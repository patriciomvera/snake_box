import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R3_H2_R1_H1_R1
import Mathlib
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
  | 0, xs => .tip (Replay.readBits 40 (xs.headD 0))
  | _+1, [] => .tip 0
  | _+1, [a] => .tip (Replay.readBits 40 a)
  | d+1, a::b::t => .fork (mkStore d (evens (a::b::t))) (mkStore d (evens (b::t)))
end C6Projection
namespace C6R7LiteralCase0
def rootWords : List Nat := [0x2,0x82,0x1a,0x9a,0x62,0xe2,0x10,0x90,0x2041081101201401802003,0x8a02402803,0x2a03402803,0x8a03402803,0x4a05402803,0x8a05402803,0x8a09402803,0x2082102202402803004005,0x8e03c03803,0x4e05c03803,0x8e05c03803,0x20c2182302602c03804007,0x3204404807,0x5204404807,0x9204404807,0x3204404805,0x5204404805,0x9204404805,0x5206408809,0x9206408809,0x920a408809,0x12222408809,0x9a0740880d,0x9a0b40880d,0x2182302602c03803405004,0x1222340880d,0x9e04407807,0x9e07c0880f,0x9e0bc0880f,0x21c2382702e03c03c05006,0x12223c0880f,0x87903,0x1220440780d,0x12204407809,0x1220840880f,0x1220c40880f,0x12204406809,0x1220840880d,0x1220c40880d,0x12208408809,0x1220c408809,0x12214408809,0x1220c410811,0x12214410811,0x2201401802002203806008,0x14224410811,0x16224418811,0x1a224428811,0x3a0640a805,0x6a0740c815,0x6a0640a805,0x12a0d40c815,0x4504a03403805409004,0x720d40c815,0x8a903,0x6e07c0c817,0xae07c0c817,0x6e0640b807,0xae0640b807,0xae0dc0c817,0x12e0dc0c817,0x12e15c0c817,0xae0dc0b807,0x12e15c1b817,0x22c2582b03603c05c09006,0x720dc0c817,0xb215c0c817,0x8b903,0x1321641c819,0x2302602c0380400640a008,0x2302602c0380400640b008,0x2302602c0380320580a008,0x2302602c0380400640b014,0x2302602c0200320580a008,0x2302601c0200320580a008,0x2301601c0200320580a008,0x8c911,0x1360ec0e81b,0x13616c0e81b,0x13616c1d81b,0x2341681d01e03806c0900a,0x13a26c0e81b,0x13e26c0f81b,0x17626c1d81b,0x1b626c2d81b,0x8d903,0x3a06c0a80d,0x7a0740d815,0xba0740d815,0xba0f40e81b,0x2382702e03c0400740a00c,0x3e06c0b80f,0xbe07c0d817,0x23c2782f03e04007c0b00e,0x4207c0c811,0x820840f811,0xc20840f811,0x420740c811,0x820840e811,0xc20840e811,0x820840c811,0xc20840c811,0xc210410811,0x6a0b414825,0x5a0a412805,0xca0b414825,0x6a0a412805,0xca0d414825,0x14a0d414825,0x6a0b412805,0x14a0d416825,0x6e0bc14827,0x5e0a413807,0xce0bc14827,0x14e0bc14827,0x6e0a413807,0xce0dc14827,0x14e0dc14827,0xce0a413807,0x14e0dc17827,0xce0dc13807,0x14e19c1b827,0x2502a0340380600a412008,0x2502a0340380600a413008,0x2502a03403005209812008,0x2502a0340380600a413024,0x2502a01c03005209812008,0x2501a01c03005209812008,0x94919,0xd60ec1782b,0x2542a83503a0580ac1100a,0x9591b,0xda0b41580d,0x2582b03603c0600b41200c,0x2582b03603c0600b41500c,0x2582b03603005a0a81200c,0xe21b41882d,0x96929,0xde0fc1782b,0xde0bc1580f,0xde0fc17827,0xde0fc1780f,0x25c2b83703e0600bc1300e,0x25c2b83703e0600bc1500e,0x97919,0x97929,0x620bc16811,0x620bc14811,0x820c417811,0xe20c417811,0x620b414811,0x820c416811,0xe20c416811,0x820c414811,0xe20c414811,0xe210418811,0x760dc1a833,0xe60dc1a833,0x1660dc1a833,0x2642c83903a06c0cc11012,0x720dc1a833,0x9991b,0x7a0d419825,0x7a0d419815,0xea0f41a833,0x6a0cc12815,0xea0d419825,0x7a0e41a825,0xea0f41c835,0xea0e41a825,0x7a0d412815,0xea0f41a825,0xea0f41a815,0x16a0f41a815,0xea0d412815,0x16a0d412815,0x2682d03a03c0700d412014,0x2682d03a03c06a0c812014,0x2682d03a03806a0c812014,0x2682d03a03c0700d419014,0x2682d03a03c0700d419024,0x820f41c835,0xf21d41c835,0xfa1d41e835,0x9a919,0xee0e41b827,0x7e0dc19817,0xee0fc1b833,0x16e0fc1b833,0xee0dc19827,0x7e0dc13817,0xee0fc1b827,0x16e0fc1b817,0x16e1dc1f837,0x16e1dc1b827,0x26c2d83b03e06e0c813016,0x26c2d83b03e0700dc13016,0x26c2d83b03e0700dc19016,0xfe1dc1f837,0x9b919,0x820e41b835,0x720dc1a829,0x720dc1a819,0xf20e41b835,0x1720e41b835,0x820e41b819,0xf21041c837,0x720dc14819,0xf20e41b829,0xf20e41b819,0x1720e41b819,0x1721e41c837,0x820e41a829,0x820e41a819,0xf21041c835,0x720d414819,0xf20e41a829,0xf20e41a819,0x820e414819,0xf21041c829,0xf21041c819,0x1721041c819,0xf20e414819,0x1720e414819,0x7e0f41d81b,0xf60fc1d81b,0x820f41d835,0xfa0f41d835,0x820f41a82d,0x820f41a81d,0xfa1041e835,0x17a1041e835,0xfa1041e82d,0xfa1041e81d,0x17a1f42083d,0xfa0f41a82d,0xfa0f41a81d,0x17a1f41e835,0x17a1f41e82d,0x1822f42083d,0x820fc1d837,0x820fc1b82f,0x820fc1b81f,0xfe1041f837,0x17e1041f837,0xfe1041f82f,0xfe1041f81f,0xfe0fc1b82f,0xfe0fc1b81f,0x17e1fc1f837,0x1822fc2083f,0x820fc1e839,0x1821041f83d,0x1821041f821,0x1821041e839,0x1821041e821,0x500600410780e018020,0x5006004107c0e018020,0x5006004107c0f018020,0x5006004107c0f01c020,0x5006004107c0f01c030,0x5002083e0780e018020,0xa0919,0xa0929,0xa092d,0xa0935,0xa0937,0xca13424845,0x9a12422805,0xca12422805,0x5106206409811421004,0x5106206409011421004,0xa2903,0xa291b,0xae13c24847,0xce13c24847,0x9e12423807,0xce15c24847,0xae12423807,0xce12423807,0xce15c27847,0x28c3183305609c11c21006,0xb215c24847,0xa3903,0xb212423845,0xd212423845,0xd216424847,0x1921a42c849,0x290320340580a012422008,0x290320340580a012423008,0x2903203405009211822008,0xa4919,0xa4929,0xa4941,0xb613c2684b,0xd613c2684b,0x2943283505a09c12c2100a,0x2943283505a09812c2100a,0xa5903,0xa591b,0xba13425845,0xda13425845,0x9a12c2280d,0xda17426845,0xda1342280d,0xda1742680d,0x2983303605c0a01342200c,0x2983303605c0a01342500c,0x2983302e05009a1282200c,0x2983303605c0a013425044,0xa6929,0xbe13c25847,0x9e12c2380f,0xbe13c2580f,0xde13c2580f,0xde17c27847,0x19e17c27847,0xde13c2380f,0xde17c2780f,0x29c3383705e0a013c2300e,0x29c3383705e0a013c2500e,0x29c3383705009e1282300e,0x29c3383705e0a013c25046,0x29c1b82f05009e1282300e,0xa7949,0xc214427811,0xe214427811,0xa213424811,0xc214426811,0xe214426811,0xc214424811,0xe214424811,0xe218428811,0xe616c2b853,0x548690720b414c21012,0xa9903,0xa991b,0xee1642b847,0x1ae1dc2c857,0xee17c2b847,0xbe15c23817,0x1ae17c2b847,0xee17c2b817,0xee15c23817,0x1ae15c23817,0x2ac3583b05e0ae14823016,0x2ac3583b05e0b015c23016,0x2ac3583b05e0b015c29016,0x2ac1d82f0580ae14823016,0xc217c2c857,0x1be35c2f857,0xab919,0xab929,0xab92d,0xab935,0xab937,0xab941,0xab949,0xab94f,0xc21642b849,0xf21842c857,0xc21642b819,0xf21642b849,0xb215c24819,0xf21642b819,0xf21842c849,0xc216424819,0xf21842c819,0x1b21e430859,0xf216424819,0x5606c0780c016424018,0x5606c0780c01642b018,0xac91b,0xbe1742d81b,0xf61742d81b,0xb614c2581b,0xf616c2981b,0xf616c2581b,0xfa1742d84d,0xfa1842e84d,0x1ba1842e84d,0xfa1842e81d,0x1ba1f43085d,0xfa1742681d,0x1ba1f42e84d,0x5706e07c0ba1682601c,0x5706e0600ba1682601c,0xae917,0xae91b,0xc217c2d857,0xc217c2b84f,0xfe1842f857,0xc217c2b81f,0x1be1842f857,0xfe1842f84f,0x1be1842f84f,0xfe1842f81f,0x1be1fc3085f,0xfe17c2b84f,0x1be17c2b84f,0x1be1fc2f857,0x1be1fc2f84f,0x2bc3783f05f0b41582701e,0xaf903,0x1c21842f85d,0xc217c2c821,0x1c21842f859,0x1c21842e859,0x1c21842e821,0x1c21842c821,0x580700610b816028020,0x580700610bc16028020,0x580700610bc17028020,0x580700610bc1702c020,0x2c03803085e0b816028020,0x580700610bc1702c050,0x5803085e0b816028020,0xb0911,0xb0919,0xb091d,0xb091f,0xb0929,0xb092d,0xb092f,0xb0935,0xb0937,0xb0941,0xb0949,0xb094d,0xb094f,0xb0957,0x1c619c32863,0x1c61ac33863,0x1c61cc33863,0x1c61cc35863,0x2c41c8350660c818c21022,0xb1903,0xb190d,0xb191b,0xb1933,0xb194b,0xb1953,0xea1b432863,0xda19431845,0xea19431845,0xea19431825,0xca18c22825,0x2c83903a06c0d019422024,0xee1bc33863,0xde19c31847,0xde19c31827,0xce18c23827,0x2cc3983b06e0d019c23026,0xf21c434867,0xe21a433849,0xf21c434865,0xe21a432849,0xf21c434849,0xf21c434829,0x1d21e438869,0xe21a424829,0x1d21c434849,0x1d21c434829,0xf21a424829,0x1d21e434849,0x1d21e434829,0x1d21a424829,0xde1b435863,0xf61b435863,0xf61bc35863,0xf61ac3184b,0xf61ac3182b,0xfa1c43686b,0xe21b43584d,0xfa1b43584d,0xe21b43284d,0xfa1c43684d,0xfa1c43682d,0x1da1f43886d,0xe21b42682d,0x1da1c43684d,0x1da1c43682d,0xfa1b42682d,0x1da1b42682d,0xfe1c43786b,0xe21bc3584f,0xfe1c437867,0xe21bc3384f,0xe21bc3382f,0xfe1c43784f,0xfe1c43782f,0x1de1fc3886f,0xe21bc2782f,0x1de1c43784f,0x1de1c43782f,0xfe1bc2782f,0x1de1fc3784f,0x1de1fc3782f,0xe21bc36869,0xe21bc36831,0xb80710d81a028030,0xb80710dc1a028030,0xb80710dc1b028030,0x5c03886e0d81a028030,0xb80710dc1b034030,0xb80710dc1b034050,0xb8905,0xb8907,0xb8911,0xb8919,0xb891d,0xb891f,0xb8929,0xb892d,0xb892f,0xb8935,0xb8937,0xb8941,0xb8949,0xb894d,0xb894f,0xb8957,0xb8961,0xb8965,0xb8967,0xf61d439863,0xea1cc31853,0xf61cc31853,0xf61cc31833,0xf21dc3a873,0xfa1e43a873,0xf21d439835,0xfa1d439835,0xfa1e43a865,0xfa1e43a835,0x1ea1f43c875,0x1ea1e43a835,0xfa1d432835,0x1ea1f43a835,0x5d07a07c0ea1c832034,0x5d07a0780ea1c832034,0xba903,0xba963,0xf21dc39857,0xf21dc39837,0xfe1e43b857,0xfe1e43b837,0x1ee1fc3c877,0xf21dc33857,0xf21dc33837,0xf21dc2b837,0x1ee1e43b837,0xfe1dc33857,0xfe1dc33837,0xfe1dc2b837,0x1ee1fc3b837,0xee19c2b837,0x1ee1dc2b837,0x1f21e43a859,0x1f21e434859,0x1f21e42c839,0x5e07c0790e81a02c038,0x5e07c0790ec1a02c038,0x2f03e03c8760e81a02c038,0x5e07c0790ec1d02c038,0x5e07c0790ec1d034038,0x5e07c0790ec1d034058,0x5e03c8760e81a02c038,0xbc911,0xbc919,0xbc929,0xbc941,0xbc949,0xbc94f,0xbc957,0xbc961,0xbc971,0xfe1f43d873,0xfe1f43d86b,0xfe1f43d85b,0xfe1f43d83b,0x1f61fc3e87b,0xfa1ec3583b,0x1f61f43d85b,0x1f61fc3d83b,0x2f43e83f07b0e41a82d03a,0xbd91b,0xbd953,0xfa1ec3a86d,0xfa1ec3685d,0xfa1ec2e83d,0xfa1d43685d,0x1fa1f43683d,0x5f07e07d0e81b02e03c,0x5f07e07d0f41b02e03c,0x5f07e07d0f41d02e03c,0x5f07e07d0f41d03603c,0x5f07e07d0f41d03605c,0xbe919,0xbe935,0xbe937,0xbe941,0xbe961,0xbe971,0xbe979,0xfe1ec3b86f,0xfe1ec3b85f,0xfe1ec3b83f,0xfe1ec3785f,0x1fe1fc3d86f,0xfe1ec2f83f,0x1fe1fc3d85f,0x1fe1fc3b86f,0x5f87f07f0ec1b82f03e,0x5f87f07f0f41b82f03e,0x5f87f07f0f41d82f03e,0x5f87f07f0f41d83703e,0x5f87f07f0f41d83705e,0xbf919,0xbf937,0xbf941,0xbf961,0xbf971,0xbf979,0x21441803,0x21c41803,0x12a23442883,0x15226448889,0x19226448889,0x1922a448889,0x15a2744888d,0x19a2b44888d,0x3305609c11a2284200c,0x15e27c4888f,0x19e27c4888f,0x19e2bc4888f,0x12223c46811,0x12223c44811,0x14224447811,0x16224447811,0x1a224447811,0x12223444811,0x14224446811,0x16224446811,0x1a224446811,0x14224444811,0x16224444811,0x1a224444811,0x16228448811,0x1a228448811,0x1a22c448811,0x340580a012223846088,0x13625449883,0x1aa2744c895,0x1aa2d44c895,0x1aa2644a815,0x1aa2d44e895,0x1aa2d44a815,0x3505a09c12a24842014,0x2d04e09812a24842014,0x1b23544c895,0x1ea3545a895,0x16e27c4c897,0x1ae27c4c897,0x1ae2dc4c897,0x16e2644b817,0x1ae2644b817,0x1ae2dc4f897,0x16e27c4b817,0x1ae2dc4b817,0x3585b09e12e24843016,0x2d84f09812e24843016,0x1722dc4c897,0x1ee35c5b897,0x1422644b895,0x13225c4a889,0x1722644b895,0x13225c4a819,0x13225c44819,0x1722644b819,0x1422644a819,0x13225444819,0x1722644a819,0x3605c0a013225044018,0x3605c0a013225844018,0x3605c0a01322584a018,0x3605009912c25044018,0x2e05009912c25044018,0x3605c0a01322584a088,0x13e2744d81b,0x1762744d81b,0x1b62744d81b,0x17627c4d81b,0x1b627c4d81b,0x1b62ec4d81b,0x3685d09e13826c4908a,0x1422744d895,0x13a26c4a88d,0x17a2744d895,0x1ba2744d895,0x1ba2f44e89b,0x3705e0a013a2504601c,0x13e26c4b88f,0x17e27c4d897,0x1be27c4d897,0x17e27c4d88f,0x1be27c4d88f,0x1be2fc4f89b,0x3785f0a013e2584701e,0x14227c4c891,0x1822844f891,0x1822844e891,0x1c22844e891,0x1822844c891,0x1c22844c891,0x1c230450891,0x1c629451883,0x16a2b4548a5,0x15a2a452825,0x16a2a452825,0x16a2b452825,0x3905a0ac14a28842024,0x3905a0a814a28842024,0x16e2bc548a7,0x15e2a453827,0x16e2a453827,0x16e2bc53827,0x3985b0ae14e28843026,0x3985b0a814e28843026,0x398570a814e28843026,0x1d22a4538a5,0x15229c52829,0x3a05c0b015229044028,0x3a05c0b015229844028,0x3a05c0a914c29044028,0x3a05c0b015229852028,0x2e0580a914c29044028,0x3a05c0b015229852088,0x1762bc568ab,0x1762b45582b,0x3a85d0ae1562884502a,0x17a2b4558a5,0x1da2b4558a5,0x17a2b45288d,0x1da2f4568a5,0x1da2f45688d,0x3b05e0b015a2904602c,0x3b05e0b015a2a84602c,0x3b0580ad1542904602c,0x3b05e0b015a2a85202c,0x2f0580ad1542904602c,0x17e2bc558a7,0x1de2fc578ab,0x17e2bc5388f,0x1de2fc578a7,0x17e2bc5382f,0x1de2fc5788f,0x1de2fc5782f,0x3b85f0b015e2984702e,0x3b85f0b015e2a84702e,0x2f8580af1542984702e,0x1822fc588af,0x1622bc56891,0x1622bc54891,0x1822c457891,0x1622b454891,0x1822c456891,0x1822c454891,0x1762dc5a8b3,0x1762dc59833,0x3c85d0b416628849032,0x3c85b0b416628849032,0x3c85d0b61682cc51092,0x17a2d459895,0x16a2cc52895,0x17a2d452895,0x3d05e0b816a2904a034,0x3d05e0b816a2c84a034,0x3d05e0b816a2c852034,0x2f05c0b51642904a034,0x1822f45c8b5,0x1722dc4b837,0x17e2dc53897,0x1ee2fc5b8a7,0x17e2dc4b837,0x1ee2fc5b837,0x1ee2dc53897,0x16e29c4b837,0x1ee2dc53837,0x1ee2dc4b837,0x3d85f0b816e2984b036,0x3d85f0b816e2c84b036,0x3d85f0b816e2c853036,0x2f85c0b71642984b036,0x1822fc5c8b7,0x1822e45b8b5,0x1722dc5a8a9,0x1722dc5a899,0x1f22e45b8b5,0x1822e45b8a9,0x1822e45b899,0x1f23045c8b7,0x1822e45b839,0x1722dc54899,0x1f22e45b8a9,0x1f22e45b899,0x1f22e45b839,0x1822e45a8a9,0x1822e45a899,0x1f23045c8b5,0x1722d454899,0x1f22e45a8a9,0x1f22e45a899,0x1822e454899,0x1f23045c8a9,0x1f23045c899,0x1822e44c839,0x1f22e454899,0x1f22e44c839,0x17e2f45d89b,0x17a2ec5989b,0x17a2ec5589b,0x1f62f45d89b,0x17e2ec5589b,0x1762cc5589b,0x1f62ec5589b,0x3e85f0bc1762c85503a,0x1822f45d8b5,0x1822f45d8ad,0x1fa3045e8bb,0x1822f45d83d,0x1fa2f45d8b5,0x1fa2f45d8ad,0x1822f45a8ad,0x1822f45a89d,0x1fa3045e8b5,0x1822f45a83d,0x1822f45689d,0x1fa3045e8ad,0x1822f45683d,0x1fa3045e89d,0x1fa2f45a8ad,0x1fa2f45a83d,0x1fa2f45689d,0x3f05e8ba1682b04e03c,0x1822fc5d8b7,0x1822fc5d8af,0x1fe3045f8bb,0x1822fc5d83f,0x1822fc5b8af,0x1822fc5b89f,0x1fe3045f8b7,0x1822fc5b83f,0x1822fc5789f,0x1fe3045f8af,0x1822fc5783f,0x1fe3045f89f,0x1822fc4f83f,0x1fe3045f83f,0x1fe2fc5d8b7,0x17e2dc5789f,0x1fe2fc5b8af,0x17e2dc4f83f,0x1fe2fc5b83f,0x3f85f8ba16c2b84f03e,0x2023fc608bf,0x2023045f8bd,0x2023045f841,0x20230458841,0x400608bc1702c050040,0x400608be1702c050040,0x400608be1782c050040,0x400608be1782e050040,0x400608be1782e058040,0x3045f0bc1702c050040,0x400608be1782e0580a0,0x38c62883,0x38c63883,0x38c65883,0x38c69883,0x38c41843,0x1d236464849,0x1b232444849,0x3a06c0c918c31044048,0x3a0680c918c31044048,0x360680c918c31044048,0x3a06c0d019231862048,0x3a06c0d019231862088,0x3b06e0cd1943104604c,0x3b0680cd1943104604c,0x370680cd1943104604c,0x3b06e0d019a3286204c,0x3b86f0cf1943184704e,0x3b8680cf1943184704e,0x378680cf1943184704e,0x3b86f0d019e3286304e,0x1fe3bc6f8cf,0x1a233c66891,0x1a233c64891,0x1c234467891,0x1a233464891,0x1c234466891,0x1c234464891,0x1b635c6a8d3,0x1ea3746c8d5,0x1ba3646a895,0x1ea3646a895,0x1ea3746a895,0x7a0dc1aa34862094,0x7a0d81aa34862094,0x6e0d81aa34862094,0x7a0dc1b0354690c4,0x1c23746c8d5,0x1f23d46c8d5,0x1fa3d46e8d5,0x1be3646b857,0x1ee3646b857,0x1b235c4b857,0x1ee37c6b897,0x1ee37c6b857,0x1be35c4b857,0x1ee35c4b857,0x3d86f0d71a43184b056,0x3d86c0d71a43184b056,0x3786c0d71a43184b056,0x3d86f0d81ae34863056,0x3d86f0d81ae34863096,0x1fe3dc6f8d7,0x1c23646b8d5,0x1b235c6a8c9,0x1f23646b8d5,0x1b235c6a899,0x1b235c6a859,0x1f23646b8c9,0x1f23646b899,0x1c23646a8c9,0x1f23846c8d5,0x1c23646a899,0x1c23646a859,0x1f23646a8c9,0x1b235464899,0x1f23646a899,0x1f23646a859,0x1c236464899,0x1f23846c899,0x1f236464899,0x3e0700d91ac3204c058,0x1be3746d89b,0x1f63746d89b,0x3e86f0dc1b63486505a,0x1c23746d8d5,0x1ba36c6a8cd,0x1fa3746d8d5,0x1c23746a8cd,0x1fa3846e8d5,0x1c23746a89d,0x1c23746a85d,0x1fa3746a8cd,0x1ba3546689d,0x1ba3546685d,0x1fa3746a89d,0x1fa3746a85d,0x1fa3746685d,0x3f0700dd1b43304e05c,0x1c237c6d8d7,0x1c237c6d8cf,0x1fe3846f8db,0x1c237c6b8cf,0x1fe3846f8d7,0x1c237c6b89f,0x1c237c6b85f,0x1fe3846f8cf,0x1c237c6789f,0x1c237c6785f,0x1fe3846f89f,0x1fe3846f85f,0x1c237c4f85f,0x1be36c6b8cf,0x1fe37c6d8d7,0x1be36c6b85f,0x1fe37c6b8cf,0x1be35c6789f,0x1fe37c6b89f,0x1fe37c6b85f,0x1fe37c6789f,0x1fe37c6785f,0x3f8700df1b43384f05e,0x3f8700df1b43584f05e,0x1c237c6e8d1,0x2023846f8dd,0x1c237c6e861,0x2023846f8d1,0x1c237c68861,0x2023846f861,0x1c237c50861,0x2023846e8d1,0x1c237468861,0x2023846e861,0x1c237450861,0x400708dc1b034050060,0x400708de1b034050060,0x400708de1b834050060,0x400708de1b836050060,0x3846f0dc1b034050060,0x400708de1b836068060,0x400708de1b8360680a0,0x39471863,0x39c71863,0x3ac71863,0x3cc71863,0x1f23a4648a9,0x1f23a464869,0x1f23a454869,0x1d232454869,0x748e61c832054068,0x7c0e91cc39054068,0x7c0e91cc39064068,0x1da3ac718ab,0x1fa3b46686d,0x1fa3b45686d,0x3f0768ea1c83305606c,0x7e0ed1d43905606c,0x7e0ed1d43906606c,0x1fe3bc678af,0x1fe3bc6786f,0x1fe3bc5786f,0x1de33c5786f,0x7f0ef1d43985706e,0x7f0ef1d43986706e,0x1fa3e47a8d5,0x1f23d46a8b5,0x1f23d46a875,0x1fa3d46a8b5,0x1fa3d46a875,0x1ea3545a875,0x3f07c0f51e43905a074,0x1fe3e47b8d7,0x1fe3e47b8b7,0x1fe3e47b877,0x1f23dc6b8b7,0x1f23dc6b877,0x1f23dc5b877,0x1fe3dc6b8b7,0x1fe3dc6b877,0x1fe3dc5b877,0x1ee35c5b877,0x3f87b8f21cc3585b076,0x3e07b8f21cc3585b076,0x3f87c0f71e43985b076,0x2023fc7c8f7,0x2023e47b8f5,0x1f23dc7a8e9,0x1f23dc7a8b9,0x1f23dc7a879,0x2023e47b8e9,0x2023e47b879,0x1f23dc74879,0x2023e47a8e9,0x2023e47a879,0x1f23d4748b9,0x1f23d474879,0x1f23d45c879,0x2023e4748d9,0x2023e4748b9,0x2023e474879,0x2023e46c8b9,0x4007c8f41d03605c078,0x4007c8f61d03605c078,0x3e47b0f41d03605c078,0x4007c8f61e83605c078,0x4007c8f61e83a05c078,0x4007c8f61e83a06c078,0x4007c8f61e83a06c0b8,0x1fe3f47d8db,0x1fe3f47d8bb,0x1fe3ec6d87b,0x1fe3ec5d87b,0x3f87e0fb1e43a85d07a,0x2023fc7e8fb,0x2023f47d8f5,0x1fa3ec7687d,0x1fa3ec6e8bd,0x2023f47687d,0x2023f46e8bd,0x2023f46e87d,0x1fa3d47687d,0x1fa3d46e87d,0x1fa3d45e87d,0x1fa3745e87d,0x4007e8f41d83705e07c,0x4007e8fa1d83705e07c,0x4007e8fa1e83705e07c,0x4007e8fa1e83b05e07c,0x1fe3ec7b8df,0x1fe3dc778bf,0x1fe3dc7787f,0x1fe3dc6f8bf,0x1fe3dc6f87f,0x4007f8f61dc3785f07e,0x4007f8fa1dc3785f07e,0x4007f8fa1ec3785f07e,0x4007f8fa1ec3b85f07e,0x2023fc7e8f9,0x2023fc7e8e1,0x2023fc7e8c1,0x2023fc7c8e1,0x2023fc7c8c1,0x2023fc708c1,0x2023f47c8c1,0x2023f4708c1,0x2023e4708c1,0x1011fc3f0700c0,0x1011fc3f07c0e0,0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83ac750e91ce398728e41c6388700df1bc3706d8da1b235c6b0d51a834c690cc194,0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83ac750e91ce398728e41c6388700df1bc3706d8da1b235c6b0d51a6348660cb194,0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83ac750e91ce398728e41c6388700df1bc3706d8da1b235c6a8d41a6348660cb194,0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83ac750e91ce398728e31c43806f8de1b836c6d0d91ae3586a8d41a6348660cb194,0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83ac750e91ce394720e31c43806f8de1b836c6d0d91ae3586a8d41a6348660cb194,0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83ac750e91cc394720e31c43806f8de1b836c6d0d91ae3586a8d41a6348660cb194,0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83a8748e71cc394720e31c43806f8de1b836c6d0d91ae3586a8d41a6348660cb194,0xca814,0xca894,0xcb816,0xcc818,0xd2824,0xd28a4,0xd3826,0xd38a6,0xd4828,0xd582a,0xd58aa,0xd682c,0xd782e,0xd78ae,0xd9832,0xd98b2,0xda8b4,0xdb836,0xdb8b6,0xdc838,0xdc8b8,0xde83c,0xde8bc,0xdf83e,0xdf8be,0xe0840,0xe08c0,0xe28c4,0xe38c6,0xe48c8,0xe58ca,0xe684c,0xe68cc,0xe784e,0xe78ce,0xe98d2,0x1d5,0xeb856,0xeb8d6,0xec858,0xec8d8,0xee85c,0xee8dc,0xef85e,0xef8de,0xf08e0,0xf4868,0xf48e8,0xf686c,0xf68ec,0xf786e,0xf78ee,0x1f1,0xfa874,0xfa8f4,0xfb876,0xfb8f6,0xfc878,0xfc8f8,0xfd87a,0xfd8fa,0xfe87c,0xfe8fc,0xff87e,0xff8fe,0x201,0x608a513210412819,0x608a713210413819,0x708a913218414819,0x648b71321241b819,0x6b8b713215c1b819,0x708b71321841b819,0x6b8bd13215c1e819,0x7c8bd1321e41e819,0x708bf1321841f819,0x648c113212420819,0x6b8c113215c20819,0x708c113218420819,0x748c11321a420819,0x778c11321bc20819,0x7a8c11321d420819,0x7c8c11321e420819,0x6b8c913215c24819,0x708c913218424819,0x7c8c91321e424819,0x7c8cd1321e426819,0x6b8cf13215c27819,0x7c8cf1321e427819,0x6f8d713217c2b819,0x708d71321842b819,0x748d71321a42b819,0x778d71321bc2b819,0x7c8d71321e42b819,0x7c8df1321e42f819,0x778e11321bc30819,0x7c8e11321e430819,0x7e8e11321f430819,0x7f8e11321fc30819,0x7c8ed1321e436819,0x7c8ef1321e437819,0x7a8df14e1d42f827,0x7c8c11521e420829,0x7c8d71521e42b829,0x778cd1561bc2682b,0x708c115e1842082f,0x6b8c116e15c20837,0x708c116e18420837,0x7c8c116e1e420837,0x708d716e1842b837,0x7c8e116e1e430837,0x6b8c918215c24841,0x708d71821842b841,0x7c8d71821e42b841,0x778e11821bc30841,0x7c8e11821e430841,0x7c8ef1821e437841,0x7d8f91821ec3c841,0x7c8e11ae1e430857,0xb,0x8b,0x13,0x93,0x4c018,0x23,0xa3,0x54028,0x5602c,0x1982b02602c,0x2b03802c,0x5702e,0x5a034,0x5b036,0x60040,0x64048,0x6604c,0x6704e,0xd4,0x6b056,0x70060,0x70,0x7c078,0x7e07c,0x7f07e,0x3506604c,0x3303804c,0x1f83303e04c,0x1fc3383f04e,0x8304600c,0x15f20d,0x1692bf,0x1732d3,0x17d2e7,0x1872fb,0x88050020,0xc9187a21,0x19c325,0x1a6339,0x1b034d,0x8c058030,0xdd9b0a31,0x1c5377,0x8e05c038,0xe81c5a39,0x1da3a1,0x1e43b5,0x1ee3c9,0x91863046,0xfc9eea47,0x9286504a,0x2033f3,0x1021f9a4b,0x94068050,0x107203a51,0x107a04a51,0x94869052,0x21841d,0x21941f,0x10ca0ea53,0x9606c058,0x111a18a59,0x112219a59,0x22d447,0x22e449,0x23745b,0x23845d,0x24146f,0x242471,0x24b483,0x24c485,0x9b07606c,0x12b24ba6d,0x12ba4ca6d,0x2604ad,0x2614af,0x26a4c1,0x26b4c3,0x2744d5,0x2754d7,0x9e87d07a,0x27f4eb,0x13fa74a7b,0x140100,0x14527fa81,0x515,0x81042004,0x295205,0x81843006,0x29f52b,0x29f207,0x150295a07,0x8284500a,0x15529fa0b,0x155aa0a0b,0x2b4555,0x2b5557,0x84849012,0x15fab4a13,0x1602b5a13,0x2c957f,0x2ca581,0x8704e01c,0x2d3593,0x2d4595,0x16a2c9a1d,0x16aacaa1d,0x8784f01e,0x2dd5a7,0x2de5a9,0x16f2d3a1f,0x2df5ab,0x16fad4a1f,0x1702d5a1f,0x88851022,0x1742dda23,0x174adea23,0x1752dfa23,0x175ae0a23,0x2f25d1,0x2f35d3,0x2f45d5,0x2f55d7,0x2fc5e5,0x2fd5e7,0x2fe5e9,0x2ff5eb,0x3065f9,0x3075fb,0x3085fd,0x3095ff,0x31060d,0x31160f,0x312611,0x313613,0x31a621,0x31b623,0x31c625,0x31d627,0x8e85d03a,0x325637,0x192b1aa3b,0x326639,0x19331ba3b,0x32763b,0x193b1ca3b,0x32f64b,0x33064d,0x33164f,0x33965f,0x33a661,0x33b663,0x343673,0x344675,0x345677,0x34d687,0x34e689,0x34f68b,0x35769b,0x35869d,0x35969f,0x3616af,0x3626b1,0x3636b3,0x36b6c3,0x36c6c5,0x36d6c7,0x9686d05a,0x1bb36ba5b,0x3776db,0x1bbb6ca5b,0x3806ed,0x3816ef,0x99072064,0x1c5b80a65,0x1c6381a65,0x99873066,0x396719,0x1cb38ba67,0x1cbb8ca67,0x9a87506a,0x3a172f,0x1d0b96a6b,0x1d1397a6b,0x3ab743,0x3ac745,0x9c879072,0x3b6759,0x1db3aba73,0x3c076d,0x3ca781,0x3d4795,0x7a9]
def store : Replay.Store := C6Projection.mkStore 11 rootWords
def prog : ReplayFast.Prog := (.seq ((.seq ((.seq ((.seq (ReplayFast.packedGroup 6 0x2dbe22e82e116dd2e5e0fb8212972b0e0c1bb4b938b2217f25c8c06300be0b8418e8346971b18145c645c58b8a17925c7c899112619f40038578971b13f42914b7980c6017c229831f16f12e2e1a382bd08e92e2634b8b878dce1abe3578b858d8215e25c1c60517012d7e0478b5e970316ac2e44b7f87d204b2369c6db0da61b925bec31f068d2da634b8b6896f7141c2f24b7996de0d1a30ec61d0c852dde335859d0a492dd634e8b68968b22ec5a24b7389da136a5b8c06300be0d145b7c48f08e914d607f853496db18142d585d096d710dc1bb45b988360fe229ac5b913a514962b785250a692da62d088bb0db5023e2a2808f13c52d8e031806100be2d8a5b3c49107f52d9635b86dc8ee3167c3b88b4096c72d8c10d476f8b3e1dbc2b44b6388360fea29ac56f0ad214e429a4b618fea1bda5afc9d70a8627122ddc5bb13ad2d7629686610acd1a1605b868496b7080c26d4b5989fa1c02018c0e5006204125abc37906ed2d5619284da96a70c1c2594b518ca22d3e2a08568969b037c08d4b4b8d5a1b7a5a4c03f00d115b6396853b0e5d03c62b685510acd00ae01580f1020d2d1e0778106968b1e143ef4b438a822d02332c52d0cca159a325c5410c952d0627a86570ad1192e325852d0ad52cfe21f8826967b1e6459dc7a30af11c7e38f878110e61dea59bcb3706ed0a761f1829d07f52ce61a584eb09b52cd607780df021d2cae0fd83e50426299e20d83fc8e3b1c7459a47778eee2caa532ca6714c92cde1bc80109667070421e8472965f036c177834690071a0433f82eb05de0bc44ed89c50de21fce27b86fa8fe301b409d8145028e274c4e589d90d6616dc32785fd0a161b720e9c4db09c6074c24a84970162099c13147ef93ce1a0c33f83fb07fa0e8c1e483cb079a276c3f6c9dd139a1bc43bcc4fd0e051dde5978b330e3b2cdc59c8b3d1675002e401800a8013002c3f980088e37002c3f880088e33002c3f780088e2f002c3f68008800f1de400347158eee001a007c71d001d1c4e38d800e8de31c6400746ef8e2e003a376c715001d1bae389800e8007002c37880028dd3002c37780028d07002c37680028d03002c37580028cff002c37480028cfb1a0c003467b8d02001a33cc67f000d19de33e80068c1f19ec003460d8cf2001a305c677000d1826307800e8c0f183400746058c16003a2d4c609001d169e303800e8b4b181400745a3800616a400545a18b4e003a2cfc5a5001d16762d1800e8b37168400745978b3e003a2cac59d001d164e2cd800e8b23165c003458f8b2a001a2c6c593000d16262c880068b0f163c00345858b1a001a2c1c589000d16062c380068aff1614003457d8b06001a2bdc581000d15e62bf8006800b001c2be80048aef001c2bd80048aeb001c2bc80048ae7001c2bb80048a53001c2ba80048a4f001c2b980048a4b001c29480028a47149c007400d801e14940064521801e148c006451f801e1484006451d801e147c006451b801e14740064519801e146c0064517801e14640064515801e145c0064513801e14540064511801e144c006450f801e1444006450d801e143c006450b801e14340064509801e142c0064507801e142400645058a0e003a281c505001d13fe281800e89fb13fc00744fb89fa003a27cc4fb001d13de27c800e89eb13dc00744f389ea000a000c00309e60002278c00309e20002218c431001110be2178008885b10b4004442b885600221dfc3bf00110ef61de800887770eec00443b9877200221dbc3b700110e5e1cb8008872b0e540044393872600221c8c39100110e361c6800887170e2c0044389871200221c3c38700110e161c2800886ef0ddc004437580120dd4005437380120dcc005437180120dc4005436f80120dbc005430386060012180c30100090bfe17f800485fb0bf400242fb85f60012154c2a900190a9e153800c854b0a9400642a385460032150c2a100190a7e14f800c853b0a74006429b853600320e9c1d3000907460e88004828f051c0064145828a00320a1c143001905060a0800c827f04fc006413d827a003209dc13b001904e609c800c826f04dc0064135826a003206ec0dd0019036e06d800c81b3036400640d781ae003206ac0d50019034e069800c81a3034400640cf819e0032066c0cd001903260648004818f031c00240c381860012060c0c1000902fe05f8004817b02f400240b9800a02e400340b7800a02dc00340b5800a02d400340b3800a02cc00340b181620012057c005015e001a056c005015a001a055c0050156001a037c00d00de003a036c00d00da003a035c00d00d6003a034c0690019019e0068067001d01960068065001d018e0068063001d01860068061001d017e006805f001d0176006805d001d016e006805b001d01660068059001d015e0068057001d01560068055001d014e0068053001d01460068051001d0136006804d001d0126024800c808f011c0064045808a0032021c00d0086003a01fc03f001900f601e800c8077003401d800e807300e40064037806e003201ac035001900ce019800c806300c4006402f805e0032016c02d001900ae015800c805300a40064025804a0002011c023000100860108000803b0074000401b8036000200cc0190001005e00b8000802b0054000401380260002008c0110001) ((.seq (ReplayFast.packedGroup 6 0x21c3a74975853a279a3c7c9e10e2e0024374867f0e5a1cac3c28826861b27844f2875101261ba433f856d0f0e1e143c1877d13d6277418682f30f1e2aec4ba8b6113b12e5e374868108ea2a542418749011202724bac9e515760bcc5b0897495771ba4340845508ba117c55d89ec96c30a7c4f383a30792051c59dcbb708e925d632f8609053e1c6400486e90d0226744f6845515ae1f2c4f383c912ea1d243a585538aa6210256bc99d0b421c6400489c3137e1ba434089ef0dba15e435a87a30b0e21043a6499d8b42270c4df86af133722dc36e497593ce0e8c17987170e32117423a849107f201940a08145152a273427a89750b5620042e4478f93ca0c3417989e10cfe1d44374856d0f0627743c2877d0f0e024c4e189bf0d022074333872b0a6614b43c786090b4222f44cd89ef0dba1b6c2bc85870c3e1e8c3a687e10e92214428e899d0b91266e4f288bd0b421824333800113861ba434080d91336269c4d8809b09ca2b0c4f6845503ee2b544288ad70fc21d2428e80890a9e161c2e4861f0dcd2b5e4f6879f0f4a277c26d83e313cd2b5600089c30dd21a043a587470f462b2e044854e95871ba4340882915771e843a5478f85e627ac4ec80d90136102c14f89e707460f240a383f8861b278433f87510dd215b43c189dd053e1e144f5809313d22074333872b0a6614b418689d901b217ac052821d0f1e22cc4f389ed13e7051c5cb478f93b227a4435882913da279c0fb8147042517ae4f486e90d02021c04487470e9e1d2441889ed0f961e7c3d281f710ca277c3fc89e70792051c1f18b7307f10c364f48667103a1e0c4ee829f0f0a27ac3be87870ea21c6c38b89c3137e1ba434086090b4222f44fa886510521fe44f689e70792203418680d903ee051c1fc841b08161d7405281ef03c2021c04486e7139a1d242d587a30bd619e42bc430d8c1227a433389c3137e1ba4340830d157627bc36e809f0af2161c2c880870e91024e4f089c3137e1ba433f81b3035606d40d781a5012627a44ec89cb13aa1d54304856d103a1cac29985310a5a0f4c55d830d014601ac06d8ac313ca147445e877d0fc21d6e4f78b3a861b27a44ec8609138626fc1aa840b061a27942d088bd0f061df44f786dd0db627742bc86c10d761a4c14f89ed13a627344f38135079e2f9a186c9e913b2182455d8755138626fc374868101b60c24152830d0b4222f43be87cd13de1b742bc86c10b0e27b43a4831f06a10f4e0d789cb13b613e43ad430d93ca0c241a282a913cd0c26186830907a61e3c4f94ac38a62272c4ec860913d21d540008719138626fc4e4806b01b6279445e877d13ea27bc36e86db105e15e430f86bb0ba214d42df4abb8eaa27644e189bf0dd21a0417682e713ca168445e877d0db61b745ea8ab38b0e16443a4475b93b61a0433f81b3035e27a44e5875b16c12aae22982e508e92a8e1d4803903822f1420883f88133167404c8568953300b411c8252952b11740438bbb08e92a2e15f82bd051d02ae56a8acd158a2af455a8aad154a2a5c5458a8f152a2a645518a931556149c5598a89157602ac5618ad315ae2b2a5f4c31f068d189e1d183a70df114ee312853b0c4d17a62f4860f0bc92ece06d8bb289e715f4279853697c71fd43fc8be28e4b21b4392886697cf0f941fe4be58dde1e9c3f44be387fe10741294be187ca0fea1dbc3f9076e0fea3aec14704351a6e016823d004d15162a2875d0ad1002e2f285ed001620322c5c443044e0e3a27dc4fb0d36162a033c06700b609dc13a830304522f7e05880bb00212a864e389c9154129d64de89bf14e929fe4e089c314fd2f762498495092e12641bb837d01612f6e0ee80dd096613141a24bd9816603540624217842e019410c4bd78ec61e0c3ef4bd58d0e1a542bc4bd38c0e22ec34e86e697a3117422989d70d6e27b25c1c9e513b2051c06e834706ca08440f081dd139a2e0c4ea4bcf8ea227ac4f688bb0f0a1e843f24bcd80da16a42d289d9139a03640f082108b67003428d85b281db16b407689cc979707540ed80b09793145c28885b38cfe1a0437c45a38b4627344ea80ed0b652f1e2ca85970af12f160a283a902092f0e01d84f5020d2f0627b87fc8f871f0c3d38346823304ec02483e900d204bc08c83fe977f20a441b8474977b036c04387931777120c04e477389ee1dcc2b84bb98486091c0084bb789220fe25dac107090a11ca5d9c2e3010e02725bfc04916fd2ec614d8087063a02745d7c355068d2eb6154831d07d20d1c21283fc97571a2c35085789753036c01a8087035e029a5d3c4130822042402c811a8f271174170847487a71e4c1e9488d828e0fea222c30705420d12188c1dd07920c44446844509652e961ea81e109652e8e11a825286970c941a8416d8696019c1a7416982da05a408d4b4985422d224fac663103a21aa4f8c59d0cde1b724f7c6dd0c161b6a4e8c3af16691dee05c877a8267023c2a6412d826604b24e7c0d701a22a245498a9d151d201e35586b50af1060604d818102e11e5638a85788e9f1d1c3a7874887a3201440383d087af0184029812d07ca0fa44fa43d38f2a0c244f743d187ae0f4c1e889ce87af27441eb89f0974306b422e8474970b1b6c36e868b17092e7e1928348973b1d243a3845f0e9e21025cdc3e507f52e661a4842507f1) (ReplayFast.packedGroup 6 0x14dc395881f109210041738087028a0fe4263840b082212cc04f8165020914de27889c300ee14da096c1f71396050c4e980ef07de012409681068d8725cc4d389b115a918ae4ec813d026e27344e98689169518a64ec89ef1396041408380ef13a61ab436f86890c52273406f89d48bd714b44ea43b38426086c34686e6832b06744e589e113ca1d4438b87190d0219fc4ed800f0dfa06544f483b30ffd14ce4f589e913c21c5c00486e90cfe1cbc2b68b3e80ef14cc03b89d488031ba434087470c562b52186c2e9152906564f289db001e19fc34089e10ea21bf40ce89cb01261fdc4f38145032a1004426830c8803272c4f3814513ca1d4433f868113b6003c37d851b0a12146438d87190fc21f7c3cf87a10f4a1e143c189df13da27ac4ee83e30792206420084ed0822136c083820303fe122e07d85fd13a50c364ed89e10ea219fc340800f0df613dc37e80930dd222f4459886110a6217c4ec89ed0e561cbc60080d903ee02245fc82130a660874052419593ca276c007867f0d0227843a886fd033a024c3748831032a22cc42989ed0e5e11943e5874a832b20c44e589e513b6003c33f86810ea21bf44f381450fee1bec27b85190fc21e7c3d089df13da119414e8ad508220654083419d93c227943a886810cfe06744ed800f056b13e437d419d93c227943a8848b157627a4418819d13b2182433685a1117a27bc36d8b3d0f0e1df456b419d891627944f08751157627a4418830d13aa1ba434082b513da11940ce874713d6206c5fc42b5891627944f08751157627a441886e90d021e84561874d056a2fda0cec1dd01b227843a88abb13d220c404986e90d0219fc0ce84650e8e1d2c044879f13be17ac3d188670f961b0c2ad872c8f471fe44f381470eba106c14e46c381b22784374867f117a1f2c10b872d043a01dc05245eb957627a441886730cb22b52245c30d13aa27844f2875101261ba4340867f091627a436180d90bd60b9c56189ed03ee1e8c397881b13d60774601874b0f3e1e944ef8bff13cd1e8e4f289e10ea227a456189ed03ee03644ea878513d607743d1879f0f4a277c5ff89e696e71e0c4ee878517e91e8e4f089e50f0627743c280d913aa1d4437486810e921d2c5fe8bf88d8727844f28751138626fc374868113b2182433685a1117a27bc36e86db167a1e1c3c287830efa15e44ce89eb13ba1e8c2c386bb0d8627b414f87490fc2274c4f386ef02760f941e489df17ce0cb45b94b3d93c227943a889c3137e1ba433f872d0fd215fc59e45eb891627a418689d513c227943a880930dd21a0433f80d917ee17ac397872d103601dc4f581dd18061d1c3a680870f42029c4f6821d03ee1d744f34c0393ca20a442289ed0fd207dc3cf87a513be279c5ffc3e30eba13a426d45eb89162fdc06c89e9061a27544f089e50ea2024c27889c30dd219fc3c387850f0627ac4ee81dd053e2ffc39580770a6e15942f580a7043a300441489ed03ee1d744f34c0193d21ba4340874d0f9621aa5ffc9e50f0a27ac0ee878313ba03643a886e90d022ff43a3874d010e1e844f681f717ea130c25e821712d202725fec9eb03ba20a44f681f717ea130c3ae89e697ef03644f4830d13aa27844f28751012602245fc881b17f62fdc4f588290e7a07744f687e903ee1e0c4ee8bf509861d744f34bf993c21ba433f872b0e5e1e1c5f74bf7811203644f4830d13aa27844f28751012600044e186e90cfe206c4f581dd17f62fdc5fc872d0f421e8c03b855b17de27b42a78bf1014e15fc0fb862b0c621f7c10e800d0dce085a5fdc9e1103627ac0ee80d90dd219fc45e89e7028e084410e84c3014e01dc3968783062227725fcc9e50ea22fdc3f4c7e90a421f925fbc9e9103627ac4f287510f06277414f8bf70abe219c3fc8bec97ef036404e84bd17eb27ac18889e697df275427889c300ee156c29b4bed93ce051c3c189dd07921e3e18884c707f1122e18689d513c227943a880930dd21a0433f82f309161cb439587870f0a1e0c3be844113d627743c7885510b6212c56b80d903ba2fbc0448bed0e96262404e84bd0622279a5f6c2f313d611043cf87a113be2fb44f64bef81b21ba434087470e9a021c4d889890f4202744f6821d03ee085a56bc9c3137e1ba434089d90c1216844f786dd0af21e8c2c3874c89170bcc18689d513c227943a8809309e2270c03b8bf117de09ac3c387850f061df429b89eb13ba15942ad843d08f2120c2458bf50fc200345b08ad697eb0bcc21e879f0f42277c5f689ec95af2b5c4ec448b8e32002437486810f961d343a4808712ba029c42080d9116e2762135c9d513c227943a8871700121ba433f872f0882209c4f383a308ee1224245849104d62d143ef87e713b222bc3cf814713da25d44ef426b93ca1d444f383a3054e1c6400486e90d021bbc007871313be094c12889dd046a09ac3f2874b0e9222bc2a9426b93be279c4f287a10f4a27b41f189750806015c135829097df27944ea807717e20bcc4f087510dd219fc5f7872f1036215440f89eb0fbe1f9437787130f42277c5f9c9dd17da27b25f8c4f11386166c2cf853697df275403b82f313ca1d4427889c30dd21a043c387850f0614dc4f589dd1312156c21e8ac30e9227b43cf89df17db0a7c4f383a307920f8c23f849108052fae2ad87469777))))) ((.seq (ReplayFast.packedGroup 6 0x1d5437b87f50fee262c17184f306120d2c2d880930dd21b6c373851509ee25ac37d86f10dda27744ef878f13121cac435855b10521d244f687150f4a04b24c4c7551036211c3cb80050d851e3e4ed867f0d021bdc4f387f5139605143fb89e10dd216043c8872b13d620741e4878f13a914564f0875505c61bf433f82ed0d02276c37b83090dd226543a3874f108e27b439585810a291bf637486811565145617689db0cfe1a0437b89e70fea272c0a287f705c616c406d86e912fe26543a487cd0e2a0d243d2842517c2274a279c07d13c21d542d8809313861ba4340867f0e5e15b4396881b00ee27ac28a84f30802149c2cb857f12fe262417682e313b6262c37b8857108e214c37389950e8d1bde37b851d0df92656318884e9317276c340867f001a146c37d498981b6026c1aa896292ff25fc4c0c32b0f7e27b24bfc97b0dd21a043a5874d063e213c4f686310ca6268c45a86e092f71ba43408829105e27b4427832b063e1d224b1c34706a20c1c3ad484f8002270c565475b8d0619fc4ee87130e09145640d89eb00ee207c3aa85b101b61a0c37486810cfe19bc295855b0ac6212c4148831108e21144f6854f0e920cac42882ed109e0d1c1a887d10eb60c1c28a870513b9213e4f58425109e01b430486071396279c4e689558752216e1e583f890a31a0433f86f713b5213e4f6866f13d6275406d836506c2213c0fb81dd02e2086c4aa81430b92272a427c4eb13da0cac2ce866f138626fc4f889ef0406164426d85790f66277c1f189e68eb716744e189bf12d61e643ad454f81b6260c04382e3063e153a425c0db0dd21a043a3874d1306021c17189810a9f2ebc053434b93c21d5437486810cfe153c290800d06962624427872f0e5a212c5f5434b80fa0d2c1aa82ef13c21d5406d80930dd219fc04d87a300ee212c395484f8cde25cc42786db0b062142427c98913c21d5437486810cfe213c42a87470ab61caa428c973131219bc4f08755138626fc37486810cfe27c44f786c310961cac2ad87490e2a1e562c885788d87270c4df86e90d021d1c3a5853f0f29153e03e834b084a0d6c1aa84c505de27843aa8093138626fc34186e90d0219fc2a7881d1036207c42a885b109621644ea89eb0f46263c2ce898912e61d1c3a5855b0aba14fc39686ff06121c544ed860312c6160c25987970af226544bd89ef0a2a1c0a301c6e10db6180c03686090c0e274c4e589d11399153e17789e10eaa036c37486810cfe1cac39780770b02026c4c785650ab615842b1898912e61d1c3a4874f10a2213c38a898b13da1bfc4ed854f12fe1f142c889f100da18244ba83af1395153e4b9871b0e32270c4df86830d02277c3dd857913de14342d4870b132e205a1a5c2ef13c21d542d880db0002270c34186e90d0219fc4d3898f137626ac3618ad513da212c39783090f9a1f641a5874913be022438685850a9d269e17789e10eaa16c406d86830dd21a0433f8345068e0c24397856d0e5a206c425807713d611144ee89a70e0a1bac4ef8327063a1d2a4d3c9c30dd21a042be84f317de262c3a6486193ba1a0c340867f0de21bfc28887048f47036c3748681013a2ecc3cfc0890e8d1b0e4dd8ac28b630aa44f342a186121e143c5834505422772135c7bf0e95067609b8b4680fb01f44f3419593d6276440e881f13aa077410884c30965059610e821280fb27844f2875102ca166c2cf8401033a272c2d089d90286065404983a904d601f2200c9e10dd219fc2b685370e5909ae15385a10b3e01ac3a880bf080227b4561808704d510064ec81f70426106c1fc426b854e2b0c173809d043f102c1fc407d832a06744e583a913ca05942d089e10ea2024c4f482f3157601f20b2c195033a272c4f089e50ea2024c4f382a7028a0ea410f89e905e62aec0b280bf167505964f489e113ca1d44374867f0ada09aa05fc7850f0627ac1e489dc80fb27a44e5814513c2271c00189bd1382276406c8475090e120c242821304220414083818d01ee029c03b8165017e006403cc07900fa004210fc195033a272c4f383a9028a0a9c4f089e50ea2024c38d87170802276406c80310f0a1e0c4f589dd079220341fc841b0822084c108810503ee07cc0ee81e103ca27b44e989d5139a1e844598bcd0b62179428b87e08063276406c89cb13ce05144f089c7000626f44e086e90cfe1cbc2b6872d1036207c4ea807713d60774108821f0446106c0828107006205dc1db80e701f203dc008814b16ad10060ca819d1396279c1d48145054e27844f2875101261c6c38b86e90cfe22f420085290f0e2cf4397856d0e5a1fa43ef881b13aa15f43cf87a1001a1c4c4f589df13da27741f183c907f62034208810501be03a42f289cc8803279445e8195033a272c4f383a9054e27843a880930dd219fc200872f0ada1cb43f487df103614dc3d087990e2627ac33789ed13ba0f2442f440193ca22f40ca819d1396279c1d482a713c21d4404987170e321e143c1877d13d627741e4840110be27b44148ac30f461b0c43389ad0ff9217e4e589e7028a0fe420d8411020e03bc4e98bcd0f4a1b7437380d903ee07943ae47a5938626fc35686bb0af11e8e4f287a1133a00343f0440193c227943c289eb13ce1e0c4ee83c90f1206540ce89cb07520a9c3a880930dd219fc331866f13aa) ((.seq (ReplayFast.packedGroup 6 0x27c44e988b9109a17fc2fe89eb0b8207ac35481770bb612a42e4814507f91eee38a8583138626fc37587bb0f2e1a2c2bc473f80fa20a44f6832b09e61c543e6842509d620c44f3815b0b0626244f083090eaa16c44e189bf0d061a0439f87bb0af21a2c34489eb139a1de40a083fd17ce0f8c1f389d30ee71414385473f8b061c541a589ed13c21ba433f89df0f8a0f8c2ba858f09b607dc0ff89d30b5227c445c884513d61e5c395852d0ac6275429181eb09fa1aa2166c9e7131204b44f0807d09e60c243aa85b101b6024c04382cd10521cfc3a189ed063e0d441aa8425013a029c33780770ae21dcc28e84f513b621244e589df028a0ea44ba42cd825a278403e84f306121d542d880db0d061ba4340896106a20d14166874d863a1f644c189a90e9a277c4cb884e92c3021c4f384f302b6160c4c4812d13c201f4184875501b6024c4e189bf0d061ba433f84c506aa1e8c053866f12c201dc395881b103e27ac25983c907960f344ee89cd0efe13f434487030af2147429f857092bb272c4f786890286273406f810490df0c2406d89c3137e1ba43408351068a0cac18f877d12d61d243cac9ef0a7e15e23c7c9eb01b6271c00189bd1382182c2628355096e026c04e8499092e01cc03a807f01062f7a305c5b101b61a0c374868106a20d14192832b063e1f644ef870d0e96140c4bd434b938626fc305879482b7262409689e100fa13cc1a5809302b61c9c3c7895d13cd1e3e4f08755105222d4435878f10dd25762c080770e4e0c243aa85b101b627b44bf87cd0e2a0cac4ae834513d60d541ad88b9013619bc296886b13aa20c429485850dcd25fe2d880db0d061a042a7809b06aa0d441a2897f064a1f644ef89978a061c322a7c6e90d02156c2a7874892bb27b42c0807706121d542d880db0f9a1c54195834506ca0d541ad809b0cde14b42ad89d51096265441885290dca16164be898a8a5327b410187a516720b261f289d282b7262409689e100fa13cc184834b0eaa16c406d8093138e000c4de89c10dd21a0433f872b103a206c40f89d513d6161429488bd116a214c422834513da279c1b284c506aa0d8c1ac835b084a1e8c16487150656056c3a380890b1215742a080a70f8a2144039897d132a1b94101895d08c61de425d84cb07fa100c02b83a101962f723bcc6830cfe0f241e583cd13ba27343758778932b07dc0ee875c92fb182430389cb139a037c5e2495d93da27ac184820303362ce40ab83e50966274c1e487a50f1a27720adc5b1010e25743a0846512d2153c2b887730a3613d44ed86e513962f14101815b03350b26049807d13c21d5409686e90cfe1cac1a584f313120c242c28529108a036c2d888bd068a0d543d1836d06d613ac4f388b513da214c40d89eb103a27544e38003137a2704340874b0e9a021c18f84650a9e157403a885112fa277c1f18235051e138c1648045130f124c24b82ad055f0abc008497d92d227b423286830d0225f4424850f001a1c24372898716b521264be871b0e321a0c340870d0e1e14144c388168b0b16c406d86830dd21a04329866f10921e8c1aa8351068a25fc3e687d915aa1d3418e858512af1c344ef4529903627ac40e89d506121d542d880db0a52219c1da86e70db608140ee89570436051c4f3495781b608741b287a312d60d121dac06d0c12181c2d4898b1396279c4e689d3076a079c1e580df01de2e9c1fc4529903627ac40e89d506121d542d880db105220c4417884713da265c2948743063e0d441aa8bb30ae225a428d86da8a5327b437486810e92255c36d86e10c12181c2d4898b04061bf44e589e7139a1b441d483cb0a52001442f49578112036c0fb81dd13461b9c37e89950aba25ac1a2836506c6086c0cc814312ae269e2e589ca934701b430485a91316086c4e589e713a6106c1d48be0932f27b44f583090f9a0d141b289970b221b8437381f703ba01b410d499793da1c543e68309138626fc4cb85790f1a27744d186db0dc216a410186d093470d1426289eb0622279a4cbc7cd068a13ac1b289ed065627ac4cb81f703ba1d744f3499793da27bc37085a90d62279c4e983e509b5262609689e100fa13cc18487550b62036c04989c7000626f44e089c3137e1ba4340867f0a3e1f742ce8595068a13142758355013602745d987a300ee022403f8083105220c44bd872b0e9227b440e881b103e2124422871513aa27ac5e3807300ea02dc00880bb0162125c25b84df03ba1a3410186e2825b27843aa807d0d0219fc17689db025a146429086fa825b26244f0875509e619fc03e82ed0d02276c37b878f13ce1fd44e581450fee0b8c1a585b10126270c4df86e9025a160c4cb872b103a206c42389d513d61d1c3a585890e2a15e434489cd0796037c1fc84110209265e4ed867f0d021d5437b89e70fea272c0a287f7061216c406d86e90e4e21ac41489ed132e13dc2ad86fb0e921f44376832b13be0d242128974932f20a44f6858313ce272c0a283090eaa16c406d85370d261a5c4e689eb07960fe442f84250aee1df44bd8348931319fc03e82ed0d0227843aa89db0dee0b8c27983090b62036c04986e9117a22d4429884d13da1cac3a3874b065601dc044855b06920d54052478f93c21ba433f86630cde215c39585158b0214da096c07d05da276c33f868113c2) (ReplayFast.packedGroup 6 0x2ecc04d809d068a2cbc044807f01060c2406082fb064a0cac3a28841032205941d189e682cb000453689ed13b62a8453a8a7f138e1c6c38b800309e226f44e080090d061ba4340825304a2006c534801114d602ec1238a730162090c53c836f06e20dcc1c98a7d162e2c9459884e115061c742508a87165a1dec5468b2916162c7c58d8b1516222c1c5808afb15ea2bbc5748ae315b22b3c5638abf156e2abc5538a9b153a2a4454985271511056e03e812d13d20bbc06d809313c21ba433f815b0d1607fc4f6845508ea120c247829b0e5a1c7c1848165172e0cac3e6816c82cb0594152843f09ee276a14dc9e913da115417780db0e320024374868100ee029c04d80870112158c3a38749087e182a0ffc12d02b61a2c03e89e905de024c4f0854f0e3e07fc1aa8483053611d20ffc0db03fe156c2b185610aca157a38fc9e10dd219fc39588250ae5153e09689e900fa153c4ec815b0d160bbc06d809313c21ba4340867f08e6120c247849103fe279c15481470e3e1d3c2ad872d06120d1405f83f88e3f01f409689e905de036c04989e10dd219fc04389830cbf029c279c34500ee0c24396443f8d0219fc279429b8dd21a0422e845f087e1d2c14d87b913bd153e096815b0d1601f44f482ef012627842a785730cbe14dc0ff8581090613ac239468b93d20e9c4f3465f93d20bbc06d86e90d0216742ad85630aca1d3c2af898509061e4a2b9c9d513d2278438b80090dd219fc396872b0e6a1104413455f8dd21a043a78571010e154e03b80a68a9f056c03e812d13d20bbc04989e10e2e1c644e189bf0dd219fc2b689e705520e9c3ff88010c12197c27c85530aba07fc296859d0a9e15c429f8bd48abb27a41778355090610fc23a454f8b3a153c3694553861227a417780db000a15cc3be834506aa123c0ff8793177e1b0a2a7c9e913c219fc374856d06120bbc06d86810a5a25ac4b689690e561d3c412855d08e6123c1a284f380de0a9437d89da83ff036c374868109e502e605c87b50e3d056e03e82cd054a04b44f482ef01b6024c4f0871900121ba434081ff00ee153c0ad852d0ab6117c4ea855f0aa613ac23c8483014e021c3a7874913da182e420832b12be0d1a2a9c9e905de036c2a982a1087a27aa2afc9e908be123c23a83a313cd154e4f482ef01b61ba4340847902ca120c4f68bbb014d153e4f081ff00ee01f416682a5025a27a417780db0126026c1aa8483087e11d41d189e6827304e44ec44eb93c21ba433f872f104614ca21fc6e90d022aec22a845d08be2cbc13589ec83ff01f416682a5025a27a417780db0126278438c80090dd21a0433f872d0e560c2439a89eb087e07fc27589ed08aa11e4241848f17661e8c25485530e9113ae4f482ef01b61ba434084eb09e72ecc04e80890e9d13ae4f482ef06aa120c275883708f107fe00487350e2e27a44f5843f104e0b3417781ff091e11cc1d189e68957078409f821083ff0b34152816513da0c244f482ef01b6270c4df86e90d0213ac1a288370fb61f743c1877d0f0e260c4ee874f0a7e157c0ff896b0d5e2f5437041ff93d20bbc4f58b6113b104e609c81f30425059618489e905de036c38c800908aa11e424784eb068a264c4af8840825b01f406d809313c21ba433f87550b6204b44ec81ff105227b40fb81650e5a1cac184881d1036207c423818d13aa27ac16681dd05da085c1a284c3096602fc4f34165825a27640ff882913da07dc03e80db012605941b28213028e279a0b2c9e100ee04b44ec81ff105227b40fb807d0eaa16c406d80930dd21a0425583090952153c30582e30e9202244f380a5028e0592255c9e100ee04b44ec81ff105227b40fb883100fa1d542d880db01261c6c38b86830dd219fc397856d1036211c4ea89eb03ba085c10e84e9059a0bb404d854f06560d441a3896309be0c1c3e884ab13ba1c1c27e880a859b1a0433f86f713b507fe09689d900fa27843aa85b101b6024c374867f059a13ac397856d0e5a206c4ea81ff13d6077410e8211028e279a275c0db0d061ba4340830909521d2c17183510e9a0d12254c7cd13020d22166c12d00fa27843aa85b101b6024c374867f06aa07fc0c6872a83ff036c374868100ee056c5d9879f014906361b289d9103a206c4ea89eb03ba08440a389e682b701dc2ad884a825b01f44f087550b62036c4e189bf0dd21a0433f84f3061204b40ad858313ce0b340c6874b0e8e1f3438a8589068a15e45ea84c50d161a243468bef13d6273439583cb103e12ca0c6c4f302b6160c4c4812d13c201f418487550b62036c3418681105227b40c68351068a182c192832b117a1f6433789df0e1a1434437418d905227b40ad812d13c201f427983090eaa036c04986e90cfe0d540c6809b00ee1cac40e881b103e27544f581eb0f1d06361ad84c506ca20a44f689e709e6056c2c1898913c201f4184875501b6024c4e189bf0dd219fc337818d0ab6157429f872b103a206c40f8847108a27544f58851132a07ac4be84b313de0f242bc877f13b90636337842506c20d54275882913da20bc41882cd13ce13cc0ad8583131204b44f0807d06121d542d880db01261c6c00087190dd21a044e487490f9a1c54195834b0e7e143c28e800d0ae201dc29680a713aa1eec4ef87c507c615d427184db103207dc0ff818d030a))))))) ((.seq ((.seq (ReplayFast.packedGroup 6 0x274c40a877286e7272c315862880330dcc03e89e302b60b9c4f286810cfe003c37f84f909ee00644e5437380fa278c4f4845d0366056c17389e500c6021c4f087170e320ec44f387ff10020a9c007875f06e21e143c1877d0f0e02fc4f589dd08ea120c2488b6107f22764032806d027605042d08a95014e274c4e6866b00ee1e942b986930dc90dc64f489e513c21ba433f85330e5a15b4275807708ee2fc42418b45014e03644ec416f8f4e277a00cc485090627a40d9806300fa278c043801913c1056e0ad89e68033027404f806501a601dc08381050ae603dc00c816f00f1056e4ed867f0d02279400789e10ebe1bec27c89cb035e13dc28c82cd1316018c03e89e3010e1ba40a283ad02b627a417487850f061df43c380bf13d6277415183710e5601dc29b821f13b222f41b987e0843f036410f80a486e7272c0d789c3137e198c42f89ed0d5e1eb45ea86e686e327943c289eb0f0e1df44ed875f059a19fc340800f0df614644c5881d10ae214c4ea87e117da27641b7c6db06961b72174c67f0d0227944ed800f13c21d7c37d8519059a1ba439788530fbd056e4f289e113b61d7c166867f0d02003c37d84f913960eb438b87190dd2056c39788590ffd056e4f089e500fa278c17489db0ebe0b3433f8681001e1bec27c89cb075a05140d784f700c6021c3748783017e2774151815b10b20fe4395840b00ee027a0adc9e513c2276c3af82cd0cfe1a0400786fb09f2272c1d687170e321ffa031c9e10d0219fc01d803713b6018c4f2800f0ebe1bea031c037006a272c4f0812d00c627a2096c9db0fea03fe3b382cc80c701f44f1845d03660b8c4e389c1000626f4014802f002208c41bc803713b6018c02f803b00b2021c4f086e90d0219fc07f868b059a1be43b486f10dda02244ee89e713be0d54247836906da0e6c1cf831d014211e411782c700ee0594216872906ee0c241e1827481ff06cc171803713b6018c030803b0d061a0433f8793091e124404486fb0ebe279c5c88b79165e0fec4ef89ed0646030640881fe8113003c3768b9113bd01f64f089c7000626f44e086e90d0219fc03e803b00be0184031802f006e00d4014801113b60f4c4e583790ea61bdc3fa87fb0df627a400786ed13ca277c177855d01820d145978b9106121cb41938749011201dc2ad80a0818327a44f389c70006123c212847508e60edc1fc845108b60e141bb4093938626fc5d5408393b2270c4df86e30db6165c357407f93a6000438c89c901fe16fa03ec0c100fa27840ad875313b60a943ab8751025a27a404986830d02020c22e845f13ce0e8c1b7807f13be1ee40ff8811101e0fec090c13b13a501fe049807d025a27a44f0815b0ea21d5c3a989db054a0304041845d08be0dbc4f383a305de036c34186e90d0219fc03f87450112027412b8355090609441298345165e11cc143830908060fec257826f024227ac4ee89cd100a2d6203fc9e102b61d4c4ed812d13d2279c1d1827b0e32020c22d8b1d1646030403e82a50eae1d4417780db01261c5c3da87bf0f7a01fa1b7c2ef01b61ba4340840b084a027459780890f7e1d1219bc9d3015b04ec5bf407f868e0d542478367013602742398a9904a201fc1c48a93162e02b458d8b14815b278403b800114da276c4f487170dd219fc239825102ca0e2400d8729162e02bc0564083818201f44f0815b0ea6276c1528751025a27a417780db0126020c3df8347091e11d41d189e6815b00045368aa114ea29fc2788a6900f229ac0568a73161629e45888a7d160e2a0c5808a8715f62a3457a8a9d15de2a9c5748aaf15c62adc56c8abf066b2b3c563427b8e3600245938777165a2c9438e83751661064605e801500f1020e0c8807d13c2056c3a987570ea204b4049808304f50a6e34e86de8107276c15289e905de036c4e38003137a270433f89e707460c3423a84830912123c248809b013a09441a28b2f00fe020c00d82fb002208c419b833507d60dba13dc07d13c2056c3a989db054a1d5c3a8812d13d20bbc06d8093138e000c4de89c10cfe09ec4ef829b08ea120c244848f0922026c129825115320d14597801b050e004411889e706df100c1c3826f04590a6e4f0815b025a27a43a989db0746279a144c07702ca1ca213dc9db13d21a0c34081ff04f60e8c4f3427b854a0bbc23a8489091e094c1448b2e8323030403e89e102b61d4c4ed82a50eae1d4409689e905de036c04986830dd21a040c8830d08ea120c247809d165e02243df83250e8a277c44f81ff8e1e143c384419193c2056c3a989db025a27a41d189e6818301f44f0815b0ea6276c3ab8751025a27a4177809313da115406084750746279a038c9e1138e000c4de89c100e20ddc24a83bd077227ac223878b0896277413d801b002101c64e38003137a27041bc844d0022111c0388bdc80f3271c00189bd138201e2057caa114ea29fc278800900e601d421e843714d227ac5988a6b0f221e0438e8a7315122cb453c8b2714fa2c8c5418b1b150e2c545488b0f15362c245538b03155e2bf455b8af7157e2bc45638aeb159e2b9456c8adf15ba2b8c5688ae915922bbc5608af515722bec5588b0115522c1c54f8b1115262c2c2ba80af15a50596412844113a903064f489ed08aa276c15282ef01b61c6400486e90d0213bc2418489091e) ((.seq (ReplayFast.packedGroup 6 0x1df44e189bf0f0e1ea42bc808700c6056c13c813f1396050c086818f01b20b9c374867f103a2f5439586e700ee1aac3d280a713a6067c0778198824701f44f1808700c627940ad801900d60d2c2d089e10ec222f43f08279027e272c0a1810d031e03643c3877d0f061e1417386e90cfe08d4197812313aa20743958077014e0b3c162845d08d627d2091c9e3065e08d44e5814301b227ac173808703ba048c4f68465058a0b6410d412393d607744e581430b4227744e189bf0f5a1abc2bc86e70d12273401f83d501be046c0918bc513cd063e06c89e10f0a27ac17386630cde275404e81dd043a086a0b4c23500920a3a086c279027e272c0a180d913ca16844f080190ec20d2c45e87e100d61e0c4ee878513d61e1c3be807d13c6056c1738063010e270c4df86e90cfe07dc0fc820913da1ebc3d387ad13be15e411a810d0dce198c33789d5013a14dc25e872b0622279a086c9cb13c61a1c34489d5139a00fc1ea80df0236048c169810d031e0b1209fc9e50b4209e406c8a0313c200643b0834b117a1f840ad84f100d61e0c4ee829f144e1e144f587870efa1e2403e89e305ce28d403180870e361c5c00189c1138626fc34186e90d0218243368a13044215e415580b70dce1a1c344867713aa273409f803f07aa05a45068501101227b44fb8a4b0f4e27e44ef89fb046a27f450e89ff140228145038a091416283c5088a15142e286450d8a1f144628a45178a37147628fc5218a47149a294452a8a5914c6299452f8a6114b6297452b8a53149e29245228a41147a28e45188a33145628b45128301085e0ab451084a704be128a110c66d0c1222f42d089e30f6216443d487ad0dce277c4f681ef08ca07dc5ff89e682d30f5401f813f01b207dc1d9821d0442130c053816917490aae4e189bf0af219b406c85a10ec200044f18087040a1aac35787a50a9a27b44e9846506620aac26d84e5013a029c27a82d180ee15c2155c3e513cd09e64f285a113c200643b0834b117a1f8403587870efa056c031807d07a609e4304866d06dd09e645e85a10f06277414f878513d61e1c3be878913c60b9c04389c3137e272c13c827d06de198c329866f13aa0b5c36f82ab0af21eb42c789ed0f52278c23289cb010e277c19782c5059e0b74168809d00aa0194147810707de0fc424542ab83d6272c1b9862b0d12048c4e6803f07aa2d3213ec9cb00da16a44f389d3017e03bc083841117ce0ffc4f683e902dd09e645e85a113c61c6c38c89c3137e1a0c340823d047608d44ef87a70f561ea44f6857908ca09e428685a90e16274c1f9881684f302dc4ee829f13c60b9c04389c7000626f44e0836f06e6198c337811104fa0b444ea809f013a0b1c03a807300b603340088379017602c417f82ab04f209dc11383c506ed0f4e0ad83d3088318244e583a913cd0f4e4f285a113c200643b0834b117a1f840ad806b0f0e1df41b7866d13960ea44f342d793c6270c4df85910d5e1e942bc89ed13a61ac4232833101de0b1416b81988697056c4f089e500d61e0c4ee829f0f0a27ac3c3877d0f1200643b0807d13c60b9c03180870e320024290850f0a2e1474006800f0dde1f5c4f389df017e08d41a583d308820e8c1d483ab139619b42e58867133a11ac31c883c8883278c11a82e7010e094c12b841d13ce0fe4201806502760f8c04e89d313da1af44f843d393ce0a7c4f182e7028e0f4c129841d07f10f4e4f3814701b20a7c27889e305ce021c38b87190012270c4df83a307520eac4e5866d10ca17242e58867103a168c235863913aa20f403f831103ba1abc26184bd098e086c373809d07fa07cc2ed896f0bfd0d2e4f389dd053e27ac4f087170dd219fc4ec80d9028e06543958077014e087412b84ab0422094c4e681dd03ca0ea400582db93aa16ac4e5406b93ca278400c876100fa278c0ad82e700c6021c374867f0e5a1cbc2b680771036207c4ea8bf113d601ac1b887df0fd21474006800f0dde277c11a832f00de279c16d825307520eac1a589d901b2051c0ee80a7043a08421a5c9cb00ee278c0438719001219b42e5872508d618e4162883d059e228405380d90db90b6e03b89e3010e095c16d809f014e0b142b2852b01b211944ec86db0dba27b43ce834a86e319fc4f087610dd215b44ea872f117a2fec4ec406b93ca278c22e88550fbe1fa437789e713be0e8c11a832f08fe1234162401980fa278c0ad82e713ca018c04389e113d206cc22e801913ce0e8c153844100d61bbc4ef823504a612241e984770ec613aa035c07d13c6021c031815b13d206cc22e801905ce279c1d1844100d6274c15389e513c21a0c34083710ec60f4c129823513be14143858815152a11d40328b6687a727a44f086e90cfe095c24483d2888327944f0800f0ebe0dc2035c9e7054e27a41d182e713ca2784035876306e213ac377847713be12245d1406b93ce27a41d182e708ea279c09d82a707460b9c4f2848309121244035809d04a6036411a89d913be10fc5cd89ec887f1bbc45b87a70fc50f4e04f828908ed0ee6341868112ad0ec629b8572873f1c7c21e85ea803327a40ad80190746279a035c06b0b3e027200cc15b13c227943c189dd053e1cc403e89e313d211740d982e700c611d424484910032094c11a838793be1bbc341868113ce02fc1fc84030276) (ReplayFast.packedGroup 6 0x19fc395872f00ee0c2408c80a6827b01f44f1845d13c200642d8801b05c6036c374867f027a207c42c82cd075e11fc241848f09e62ea209ec07d13c6006417180db13c21ba433f872b0e5e01dc1848ba902330d541a2407993c200642d8801b00fa278c17180db00c6021c374867f0322027410e835500f227644f38147042604e40fb89d313da03fc18e8bb106a21d84184856c81ff1a0c34089df0a0a203c3e1870880f303fc30480790032036c031807d13c6021c171801b0322027420589e1103a16c4374867f13ce051c08c8761117a26d42b68865017e1fe41fc4119803203fc30480db00c601f44f1808705c6006c0c8809d08160d544f0881d0b62270c4df86e90cfe2fa41a289ed061222d409e81190e5227ac29886970356225a07fc9e11396050c0d289e707520eb407f89da835721d45e38b88828701b40a18078834b272c00c80db00c601f44f1808705c6006c0c8809d06aa04444f0881d0b621ba433f8107020a03bc07b89d30b5201e40d28077035615b44f3830901b602741aa8345017e087a0d5c40b06aa095c4f085b1138e000c4de89c10cfe1d843b389db04a20e3400e8011046208b44f3834504de0fe20d2c9e10b621ba433f87290e560c243b083448323278440e86e90cfe1dac296872a8263279c30489cb08820eb42d989da80f3278440e80190b62006c03e89e305c6036c03180870dd219fc03c87290e560c243b0876b013a0d541a2407993c2207400c85b100fa278c17180db00c6021c374867f0a62063c1aa807913da0c7c09883090e5e1d841a3407993c216c445a8079027a2784374867f0ec21df42b6413d88160d5409e83470d061ba418e83230ef601c443989ea827b102c1aa83090f021c541a689eb063a01c2098c07d13c6006417180db063e0d4208cc2e301b62ec41a3810d864601c2054c13d054a25544f3408393c61c64004846b0c66227441e401b80fa278c00c82e301b6018c04389e10dd219fc0d981ab036a06bc0d289e913b2272c4ea812d0c122074152810d00361ca40c780a902620d54205808313da0c7c1a3408393b2272c30488b501061b7437185190d2e1a4c30f85c913d627343fc89e70282216a041c9d9116a272c30486830d021b1435b86bd00fe274c04186db0a16146429085cb16da1fe44f389cd023204d64ef83b90e221c2a041c9cb0c121a5c349861f13d627342e781350ff2216c4f3407993b2270c4df86af033d006e0d589d9035e272c30481a513aa06cc4f481b5138626fc00d88b500f2020c0cf86950d5d01e600d89e100320c2403e81b3035606d40d289d513b206bc4e58609021a27a409682a513c60b8c06d87810e2a27ac03c831d00e210941a2407993c21e044f58715036627a40d589d9003622d400c830900fa06d40d289d5035e272c304810d025a0a9440e89e305c6036c03180870dd219fc1a6835506ce0db4212818f0e561d9c0388235058a094c23587f910d901c6341868113be07fc408880f13ce274c3bc813b07f9006e4f08019061201f40d981ab036a06944ea89d9035e272c304810d13d204b4152881d13c60b8c06d8063010e1a0c37486810cfe27b4232831f069a0d541b4836d084a0b1411e823513be063c395876b0146064400d877f0f021c544f581ff13ba279c3bc83e704ea092c201401b834a278403e89e3010e018c00c80db05c627540d981ab036a27640d789cb0c12043418489e9025a0a944f6831f069a0d540c7846506da0b1411e881d0dd219fc395876b0146064411a89df06d201c405987910f1a01e44f589dd003609d43bc89e680e301f40d589d9036606d40d289d5035e272c304810d13c600644f6831f13c227a4096808705c6119418480db054a0d341b682c5046a08240318355031e08f440e86e90cfe1cac3b580a30322277c11d82c706ba0da426289c3137e088445c89eb13ce14a43bc86e50d322f5434984b3096a02d44e6842d00e205041c5811a8443277c4ec89c3137e067c4f786db06de15e434b858d0f2e1bac1dc42098a1614842ca87c70771067e4ec89c3137e1b743718687178d063e03b852d014504364f489e1103a27644f187190012270c4df86e90cfe1d842d088bd0ada1b74086886a80d711ac41e401980fa278c4f087190012270c4df86e90cfe279400c876100d606cc0d581b5035e06944ec89cb13aa168445e89f50c1215b436e810d88d61df43c386330d5e20f2035c10d13b201ac0a389e682b717542bc406b831e04344ec80d902b627844f2806b0f06277414f878513d61e2400c876100fa278c1738063010e1ba433f89e7017e06543958077014e0874205821304220fe40fb81dd0ff20e8c4f689d51166199c432418f821a276406c815b13c22794035878313ba0a7c3c2878900321d8403e89e305ce018c04386e90cfe272c0a189e7017e0ea40ca83f90e56102c2a9413f8f5e048e11a82c4821b0d2c0ad89e113ca01ac3c189dd053e00643b080630b4222f43f0813f021a110413e410d84f204fc4e5814301b227942d089e100321d841a588bd0fc201ac3c289eb00fa278c0ad82e700c6021c4e38003137a2704374810d0246277c3d387ab13da11940c789d503ba086c10e82d909d2029c16282c709be01d411e8986831f01f44f189e50b42278400c8761069622f43f0812313be1e9c4f6846500d6))))) ((.seq ((.seq (ReplayFast.packedGroup 6 0x19fc0318221065a13dc00782c5046a1bea031c9e7035627944f089df070e1bbc5a28532806327cc4ec401b80ee1c7a00cc03113d2006c03e89e300320b8c06d806313c21a0433f89e7010e046418683a3074a276c4e584f90c4e1d7c3768bb113bd04664f489e705521a0c34087690ec6276c1d187930912123c2488221068e2df403889df064627b44e981ff102204ec1fd410d93d20aa43b4876313b606d41d18b6e810f006401889e913ce01f44f1845d00360b8c06d8063010e2784374867f023206ac5de8793021a120c4f580a70f0a01dc39641ab93d21a2c0a1c3a3059904664f482a913c204640d5816508f104364f382a913d20b8c4f081af1322276c29983a308ea12242488221070d011602282ae806300c44f080190b62006c03e89e305c6036c0318087028627ac15587610ed62ec404e821d06aa0d1c18f89ed01fe274c152810c8557278440d85b104960462152c66d02710a6609c89d2828700c400d801900c601f44f189e102861dac14c414393ce00c400d807d13c6006417180db00c6021c04e810d043a19b433389d90286275214cc9e713c216c417180db0dd219fc339866f0aca19a44e589d90e561cb44ea822d06122fb410f8344831b270c4df87810f221aba041c9df0d061a0404188a103fd04f64ec89e10dd219fc36e86e30b2e165429b80930f021ca203cc9e10dd219fc39585150e5d00c600c80db00c601f44f1808705c6006c018809d08160d5403c89e10b621a0c37486810cfe279c09e87610e662ec41a28347036a2fa403889df06120c8c4f589ed13a61ca40ff88ad102204ec29b857f07fa0f44449413d8032036c031807d13c6021c171801b006202741aa89e10dd219fc09e89e713c20634096801901b6018c03e89e3010e0b8c00d8031013a102c1aa84e5043a01e44ea85b10d061a040da829f05320e8c3fc82ab13be1de415289d302760ff45f383ed13da1f0c0ff42a58b4e0a92155c9e1031a04b400c80db00c601f44f1808705c6006c018809d06aa0b3c2d8831d02460d44235830906e2219a152c6830d02277c07f85050dde27b438583b908ca0c7c4ca88150faa1f4c4ec86dd0d7e136a14cc9e70816095c11089df05321de44e9813b07f10a7e340867f09f21fd400786fe8533279c20583550d061a044ef80ff0a0a1bbc3bc89ed0e160f9c201418d8062043209ec9eb10360a84397410d9396006406d806300fa278c04382e3003602741aa811113c216c44f3810d0ec21d9c03889db13a60ea40ce410d9396279c0a2801901b6018c03e89e3010e0b8c00d809d08160d5408889e10b621ba433f822d033a0fe44e98071049602fc4f584010e5a0f242be875a80d70c74086403193c21dac03c80190b62006c03e89e305c6036c03180870dd219fc09e8031025a13d403581191036207c4f581b506aa029c03b872d061206342ce8571053e18241b689d5000213c44f187171386279c09087f9045a17242e585a30c6e01fc2a685270aee13fc3cb8b8d0dd6277c091846508d627b445a88668243279c4f589e303660a64090429f89ea00044f1808713861a0433f87f50dfe256c378854d0a4e15dc3cb429993ce10941b384c513d6278c3418681036608840a389df0a0a1de420184b3102a07ac38486d30dca0c8c12dc7150b221f1a035c9e10ed6092c4f58019006225642cf895f09ea04f403c89d5003601f44f182e300c6021c4f3825b0ff20a644ec806b0c1201fc2e5429993c21dac12589eb01b61ba433f896b028e0774108821d0986029c03b872b16e61cb212dc9e712b21dac0d7859f12be13d409689d50b6213c44f182e301b6021c38b825b13b222f414f86090db6274c03f813b0ba2168c2ef82a513be0c74110823507d2012414c828e854b279c2cf800113861bbc3bc852307f2140c205854d05a2029a14fc9d9117a1dac0d7859f12be13d42d8800113c60b8c06d80870e3200244e186830d02169c4f886bd12ca1aec4f6854d08ca0c7c2b8883d00ee21ac053872709ca095c1aa896309b6088428b8507131a09e638589de84b70b8c06d896b0461092e4f086e90cfe206c3c2872e8463279c0a381dd0422096c20d8221026e0fe2018c9e10ed601e44ea80190b62006c03e89e305c6036c0318087139600c408c881b13d606d410f822d13cd048e18e8122845b0ea41d682cc84432e8c4ed421f884a0d6c4e586830cfe279c0a281b3020a0fe406f83c9079a1fb2104c6f10e0506d634186810cfe0d141a3844506120c7419189dd13be1bac38285070e1906ce4ed89e706ce109412983f9046a04de3bc89de80e30d1c5f4831d01fe27b2018c9cb13c21dac00c81af13b600c44e9813701de01c41d489e680e3276c4e589e1003216c400d807d13c60b8c06d80630dd219fc083811106b609642088ba904a601dc11a872b0e5a206c18487cd13d60d44038831f13d900c600c89e10ed606bc4ed859f12be272c09e85b10036036c031807d0e2e1c644f3814507521ff4035896b00620c243ed8785017e0654432406b93c61c6400489d90b5222f436e88670d7a01aa0d7c6810cfe25dc27b800f0df504f64f0876b003216c400d807d13c60b8c031808708ba263c09e89cb025a046440f81ab08fe0e8c4f341ab81b62784374867f0906123c32f41a592e6050e0a381dd0421046606d89e10dd2) (ReplayFast.packedGroup 6 0x1fa440f87a10f5a05dc0c4854c802727ac0ee805913c2271c00189bd138219fc3c480bf0f062f6425a84b313ba110c13b82750606004c05880bb04660044016822e878b279445983c50fd21f7c1e9c79d001a0dba1e2c8b30efa1c9c4ce83b510c90abe030805300760dc44f28019138a27843b1824b13d606444ea89e713da0f144ec803103ba07dc20d82af16c50f164f6837113ca00644e289e10ec6092c4f5819113aa279c037859f117a19bc2b3856907660ba43f487df001a1bbc4ef83e3053a0ccc20d8421132a0a3c4f786db046a2cf44f143b38a5619bc45e89ed13ce1d8c037859f0e3200244e189bf017e1df439383f910ca21ac20d83b508ce18ec41e89950f290dc600c89c5032227942cf89e10ec6279c38b800109e2270c11689cb09ea19cc3fc85670ad2023c1d385a30c0a172c31b8371075f22cc16c886710ca1d0c1d6c7270a9a16243f4437193ce00644e289e113ca1d8c11689cb0322275427a86730ff2167c2b483a701da159c297824b13d601bc374867f13da0bfc4ec8031028e0774111841b06e205c41c6881f0e5d0e9e4e585cd0b9218dc2d3807e871b279c3418681017e1f2c1fe838b87c60f9c1b9c1ff13bd0dc64f687190012219c43284670c761c9c601883c85ff27b44e587f913ca1c6400488bd0262219c43285cb0c72119c393883d0e7a1fa2118c9e5003227144f0876300fa092c4f5819113aa279c037859f05fe27b445982d9069a27640a381dd04620844007841b0fbe02fc1fc434d93ca1d8c16c88b313ce01bc2cf89c3137e19bc1978411083a0b743f087df0f3a1e9c3d687870d5e277c2bc8221053e09f44ae86e6865f19bc4f288b313ce1d8c037859f065e003438989dd07920fe40a3834b827627c435e89d2865f27944f387e10fbe1e7405f878705ae0fe217fc019138a279c4f089e50ec601bc17f89d90062051c20d830d855e0fea17fc9e5003227144f0876300fa092c4f5819113aa279c037859f138626fc45e866f05fe147400687130dde159c2b489dd13be14ac1e483e30806106c20e899505ba27c44f786db13c6161c59e877d0af10bfe4f289e70fc21f7c38a80bf0f0e0b5c1fc841b132a0dbc304827c85af01b40a3836e85a7279400c89c513c21d8c03e824b13d606444ea89e700de167c374867f035e10f40a1847f09220b4c03083f9017e0f2439789dd10aa1c4c5eb42d393ca00644e289e10ec606bc03e819113aa092c4f5843d13ce050c23f849109121324037859f05a627b445982d905ba1f7c16b80bf13b2051c1fc42dd801e1bbc15542d99586278a16bc9eb13ca279c4e189bf0fc21f7c3ce87ad0f1202fc3c386af0af20fe4259868d00da051c36f42d393ca00644e289e10ec606bc03e819113aa092c4f5843d13ce050c23f848705a600c20a1c3a702850b4e00c89c500fa19bc4f288bd032227544f08763049627ac21e81af13ce01bc2cf800109e2270c374867f08fe121c2428491132a0b44174872d0fd21f7c4be852f0a56147436e836f0a4a18c42c8879902650b464f380bf070e0f8c201407d803227144f2859f13c21d8c4f4807d059f069c0d681b113aa27644e584f516b901f64f28019138a27843b189e9035e279c0d5806f0b3e11d4244849100fa017c03283f907f602fc29982af13da22bc5f287e90fbe277c00782210f42278a157c9e70d061a0414e83e5027f0f9c4ef89d30dde1dca03ec019138a27844f2876313ce06ac4f481af08ea01f4030813e835f2aec22e89e2827f00644e289e113ca1d8c4f381ab00de270c4df86e90cfe121c24883f907f602fc299856d0e5a0f444ea852b027e2764018821113da12c40ef88af112a1fa443988750f5a15e209fc9e10dd227943b1867f13ce02fc396852b0a660f44037859f138626fc03188bb168a0a941f483eb0fd2143c28b800d13da274c3ce87ad0eb61af42ff857901260f2433e889480fb00644e289e113ca1d8c4f381ab13d201bc2cf89c3137e1ba4340807d157611d42438491035e018c09f82a513da1d3c3d088b70fd21f8405f87870efa147400683f90d5e2d740a386dd0ab215ca152c9e10ec6279c0d5806f053a0f8c0368145028e050420189cb139a02fc3358b750a6506be00c89c513c227943b189e7035601bc4ec8031028e27b41fc87a1017e14cc45787e8827f27144f089e50ec6279c0d589e908ea1244244806f0b3e1a0433f8063054a08843a084f7001e2d7437d8b450fc21f9c4ea89eb116e1e0c21e8bf280fb00644e289e113ca1d8c4f381ab13d201bc2cf89e308ba11d4244849100fa2d7c09f89ed054a06ba155c22113bd0a964e289e113ca1d8c4f381ab00de167c38b87190d0219fc031822109ee003c3b786ff0cd61ffa09fc019138a01f45af89e113ca1d8c4f381ab13d2278c22e847509221224243806f0b3e00c4031829d0442051427b876f0cd6272a03ec019138a27844f2876313ce06ac4f489e308ba11d4248848d091201bc2cf807d13da04fc0d7c9d9028e0fe405f8533115e2f943ef89df001e088209fc9e313c227943b189e7035601bc2cf86810cfe018c45b822109ee003c37d813f0fc101f600c89c513c227943b189e7035627a44f1845d08ea12442468489090e01bc03e803080df1a0433f806f054e021e3f989da80fb278c4f089e50ec6279c0d5859f0d02))) ((.seq (ReplayFast.packedGroup 6 0x7d40f8805b01aa11b4221843904ee0ef418180b106fa099c17c837704c20bd423483df046e0e640808066802727844f2878313ba1df43c3878913ce00644e287630b3e018c12589eb05a622cc02c819113aa01f403789c7000626f44e089c3137e1ba433f866f0d5e0cbc107827f098e107c20c841117da12cc25a872b08da110c21c852f10ca21ac1da8829105a20ac373801300b6017c067820b01aa09dc18683bd06061eb43f0850f001e16644ed808f0332066c0a480b100ce0df408083768027279c00c89c513c227943b1859f00de01f4031819113aa092c4f582d311660b64337820f065e106c210878900b209fc26384b517da12cc236886b05ee002421c8b310e3a2cb44e18787137e1df43578865076a1b9c415882d10521c5c2218b170dd219fc395852f028e108c20e84090822107c278878313ba2a8453a8a7f0026086c0f981f513a60c342ba87ad09fe1f842cc800f0dde023c4ed89df048a09541148a6914d629bc53b8a7b15022a140558ae115ce2bb45798af915fe2c14199804500a201a4136829280a301441418276808b277c4e38003137a270437482c3051e0c0402282ac86671c6c38c83db07d60f7c59288a7163a2ca424f8b2116162c645898b0c861b27544e2800109e2270c4df857912ba13d40998b7685ef27944ca84d309ae228c02a87e1001e1bbc4ed89df048a0a3a169c9e5003227144f0876300c6092c4f5819113aa279c03789ed05a627640a381f703ba0c3411742d393c200644e286e913ca1d8c33f82d30e5a14ac031872f103e0ba44f6824b13d606444ea807d13ce01bc2cf89bd138222f433787e90fbe016413f85170a3a0034377875b0ad2277c1f183330806106c26384ed096612e4182830f09320d341b881f7132a136c067846501620be417b43718b12023c33788bd0b3e00044e1836f13e21e64318854c869b27b40d782e509b6278c0fb879906dd0b4e4f689e5003227144f0876300c6092c4f5819113aa279c03780bf05a627640a381f703ba0fe4186c41b042d0b4e4f089e50f0627744f380bf0f1227b400c89c50ec6018c12589eb0322275403e806f0b3e271c00189bd13821a0c45e866f04fe0b4c157814703ee2fb41fc886b0836131c276841f08ce086c25984b500b6033c06a8443092e126424a827701622f7413382f907ba098417b832d09b50b4e4f380bf0f1227ac23682d1054b131c259427f83ba07ac0f386db0c0e2732031c07d003227144f2859f13c21d8c4f481af00c627b413e8533115e1fa43ef87a1001e278c17289da84fb27843b189e7035627a403780bf0f0a1e1c3be89eb04ba11ec24883f900da05140a389cb13b219ac4ce425d93d20e7c4f041a993d2279c330866b13aa272c21e8145176e11ea031c019138a279c4f489e513c21d8c0d781ab00de167c0c484eb08f6121c248822f00ca00c41528062831327843b189e7035627a4037878505a227ac248839f08f501f600c89c513ca167c4f087630002270c4df807d032227540c481a3034206a44e589d909ea182445e85670ad227c44f786db0a56023c31885870af215343be8b3c847327644f2859f13c21d8c374867f0e5a1fa43ef852b07a5083e4ec89e50f0e1df44ce800d0c12262c3f089cb007209f20c4c019138a01f40c889d513ca27843b1824b0b3e279c00089c30312083c4598239045a050c4e584f50ce61fe42b3856910ce2194047882910560eb211cc9e713ca1d8c2cf89eb1166016416c806500be016c03789bd1382270c4df834d13b2033c06a81dd07f2106c263841f083a086416e81f703e21f843ef8bd70f3a1e9c3d687890f0e27744ef857904ee12cc25a825f04ba10e443c80b1094a128a02cc05913c9083e4f28019138a27843b1807d049627ac0c889d50b3e279c38b84f113da083c1168143139613d433987f90ace15a41d3852f011e0bfc2d180ed13b218140ee81f70b96085c31b85350463088c112819902e2119c40f8868841f27b40c4806513ca00644e289e10ec601f412589eb032227544f3806f045e106c10789d903ba07dc10c420f93ca00644e289e10ec601f40c889d5049627ac4f3806f031201944f6822f092208c420e84110842015402f859f138e000c4de89c1138626fc374867f117a19bc10782e90e5a1fa43ef897d0a56145c28e800f0dde0b743ad856904a609444ef89e30a7e08e411483e306661e642bc801105220dbc05b80bb04ba033c06a80b0841f271433789e5117a279c3b1806f00ca27b4117841d083e13b4263805f00b627ac2cf89c7000626f44e086830f1202fc3c189dd04ee0abc067820b041e03545f684b5096621ac24b8499092a110c23380b117ba099c1ee826109b60ccc13f87e1001e094c4ed42af93ca1df43c389c50cde22f44f6859f0ec61c6400482330ace15a4393886510d60ed4233863b107a27c44f7853f04061e94368423393ca147428d836f0fc108c60d7843d08fd08be18689e68313279400c89c513c21d8c03e824b13d606444ea89e700de167c16983710462018415788b3002627640ee821108360fe402cc0bf07921f7c28b875a8027279415788b300c200ec1b88019138a27843b1824b13d606444ea89e700de167c00089c30dd219fc337832f0ace15a420d84c7083e103420b852f0a56023c1e281dd043607d40f880130e5e) (ReplayFast.packedGroup 6 0x11427b86f10ad21e5c04785770a99018e4f38013055200644e289e1138626fc374867f0ec6167c03e806300a227a40c8824b0cea27544f581a3034205444e589d909ea182445e827f0ace15a44f886db13de14bc29583710c62161c35485790efa1cbc04c87eb103e145c3ad8307096612fc26381730b5a0e9c2e883ab00fe086435e89ec80c700644e289e10ec601f42cf89e700260aa4374867f00c627a40d581af05d611d424384850922083c4f68189045e14cc2b6806100ca05140a3814113aa00c44e589cd117619ac34e8602841f00644e289e10ec601f4009806313d20bac0d789e7035611d424884870b3e0aa438c8009138626fc374867f04fa14cc397856d0e5a22bc4ea852b010e02344ec80dd028e084c018821102720fe41fd81f903ea07640ef89d307a2273444a88130b4a21cc43a85790f5a13fc45285fd0b3218dc29f883e811b22bc2cf89e7138626fc04683f907a2083c1e789cd0d3a225443988750d5e15e45e980b50f5a156410bc7eb0a1e1662107c6830cfe27743898706811b167c0a281410276272c4e689d30cd61af45e940878b3e279c447809907f201b40a281471396276433586da80c700644e289e10ec6279c00982a90d061ba4340867f0322092c4ea89eb00c627b4043872f0e5a026440f808d13b203740a38995032a0d9420d833f06720ff44b183e307ce145c2838278811b2714295852f13ce27ac4ea8087013227b43b1807d0b3e0aa427888bd0cde09fc1078185042e278c046822d028604c41d589cb10ce13d45bb873d0b921fac076851702e21d6c25f8b52842f271433788bd0a5614bc4f6876300fa279c15484f10e3200242328217043208b40a181310756272c4f8886709ea2ddc3198743107908664f389c509e20fe4201806d028a04cc4e5837109ea2dda10bc9ed08ca22f44f382a90e3200244d289b5028e26bc1fc883d07561c92107c59f13aa27ac13f807d13ce0aa416f833f13c612cc25f84c702e2023411681310756272c27a820b81da1722046c9e707f2100c099879905ad021e4f689eb13ce0aa405f87cd0266021c4ec80dd028e299c4ca408793ce27b43e681330efa1e0c3c387db017e0c244f589c50ec601f42cf82a9138626fc37486810cde09fc04380ab0416131c04684b313c6207c21e87490a7e21942bc83b513dd082e4f3840307fa04c409d89f103e71e944e941338d061a041c5408d863e00044ee89eb138e000c4de89c1098e107c2128407096612d41a884430932015406880d700ce2f7404681010d3502ae15480dd028e26541b2841b09860d441fe84d10969021e4e2859f0fb619bc13f877d0f9a1e1c4f380bf13da1d8c03e89c3137e1ba4340834305be0cf417589e30e961d2429f84670af2021c4f7851b00da04c41d98566810f27b44f382a90d061a040a381f7132a2ffc20d89df07fa26cc0ff4063803227144f08763049627ac0c889d500fa279c00982a90e361c5c34186e90cfe0b6416f80630e5e1cb440f852f0a56026404389d901ba051c0ee8211032a0d94055408793ce27ac04c89c500fa0b6416f88b313aa167c154800109e2270c337827f010e06140f883f9045a050c09883ab139627c443384f516ee1adc3608829026507c6036834a830b279c4f5809905521c6c38b86830cfe131c21284b3068202ae19c830712c6277428b84fd10161c1a043c9c500fa167c4f382a90e2e000427889c3135e26940a3808707f20ff41168131075626cc4e584f516ee17242e5808f0a9a168c03f858709fe26842ff85db0dcd02661e583c9139a277427e875a810f037416f89d50836109420b8423043605dc0f98187030a274c09180fe80c727143b1807d05b20b7c4f382a90612018c4ec80dd028e07741088365083601ac1a8407d93b6003c0224063938a167c459866f04fe1d8c16c89e7061202fc3c387cd0efa1f640228063045a050c1d589cb10ca13d4393856680c70b7c4f382a90d0219fc02c899d0a3601b42868609076a0fe41dc89cb0dfe107401c822080b3279c15480dd028e0fe420d842504360d440f9831d01fe274a022c6810cfe021a009c9e7003227144f089e50ec6167c037807d0026014402289e880a30b3c4e24045803227144f2859f13c21d8c0c8824b0cea11c44ea89eb034606844e589d909ea182445e80990ace14ac1e28371055e1fa2009c9e5003227144f0876300c6092c4f5819113aa01f42cf89e70e2e13c4009846f045a272c27a86730ff2159c2b483a70a5e023c2d180ed0c0a172c31b8535008a27b417f89d903ba07dc1188216808b279400089c3075d004e4f28019138a27843b18063049627ac0c889d500fa279c037859f000626f44e089c3137e1ba433f82d311660b6402c801305d21cbc39687e90fbe091440f852f0a561e843ce87af0f5a145c28e800d0af21d6c05b804513b2051c0ee83f90836131c20b842304320844259817703ea061c06a8305030a052c05882c305620ab2022c9c3137e15e44f288b313aa27142cf87630e2e0004278866f0d5e0cbc13f85690dce105c047868902e215344e685a30c6e037c2e889ca802727844f38019138a27943b1859f00c6092c4f582d31166016416c819113aa01f403789c7000626f438c89c10d061e243c189dd002627640a381dd07f2106c263841f0852086410884b3096a))))))))) ((.seq ((.seq ((.seq (ReplayFast.packedGroup 6 0x2c7c58d8b15161e2c245818afd15ee2bc45758ae50932125c2038413082210941548aa114ea29fc4e38003000226f44e0815d00b6017c02a806501a2035c5ee80b1073a02ec17c89e305fe15a42a2853f004e29b40088a7114ee29ec5408a85139e2a9c5578ab7157e2b1c5678adf15a61a244e680eb0235009e11f8101004d0bfe27a89cb01f22f0a17cc2df063e0d3a0aec411084a10644f689d513ce0aa438d87190d061ba4340834506920b7c26884cd064a0cac26a89e30e92277c3a58541011e155c0ff884d0336066440b815d0a0a0ee43758797000a1aa417b8145007203ec07786010bb608b42e9810485ef272c29a85ca85eb03744ca42d580322714337859d00b227b44f38013055227840c482d507f2100c0368147027604cc36e86db13a61c542c187a485ab278400c89e7138a19bc2ce8189125a06444ea89eb04fe004c184805913da1dac15487190012106c26384ed083e1064212840d096612d440f843d10ca21ac1da846704da240c36e89ef0c66080c41e829313b6011437689df07c62d52149c05913da080c4f08019138a1dac374867f103e1cac29589eb093206444ea84431262004c18489e7138e000c4de89c1138626fc340829301a2035c5ee83dd09b60c7c19587490dfa023c2bc81990efe0404169c06713b90a4e00c89c50322270c4e480090c3223bc02c89ed040623fc47a893f13c21dac374867f103e1cac29788d10a5627ac24d894913aa10f44a1893d088623ec47b894d00260c24491895111e22484031892b12a6279c154893911ae2464341890d122e1a044848907138e000c4de89c1137e0d141a484a905be134419283291252246c3a486fd126a244c4ef808f0af21b440ff850511aa066c0cc877f0bf617d42f883b902ba24444ee88e911be239437688d91216231446388e711c200fc07c80c517b909b606e81f70eb9016600c89c5032227544f0876b13ce004c1548717000213c44e189bf0d06016433a81a7034606840a889cb13b204b427a86090b3a22d404185670dba15a4297852b0d6e161c35e86af011e153403f80b9105217442e589eb10d6168c2d683ab04fe207c3938173059e105c1fc4059803227140c889d513c21dac03189e700260aa438d87170d061ba433f80590e5e1cb440d881f0a5e14ac4f582cf04da276406e814703ba065410883070446106c4ee817107f20864118822d0756202c4e584f50ce61814105426d93ce27ac16789d5138a1dac1548717000213c44e1859d0cde22d4041827f05260fe41fe822d028604c44e5812d09ea2ddc3fc808f10ce17242e588291056168c2d6807f13c615340b886bd10260b7c05a84ff0b120b541368133114d0a4e45a89c50cde16744f389eb059e1dac38d87170002270c4df86830dd219fc26384b909660c1c4ee82311016181c27e87050a3a15a404782930dba1adc2c386af0a9a21dc3da877a85271c6c4f389eb059e1c5c26384b3060e1a0c33f89dd0462202c303841b010622d4337859d01ba086c14981f90dcd0b3e341867f07920f34157c23113b90a4e21284c713d61dac4f382a90e361c5c341867f09660c1c4ee82190462202c344829305be06d2149c9c3137e1ba434089e3046e20a42bc87b50e9508c638085170e0d08664ed86f10089016600c89c5032227544f0876b00c6279c00982a9138626fc02c881b115a1e043c8820f13b203740a381f106ca0d9c1b68425042600c4108813903f207d40ee81d903be274c4e685a5043208c428585930af221d42ea88990bfe0f4440983fc8433274c45689e700021c644e189bf1392196c33989cb045a0fe41fd83d11026226443a857909fe08642fe423193a61e443c088ad103627143b589e70552000438c89c3137e27240c483f907f60f44409889910ea15e427f85fd046e08c414989db025a13dc4e5856901f614f42e04293938a08dc14188a5105209b2141c9c5046e1f042c489df0ad208d413ec03b09ee094a136c6830d0220b444d8599011e048c1b942378dd21a044f1853f0e9d08c6456881b00021c644e482df05c204b443589cb1056086607d85c0841f1e2c4ee88ad138a1dac4f382a90b3a19bc041818d0312083c1fc83cf139a1a7430386e6841f1e443c088ad0552270c4df8425082207c402f80dd0b0a2e120f8c3090dd21a040f882a080b327840098309003227140c889d50ed6018c4f382a90dd21a044f5805913b203740a381dd04220d941a281f186920b2c4f18829035f12a43a5405993d627840098309003227143b5806313ce0aa44e189bf0d0619fc2ce866f116a0164041818907f60fe43bc83cb07920f344ef89cd13ba0f8c1f586070f1a1dfc27e86af0e0627c4373851d0de20374344856913b615e404785890a7e22944f1882d00d60b7c091836d069106264e2876b045a050c4e584f50ff2159c3938864810722d40a381f080b322d400c89c50cde16744f589e100260c243b5806313ce0aa44e189bf0d0619fc212805907960f241e689cd13ba181c3c6877f09fa1abc38189f10dce147437880dd0d1215a44ed83450af20b7c29f89e280b310942638019138a16740c889d513d619bc45a827f13c2004c184876b00c6279c15486e90cfe12cc40f843d0e562194435852b076a20a441589e303120b7c1a7831d01060eac02c89f08313271400089c313b6) ((.seq (ReplayFast.packedGroup 6 0x2784009830900b227b400c89c50322275403189e7055202ac4ec80dd028e26541b2841b06920c9419589df02661de41fe40ab93d62784009830900b227b400c89c5032227543b5806313ce0aa44e189bf0d0619fc2ce866f01561de41e583c9079a277c4e689dd07c60c94303878d0efe086427e87030a3a15a407581d305f20d244f1806501ba150429f89750af208b41d586891396172c37285e70bde01fa0e9c08f139a181c2ce89c3137e0d941b682f5024614fc2bc817f8d121b9433c85e68247278c16f8465024503ae4ee821913da277c1928003137a270434186e90d0213b4210842505f20d244f1805501a2035c29f82910f8a074c233874a815700644e289e10ed6279c00982a901d6093c4e5812d0c1200644e2866f13c21dac2ce89e700260aa402c89ed01d6093c4e584f50ad2023c2b387270a560b544f5830903222754031800113860b1405581dd03d6079c0bf86e5040605743188587080615340a183ab05ee21a42338743033213041b180f909750b162ce89e70552019406e83fd02ba040c372424f93ce051411683f8815723ec07582d5126200644e2866f0b3a23dc4a689e100260c24491805913da25440c889d511e21dac49080631256254c4f382a91272235c48c8683121a1ba448b8681121219fc483871b0e2e000400489c3139202ac36b86d50406057448188ff126a100c1fe822d02860eac0a0813b11c2272c4a1892f11ce273447489d309ea17242e587a50d761ab435985670ad20bdc07685ef000e1dfc38a861911ea14bc393808f11ba236447289491222203449488ef11a224f443488d50a9a179c23387430a2e24fc48d86ff12162332055c8fb01d60b544988019138a19bc2ce88f713d625344f080130612248c02c89ed12a206444ea88f10ed62484031892b12a6279c154893911ae2464341890d0dd2245c34089090cfe241c00489c313922404055891b13c60b144a384b50986131417a8345069212a448186e505d60c9449481330e921d2c0818943122624d4201808f0a8221144268467028a050409d824f11aa23d449e872b125e24fc47089cb11ce2734474890b0a5e155c2e4868911a20bdc2ed80ed0c32237447288d911de232a162c9e100260c2407580ab13c6246c48088fb05aa24c400c89c50cde167447b89eb124601644f68951032227543b580631256254c4f382a9127200244e189bf1392126c4a482c512061b940818145028204ec47089cb11ce273447484f516861a242b4854511ea1864361853f11aa23bc42684670e7a15e42e482f7127e24a4099877f0bb603b446e89351222239446c82c70ace12cc29782d3897e05c2163c92f13d625344e2819113aa23c44f0876b1242235c48c8683121a1ba448b8681121219fc483881f087a24f439589430a5e234446488cd122a242c37686fe858b0aa40a3899507fa0d94149c4d1069102ae00c89c50cde16744f5805913da06444ea89e10ed6018c4f3801305520b7c18f846505f202ac262836d0dca12cc25a881f087a110c21c8497092a040c0a289cb09ea15a4047823f0e821d0c09988690756100a11fc9c70006270437482c5058e08ec5ca82ac8207279c38b84f107f20ff45f3822d07560f8c1f389d31396277c28284f50b9217fc2ed85a281d700644e2819113aa27843b589e7082203ac304898b12fa040601c89ca81d7131c4f589e100260c2402c89ed003227140c889d50ed6018c4f3871709e2272407581eb03ce05fc4e684bb020604b402282190202272c28b80e70b6a002a081c05913da27ac26389e100260c2400c89c503222754075817f0976125424b859d0cde279c20d82f503d61b940f481e703ae101c212841f05aa1dac03182a9138e000c00089bd13820be407c805b00be015406880b1022e040c3c6852b13ba09d42b58067044e023c0138bdc8207019402a801313ce0aa4031805913da2784184842505f2278c00c89c50ed61ba4340867f02ba045419581030e962114395415d87ca04cc4e987150f4904564f189ed0406105427689c7137a136c23386c30d5a19e44e98115025d040e06889e313da080c20c841f0cde0c243b589c70e36000c4de871913821a0c374868109a21334192832b13be1d243a581ff011e18ec2ab884d102e066417b87a501ee1dfc16940f993c627344f0830913da1dac4f382a90e361c5c38c86830dd21a0433f834909521344192874b13be21140ff872b102e17c42fc852b0f4a0ee43bf8517101a179a075c411084a106427684c705aa00644e2866f0b3a27ac4f08013061201644f6819113aa1dac03189e70552271c00189bd13821ba4340867f096612d440f84430e5614ac08082f901d6278c101815d00ca034406b8bdd07ba0e7423182ff09b615145a8832b03321d2c07c8103109a269a0aec01313ce0aa4031805913da27841848425003227144f584c7096a06444ea84b30886040417c89e308360bd4481840d0832107c27682d50ed61c6c38c86830dd21a041a484a909a2133419287490e96277c31d884d03fe24bc40b86ad0525040620884250ed60aa44e38003137a27044ed812d059a01144e587f70dda05144ef83250692017c06880d7020e03e45ee40eb938a167433789e713aa27b44f5841b05ea1b9438b84c70966110c58b871b096a1254592800908722cc438e8b2d1652) (ReplayFast.packedGroup 6 0x17410188ff01ca0c1c185890f13ba08c440584fd0e0a147437586f10ad224544ef890b011e18c42c383e3064a048c46a893509b6249c26e845508ca119c256849b1286246c4a0874b11f605dc0b889490f8a05340c5800511de237436880eb028a08b401c80e701a2009a075c63111ea23e44f389390d06243437489170d02242433f890711c2272c07688db074e17441d585ef0bee24b447288e9118d03964f68203084e109420c84ed098e19bc2ce89eb13aa0aa44e38717000626f44e086e90d0212cc25d82f903ae07a413f849713c6214c42287470e96023c2ab863106560d241a7805f00aa019406880b10176039411680e70332066c26d839501ee05545ee801104560e3a073c417082227544e38003137a27042318bdd01ce05d40c5810e81cb18c41018427084210644e38717000626f44e089cb05ee0e9c2e5819901da01fc23184cb0f4a2f743d983a1071e277c124828e80bb279c4ea89eb0836007c211840f082e131c4e2866f0b3a0b3c5508a7514fe1c6c38b84f100121a0c33f89f10dca214c0f58177096612e40b8814902960c1c1858495166227745448b250e3a08c4596880b0bc2178c59486890e0a2c7c569851d0dd615a44ef808f074e0c9409180e501ce14fc5348b1714d62c6c5378b1514ee2c3c53d8b0915022c0c5428afd151e2bdc5788aeb15ca2b7c5678ac7157e2adc5578aa7153a273c5498201004f011c065400780b227b400c89c5032227544f0876b00c6279c00982a90e361c6434186e90d0219fc184800710361e2c39589dd00ba0f3c4e6802713b2068406e814703ee084c112836508360a841a482cb064a0cac4f1874913be04cc3a5882f011e15542ac855703fe0fec2338817045a06240cc85a5109a0bda013c78b13ba279c02e83cf139a1e444f682a9138a167433788b90d3a181c0c486e70db6009c0ae888c80bb0c244f689e7055201744ec81a101ba051c0fb821306ca106c1a483fd065604ca02ec7910f0227b44e2876b13ce0aa42ce866f117206240558411004e18242d4898b1396274c0d180390339009e4f389c50cde167445c81890f021dac01381a30342272c36e86db09ea024c2c38568804f1054208841b11721e443c0830913da1dac4f3805d004e276c096804504061e944e586ed13a6067407783d68157279c20183f905ae04ca02ec8b90cde16744f689e705521c6c38c86830d02106c21282f913c6009c0ae87a50dfa205c04986db01ba0d24254832506e5009e337859d13e21b9c0f7826c803f068417a400793c2004c184805913da00644e2819113aa1dac03189e70552270c4df89eb015619d40d181a11396276409684f50c1216742b385690a56023c003877907960f241e689df139a27743bf84fd02fe15e429f89e302460db417c400780322714055867513c21dac0c889d5034227642ce81a3139613d42b4808f0ace1c9c2958609025a05440d3805913da018c4f38013055200044e1801f058a001c101815d0c62161c1fe84030a9a05040c483ab0daa0bdc43484670e86065c273836301f21382003c019138a004c4f0876b032201644f689eb13aa02ac0d089d90cea068c4e5812d0b3a13d42b3852b0c12007c1628569011e1c9c2978151034e0c244f382a9138626fc37281eb0206017402b8141139a1a2400384c506c60d5c1ac836d096612d406284430872125c24a80270a8214fc2bc87150266100c1d5839d10d2058c07582010195009e4f182df063e119411f4007803227140c889d5015606844ec859d0346272c30486750dca279c00982a913c21dac02c89ed13d6007c096810302822734344813b11d2239c0f588fb13e2240427a85670a560b144988569011e2354393893d0a5e23440a888ed120623840d3894311f22534184892312a223c449080631256254c49c88d712321a0c48686e9122e1a04484867f120e270c4df82f90692246c4f186c3064a0cac2a0853f08ce21344898929026623d42bc893f125e172417b8935000e1dfc2ed80ed11ba252448888e511b2232200fc9e1003227140c889d5015606844ec859d0ed619d40d189cb09ea159c393893d0a5e23442b4808f0a56182409681a7128605444f58013061201644f688f100c6279c15488d71232271c38d8717000626f438c89c10d061a0426384ed083210942098427080a101c17c89e30a8214fc0e9805b00be015403280d101ae007c372820302ba009c0b1815f02c2075c0f384bb092e12545ee80b10742045c2c5811513ba0c94195877f13be07fc3d2881682c727ac4e38003137a270425984b508862f72013c06500be272c4f689e70552118c0cb84db05ee0e5c19d8be2803f06844ec89eb138e000c00084f1137a27044e189bf03d612cc25a844302c6125c24c8bdd0162009c05d8011003e08a44ee877f0af21a24163c11b1399074e47a89e7055227b417c89e3123624c446a89d90b3a272c30484f511da240c47088f913d625344918951124224ac4a989390d06243437489170d02242433f89070e361c641a484a9064a24a4099874b1226277c49a846703fe24fc40b850507721bac37689110f2e242c003894901d6080c2fa85f10bf623fc46f85cb0ba2239447483ab109a03b4496827f11b223ec46340eb88ce27642ce89cb0c1213d44f589f10dca21340f582f7096a13540cb40ab93d6))))) ((.seq ((.seq (ReplayFast.packedGroup 6 0x1a0402c89db1316011427b86ed16a215a44ef853f0126023c4f68455064a21043e2874a811f063445886e680b31044212849113d2069c3c88781138626fc17582a108ea017c06e845512fa27b4028c8b11709001e00289e900c6279c00982a9003227144f086e90cfe27ac0038533059e0bc43ab87690a72278c4ed872908ba0e8c0b2847d091e12440da806507f1001e4f5800513d2018c00989e7003227144f087170e321a0c33f8309000e0f241e68779079627744ef89cd100613f438185210a3a003437889db0746200402c80510eae278c3c981a7036206dc03fc9d51702272a028c9e9003227144f0825d00a211ca02cc2a90912123c2488345069e017c0328253050e0fea003c9e100260c244f5800513d2279c00c89c5000e276406e81ad00b20bc43ab810d13c5016600289e913b206b44f381470026037403182a9003227143748681035609741fc841b09221094018879308f60d244f689e308be09aa003c9eb000a27a44f38013055200644e289e10e2e1c6400386710cc219ac4ea89cb087a05141d283f903521ffc248845d08e6278c3ac82eb0599001e00c89c50b3a2784009830913d600144f4806313ce0aa400382f10eae1da44f189db074601644f688c1063e0be4247842517420fe4201806d0266096c36e40598e321c5c4e2876913ce27a44ed83a310021d5c4f1853905e21674154802707f2019403681470282043436989cd034e015e34989d4804f27142ce89e90d061a0424884250f260d3c0d88323063a272c4ef84f50c12172c0ff856f0c6e203c03f4007803227142ce89e100260c244f5800513d2018c4f382a903560974028800713da115423d84c9091e124425d83f908060194149400793ce06ac4e2859d061227ac15480070992124425983f900da051c00fc1410da61a7c4e6400793d2014418489c50dd21a043c9847b08e6278c41b82eb10061d2c4ed871509ee1e5c2958566800b279c00982a9003227144f086e90cfe1dac0c889d500b227b4003872f0e5a206c40f852f13d60b3c00289d9034203740a381f70426077459582230836274c0b8824f07f2272c3fc84f50ce6169c105400580b227b44f086e90cfe00644e2876b000e1cbc40d89eb01d6279c16789310e5a14bc468881f12762534295892512a206444ea88f11242018c495895300260aa449c88d712321a0c48689170d022424483871b0e2e00044e1859d0cde23e4002824f11c2272c09684f50c1215a404788d5003e069c0d081511286240c4768027060e243c4ee82311016039427e82030c62161c38288ff11ea153437586f101ce24544ef890b126a100c1fe83250756050409d8927125e0e9c17b88e711d203b42f085dd11ba236447e86db11ca233c4228940804f023c4e584f50cde279c4f582cf13da275415489c70e36000c00089bd138200244e186830dd203bc10186310b0e1534073840307fa0eac1d0839d00ca04ec02b83a713a603b43d286ad004e07a40654027804e12ca077c9cb0c1213d4337859d13d627544f886e510a607ac1d384b301da009e25f8172803f23544f382a913da27ac167824f1396182447088f901d624c4468893b129a24944a889d511e22484495895312721a0c48686e9122e1a04484867f120e000400489c31392009c10186310b0e23fc47a854d01ce24d420183fd003e050c1d58147028204ec1838943125e0e9c2e582f71206239c4e688e913a6243c4ee886101da17bc2f988dd0d5a08c45c6890b11b2239430c85e10dd623bc47e86db122a277c42283251282249c46740eb9292126c4a340e787ca04cc1f189d313be1ecc3d2401f8b0e27b410189cb13ce27ac16789d50552271c38d8003137a270400486830dd2100c1fe83ab07420e74032813b074e274c07687a50d5a007c0f4805701972f7443d84bb0ef6131402ec32b0691015e02b80650652032c1ac8348804f272c30489e713d60b3c15486830cfe017420183fd004e0eac0a38141060e0e9c37289cd13ba1784118405d9396182438b800109e2270c4df83e502660f8c1f389d30b12277c28285ff0bfa18dc2a687b30af2183c2ea86e70b46214c1d34027939618244f589d513ce100c1fe83ab028e0e9c37280ed03d6007e16984b2800b279c4f582cf13aa27142638411004e001403686090c0e16a409889cb139a274c0d18039166900164e289d513ce27ac16784c7004e27b420d801f1206109c20b8415084a108420c84ed0cde167449888d112762534492895111e2248449589530552235c38d87170d0619fc00281a7034605444a189cb11da13d42b4808f11aa0174183890f13ba08c440584fd0e0a1bac378891513be242c1f18325126a249c072820311fe136c26e818308ca119c256849b11ba246c4a088fb02e62524075833681cb272c27a866f0b3a27c437288530bc20e9a02ec9c50cde16740d189cb09ea15a40478151004e27ac4e38717000626f44e086e90d0212cc25d82f902be07ac0f4827f13c61b94429884516a2080c2e582f70e9601fc0cb832b0f4a118c2658349069e1ecc02a80d113be0a3c5ee824d04920e3a013c66f0b3a27ac166821910a6277413f8b52800b279c4ea89ed13d6106c00f89030846103c20b84ed138a19bc2ce82cf1262234449d894d124a254447889211256254c46b871b0e2e1a0c37486810cfe) (ReplayFast.packedGroup 6 0x3a64f089e713ca02fc03e824b0b3e051c0c889d5000a275c32d806f00c620ac41789ed13c6039c07480d9037603fc4e5829f01f603bc09885a71656274a07fc1bb01b227ac0ee89e113ce02fc03e814700de093c116841b01de259c10840fb832227540dd80d9000a275c4f089e700de196c125807d00c620bc4f1882b13da27ac0ee80bf0f12167c0a384f5053e03bc1d5822d0286001c4d38865096618bc0ca84c702061b9a077c2e7006e06ec06c89eb03ba27843c189dd13ce02fc3c481470dd219fc5f683f90e56106c263840d083a01dc3ae8253007a07f411d816281d300144eb89e113ce01bc32d819113aa092c03e8063105627b4417883313d607743c189dd017e1e242cf81470e2e1c64374867f03122fb41fc872b098e13b420684230a5e12d4259803d0932124c24a84970886001c0598b5f0ee22f042b440e793ca0cc419687e10dde277a059c9e313da271c00189bd13821ba411f824505860ab41c182b106ee02c41ee81fd09b500f601e8bd880c7279c01980598756050c433403393d607744f380bf0f12051c5f683f910d6131c21e84b2804f1ba4340802680631ba4340874b13c500b64f185410e91009e3a789e2803303a42f24013817e0262003c81f087a2192002c9e700260aa400c89c513c21ba433f8063000a27a40038027005a0bc43ab87690a72278c4ed872908ba0e8c0b2882108fa27542438489091e12440d3803107f20f4402e80f913da00cc4ec80dd00e20a62019c9e7055227a43b489db074600c41fc83d100ba0f3c4e685390b3a00cc05984fa8067279c15489e90ed2276c1d1803107f20f4416788b100ba0f3c4e6869d112a21cc303859d0eae278c17889c3137e023c357866b0dbe272c06e8039023100c63ab89e313d20bc40308065023100b60138007000a27a403189e700260aa400c89c513c21ba433f81ab0e5e15b4275872d13aa14bc29581a700b2276406e814701ce0fe41fd83d100ba00b44f684550062121c23d402d93ce0f3c4e683d113b2051c06e89e9034e06ac15487170e3203bc2438481091e084c09c821103f207d44e981df1026169401682cd008a1ffc28785170b8a17f2016c0dd138e000c4de89c105d60d1c07f834505f60a341398bcb00d202ec0168033002103be4e681ab13d2270c4df86830f2611cc4f1823705d602e44ed898b01de0112073c9e713b2051c06e89e913aa069c0d587170e32270c4df86830836124420b8213027200c4108879308e611ec4e989ed03b2077c4f1823705d6061c4e680b913160b3402281750af21ffc28b80ed0baa17b202cc9e9034e14ac4f381ab0b3a016427784850912123c24880e713da115407b83d100ba0f3c4e6869d0c0e03e40a2814707ee032c4e5866b13da1a0c37486db0dca21fc101877b0656136a07cc9e705521a0c34083fb12ea0f9c09983e513be0cac4e985050e161bb44ed82eb068e0d3c02f826f04a103de4f382a907f2100c03280cb07c604cc4ef832b0f660d1c17089e281cf16744f481a713ce06ac15487170e32023c33589cb0ffe051416683f907f60bac01c83d112fa04140ce8bb501d2037c4e980fb139a204c35e85fd0d3a2dea047c9e7011e0fe4036814702821b4c072c69d1399023e45889e7138626fc1e882cf00ba0f3c4e6869d112a21cc3038b8680bb1a0c33f82ae80b3167429589e9138626fc34186e90d021e4c239847b13c60bac22a845f131627b43a388b1046e02e42ac8093170d009e003800513d2018c00989e7003227144f0830900b20bc43ab876913c6276c22e83a3004e276406e81ad00b9009e38c8717138a1da44f389e913b60e8c400875713c614e417887810f22032c3c589dd06120aa42ce802707f20fec1e789cd0d3a181c04789ed02ba0be42478793174206dc372408f8b3a279c4f4876913b60e8c3ab89e308ba0bc4184818d1162023c36f867101ba01765b88118804f27a424884250f260be40db802713d9016600c89c513ce001c4f087810f22032c3c589dd0e6a004c184800513d2018c15486e90cfe06ac395852d13aa069c02c83f907f60f441e483cf139a03944ec80dd01ce27b4018813306ca0172073c9cd03561e043c880cb13d2270c4df80e705d60b844ed898b008a08dc077c5170dda15e44ef869107d2179c075c5d513a5039e4ec80dd13d227540d387910f0200244e189bf13920a841b2848f042604e4108879308ea07e44e981df046e061c0c985790c2e21d42ea868481cb279c0d5830913d20aa44e287170e321a7430380e50cd61ffc16682eb01ce27b422a813308ea0cac247834e81cf16743c887810e6a27a44e189bf031a22c436f889901ba21d41508579091e1e4c11b40e58c0e1a744e2859d0f221e044e189bf0d061a0404789ed07c60f9c099815d07ca277c4e985050e1617fc28e85d50ad216242bc40cb80da05140a381410276272c4ec89cd13a619ac2ce869d0f4a1b9202cc9e9138a14b44ea81a703561e443c08309055200244e189bf0dd21a044e4841b092210943c989e300b2276406e8147042604e401884a9042207e44e989ed0e9607640ef8237106e20d44e6857908f6175443a81590c2e1a1202cc1ab13d2271429689d5034e12443c989e30e320024374868100b219442ac8b9c80b327142ce81ab13d2069c248879313c61e0438c80090dd2))) ((.seq (ReplayFast.packedGroup 6 0x3540588319062903be4f2859f13aa07744f3871b137a1c644e089c3137e1a0c340830f0162054c07789df0dde1f9c3cd87a90af203f40bb81730372272c27a80ed0b9214342d3870b07ce205a07ec9d7138e2704309814e81df01bc340867f07c608d4196828f052e1bbc134825509ee1bfa029c215042207ec0dc89d31396169c27a8102808f27944f389eb059e271c00189bd13821f7c0738517001e1bbc3ad89df07c608d41fe84c70842107425984b9051e0c3c029804707420e745ee40e98dd21a044f1882f016715043a3405993ca279c4f582cf138626fc4f688b310560b645f287e50fbe277c3d787ad0f3a145c00782350af21d6c363805907f2131c210841d096612e443c88ab07d6014e147829500a609a412a400793ce051c0c889d500de00144eb89e10dd219fc05980dd0612001c3ed80ef13da03fc40d878b0f0222e439589dd0a5e03a44f680dd13ce051c32d806f01fa0d941aa835306ce109405383ab045a272c27a810502f608540fd89d30b4e040a082c9cb0422084c0ec81fb139a274c30281038b6e172a053c9ed13ce051c03786830d02029a07fc9ed01ba279c0a3806f13d622fc36c810301ba279c0a389d70cb601bc07e835f084a03ec1d5822d139613d42e585bb0b6e274c0fd8be7015a04da077c007016603744f381470322275403789e1116a22b44f581dd01de276c09682cd04321fdc4e589dd03720f242dc821081df06444ea8007115a27ac0ee800513ae009c41588b501661f6c4f0830901ba279c0a3865b00de1a0c33f82df068a0d942628425042208540de81bb03721b3c4e584f500c60eac4348727103e0c442b384b313ba144c29080ee80c7279c341867f07f20fec1e683c907961de44ee89cd13be13f430283eb07d21c0c4e9850f003316dc2fe400793c202cc18480dd13ce051c03780070496006403180e993b60b3402287f70dda277c07f829c80c700644f086e90cfe001c40d872b0a5e1e2c4ee8781049602cc18480dd13ce051c0c889d5000a275c32d806f0d061a0407e806306aa0d4c1b38425018e029e4ba83fb014e277c1f3850b0a421c2a063c3ab02862192053c0dd13ce051c03789c7000626f44e086830d020fe45f0897507f6274c4ef83e702661414385832b0a3a1bb40748569037600dc17680a704a60944012822904e20044034804f018e012a074c5410a7a1f1a00cc9e1000e1e2c4ee824b103602cc06e89e7028e06444ea800513ae196c03789ed03e220ac1ad842510d6050c0de83f907f60f441e789cd00c6276c096898b008a272c28785170dda277c1f583e913a61b2c2fe88ab0b7a220c00c810a80c72784003878b13ba279c03780b3049603740f88425028e00144eb865b103620ac435814307f20f3c4e683c707920f441db802705c206444ea81bd06ce123c1aa83650dd219fc395852f0f22270c4df80e9041e018c10885130a3e164c0ef8b8f0bcd03a64e38003137a270401b8979014e094c128808504760afc114801108fe0de45b5406393c2001c3c589dd13ce01bc059824b01ba07c42128147000a275c32d881b105621ac0a183f907920f4401382e1032227540de836706ca1e443c089c3137e083c108821303be1b3c44c88750af202d429e82830ad214242cc400793c202cc18480dd13ce051c03789eb00c603a4003810393b60b3402287f70dda03ec4ef80ff884a2e7a003c0e900c606444ea89eb03ba2784059830901ba279c0a3800513ae196c03786830cfe03f41b284c5084a03ec1d58143000e21942598311079627744e680ff079a13f4290870281ff08b44e584f513c200144eb865b028621943938867028e06444ea81890376084430485710c6a269a07ec34905f20cac4f1882f006103ee4f383f912ea04da074c06313d62784059830901ba279c0a3806f000a275c4f6802701d2276c166804504321fdc37689dd13be0f2418e8b9881d300144eb89ed004e20ac031819113aa27ac0ee89e101660c2406e89e7028e196c03786830cfe0b7c0da8365098a03a428985210b3a08440de886b103e0c4425989dd01df0f3438140e993c202cc06e89eb000a275c4f6802705be279c0378063036a0d6c1b2882b032227540ee8309028e196c07481bb006e0694108886b10ce25a44b3897d12e225b409040e9800a275c4f6802700c627ac05980dd0322275432d89e700de27840c480e9139606e4077402793c6150401340ef939600e416f821f036903a600289d713da20ac031819113aa27ac0ee89e101660c2406e89e7028e196c03784f51686159c4f1872705be06d44358365098a10943f781bd087a086c10884b7040a26dc4dc88aa80c72784059830901ba279c0a3819113aa00144eb865b00de01f43e680bf00c620ac41789ed13c604cc16f831f07fa10941a840b393ce051c0c889d500de2784374867f13ca167c125807d0f121e0c05f89eb13ba077407488bd116627b41c6841b098e13b420f8411081a108c188872b0a5e00f407780b301b206ec10840ef93d6077425a849913ba051c4e38003137a27044e581b9007208b41088107019e019c07e8162816727ac0ee84b3088627b425a8497092a124c24c89dd028e01bc00289d7000626f44e0868316862d044f1854301de085402d80cf04ee02c40b1826708c2098419680b281df27b426a84cf0165) (ReplayFast.packedGroup 6 0x14cc12e80b3116e1f2c4f682d1092200b4172845308f900b63748681005902ce00289d700a627644f080070a661e1c3be80d10f12279c4f5801304ba19442cf81ab13d201bc05a86dd0a36024c05940d1938626fc40340b593ce00144eb89e107f2100c1c383eb0fe102ce4f589d913d2131c24884b308e609fc4ea8b5d0d32073436d80ab8c12272a029c9e7000e06ac4f4806f000a275c4f086e90d0219fc0a380530f0a15b4397872d09d6275429581bd015622bc4f6822f092211ec55584570166278a055c9e9037a279c0a3859f035601bc4e189bf015603741758473090e12441fc822f010e0f444f6808d0422084c0ef86cf112a21cc43a8579016a14f43d682168157167c4f381ab13d201bc37486810fca1f7c28785170a3a0034377875b13be02ac248847b08e60b9404989e30aa2033e41d87468157279c4e189bf07f20fec11783cf07d60fa44f689cd13a61eb43ce86cb02b617fa049c2e505e62d3c4f1408d93ce01bc046822f13d9014e4f381470b3e001c0d589e900de00144eb89e113d614cc12e80130f120fe42638491096607744ea852d00a611cc17282f30c96278a029c1c70392272c27a80f08047270c4df8607100e1b9a003c00713b2167400289d701d206444ea865b13ce01bc4f086e90cfe008c4ed812d13160b34022807d04321fdc4e586ed13ba05144ef808313da25d426384ed08421094029881b11721cbc36e86db0f021ad4049405393ca277c18e89eb07920c1c1a4834f00aa034406b8052810722d45b2405393d6277c4ec89ed07c60a3c12082b302c6136c0f580478d721b92011c00713b200144eb80e90cb6279c03789e10dd219fc011881b049622e439789e5018e0c243c587810f222774065804713da0be421283f907f60f3c0ae89cd0c0e27c2023c9e70cb6276445c80c70b3a1c5c38c89c3137e20ac35b805110e221ac370851b0c12024c3fe853d12f215a2011c00713b2167400289d701d2196c0c889e700de278438b84f113d6011c16f8023075608b40a18131139613d42e485cb0b4616dc4e98053117a22d44f6831f00ce06d417c80db06120c1c5a0805d0c5a1784372406793ce0f9409d836b084a2f9c3bc816913bd014e0778866804700144eb80e9008e0b7c4f5800713b216740c889d50cb6279c03789e10dd219fc011808300a61cbc167881f07f2131c212841d036a017c054830700ce12cc4f688b504fd02a64f389eb059e1c6c38b86830cfe277402e880b09fa1c1437886eb0555014e4f3806f000a275c074800713d6011c16f8023010606444f0830900a5020e4ec859d000a275c32d89e100c201940368145028204ec0da89cb139a274c1b384f50b6e1acc4d385d10dca1fd42ed82210c0214144ef405393d627644eb80e913ce01bc03389ed116a014a033c0fb084a0be2029c9d90b3a27544eb865b13d609fc07482df13ce01bc4f6882b0d6e27c437086090c0e160c4e589cd0d5200e405480df0796183433b84c7084a104455181090c8222a4259816d133221aa011c00513ae03a402382df13d6001c4ec859d0322275432d89e700de2784374867f002622f413f80230e5e207c067818501061fc420183e713d9008e00389d90b3a06444ea800513ae196c4f588bd04fe27844f38013008e03a403787890f0e1e0c3be87cd00460fe4055808313d9008e4ee82df13d600144eb89e1138e000c4de87191382131c20f8425084610a425984b5103e10f421c844310d620cc415882f13da0c7c0998499092a125c1a8823f01a2035c0338bdd004600941cc4047800e27642ce800513ae196c4f389e113ca22f402387870efa014c11983ab045a050c0988867134e03be31786dc808f001c4ec859d0322275400289d70cb627ac4f288bd04fe03a44f3806f13c21ba433f872f04721f7c40f89ed001a011c36e80e78276035635989d280a7001c4ec89e5117a167400289d70cb6279c4f087870efa014c036813b03e61b72029c9e113ca1e0c4ee877d0f0e1e2400389d90b3a06444ea800513ae196c4f588bd04fe279c00980e900de0fe426384ed0842104c259881f087a21ac419882b13da039c02986ef0fc20dbc30486071396273401f8b4c80a727b44ec89df046a0f8c26d828f0d7201244f885a913a5001e0c889d513ce01bc4f086e90cfe051c003872f1036207c4f581dd059e014c4ed82e9059a08643fb89dd07f20c1c152405393ce001c4f086e90cfe1cbc40d89eb059e06444ea81dd103e051c00289d701d2196c037871b0e2e1a0c02980dd05be033c0da8bdb084a0c1c1fc89dd00ba0eac116880b1396181427e84f5134e1c142db86eb13a62eb44ef40cf93ce27ac16786830d0206141fc83fd0756050c02c89ed17ce0f8c1f3813313a6277c3e8877280b322cc415886680a7279c00389e10dd219fc397881b13d60b3c0c889d503ba1cb4295881f028e00144eb80e90cb601bc341868113ca167c02c804710a622f407783a1073a014c1fe8be707c60f9c09989d313be1f3c3b9405393d607744e38003137a270420d84c700a612e406780d517b903be4f289e700de00144eb80e9028e001c4f086e90cfe1cbc40d881f032227544f581dd0b3e196c396852b00b2011c45e885311660b3c29789bd138208bc20d84c70842105c20e84b309720bf424c849300a6017c02a80cf01de))))))) ((.seq ((.seq (ReplayFast.packedGroup 6 0x4cc01e81e3040e2f74270403d93d6271c00189bd138200f45ee84b4808727144f089d516e601e2013c6e90d02278c417874b0f96219a00fc007138a03644f3814713c21e0c4ee82a3017e00144eb86e90d0219fc1fc840b004e20743958077003e04b44e581c5006a00ce04d80a5012a278c417854b0e8d007e4f08007138a1ba433f8027103a1cac03b800513ae19344f3878313ba0a8c0a380bf07f21074204841f0816131c06c878513d61df43c38789138e1c5c00189bd1382270c4df8037003e063c04d81c5039206ec4e5829f04a2094c1148227004a0044225802d03c207944e686050b56189400586110086145c283857904ee01a414089df0f520ee2016c4b3096a10ac224402793ce27843c189dd05461e144f58007138a27545f68078803f001c4e280d913ce051c4f08785017e1e2400289d70dd21a0417382f313c620bc3a587cb003e009c32e864d032a01e2013c9e70f0627741518785006621ac40e89d4803f279c4f0878313ba0a8c3c2800513ae194c4fa803313a9001e4f38007035627a4037800513ae278438b87190dd219fc01689db059a011403e87ff0a421bb44f2865713be01ac00f856d0e5a14cc27589d50a56009c4ec8093091e124404789ed064a0a740328346803f00144eb800713d21c644f381ab0e2e00b416687ff008a148403e89e500d6276c37689df0cae143c4c5806f13c2270c4df8309010e27640298425003e1e043c880cb00a225d44f6401f800a275c4f3806f005a01f438c800703561c5c16687ff008a14844ed86ed13be27a44f2806b00a61094262898b0a1e021c4ec8657043227744f5825d079203a41fc84b3003e2302029c9e5068a0d3c06d831d00a5021e4f289e7028e03741a2842507f625d41f583e9003327b44e986cb003101ae17082ef00a72d0c4f1402d93ce001c0d589e900de00144eb89e10dd219fc02989e505d601ac043856d0e5a13ac4ea852b004e27642ce8651012612242478491011e27b407b83d100ba03e4032834717d200b2049c9d90ca216744f4847308fa07040e189cb0c122d0c4f1845317a227b445886dc804f27944f381ab13d201bc3418681028e03740de84730912123c248834707f20fec1e8805d01f227b4013831d064603044ef408780d6014c4f38007035601bc00289d713c21e2c3c0879113ba032c04389d90b3a1944068809307f2029e1e789cd0c0e1a743724093800a275c4f087810f22276406886e90cfe1cd4395852d13aa279418489e905d601bc212834f0542017c04988b113da0be4016c32b0059024e20889d90ca216744f489e505d606ac03780930dba05f44be408793c21ba433f806b0e6a1cac29689d50a5e24f43c889e70f02032c3c589dd1222014c4f283091246001c4f482eb1256254c0d5892d128a01bc490800513ae271c00180dd037a0d1447b836506aa123c1a9835b06ce1094239847507f20edc1fd825d086e0e141e883cf0722252c1bb89cd06fa03fc053802709b220e44a780ef10fa22c44438949120a084410981d503b6059c0ac86cf11da02c44938087020a181407889ca820b00144eb86cf139a279c3418681020a145c283813507d60fa44e985d50bfd041648088d911fa25044e688e71266278429688f10a5e23444f38939000a275c47989190d06243437489170d02242433f89070e2e13c44e485e70bca175433d85d70b6a23ac4e9863f0c82238c1f4812907da150c2ad85410b8e244c46e893711aa235c48e88e11191021e4eb8009138626fc4e48086816326f44e0831b064202c2077c9d713ca275405389e700de032c1fc83d101ba270c4df80ef0b3a164c108857903be21d444c40ff8ca2195c10889cb02ce03c601c8bc481df279c03780cb07f20f3c4e683d113ca03744ea89d70012270c4df89c9014e20e401182110426077c0ac86cf113221d4043c5790c2a14f431f40238d3a008a035c00713d2014c4f282eb13ce06ac037800513ae278438b87190d0619fc4f5853304ba0c2404389d90b3a194407488c1004e1adc07780b300d61b940b684c5091e015c0a281410276272c4e689d309ea1a7c2db84b3134e17441e683c91002177c10489dc80af27a44f383f900c60f2c4e589cd1666015a077c9d90b3a27ac4f489e505d606ac03786830d02131c2488425083a11f41a78345063a0c8c15b805f01b6277c13e825316ba1de4376870d13aa12cc28681eb0dc903a64ec86510b3a279c0d5806f012602cc36e86b70d6627b44e9813b01f5033e4f282f9063e019a059c9e700da181c1fc83cb1399024e4ec86510b3a27944f486e90d021244212847d069e02344f18541019d02364ec86830d022f4418e83230dba277c006850d0e19021e4f2830913ce06ac4f4806f138626fc0a380dd068a123c212847307f206f40e381c9079a0f241e589d5139627744e684f50b561814332878d0efe13f42f485930af1014e4f38007035601bc00289d713c21ba433f859f00a6276432880b30f0a22ec397872d0a56024c2488087011a01b40a080e50db5024e33f89e10dd215b44ea84eb000a275c4ec86510b3e27a404982eb08e611f40e081c3139618245a180e90db9024e275800513ae2764328859f13d21f7c28e800d01261b6c4f786dd08fa2cf4074cbd113c502ce02989d913ce001c0d589e900de00144eb89e113d6) ((.seq (ReplayFast.packedGroup 6 0x275c4e2800f13ca0aa44f08309003e109426289d500f2207c25981eb00a622d44f6803313a604ec5f340339396276400289d70b6e1acc019405393b2194c36d86e310ce146431789a68083001c00a806b13d6279c020805300b2276a035c00513ae276432989c513c2206c3c08791117201e4068819f0d2e147c3704053801e279400389c505da00dc00289d7002a276432989e705522784184801f084a0d9c34186e90d0219fc4f580b300820f241e683cb0ef201644ee89cd13be08843bf84fd13c61c0c417874b0e8e1484193854701061f12020c9e7001e2794154801513b200144eb8007138a2784184801f084a27ac0598653098a0fe40a281410276272c4e689d30b6e1acc01980358d262db428c86e4806727ac00289d713b2194c4e289e113aa01e440f84b303d61b94371851910a6269a00ac00513ae001c4e2800f13ce279415489e10612007c1b0835306aa131406d8033045a272c09686590ff20e841ce82ed006a005440d878b07a201e406389dd110e0f3c4e6803d8c0a16ac2f285110b9100564e289e1139604b401b800513ae19640a389c7000626f4341867f13d60f241e683cb0ef20f044ee89cd13be181427e87030a3a269c2e485b70b5616b44e989d500f201240ee81bb103e01a40bc809b096e005405e843100820dec1bb40358066279c11689cb0ff200144eb865913c204b40a18147000e271400789e505520c2400f842507fa00d440d8781018e21a4456882f13da278c1f283e702660c7c4e987c70b4e16dc27f8b92806b00144eb8007138a003c4f389e505522784184801f084a051c1fe8033045a272c09682ed0ff219640a186830d0200d44ee877f007a20740638869108620bc4f689e307ca0f8c1f38133063e274c4ef87c709fe1bac385403d93d627944e289e113aa01e440f8bda806b27ac00789e5000e27144f089e7006608b44e5812d05da0e741d080370ff200144eb865902860aa4184801f06ae0d5426280db0dd219fc01a80790e56031c434818f00ee210c417809b13da22fc4f1820d010200f201ac81d06222752019c9e7028e00144eb8007138a003c4f282a913c20c2400f842506aa036c37486810cfe0fe402989db025a272c0e2803500b227ac40d872b00ee00ca02cc6830cfe0f241e683cb0fd9014e00289d7000e271400789e713ca0aa44f08309003e10940a383fb07f20d6c1aa80db0d061ba4340867f006e0bb401589eb10361e2c1e880790e5627743268077079e026c4e681c50d46272c30285ab0bca145c28885070ba2021c2db89df00a3274c1f6870a80572794176803713ce051c15483fb07f21a0c33f83c9079a03ec1e5877913ba27b44e689df09fa1c0c1f583e90a1e00344e980870d96272c2fe81c5004f16f4083401f93ca036c3748681068a0b8c4f1882f035d003e00389c513ce2784374867f003e15b4396840113aa01dc2cd857d0eb60a8c01389e90356003c29984eb03860bcc01b847309061224248809b00ca036406d83f9045e27645a28099179e0b744f1402793ce007c374867f13c21cb400389c5080215f43ad82a30afe166c2b689d50e5e00144eb824b103e27ac009802713b222f432986db04fe0034098898b01661f7c1768184804f27ac4f382a30d061a040a380d903ba06ec01383f907fa08b40a189cb0cb21fe402c89ed07ca0f8c09f40278836131c108821b096622f43298205060e1b9c00687de803f279c4f08783017e2774151801f0356003c01389d900560b4405a8045916e27b2015c00713c21e1c00f804313ce02fc3c189dd0546003c01389d913d22714179803703561e144f5877d0f121c5c38c86810cfe102c248841f08221074022800d0a36182430385a913961ffc4e689d3039a1bfc01f847308ea2f1412982770e3e10ec21a80e100ee027c15f806d1396271c00189bd13821a04083802b01e600441bc824706ee097c1214045881a107c263800513ae276432380d10b4227a44f584f113ba27845508a7514fe1c6c38b8009133a1b944f686930d321a1c4e684b3096a00fc38f843b086a126424a849704ea01dc58b8b3115a62c9458582290e3a29a45968a6b165229bc58f8a77163629ec58a8a8116222a145838b0115f62bd45778ae915c62b6c5668ac5157a2ad45568aa5152e2a3c54480d30189010e4e283b113c1009e4f381ab13d2001c4e2814701b207241fc840b0922006a007c9e703561c5c38c86810cfe276c166800f056a1ffa00dc9e9138a278401b82f30136006c239401f93ce27843c189dd05461e144f580bf0efa1e1c3c48007138a00144eb89c3137e1ba433f801f13b2168445e80d10ca61b74370800d00da04c44c586090c0e16a405989cb139a131c20f8413084607b401f811d023612cc25a8277077e037c071881f08560c0c4ea872b0c362f5401386410c8620cc415882f0a9216244f689e30fc20b8c18f823e804f274c4e580010e32272407a85c2803f279c4f0878313ba0a8c05f8007000a275c3418681028e007c1168143139619643fc805913da009c1fe8be707c60f9c09989d313be1f243b94027938a278411689cb025a00144eb81430cb21fe401382e700b227b41ce83a1006e03643c289eb0f06277405f8789138e000c4de89c10dd219fc26384ed08161034021881d0e56031c4348077031e1f2c419809b0102) (ReplayFast.packedGroup 6 0x26c04e821100ea01cc042808103aa29a45448a6d14d629cc53c8a7d15062a1c5488a9b153e2a9c5498aaf0aea2adc5698abf15be0cd2004c9dd13ae19644f38147084a0d741a9836906ca271406d82a90d061a041fe80090086006c4e6803f169209dc026828513be01ac00685a700a101ae0268659003627340a389c3137e01ac31086230b5e184408f8579024e274c2db88150d9217f2035c659028e270c4df88870d4a1a3c43682150af220ac366804f13d9010e1aa83650376026c0b582108013275c32c814706aa0d942788001138a29d453f8009138627244ea81bb01360274108821300ea01cc0ab808b010a02040ec8a69151229b44e68a6b0c0a29cc53c8a7d15062a1c5488a9f152615d43668615009e18fc41589ec8063003c00289d7000e27843b389db13ce00541d489cb0cb20eac3b089e505521d544f1876b138a1db4341867f13d600c41e483cd07961de44ee89cd13be13f43818605063a14745c185c9037616ac4ea403193d600144eb800713c21d9c4ed89e7002a0ea44e58659073a0e841d181470eda1dac4e2876113ca036c1548309068a10942628723006e1d544f1873307fa00c44ea802d03c207944e685ab0c4100b64f589c7000600b2007c00513ae001c4f0876713b6279c00a83a9139619641d583a3028e1db43b589c50ec2279406d82a906120d1421287330262010c3c087910f1622e406889dd10da20ac4f6804f07fa0f241e883cf001d013e1f183e507ce277c4e985b70a0a17f2021c015026200144eb800713c21d9c4ed89e70752272c32c83ab0eda1dac4e2876113ca036c1548309068a0dac3aa89e30d0619fc4f5804307ea0f241e683cb0ef227744e689df09fa1c0c18e82350a3a012e14785cb009216dc4e9404393d600144eb800713c21d9c4ed89e7002a0ea44e58659073a0e841d181470eda1dac4e2876113ca036c1548309068a10942628723006e1d544f18733138e000c1fe803113aa010c4e681e1005b00b425984b5089a0eec2158376808716ac3498620806327ac4e289e501b60d141aa84c5138e000c4de89c1037607745ed809b013a12d421c8075010a0eec59b401593ce051c4f080070eda1dac4e2876113ca036c1548309068a10941b3835b06a61c8c3b389db006e1d544f18733000a275c4e38003137a2704129825104420fe401583fb047a27ac3c087910f160f444ee83cf04e208a44e680690022013c0078015038a072c0dd89cb0047275400dc5ab0d46188200ac04d06aa0d9404e8213010204ac025400f939a27ac4e189bf0ca622e4303869d004622642898bc70cfa179a003c007138a279c00289d713c2271c00189bd13821ba4340867f001e279415480db002a27a40d582ef003615b439684eb13aa01dc0e184730906123c04d80a1068e00ec01b8029005e03244ed80110df6022404b89e30a96024200dc00f13ca001c4e2801513d20bbc4f381ab01b60aa400289d713c20c241a28425006227640218647006a0fe41fd801b13d61e043c8878b07a203444ee83cf139a181c029c9cd13b21a5c4e189bf033e1b944588513178e27b42f383e501d5006e4f3800f13ca0aa400a81ab000e27144f482ef01b627841848345084a00144eb8031008600d41fc89d9091e0d5407d805913da276c35b801b00c607344e5403593b2191c0368145028204ec4e589cd13a616dc3598034808715cc2c08042806727544f48717001227ac21e8826806310942478355001e279400389c5002a27a417789e70356036c15489e1138e000c4de89c1028e07241fc83fb076e11cc23a871f070a10cc1c8807706ee026c1bc801f805200bc0084015800e271400789e501b6279c154800513ae2784374867f002a1cbc3968401103615ec2bf89eb059e007c4ec865300a60bb401981310db6020c372884513da1acc4e9813b17ce10940da8347065600c2029c9d913160b3442986da806700144eb801f13b2194c4f3801513c21ba433f872f103627ac167872d000e2714200857b0afa003c4f280db05521a0c1768033060e2774382800d0dd6020c4ef89ed064a0f8c4b18425080500ce00789e5000e27141768037003e27644f3801513c21ba433f872f103627ac167872d00ee15b44ea80db05520d142628355084a026c1fc80b3037e04ec01989d2803f279c00a89e10dd219fc397881b13d60b3c3968007138a10042be8077103e15b44ea800f13ca036c154800513ae1a0c0a381dd0376007c1fc822d139604b432c87f9006e0bb40c08bdb013603b4183821d02222774108897d00831c1428e85c8803f27ac4e280db0d0619fc263840b09660c1c4ee87050de2276c01b82ed013500564f3800f13ca0aa400389c5000a275c4f089c7000626f4341867f0612007c262836b002a2764329806b13d601041168131139604b43fc83a1073a01bc03c8053103e0fd41e483cd07961de41e089dd139a277c3c6877f09fa034438185210a3a020c37289a713da1a7c2db8325096e274c24b849300920ddc148838104c501be00789e5000e27144f089e7008208b44e5812d05da00dc3fc801513b204c40a1806b13d600144eb865305520c2400f835501b61ba433f881d0e56031c434818f116a20bc4f689e3019e022c4e985b70d6618742e740538082279c11689cb0ff200544ec81310286001c03589eb000a))))) ((.seq ((.seq (ReplayFast.packedGroup 6 0x19fc00c89c50392007c34583a3074a0e6c1fa89db0b66272c58e84f90c4e1bb40008029005e00441bc8377089e11e421b89d50c92006a000c27b16462c6c58a8b0f16122c0c57e8af715e22bac57289cb13d227140e4836b091e0d5400289d70136027400086490c9e00344ea400180020214536808113be272c4f4800513ae27844d385c90b6e16ac4e989d5009202bc5458478803f271400489e913ce271c00189bd13820fec23984750722113c1bb8379089a111c00f802d938a271c00189bd1382026c04e8075010a004200cc9e7028e2784003873113ca037400489e905e20aa41848345084a002c00789eb0f1627741e383c306ce123c3b489db074600b44e5800913ce2784003873113ca0aa44f482f101ba0c241a2848f06ce003c4f5878b13ba051c212800b07860f1c3b489db074600b438c871710020fec1e789cd000a275c4e38003137a270427a86570c0a269c2e480190b6e16ac46b89d313aa072401b83e108e609441298437045208f459b402d93b627a44e38003137a270401c81c704a2094c23a8229047a08ec015c44f166d006600289d70cae23e44f3814713c2001c39889e501ba00244f482f105520c241a284250016003c4f5878b13ba0f3c4e6860509ea1c6438b876913b60e8c40083fb125a242c3ab891d11ce0f1c1e183d1126624443c887811296123c1b28923123e1c8c469892b0e4224f44a28953127223cc48c8683121a1ba448b8681121219fc48389c70006270c4df88e1134e17242dd85b70b5616b446e88eb13a623c44ea88d917c20fa41f683e1037a253c4f6891313be24dc239847503fe10dc41c83230f820ddc4a089270af20dfc05b88750d8e1a4407e89491156240447e88ed1162241410988c3024a238a007c9e7028e2784003873113ca037400489e905e20aa41848345084a002c1ad800513ae01643f7877913b60fd44ef802b01f60fa44e289ed13a61d5c36589e300c604040d9400b801227a400389e505e2279c154800513ae2784340867f07fa0fe434583a3074a276c2d989cb0ea613e44f186f90a1e1bb44ef8bad07c60fac00c4009800e279c00289d713c21ba433f876b0e662714004872900162764329800f00da04ec01a89d30a6e1acc2bd857f0dc9002e4f080070ed6271437487330cfe002439480770ece276c01b876113ca036c4f382a90eaa278c3b6800b059e27ac1e8805d079e2734011889310ba218c45689ed17d20d5404d81c50376272c01e89d48047271435186a70a6d002e4f3814713c2001c3b589c50dd21ccc33f80090e5201dc3b089e501b60aa43aa89e30ece276c3b6800513ae1a0c340804307520e8c1d589cb0cb2002c01189ed17d210941fe83e307ca0f9c4ef89d30b4e16dc28285cb0a3a1c2a011c8ad10561c92005c00713c21d9c4ed89e70ed61d843b689c513ca1d544f186e90e6619fc004872900ee051c02183a913960e741d083a3006e036c154871b0e2e27ac0da84c506aa109404d83fd0376002c30289cd1016078402e83070059002e00389e10ed6271437487330cfe002439480770ece276c01b876d0ec2279406d875513c6279c15489eb036a0d5404d81bb13aa051c21283fd098a00144eb80430752272c32c839d07420eac1d1871b0e2e1a0c005802d060e277402e880b002b16ac27e80408017001c4f0876b138a1ba4399867f00121ca403b876713b600dc3b6876113ca036c3aa89e313ce0aa44f581b506aa026c0dd89d5028e10941fe800513ae010c1d489cb0cb20eac38d8717137e1a0c34089c903c207944e685ab0a7617242e786110a3a142428885b7001617b44e987050bb2267c5d68278801f2784003876b138a1ba4399867f00121ca403b875513c61db43b3876113ce00144eb802313d622e400783d100ba224c1e780e4801f27144f280db13ce0aa44ed804307520e8c1d581311396003c4f68be9084a0ff41f28014808700dc06d82a907f2102c212841d01460d1c15c82528047002400389e10ed627143b389db006e1d844f280db13ce0aa43aa89e30e661db400289d7059e06d40d9842507520e8c1d5813107fa272c00789ed063e019c00a4009800e27843b589c50ece276c01b876113ca036c4f382a90eaa278c399876d000a275c1848345084a00244ec8653004627ac3c087910f1622e406889dd0086012c098860707f20f3c4e6404b938a067c09e4043938a00144eb806d006a04f2011c9d90ca60d9c1b589e713ca0aa44ed86830cfe008c1e483cd07961de44ee89cd13be13f43818607063a08d4110851d07520eac1fa804b1395008e4ec865313ce279415489db004601b40a281410276272c4e689d30b6e1acc01883ab134e00fe2e785190a121b942ed86008063274c212836713ce088420189df0a0a20542fe4023884a279c4f282a913b606cc1fe83a907460eac09889cb001e27b4067801581aa013a007c653105622d4436400993c2001c3b6876b138a1d844f280db13ce0aa418483450e461d9c4ed80370eaa278c399800513ae09ec55087170e32051c00a83a907460eac1d0839d13962c5c58e865916462c6c58a8b0f16122c0c57e8af715e22bac5728add15a22b245608ab915622aa400780310f021e443c589dd00120f3c4e68023001b2a8456e8ad115922b0455c8ab115520d541b284f10002271453a8a7f0376) (ReplayFast.packedGroup 6 0x36c4f3800f06120d141b383550002276400289d7007227ac3c0879101a200ec37a86f30092012e0368030809327844f5878b13ba00144eb879113ce001c007800113b21e04068800913d2003401689c50e62279406d8309068a10941fd83b700160f441e783c7139a007c30386550386014c4ea403b938a00dc4f280db13b227a44eb89c3137e1dd4129873b0e720b04051809d00f619540e689d50c7e272c34b86110c122f1c372403993c2001c00489e9001a00b44e2873113ca036c4f3800f06120d14212800113b200144eb80b3005e1bd43798059001600c60a2813b1396274c3278102805f271401b836706aa279406d89e70eea094c0d982c1006a028c04e807b13a900b64f089e7000e003c00089d9001227a4006800513ae1ba433f87690ec614e42ce865113b60e8c016805f00ca00bc3948033084a00c2019c9d913ce0fec1fc82cf13d60f4402e83cf139a181c34e86d30dca27b435982c8806327a40b289e713b60e8c4f289d909221074239847d04a6114c5e882b713da0d3c01889eb104222c44ea86dd038202aa018c30700ba222c054402f805a019402f89e7001227a400389e10ed2276c1d1800f0002276400289d70ca216740068031084a06cc01783f880632784003876313ca0c24390802d01ae019402a805f00b6279c00489e90ed2276c1d1800f0002276400289d70ca2167400689c7000626f44e089c3137e1a0c340816d05f20c7419189ed13be07fc35b8811101e0fec2638491083e105420e825104a608f411d82b708fa11d40be838913aa00cc4ee8229002200c41e483cf13d627343c087911162181c5c44031889609944ee831d0636278418489d9000626f4341827704c20dd4223803111222224370403393be27644e189bf0efe1bac1dc850d0a062f54369403193a6271c001837901760ddc0588113093a04bc0e884b4805b001c4f0876913b600cc0168037006100ce4f3800913d2001c4f0876913b60e8c007800113b200144eb86510b3a14e43b1800d0dd219fc39481650072123c212847d08a62f444f6803b13d600cc1678035001500ee4ec808f11621a84370403993ca27644f489e7036a01c45f48347003227ac4e989ed027622c41fd808d092211f2018c7190e2e002400389e10ed2279c4f489db074620043b189e5001e00044ec800513ae19442ce8539001a0c241a28425005a00ec03080390ade272c30485cb0c5a018c37286dd110e27aa016c9e1000e00244f4800d0ec627944f3800f06120d141b3876913b60e8c00089d9000a275c328859d0442277c0168779005f27ac3c087910f16034405389dc805b109400389e10ec6279c007800113b200144eb800b01ce10944f3800913d2001c4f0876913b60e8c3b1800d001e00144eb800b00da051409d89cb13a616dc018400f85520a9c4f2875f13b5000600089e7028e2784003800913d20034374867f001e278c3ab87510ea627144f289db01b207241d180370046002c16789eb07a20174015c02904a209bc1a28355091e006a014c9c513d22784374867f04ae122400d4023938a27a44f086e90cfe102c248801b81360a24239400f80022784003800913d200344f389c7000626f44e086e90d0219fc00782cf13d60f4402e83cf07860f1c4e6801b138a03640e4802b0d160e8c1d2839b13b6272c3af84f90c4e16cc5e489e50dda277c18e834706aa123c0168029005e00441bc8377089e11e40b284370e52275401180418b561792016c9c513d227844e380030dd219fc04d80770e520594410847913aa113c5ab802c805700244f4801b138a072406c800f13ce000416789eb07a201741e383c3028e2784003800d138e000c4de89c10082279400f8491009211d4014802f08b200aa00fc9e1000e00244f4800d13ce0fec00c8355091e11cc0b2801e80332794341868100e200641a34049881612442128b8b0139010600489e9003627140e480d9001e279c00082cf13d60f4402e83cf139a051c4f08007001a1a0c340875f13b600dc01e83fb045e27b4457804102ca11cc244822113be010e3d380c0808327ac4f086e90cfe1ca40118892807b00dc2058491083a027423a82bf04a5006e4f38001001e0b3c4f5814713c2001c00489e9001a1a0c37486810cfe1da43b1853913b6279439483a301ba059441089d5037a11cc247849100e20d1c1fd801993a60c7419183ed06e5003e4f38147001227a400389e10d0219fc00789c501b200641d183a513b6272c3af84f90c4e279400586ed084a277c18e8b2e803300244f4800f138a072406c800113ce051c4f08007001a1ba433f83f908161244212847308ea059439480770136028401b82bd13b61d7c1a389e4801f00044f3814713c2001c00489e9001a1ba433f87690ec614e44ed89e50e520e8c06e816507f212442128473036a06f44f5882113a900363b282f113c900064f38147001227a400389e1138e000c4de89c10e62279415480dd05e20c241a28355091e0d9c212800b001e27ac3c589dd07860f1c00089e30eae1d4c4e289db03920e8c01b83fb08e611d404e825104a60e44219802504522cda000c71713ce051c4f080070e62279406e800913d20bc41548309068a1094005800f13d61e2c4ee83c7162e0f3c4e683c30f22123c1aa87230e4200144eb89c7000626f438c89c10d02))) ((.seq (ReplayFast.packedGroup 6 0x276c1d188010eae27143a889e501b6003c00089d9001a00144eb800300160b3c4f583d100ba0f3c4e68607002a19540e680110066272c28c85c8802b27144ed803713ca036c4f489e10dd219fc01540118386073416d400380321c6438b8009000e278400989e30ea6279c4f489db074620043ab89c5006e1d444f280db001e00044ec800d000a275c4e38003137a2704374867f08161094209841d00460d141a3825104a619540e181cd05f627544e58609003627ac4108729031e152c01280c90122025c18b8011002e08a400e805d062600541e880c3058d006e4f089e7000e003c00089d9001227a400989e30eae271400680190ea2279406d875313b600dc1d18023039a272c30481c313aa00144eb8655084a0d1c38c871710021c6c34186e90cfe0b3c222805d002a202c4458697110a220439486e30a6203443db877a802b27744e586830cfe005200cc00713c2004c4f18757138a1d4c4ed803713ce00244f483a30ea2279406d800f00022764006800513ae0c241a28355091e00640a2813b006a272c4e989d50c9e16dc35981c3013a11d42a5883b0c79006600389e10026278c3a9800913d200344f389db07461d5c4e28037001e1d444f280db06120d141b3825304a210941a98001000a275c4e38003137a2704340800b07f60e4c00c89eb0f162774114827100d20a2c0108bb8803310944f383fb06b6123c4ec86830cfe0f2405980fb0ef20f341e589dd13da277c4e684fd0d6e0fa41f5870300c6015c4e985210a1e272c36985fd039e009a009c9e113ce001c007800113b200244f4800d000a275c340867f005a271401c80130d160e8c1d2813113b6272c3af864f09f2172c4f286270b7616dc06d85210de21bb44e989dd13be04ec5d6831d059e0f3c1a389eb139a0d7c34e80470159004e01c802d138a27844f38007001e000400489e9001a00144eb86e90cfe004c4ed875f13ca036c00c8355091e007c030803513aa070c00d401f8032109401689c5000e278400989db0ebe279406d803913ce003c00089d9001227a400289d700160edc16789eb07a201741e783c7139a007c303869d0caa070c0e6803313aa272c2898040803300b44e2800713c2004c4ed875f13ca036c4f3800f0002276400489e9001a00144eb87170e321a0433f81b517d20d1c4f589ed063a0c8c35b88b113be1bb41dc850b0a12143436e86f90c9e1ffa009c9e113ce001c007800113b200144eb80190dea1bcc025802f000e006437986f5005227ac01689c50026279406d803913c2279c007800113b200244f4800513ae002c1db83d100ba0f3c1e389cd003e181c32a81c3039a01fa017c02913d600b44e2801313ca036c01b803913c2279c003800f0002276400489e9001a00144eb842500462fa432a81c3039a27b44ea89cb0d6e22c434b86090dc5006601689c50026279406d803713c2279c003800f0002276400489e9001a00144eb87750e761ce4017801907f6051409d89cb13a6193c2db86b30c790066003802d13c200244f4800d00261dd439b802913d627144f280db13ce003c00089d9000a275c341801902660d541b389ed01721adc01d402f884a10741a382bb04a500a601689c50026279406d803913c2279c003800f0002276400489e9001a00144eb82cf036a109401780b300161bd43798030802700b44e28037007227844f38007001e00044ec800913d2003400289d70ebe1684014806501b6004c4f588bb009200f41fc803300860f443238645044201744ea8259079e25f414d89cc807b27a4248841d15560b7411089ed02de1f8a009c02d138a00a406980cd01b601944f089e7000e003c00089d90b421d7c01b8039001227a4006800513ae271c38d8003137a1c644e086830d02004c1fc84ed0922107416e825104a6088411e823b13be10fc4f68453155611f4024843b086a02a45ee822900220de41bb83d909c61eac0ff83b90a0a205a014c9e113ce001c007800113b216843af802d138a00dc01c800913d2003400289d7008a27ac024803d005208840218145028204ec4e589cd13a6193c3598bd28087277c4f386830d020fec117804313d901264ec8655038607344ea89cb0c122da2022c9e113ce001c007800113b2168400289d70026012405983f90806051409d89cb13a6193c35986dd009e0112024c9e113ce001c007800113b216843af802d138a00dc01c800913d2003400289d7138e000c4de89c109da102c248841d007a094412986550386073411e823b13aa272c3048b690152089c114801106f2012435b899a809327a44f089c700061ba433f89ed08a611f40b284350e520ddc0c7849507b20ae42714039805a27144f089e7000e003c00089d9001227a4006800513ae1a0433f873113ca036c184834506be00e434583a3074a04c44ed89cb0c9e13e44d386f90b7616dc29086f10dda274c4ee89df027602b45d686b900b20f3c37280e513d500e64f08007001227a4006802d138a1cc44f280db13ce003c1848345091e1c8400089d9000a275c01c89db009a27ac02487810f2201b40a2803501a2272c4ea864f038604f423a88b108a627b2026c9e1000e00244f4800d0e62279406d89e7001e0c241a28425091e000400289d700b2002c01a89d5087a070c239403993c2001c00489e9001a00b44e2873113ca) (ReplayFast.packedGroup 2 0x4f089e7000e003c00289d70e2e1c6400489e90002276400989e30ea6276c1d18801000601b40a281410276272c4e689d30c9e16dc359803f0b95000e00c87190e2e002400389e10026278c3a989e713d2))))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
theorem cert :
    (ReplayFast.runProg 6 (ReplayFast.evenMask 16) (ReplayFast.fromStore2 store, ReplayFast.get4 (ReplayFast.fromStore2 store) 0) prog).2 = 0 := by decide +kernel
end C6R7LiteralCase0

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
    (h : ∀ a ∈ xs, Replay.Sat f (Replay.readBits 40 a)) :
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
  rows.all fun t => decide (t.1.good root) && (prune t.1.val cut == Replay.readBits 40 t.2)
theorem checkAppend (cut : Nat) (a b : List Row) :
    checkRows cut (a++b) = (checkRows cut a && checkRows cut b) := by
  simp only [checkRows,List.all_append]
theorem checkJoin (cut : Nat) (a b : List Row) (ha : checkRows cut a = true) (hb : checkRows cut b = true) :
    checkRows cut (a ++ b) = true := by
  rw [checkAppend,ha,hb]; rfl
theorem rowsSound {p : Path} {w d : List Nat} (h : Sheet p 6 w d) (c : crossings p=6)
    (sub : root ⊆ d) (cut : Nat) (rows : List Row) (checked : checkRows cut rows = true)
    (hf : ∀ k, cut.testBit k = true → model p d w (k/2) ≠ (k%2 == 0)) :
    ∀ u ∈ rows.map Prod.snd, Replay.Sat (model p d w) (Replay.readBits 40 u) := by
  intro u hu
  obtain ⟨t,ht,eq⟩ := List.mem_map.mp hu
  subst u
  have a := List.all_eq_true.mp checked t ht
  obtain ⟨good,eq⟩ := Bool.and_eq_true_iff.mp a
  rw [←beq_iff_eq.mp eq]
  exact pruneSound (DonorSeed.Rule.sound h c sub (by decide) (by decide) rfl t.1 (of_decide_eq_true good)) hf
end C6Projection

namespace C6R7Projected
namespace Case0
open C6R7LiteralCase0
def cut : Nat := 0x1000000000008000000000000000100000000001000000000000000000000
private def rows0 : List C6Projection.Row := [((.pin 0 0), 0x2),
((.pin 0 1), 0x82),
((.pin 12 0), 0x1a),
((.pin 12 1), 0x9a),
((.pin 48 0), 0x62),
((.pin 48 1), 0xe2),
((.pin 7 0), 0x10),
((.pin 7 1), 0x90),
((.low 1 [2, 3, 5, 9, 17, 33]), 0x2041081101201401802003),
((.up 2 [1, 4, 34]), 0x8a02402803),
((.up 2 [1, 6, 10]), 0x2a03402803),
((.up 2 [1, 6, 34]), 0x8a03402803),
((.up 2 [1, 10, 18]), 0x4a05402803),
((.up 2 [1, 10, 34]), 0x8a05402803),
((.up 2 [1, 18, 34]), 0x8a09402803),
((.low 2 [4, 6, 10, 18, 34, 66]), 0x2082102202402803004005),
((.up 3 [1, 7, 35]), 0x8e03c03803),
((.up 3 [1, 11, 19]), 0x4e05c03803),
((.up 3 [1, 11, 35]), 0x8e05c03803),
((.low 3 [4, 7, 11, 19, 35, 67]), 0x20c2182302602c03804007),
((.up 4 [3, 8, 12]), 0x3204404807),
((.up 4 [3, 8, 20]), 0x5204404807),
((.up 4 [3, 8, 36]), 0x9204404807),
((.up 4 [2, 8, 12]), 0x3204404805),
((.up 4 [2, 8, 20]), 0x5204404805),
((.up 4 [2, 8, 36]), 0x9204404805),
((.up 4 [8, 12, 20]), 0x5206408809),
((.up 4 [8, 12, 36]), 0x9206408809),
((.up 4 [8, 20, 36]), 0x920a408809),
((.cycle [4, 8, 68, 72]), 0x12222408809),
((.up 6 [8, 14, 38]), 0x9a0740880d),
((.up 6 [8, 22, 38]), 0x9a0b40880d)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows0OK : C6Projection.checkRows cut rows0 = true := by decide +kernel
private def rows1 : List C6Projection.Row := [((.low 6 [5, 2, 14, 22, 38, 70]), 0x2182302602c03803405004),
((.cycle [6, 8, 70, 72]), 0x1222340880d),
((.up 7 [8, 3, 39]), 0x9e04407807),
((.up 7 [8, 15, 39]), 0x9e07c0880f),
((.up 7 [8, 23, 39]), 0x9e0bc0880f),
((.low 7 [5, 3, 15, 23, 39, 71]), 0x21c2382702e03c03c05006),
((.cycle [7, 8, 71, 72]), 0x12223c0880f),
((.endpt 6 0), 0x87903),
((.up 8 [7, 6, 72]), 0x1220440780d),
((.up 8 [7, 4, 72]), 0x12204407809),
((.up 8 [7, 16, 72]), 0x1220840880f),
((.up 8 [7, 24, 72]), 0x1220c40880f),
((.up 8 [6, 4, 72]), 0x12204406809),
((.up 8 [6, 16, 72]), 0x1220840880d),
((.up 8 [6, 24, 72]), 0x1220c40880d),
((.up 8 [4, 16, 72]), 0x12208408809),
((.up 8 [4, 24, 72]), 0x1220c408809),
((.up 8 [4, 40, 72]), 0x12214408809),
((.up 8 [16, 24, 72]), 0x1220c410811),
((.up 8 [16, 40, 72]), 0x12214410811),
((.low 8 [7, 6, 4, 16, 24, 40]), 0x2201401802002203806008),
((.cycle [8, 16, 72, 80]), 0x14224410811),
((.cycle [8, 24, 72, 88]), 0x16224418811),
((.cycle [8, 40, 72, 104]), 0x1a224428811),
((.up 10 [12, 14, 2]), 0x3a0640a805),
((.up 10 [12, 14, 26]), 0x6a0740c815),
((.up 10 [12, 2, 26]), 0x6a0640a805),
((.up 10 [12, 26, 74]), 0x12a0d40c815),
((.low 10 [9, 14, 2, 26, 42, 74]), 0x4504a03403805409004),
((.cycle [10, 12, 26, 28]), 0x720d40c815),
((.endpt 9 0), 0x8a903),
((.up 11 [12, 15, 27]), 0x6e07c0c817)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows1OK : C6Projection.checkRows cut rows1 = true := by decide +kernel
private def rows2 : List C6Projection.Row := [((.up 11 [12, 15, 43]), 0xae07c0c817),
((.up 11 [12, 3, 27]), 0x6e0640b807),
((.up 11 [12, 3, 43]), 0xae0640b807),
((.up 11 [12, 27, 43]), 0xae0dc0c817),
((.up 11 [12, 27, 75]), 0x12e0dc0c817),
((.up 11 [12, 43, 75]), 0x12e15c0c817),
((.up 11 [3, 27, 43]), 0xae0dc0b807),
((.up 11 [27, 43, 75]), 0x12e15c1b817),
((.low 11 [9, 15, 3, 27, 43, 75]), 0x22c2582b03603c05c09006),
((.cycle [11, 12, 27, 28]), 0x720dc0c817),
((.cycle [11, 12, 43, 44]), 0xb215c0c817),
((.endpt 10 0), 0x8b903),
((.up 12 [28, 44, 76]), 0x1321641c819),
((.low 12 [10, 16, 4, 28, 44, 76]), 0x2302602c0380400640a008),
((.low 12 [11, 16, 4, 28, 44, 76]), 0x2302602c0380400640b008),
((.low 12 [11, 10, 4, 28, 44, 76]), 0x2302602c0380320580a008),
((.low 12 [11, 10, 16, 28, 44, 76]), 0x2302602c0380400640b014),
((.low 12 [11, 10, 16, 4, 44, 76]), 0x2302602c0200320580a008),
((.low 12 [11, 10, 16, 4, 28, 76]), 0x2302601c0200320580a008),
((.low 12 [11, 10, 16, 4, 28, 44]), 0x2301601c0200320580a008),
((.endpt 11 7), 0x8c911),
((.up 13 [14, 29, 77]), 0x1360ec0e81b),
((.up 13 [14, 45, 77]), 0x13616c0e81b),
((.up 13 [29, 45, 77]), 0x13616c1d81b),
((.low 13 [14, 15, 9, 5, 29, 45]), 0x2341681d01e03806c0900a),
((.cycle [13, 14, 77, 78]), 0x13a26c0e81b),
((.cycle [13, 15, 77, 79]), 0x13e26c0f81b),
((.cycle [13, 29, 77, 93]), 0x17626c1d81b),
((.cycle [13, 45, 77, 109]), 0x1b626c2d81b),
((.endpt 12 0), 0x8d903),
((.up 14 [13, 10, 6]), 0x3a06c0a80d),
((.up 14 [13, 10, 30]), 0x7a0740d815)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows2OK : C6Projection.checkRows cut rows2 = true := by decide +kernel
private def rows3 : List C6Projection.Row := [((.up 14 [13, 10, 46]), 0xba0740d815),
((.up 14 [13, 30, 46]), 0xba0f40e81b),
((.low 14 [16, 10, 6, 30, 46, 78]), 0x2382702e03c0400740a00c),
((.up 15 [13, 11, 7]), 0x3e06c0b80f),
((.up 15 [13, 11, 47]), 0xbe07c0d817),
((.low 15 [16, 11, 7, 31, 47, 79]), 0x23c2782f03e04007c0b00e),
((.up 16 [15, 12, 8]), 0x4207c0c811),
((.up 16 [15, 8, 32]), 0x820840f811),
((.up 16 [15, 8, 48]), 0xc20840f811),
((.up 16 [14, 12, 8]), 0x420740c811),
((.up 16 [14, 8, 32]), 0x820840e811),
((.up 16 [14, 8, 48]), 0xc20840e811),
((.up 16 [12, 8, 32]), 0x820840c811),
((.up 16 [12, 8, 48]), 0xc20840c811),
((.up 16 [8, 32, 48]), 0xc210410811),
((.up 18 [20, 22, 26]), 0x6a0b414825),
((.up 18 [20, 22, 2]), 0x5a0a412805),
((.up 18 [20, 22, 50]), 0xca0b414825),
((.up 18 [20, 26, 2]), 0x6a0a412805),
((.up 18 [20, 26, 50]), 0xca0d414825),
((.up 18 [20, 26, 82]), 0x14a0d414825),
((.up 18 [22, 26, 2]), 0x6a0b412805),
((.up 18 [22, 26, 82]), 0x14a0d416825),
((.up 19 [20, 23, 27]), 0x6e0bc14827),
((.up 19 [20, 23, 3]), 0x5e0a413807),
((.up 19 [20, 23, 51]), 0xce0bc14827),
((.up 19 [20, 23, 83]), 0x14e0bc14827),
((.up 19 [20, 27, 3]), 0x6e0a413807),
((.up 19 [20, 27, 51]), 0xce0dc14827),
((.up 19 [20, 27, 83]), 0x14e0dc14827),
((.up 19 [20, 3, 51]), 0xce0a413807),
((.up 19 [23, 27, 83]), 0x14e0dc17827)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows3OK : C6Projection.checkRows cut rows3 = true := by decide +kernel
private def rows4 : List C6Projection.Row := [((.up 19 [27, 3, 51]), 0xce0dc13807),
((.up 19 [27, 51, 83]), 0x14e19c1b827),
((.low 20 [18, 24, 28, 4, 52, 84]), 0x2502a0340380600a412008),
((.low 20 [19, 24, 28, 4, 52, 84]), 0x2502a0340380600a413008),
((.low 20 [19, 18, 24, 4, 52, 84]), 0x2502a03403005209812008),
((.low 20 [19, 18, 24, 28, 52, 84]), 0x2502a0340380600a413024),
((.low 20 [19, 18, 24, 28, 4, 84]), 0x2502a01c03005209812008),
((.low 20 [19, 18, 24, 28, 4, 52]), 0x2501a01c03005209812008),
((.endpt 19 11), 0x94919),
((.up 21 [23, 29, 53]), 0xd60ec1782b),
((.low 21 [22, 17, 29, 5, 53, 85]), 0x2542a83503a0580ac1100a),
((.endpt 20 12), 0x9591b),
((.up 22 [21, 6, 54]), 0xda0b41580d),
((.low 22 [24, 18, 30, 6, 54, 86]), 0x2582b03603c0600b41200c),
((.low 22 [21, 24, 30, 6, 54, 86]), 0x2582b03603c0600b41500c),
((.low 22 [21, 24, 18, 6, 54, 86]), 0x2582b03603005a0a81200c),
((.cycle [22, 24, 54, 56]), 0xe21b41882d),
((.endpt 21 19), 0x96929),
((.up 23 [21, 31, 55]), 0xde0fc1782b),
((.up 23 [21, 7, 55]), 0xde0bc1580f),
((.up 23 [19, 31, 55]), 0xde0fc17827),
((.up 23 [31, 7, 55]), 0xde0fc1780f),
((.low 23 [24, 19, 31, 7, 55, 87]), 0x25c2b83703e0600bc1300e),
((.low 23 [24, 21, 31, 7, 55, 87]), 0x25c2b83703e0600bc1500e),
((.endpt 22 11), 0x97919),
((.endpt 22 19), 0x97929),
((.up 24 [23, 22, 8]), 0x620bc16811),
((.up 24 [23, 20, 8]), 0x620bc14811),
((.up 24 [23, 32, 8]), 0x820c417811),
((.up 24 [23, 8, 56]), 0xe20c417811),
((.up 24 [22, 20, 8]), 0x620b414811),
((.up 24 [22, 32, 8]), 0x820c416811)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows4OK : C6Projection.checkRows cut rows4 = true := by decide +kernel
private def rows5 : List C6Projection.Row := [((.up 24 [22, 8, 56]), 0xe20c416811),
((.up 24 [20, 32, 8]), 0x820c414811),
((.up 24 [20, 8, 56]), 0xe20c414811),
((.up 24 [32, 8, 56]), 0xe210418811),
((.up 25 [26, 27, 29]), 0x760dc1a833),
((.up 25 [26, 27, 57]), 0xe60dc1a833),
((.up 25 [26, 27, 89]), 0x1660dc1a833),
((.low 25 [27, 29, 17, 9, 57, 89]), 0x2642c83903a06c0cc11012),
((.cycle [25, 26, 27, 28]), 0x720dc1a833),
((.endpt 24 12), 0x9991b),
((.up 26 [25, 30, 18]), 0x7a0d419825),
((.up 26 [25, 30, 10]), 0x7a0d419815),
((.up 26 [25, 30, 58]), 0xea0f41a833),
((.up 26 [25, 18, 10]), 0x6a0cc12815),
((.up 26 [25, 18, 58]), 0xea0d419825),
((.up 26 [28, 30, 18]), 0x7a0e41a825),
((.up 26 [28, 30, 58]), 0xea0f41c835),
((.up 26 [28, 18, 58]), 0xea0e41a825),
((.up 26 [30, 18, 10]), 0x7a0d412815),
((.up 26 [30, 18, 58]), 0xea0f41a825),
((.up 26 [30, 10, 58]), 0xea0f41a815),
((.up 26 [30, 10, 90]), 0x16a0f41a815),
((.up 26 [18, 10, 58]), 0xea0d412815),
((.up 26 [18, 10, 90]), 0x16a0d412815),
((.low 26 [28, 30, 18, 10, 58, 90]), 0x2682d03a03c0700d412014),
((.low 26 [25, 30, 18, 10, 58, 90]), 0x2682d03a03c06a0c812014),
((.low 26 [25, 28, 18, 10, 58, 90]), 0x2682d03a03806a0c812014),
((.low 26 [25, 28, 30, 10, 58, 90]), 0x2682d03a03c0700d419014),
((.low 26 [25, 28, 30, 18, 58, 90]), 0x2682d03a03c0700d419024),
((.cycle [26, 28, 30, 32]), 0x820f41c835),
((.cycle [26, 28, 58, 60]), 0xf21d41c835),
((.cycle [26, 30, 58, 62]), 0xfa1d41e835)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows5OK : C6Projection.checkRows cut rows5 = true := by decide +kernel
private def rows6 : List C6Projection.Row := [((.endpt 25 11), 0x9a919),
((.up 27 [28, 19, 59]), 0xee0e41b827),
((.up 27 [25, 31, 11]), 0x7e0dc19817),
((.up 27 [25, 31, 59]), 0xee0fc1b833),
((.up 27 [25, 31, 91]), 0x16e0fc1b833),
((.up 27 [25, 19, 59]), 0xee0dc19827),
((.up 27 [31, 19, 11]), 0x7e0dc13817),
((.up 27 [31, 19, 59]), 0xee0fc1b827),
((.up 27 [31, 11, 91]), 0x16e0fc1b817),
((.up 27 [31, 59, 91]), 0x16e1dc1f837),
((.up 27 [19, 59, 91]), 0x16e1dc1b827),
((.low 27 [25, 31, 19, 11, 59, 91]), 0x26c2d83b03e06e0c813016),
((.low 27 [28, 31, 19, 11, 59, 91]), 0x26c2d83b03e0700dc13016),
((.low 27 [28, 25, 31, 11, 59, 91]), 0x26c2d83b03e0700dc19016),
((.cycle [27, 31, 59, 63]), 0xfe1dc1f837),
((.endpt 26 11), 0x9b919),
((.up 28 [27, 26, 32]), 0x820e41b835),
((.up 28 [27, 26, 20]), 0x720dc1a829),
((.up 28 [27, 26, 12]), 0x720dc1a819),
((.up 28 [27, 26, 60]), 0xf20e41b835),
((.up 28 [27, 26, 92]), 0x1720e41b835),
((.up 28 [27, 32, 12]), 0x820e41b819),
((.up 28 [27, 32, 60]), 0xf21041c837),
((.up 28 [27, 20, 12]), 0x720dc14819),
((.up 28 [27, 20, 60]), 0xf20e41b829),
((.up 28 [27, 12, 60]), 0xf20e41b819),
((.up 28 [27, 12, 92]), 0x1720e41b819),
((.up 28 [27, 60, 92]), 0x1721e41c837),
((.up 28 [26, 32, 20]), 0x820e41a829),
((.up 28 [26, 32, 12]), 0x820e41a819),
((.up 28 [26, 32, 60]), 0xf21041c835),
((.up 28 [26, 20, 12]), 0x720d414819)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows6OK : C6Projection.checkRows cut rows6 = true := by decide +kernel
private def rows7 : List C6Projection.Row := [((.up 28 [26, 20, 60]), 0xf20e41a829),
((.up 28 [26, 12, 60]), 0xf20e41a819),
((.up 28 [32, 20, 12]), 0x820e414819),
((.up 28 [32, 20, 60]), 0xf21041c829),
((.up 28 [32, 12, 60]), 0xf21041c819),
((.up 28 [32, 12, 92]), 0x1721041c819),
((.up 28 [20, 12, 60]), 0xf20e414819),
((.up 28 [20, 12, 92]), 0x1720e414819),
((.up 29 [30, 31, 13]), 0x7e0f41d81b),
((.up 29 [31, 13, 61]), 0xf60fc1d81b),
((.up 30 [29, 32, 26]), 0x820f41d835),
((.up 30 [29, 26, 62]), 0xfa0f41d835),
((.up 30 [32, 26, 22]), 0x820f41a82d),
((.up 30 [32, 26, 14]), 0x820f41a81d),
((.up 30 [32, 26, 62]), 0xfa1041e835),
((.up 30 [32, 26, 94]), 0x17a1041e835),
((.up 30 [32, 22, 62]), 0xfa1041e82d),
((.up 30 [32, 14, 62]), 0xfa1041e81d),
((.up 30 [32, 62, 94]), 0x17a1f42083d),
((.up 30 [26, 22, 62]), 0xfa0f41a82d),
((.up 30 [26, 14, 62]), 0xfa0f41a81d),
((.up 30 [26, 62, 94]), 0x17a1f41e835),
((.up 30 [22, 62, 94]), 0x17a1f41e82d),
((.cycle [30, 32, 94, 96]), 0x1822f42083d),
((.up 31 [32, 29, 27]), 0x820fc1d837),
((.up 31 [32, 27, 23]), 0x820fc1b82f),
((.up 31 [32, 27, 15]), 0x820fc1b81f),
((.up 31 [32, 27, 63]), 0xfe1041f837),
((.up 31 [32, 27, 95]), 0x17e1041f837),
((.up 31 [32, 23, 63]), 0xfe1041f82f),
((.up 31 [32, 15, 63]), 0xfe1041f81f),
((.up 31 [27, 23, 63]), 0xfe0fc1b82f)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows7OK : C6Projection.checkRows cut rows7 = true := by decide +kernel
private def rows8 : List C6Projection.Row := [((.up 31 [27, 15, 63]), 0xfe0fc1b81f),
((.up 31 [27, 63, 95]), 0x17e1fc1f837),
((.cycle [31, 32, 95, 96]), 0x1822fc2083f),
((.up 32 [31, 30, 28]), 0x820fc1e839),
((.up 32 [31, 30, 96]), 0x1821041f83d),
((.up 32 [31, 16, 96]), 0x1821041f821),
((.up 32 [30, 28, 96]), 0x1821041e839),
((.up 32 [30, 16, 96]), 0x1821041e821),
((.low 32 [30, 28, 24, 16, 64, 96]), 0x500600410780e018020),
((.low 32 [31, 28, 24, 16, 64, 96]), 0x5006004107c0e018020),
((.low 32 [31, 30, 24, 16, 64, 96]), 0x5006004107c0f018020),
((.low 32 [31, 30, 28, 16, 64, 96]), 0x5006004107c0f01c020),
((.low 32 [31, 30, 28, 24, 64, 96]), 0x5006004107c0f01c030),
((.low 32 [31, 30, 28, 24, 16, 64]), 0x5002083e0780e018020),
((.endpt 31 11), 0xa0919),
((.endpt 31 19), 0xa0929),
((.endpt 31 21), 0xa092d),
((.endpt 31 25), 0xa0935),
((.endpt 31 26), 0xa0937),
((.up 34 [36, 38, 50]), 0xca13424845),
((.up 34 [36, 38, 2]), 0x9a12422805),
((.up 34 [36, 50, 2]), 0xca12422805),
((.low 34 [33, 38, 42, 50, 2, 98]), 0x5106206409811421004),
((.low 34 [33, 36, 42, 50, 2, 98]), 0x5106206409011421004),
((.endpt 33 0), 0xa2903),
((.endpt 33 12), 0xa291b),
((.up 35 [36, 39, 43]), 0xae13c24847),
((.up 35 [36, 39, 51]), 0xce13c24847),
((.up 35 [36, 39, 3]), 0x9e12423807),
((.up 35 [36, 43, 51]), 0xce15c24847),
((.up 35 [36, 43, 3]), 0xae12423807),
((.up 35 [36, 51, 3]), 0xce12423807)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows8OK : C6Projection.checkRows cut rows8 = true := by decide +kernel
private def rows9 : List C6Projection.Row := [((.up 35 [39, 43, 51]), 0xce15c27847),
((.low 35 [33, 39, 43, 51, 3, 99]), 0x28c3183305609c11c21006),
((.cycle [35, 36, 43, 44]), 0xb215c24847),
((.endpt 34 0), 0xa3903),
((.up 36 [35, 34, 44]), 0xb212423845),
((.up 36 [35, 34, 52]), 0xd212423845),
((.up 36 [35, 44, 52]), 0xd216424847),
((.up 36 [44, 52, 100]), 0x1921a42c849),
((.low 36 [34, 40, 44, 52, 4, 100]), 0x290320340580a012422008),
((.low 36 [35, 40, 44, 52, 4, 100]), 0x290320340580a012423008),
((.low 36 [35, 34, 40, 52, 4, 100]), 0x2903203405009211822008),
((.endpt 35 11), 0xa4919),
((.endpt 35 19), 0xa4929),
((.endpt 35 31), 0xa4941),
((.up 37 [38, 39, 45]), 0xb613c2684b),
((.up 37 [38, 39, 53]), 0xd613c2684b),
((.low 37 [39, 33, 45, 53, 5, 101]), 0x2943283505a09c12c2100a),
((.low 37 [38, 33, 45, 53, 5, 101]), 0x2943283505a09812c2100a),
((.endpt 36 0), 0xa5903),
((.endpt 36 12), 0xa591b),
((.up 38 [37, 34, 46]), 0xba13425845),
((.up 38 [37, 34, 54]), 0xda13425845),
((.up 38 [37, 34, 6]), 0x9a12c2280d),
((.up 38 [34, 46, 54]), 0xda17426845),
((.up 38 [34, 54, 6]), 0xda1342280d),
((.up 38 [46, 54, 6]), 0xda1742680d),
((.low 38 [40, 34, 46, 54, 6, 102]), 0x2983303605c0a01342200c),
((.low 38 [37, 40, 46, 54, 6, 102]), 0x2983303605c0a01342500c),
((.low 38 [37, 40, 34, 46, 6, 102]), 0x2983302e05009a1282200c),
((.low 38 [37, 40, 34, 46, 54, 102]), 0x2983303605c0a013425044),
((.endpt 37 19), 0xa6929),
((.up 39 [37, 35, 47]), 0xbe13c25847)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows9OK : C6Projection.checkRows cut rows9 = true := by decide +kernel
private def rows10 : List C6Projection.Row := [((.up 39 [37, 35, 7]), 0x9e12c2380f),
((.up 39 [37, 47, 7]), 0xbe13c2580f),
((.up 39 [37, 55, 7]), 0xde13c2580f),
((.up 39 [35, 47, 55]), 0xde17c27847),
((.up 39 [35, 47, 103]), 0x19e17c27847),
((.up 39 [35, 55, 7]), 0xde13c2380f),
((.up 39 [47, 55, 7]), 0xde17c2780f),
((.low 39 [40, 35, 47, 55, 7, 103]), 0x29c3383705e0a013c2300e),
((.low 39 [40, 37, 47, 55, 7, 103]), 0x29c3383705e0a013c2500e),
((.low 39 [40, 37, 35, 55, 7, 103]), 0x29c3383705009e1282300e),
((.low 39 [40, 37, 35, 47, 55, 103]), 0x29c3383705e0a013c25046),
((.low 39 [40, 37, 35, 47, 55, 7]), 0x29c1b82f05009e1282300e),
((.endpt 38 35), 0xa7949),
((.up 40 [39, 48, 8]), 0xc214427811),
((.up 40 [39, 56, 8]), 0xe214427811),
((.up 40 [38, 36, 8]), 0xa213424811),
((.up 40 [38, 48, 8]), 0xc214426811),
((.up 40 [38, 56, 8]), 0xe214426811),
((.up 40 [36, 48, 8]), 0xc214424811),
((.up 40 [36, 56, 8]), 0xe214424811),
((.up 40 [48, 56, 8]), 0xe218428811),
((.up 41 [43, 45, 57]), 0xe616c2b853),
((.low 41 [42, 45, 33, 57, 9, 105]), 0x548690720b414c21012),
((.endpt 40 0), 0xa9903),
((.endpt 40 12), 0xa991b),
((.up 43 [44, 35, 59]), 0xee1642b847),
((.up 43 [44, 59, 107]), 0x1ae1dc2c857),
((.up 43 [47, 35, 59]), 0xee17c2b847),
((.up 43 [47, 35, 11]), 0xbe15c23817),
((.up 43 [47, 35, 107]), 0x1ae17c2b847),
((.up 43 [47, 59, 11]), 0xee17c2b817),
((.up 43 [35, 59, 11]), 0xee15c23817)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows10OK : C6Projection.checkRows cut rows10 = true := by decide +kernel
private def rows11 : List C6Projection.Row := [((.up 43 [35, 11, 107]), 0x1ae15c23817),
((.low 43 [41, 47, 35, 59, 11, 107]), 0x2ac3583b05e0ae14823016),
((.low 43 [44, 47, 35, 59, 11, 107]), 0x2ac3583b05e0b015c23016),
((.low 43 [44, 41, 47, 59, 11, 107]), 0x2ac3583b05e0b015c29016),
((.low 43 [44, 41, 47, 35, 59, 11]), 0x2ac1d82f0580ae14823016),
((.cycle [43, 44, 47, 48]), 0xc217c2c857),
((.cycle [43, 47, 107, 111]), 0x1be35c2f857),
((.endpt 42 11), 0xab919),
((.endpt 42 19), 0xab929),
((.endpt 42 21), 0xab92d),
((.endpt 42 25), 0xab935),
((.endpt 42 26), 0xab937),
((.endpt 42 31), 0xab941),
((.endpt 42 35), 0xab949),
((.endpt 42 38), 0xab94f),
((.up 44 [43, 48, 36]), 0xc21642b849),
((.up 44 [43, 48, 60]), 0xf21842c857),
((.up 44 [43, 48, 12]), 0xc21642b819),
((.up 44 [43, 36, 60]), 0xf21642b849),
((.up 44 [43, 36, 12]), 0xb215c24819),
((.up 44 [43, 60, 12]), 0xf21642b819),
((.up 44 [48, 36, 60]), 0xf21842c849),
((.up 44 [48, 36, 12]), 0xc216424819),
((.up 44 [48, 60, 12]), 0xf21842c819),
((.up 44 [48, 60, 108]), 0x1b21e430859),
((.up 44 [36, 60, 12]), 0xf216424819),
((.low 44 [42, 48, 36, 60, 12, 108]), 0x5606c0780c016424018),
((.low 44 [43, 42, 48, 60, 12, 108]), 0x5606c0780c01642b018),
((.endpt 43 12), 0xac91b),
((.up 45 [46, 47, 13]), 0xbe1742d81b),
((.up 45 [46, 61, 13]), 0xf61742d81b),
((.up 45 [41, 37, 13]), 0xb614c2581b)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows11OK : C6Projection.checkRows cut rows11 = true := by decide +kernel
private def rows12 : List C6Projection.Row := [((.up 45 [41, 61, 13]), 0xf616c2981b),
((.up 45 [37, 61, 13]), 0xf616c2581b),
((.up 46 [45, 38, 62]), 0xfa1742d84d),
((.up 46 [48, 38, 62]), 0xfa1842e84d),
((.up 46 [48, 38, 110]), 0x1ba1842e84d),
((.up 46 [48, 62, 14]), 0xfa1842e81d),
((.up 46 [48, 62, 110]), 0x1ba1f43085d),
((.up 46 [38, 62, 14]), 0xfa1742681d),
((.up 46 [38, 62, 110]), 0x1ba1f42e84d),
((.low 46 [45, 42, 38, 62, 14, 110]), 0x5706e07c0ba1682601c),
((.low 46 [45, 48, 42, 38, 14, 110]), 0x5706e0600ba1682601c),
((.endpt 45 10), 0xae917),
((.endpt 45 12), 0xae91b),
((.up 47 [48, 45, 43]), 0xc217c2d857),
((.up 47 [48, 43, 39]), 0xc217c2b84f),
((.up 47 [48, 43, 63]), 0xfe1842f857),
((.up 47 [48, 43, 15]), 0xc217c2b81f),
((.up 47 [48, 43, 111]), 0x1be1842f857),
((.up 47 [48, 39, 63]), 0xfe1842f84f),
((.up 47 [48, 39, 111]), 0x1be1842f84f),
((.up 47 [48, 63, 15]), 0xfe1842f81f),
((.up 47 [48, 63, 111]), 0x1be1fc3085f),
((.up 47 [43, 39, 63]), 0xfe17c2b84f),
((.up 47 [43, 39, 111]), 0x1be17c2b84f),
((.up 47 [43, 63, 111]), 0x1be1fc2f857),
((.up 47 [39, 63, 111]), 0x1be1fc2f84f),
((.low 47 [45, 43, 39, 63, 15, 111]), 0x2bc3783f05f0b41582701e),
((.endpt 46 0), 0xaf903),
((.up 48 [47, 46, 112]), 0x1c21842f85d),
((.up 48 [47, 44, 16]), 0xc217c2c821),
((.up 48 [47, 44, 112]), 0x1c21842f859),
((.up 48 [46, 44, 112]), 0x1c21842e859)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows12OK : C6Projection.checkRows cut rows12 = true := by decide +kernel
private def rows13 : List C6Projection.Row := [((.up 48 [46, 16, 112]), 0x1c21842e821),
((.up 48 [44, 16, 112]), 0x1c21842c821),
((.low 48 [46, 44, 40, 64, 16, 112]), 0x580700610b816028020),
((.low 48 [47, 44, 40, 64, 16, 112]), 0x580700610bc16028020),
((.low 48 [47, 46, 40, 64, 16, 112]), 0x580700610bc17028020),
((.low 48 [47, 46, 44, 64, 16, 112]), 0x580700610bc1702c020),
((.low 48 [47, 46, 44, 40, 16, 112]), 0x2c03803085e0b816028020),
((.low 48 [47, 46, 44, 40, 64, 112]), 0x580700610bc1702c050),
((.low 48 [47, 46, 44, 40, 64, 16]), 0x5803085e0b816028020),
((.endpt 47 7), 0xb0911),
((.endpt 47 11), 0xb0919),
((.endpt 47 13), 0xb091d),
((.endpt 47 14), 0xb091f),
((.endpt 47 19), 0xb0929),
((.endpt 47 21), 0xb092d),
((.endpt 47 22), 0xb092f),
((.endpt 47 25), 0xb0935),
((.endpt 47 26), 0xb0937),
((.endpt 47 31), 0xb0941),
((.endpt 47 35), 0xb0949),
((.endpt 47 37), 0xb094d),
((.endpt 47 38), 0xb094f),
((.endpt 47 42), 0xb0957),
((.up 49 [50, 51, 113]), 0x1c619c32863),
((.up 49 [51, 53, 113]), 0x1c61ac33863),
((.up 49 [51, 57, 113]), 0x1c61cc33863),
((.up 49 [53, 57, 113]), 0x1c61cc35863),
((.low 49 [50, 51, 53, 57, 33, 17]), 0x2c41c8350660c818c21022),
((.endpt 48 0), 0xb1903),
((.endpt 48 5), 0xb190d),
((.endpt 48 12), 0xb191b),
((.endpt 48 24), 0xb1933)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows13OK : C6Projection.checkRows cut rows13 = true := by decide +kernel
private def rows14 : List C6Projection.Row := [((.endpt 48 36), 0xb194b),
((.endpt 48 40), 0xb1953),
((.up 50 [49, 54, 58]), 0xea1b432863),
((.up 50 [49, 54, 34]), 0xda19431845),
((.up 50 [49, 58, 34]), 0xea19431845),
((.up 50 [49, 58, 18]), 0xea19431825),
((.up 50 [49, 34, 18]), 0xca18c22825),
((.low 50 [52, 54, 58, 34, 18, 114]), 0x2c83903a06c0d019422024),
((.up 51 [49, 55, 59]), 0xee1bc33863),
((.up 51 [49, 55, 35]), 0xde19c31847),
((.up 51 [49, 55, 19]), 0xde19c31827),
((.up 51 [49, 35, 19]), 0xce18c23827),
((.low 51 [52, 55, 59, 35, 19, 115]), 0x2cc3983b06e0d019c23026),
((.up 52 [51, 56, 60]), 0xf21c434867),
((.up 52 [51, 56, 36]), 0xe21a433849),
((.up 52 [50, 56, 60]), 0xf21c434865),
((.up 52 [50, 56, 36]), 0xe21a432849),
((.up 52 [56, 60, 36]), 0xf21c434849),
((.up 52 [56, 60, 20]), 0xf21c434829),
((.up 52 [56, 60, 116]), 0x1d21e438869),
((.up 52 [56, 36, 20]), 0xe21a424829),
((.up 52 [56, 36, 116]), 0x1d21c434849),
((.up 52 [56, 20, 116]), 0x1d21c434829),
((.up 52 [60, 36, 20]), 0xf21a424829),
((.up 52 [60, 36, 116]), 0x1d21e434849),
((.up 52 [60, 20, 116]), 0x1d21e434829),
((.up 52 [36, 20, 116]), 0x1d21a424829),
((.up 53 [54, 55, 49]), 0xde1b435863),
((.up 53 [54, 49, 61]), 0xf61b435863),
((.up 53 [55, 49, 61]), 0xf61bc35863),
((.up 53 [49, 61, 37]), 0xf61ac3184b),
((.up 53 [49, 61, 21]), 0xf61ac3182b)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows14OK : C6Projection.checkRows cut rows14 = true := by decide +kernel
private def rows15 : List C6Projection.Row := [((.up 54 [53, 56, 62]), 0xfa1c43686b),
((.up 54 [53, 56, 38]), 0xe21b43584d),
((.up 54 [53, 62, 38]), 0xfa1b43584d),
((.up 54 [56, 50, 38]), 0xe21b43284d),
((.up 54 [56, 62, 38]), 0xfa1c43684d),
((.up 54 [56, 62, 22]), 0xfa1c43682d),
((.up 54 [56, 62, 118]), 0x1da1f43886d),
((.up 54 [56, 38, 22]), 0xe21b42682d),
((.up 54 [56, 38, 118]), 0x1da1c43684d),
((.up 54 [56, 22, 118]), 0x1da1c43682d),
((.up 54 [62, 38, 22]), 0xfa1b42682d),
((.up 54 [38, 22, 118]), 0x1da1b42682d),
((.up 55 [56, 53, 63]), 0xfe1c43786b),
((.up 55 [56, 53, 39]), 0xe21bc3584f),
((.up 55 [56, 51, 63]), 0xfe1c437867),
((.up 55 [56, 51, 39]), 0xe21bc3384f),
((.up 55 [56, 51, 23]), 0xe21bc3382f),
((.up 55 [56, 63, 39]), 0xfe1c43784f),
((.up 55 [56, 63, 23]), 0xfe1c43782f),
((.up 55 [56, 63, 119]), 0x1de1fc3886f),
((.up 55 [56, 39, 23]), 0xe21bc2782f),
((.up 55 [56, 39, 119]), 0x1de1c43784f),
((.up 55 [56, 23, 119]), 0x1de1c43782f),
((.up 55 [63, 39, 23]), 0xfe1bc2782f),
((.up 55 [63, 39, 119]), 0x1de1fc3784f),
((.up 55 [63, 23, 119]), 0x1de1fc3782f),
((.up 56 [55, 54, 52]), 0xe21bc36869),
((.up 56 [55, 54, 24]), 0xe21bc36831),
((.low 56 [54, 52, 64, 40, 24, 120]), 0xb80710d81a028030),
((.low 56 [55, 52, 64, 40, 24, 120]), 0xb80710dc1a028030),
((.low 56 [55, 54, 64, 40, 24, 120]), 0xb80710dc1b028030),
((.low 56 [55, 54, 52, 40, 24, 120]), 0x5c03886e0d81a028030)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows15OK : C6Projection.checkRows cut rows15 = true := by decide +kernel
private def rows16 : List C6Projection.Row := [((.low 56 [55, 54, 52, 64, 24, 120]), 0xb80710dc1b034030),
((.low 56 [55, 54, 52, 64, 40, 120]), 0xb80710dc1b034050),
((.endpt 55 1), 0xb8905),
((.endpt 55 2), 0xb8907),
((.endpt 55 7), 0xb8911),
((.endpt 55 11), 0xb8919),
((.endpt 55 13), 0xb891d),
((.endpt 55 14), 0xb891f),
((.endpt 55 19), 0xb8929),
((.endpt 55 21), 0xb892d),
((.endpt 55 22), 0xb892f),
((.endpt 55 25), 0xb8935),
((.endpt 55 26), 0xb8937),
((.endpt 55 31), 0xb8941),
((.endpt 55 35), 0xb8949),
((.endpt 55 37), 0xb894d),
((.endpt 55 38), 0xb894f),
((.endpt 55 42), 0xb8957),
((.endpt 55 47), 0xb8961),
((.endpt 55 49), 0xb8965),
((.endpt 55 50), 0xb8967),
((.up 57 [58, 61, 49]), 0xf61d439863),
((.up 57 [58, 49, 41]), 0xea1cc31853),
((.up 57 [61, 49, 41]), 0xf61cc31853),
((.up 57 [61, 49, 25]), 0xf61cc31833),
((.cycle [57, 58, 59, 60]), 0xf21dc3a873),
((.up 58 [57, 60, 62]), 0xfa1e43a873),
((.up 58 [57, 60, 26]), 0xf21d439835),
((.up 58 [57, 62, 26]), 0xfa1d439835),
((.up 58 [60, 62, 50]), 0xfa1e43a865),
((.up 58 [60, 62, 26]), 0xfa1e43a835),
((.up 58 [60, 62, 122]), 0x1ea1f43c875)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows16OK : C6Projection.checkRows cut rows16 = true := by decide +kernel
private def rows17 : List C6Projection.Row := [((.up 58 [60, 26, 122]), 0x1ea1e43a835),
((.up 58 [62, 50, 26]), 0xfa1d432835),
((.up 58 [62, 26, 122]), 0x1ea1f43a835),
((.low 58 [57, 62, 50, 42, 26, 122]), 0x5d07a07c0ea1c832034),
((.low 58 [57, 60, 50, 42, 26, 122]), 0x5d07a0780ea1c832034),
((.endpt 57 0), 0xba903),
((.endpt 57 48), 0xba963),
((.up 59 [60, 57, 43]), 0xf21dc39857),
((.up 59 [60, 57, 27]), 0xf21dc39837),
((.up 59 [60, 63, 43]), 0xfe1e43b857),
((.up 59 [60, 63, 27]), 0xfe1e43b837),
((.up 59 [60, 63, 123]), 0x1ee1fc3c877),
((.up 59 [60, 51, 43]), 0xf21dc33857),
((.up 59 [60, 51, 27]), 0xf21dc33837),
((.up 59 [60, 43, 27]), 0xf21dc2b837),
((.up 59 [60, 27, 123]), 0x1ee1e43b837),
((.up 59 [63, 51, 43]), 0xfe1dc33857),
((.up 59 [63, 51, 27]), 0xfe1dc33837),
((.up 59 [63, 43, 27]), 0xfe1dc2b837),
((.up 59 [63, 27, 123]), 0x1ee1fc3b837),
((.up 59 [51, 43, 27]), 0xee19c2b837),
((.up 59 [43, 27, 123]), 0x1ee1dc2b837),
((.up 60 [58, 44, 124]), 0x1f21e43a859),
((.up 60 [52, 44, 124]), 0x1f21e434859),
((.up 60 [44, 28, 124]), 0x1f21e42c839),
((.low 60 [58, 64, 52, 44, 28, 124]), 0x5e07c0790e81a02c038),
((.low 60 [59, 64, 52, 44, 28, 124]), 0x5e07c0790ec1a02c038),
((.low 60 [59, 58, 52, 44, 28, 124]), 0x2f03e03c8760e81a02c038),
((.low 60 [59, 58, 64, 44, 28, 124]), 0x5e07c0790ec1d02c038),
((.low 60 [59, 58, 64, 52, 28, 124]), 0x5e07c0790ec1d034038),
((.low 60 [59, 58, 64, 52, 44, 124]), 0x5e07c0790ec1d034058),
((.low 60 [59, 58, 64, 52, 44, 28]), 0x5e03c8760e81a02c038)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows17OK : C6Projection.checkRows cut rows17 = true := by decide +kernel
private def rows18 : List C6Projection.Row := [((.endpt 59 7), 0xbc911),
((.endpt 59 11), 0xbc919),
((.endpt 59 19), 0xbc929),
((.endpt 59 31), 0xbc941),
((.endpt 59 35), 0xbc949),
((.endpt 59 38), 0xbc94f),
((.endpt 59 42), 0xbc957),
((.endpt 59 47), 0xbc961),
((.endpt 59 55), 0xbc971),
((.up 61 [62, 63, 57]), 0xfe1f43d873),
((.up 61 [62, 63, 53]), 0xfe1f43d86b),
((.up 61 [62, 63, 45]), 0xfe1f43d85b),
((.up 61 [62, 63, 29]), 0xfe1f43d83b),
((.up 61 [62, 63, 125]), 0x1f61fc3e87b),
((.up 61 [62, 53, 29]), 0xfa1ec3583b),
((.up 61 [62, 45, 125]), 0x1f61f43d85b),
((.up 61 [63, 29, 125]), 0x1f61fc3d83b),
((.low 61 [63, 57, 53, 45, 29, 125]), 0x2f43e83f07b0e41a82d03a),
((.endpt 60 12), 0xbd91b),
((.endpt 60 40), 0xbd953),
((.up 62 [61, 58, 54]), 0xfa1ec3a86d),
((.up 62 [61, 54, 46]), 0xfa1ec3685d),
((.up 62 [61, 46, 30]), 0xfa1ec2e83d),
((.up 62 [58, 54, 46]), 0xfa1d43685d),
((.up 62 [54, 30, 126]), 0x1fa1f43683d),
((.low 62 [64, 58, 54, 46, 30, 126]), 0x5f07e07d0e81b02e03c),
((.low 62 [61, 64, 54, 46, 30, 126]), 0x5f07e07d0f41b02e03c),
((.low 62 [61, 64, 58, 46, 30, 126]), 0x5f07e07d0f41d02e03c),
((.low 62 [61, 64, 58, 54, 30, 126]), 0x5f07e07d0f41d03603c),
((.low 62 [61, 64, 58, 54, 46, 126]), 0x5f07e07d0f41d03605c),
((.endpt 61 11), 0xbe919),
((.endpt 61 25), 0xbe935)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows18OK : C6Projection.checkRows cut rows18 = true := by decide +kernel
private def rows19 : List C6Projection.Row := [((.endpt 61 26), 0xbe937),
((.endpt 61 31), 0xbe941),
((.endpt 61 47), 0xbe961),
((.endpt 61 55), 0xbe971),
((.endpt 61 59), 0xbe979),
((.up 63 [61, 59, 55]), 0xfe1ec3b86f),
((.up 63 [61, 59, 47]), 0xfe1ec3b85f),
((.up 63 [61, 59, 31]), 0xfe1ec3b83f),
((.up 63 [61, 55, 47]), 0xfe1ec3785f),
((.up 63 [61, 55, 127]), 0x1fe1fc3d86f),
((.up 63 [61, 47, 31]), 0xfe1ec2f83f),
((.up 63 [61, 47, 127]), 0x1fe1fc3d85f),
((.up 63 [59, 55, 127]), 0x1fe1fc3b86f),
((.low 63 [64, 59, 55, 47, 31, 127]), 0x5f87f07f0ec1b82f03e),
((.low 63 [64, 61, 55, 47, 31, 127]), 0x5f87f07f0f41b82f03e),
((.low 63 [64, 61, 59, 47, 31, 127]), 0x5f87f07f0f41d82f03e),
((.low 63 [64, 61, 59, 55, 31, 127]), 0x5f87f07f0f41d83703e),
((.low 63 [64, 61, 59, 55, 47, 127]), 0x5f87f07f0f41d83705e),
((.endpt 62 11), 0xbf919),
((.endpt 62 26), 0xbf937),
((.endpt 62 31), 0xbf941),
((.endpt 62 47), 0xbf961),
((.endpt 62 55), 0xbf971),
((.endpt 62 59), 0xbf979),
((.up 65 [66, 97, 1]), 0x21441803),
((.up 65 [67, 97, 1]), 0x21c41803),
((.up 66 [65, 70, 74]), 0x12a23442883),
((.up 68 [72, 76, 84]), 0x15226448889),
((.up 68 [72, 76, 100]), 0x19226448889),
((.up 68 [72, 84, 100]), 0x1922a448889),
((.up 70 [72, 78, 86]), 0x15a2744888d),
((.up 70 [72, 86, 102]), 0x19a2b44888d)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows19OK : C6Projection.checkRows cut rows19 = true := by decide +kernel
private def rows20 : List C6Projection.Row := [((.low 70 [69, 66, 78, 86, 102, 6]), 0x3305609c11a2284200c),
((.up 71 [72, 79, 87]), 0x15e27c4888f),
((.up 71 [72, 79, 103]), 0x19e27c4888f),
((.up 71 [72, 87, 103]), 0x19e2bc4888f),
((.up 72 [71, 70, 8]), 0x12223c46811),
((.up 72 [71, 68, 8]), 0x12223c44811),
((.up 72 [71, 80, 8]), 0x14224447811),
((.up 72 [71, 88, 8]), 0x16224447811),
((.up 72 [71, 104, 8]), 0x1a224447811),
((.up 72 [70, 68, 8]), 0x12223444811),
((.up 72 [70, 80, 8]), 0x14224446811),
((.up 72 [70, 88, 8]), 0x16224446811),
((.up 72 [70, 104, 8]), 0x1a224446811),
((.up 72 [68, 80, 8]), 0x14224444811),
((.up 72 [68, 88, 8]), 0x16224444811),
((.up 72 [68, 104, 8]), 0x1a224444811),
((.up 72 [80, 88, 8]), 0x16228448811),
((.up 72 [80, 104, 8]), 0x1a228448811),
((.up 72 [88, 104, 8]), 0x1a22c448811),
((.low 72 [71, 70, 68, 80, 88, 104]), 0x340580a012223846088),
((.up 73 [74, 77, 65]), 0x13625449883),
((.up 74 [76, 78, 106]), 0x1aa2744c895),
((.up 74 [76, 90, 106]), 0x1aa2d44c895),
((.up 74 [76, 106, 10]), 0x1aa2644a815),
((.up 74 [78, 90, 106]), 0x1aa2d44e895),
((.up 74 [90, 106, 10]), 0x1aa2d44a815),
((.low 74 [73, 78, 66, 90, 106, 10]), 0x3505a09c12a24842014),
((.low 74 [73, 76, 78, 66, 90, 10]), 0x2d04e09812a24842014),
((.cycle [74, 76, 106, 108]), 0x1b23544c895),
((.cycle [74, 90, 106, 122]), 0x1ea3545a895),
((.up 75 [76, 79, 91]), 0x16e27c4c897),
((.up 75 [76, 79, 107]), 0x1ae27c4c897)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows20OK : C6Projection.checkRows cut rows20 = true := by decide +kernel
private def rows21 : List C6Projection.Row := [((.up 75 [76, 91, 107]), 0x1ae2dc4c897),
((.up 75 [76, 91, 11]), 0x16e2644b817),
((.up 75 [76, 107, 11]), 0x1ae2644b817),
((.up 75 [79, 91, 107]), 0x1ae2dc4f897),
((.up 75 [79, 91, 11]), 0x16e27c4b817),
((.up 75 [91, 107, 11]), 0x1ae2dc4b817),
((.low 75 [73, 79, 67, 91, 107, 11]), 0x3585b09e12e24843016),
((.low 75 [76, 73, 79, 67, 91, 11]), 0x2d84f09812e24843016),
((.cycle [75, 76, 91, 92]), 0x1722dc4c897),
((.cycle [75, 91, 107, 123]), 0x1ee35c5b897),
((.up 76 [75, 74, 80]), 0x1422644b895),
((.up 76 [75, 74, 68]), 0x13225c4a889),
((.up 76 [75, 74, 92]), 0x1722644b895),
((.up 76 [75, 74, 12]), 0x13225c4a819),
((.up 76 [75, 68, 12]), 0x13225c44819),
((.up 76 [75, 92, 12]), 0x1722644b819),
((.up 76 [74, 80, 12]), 0x1422644a819),
((.up 76 [74, 68, 12]), 0x13225444819),
((.up 76 [74, 92, 12]), 0x1722644a819),
((.low 76 [74, 80, 68, 92, 108, 12]), 0x3605c0a013225044018),
((.low 76 [75, 80, 68, 92, 108, 12]), 0x3605c0a013225844018),
((.low 76 [75, 74, 80, 92, 108, 12]), 0x3605c0a01322584a018),
((.low 76 [75, 74, 80, 68, 108, 12]), 0x3605009912c25044018),
((.low 76 [75, 74, 80, 68, 92, 12]), 0x2e05009912c25044018),
((.low 76 [75, 74, 80, 68, 92, 108]), 0x3605c0a01322584a088),
((.up 77 [78, 79, 13]), 0x13e2744d81b),
((.up 77 [78, 93, 13]), 0x1762744d81b),
((.up 77 [78, 109, 13]), 0x1b62744d81b),
((.up 77 [79, 93, 13]), 0x17627c4d81b),
((.up 77 [79, 109, 13]), 0x1b627c4d81b),
((.up 77 [93, 109, 13]), 0x1b62ec4d81b),
((.low 77 [78, 79, 73, 69, 93, 109]), 0x3685d09e13826c4908a)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows21OK : C6Projection.checkRows cut rows21 = true := by decide +kernel
private def rows22 : List C6Projection.Row := [((.up 78 [77, 80, 74]), 0x1422744d895),
((.up 78 [77, 74, 70]), 0x13a26c4a88d),
((.up 78 [77, 74, 94]), 0x17a2744d895),
((.up 78 [77, 74, 110]), 0x1ba2744d895),
((.up 78 [77, 94, 110]), 0x1ba2f44e89b),
((.low 78 [80, 74, 70, 94, 110, 14]), 0x3705e0a013a2504601c),
((.up 79 [77, 75, 71]), 0x13e26c4b88f),
((.up 79 [77, 75, 95]), 0x17e27c4d897),
((.up 79 [77, 75, 111]), 0x1be27c4d897),
((.up 79 [77, 71, 95]), 0x17e27c4d88f),
((.up 79 [77, 71, 111]), 0x1be27c4d88f),
((.up 79 [77, 95, 111]), 0x1be2fc4f89b),
((.low 79 [80, 75, 71, 95, 111, 15]), 0x3785f0a013e2584701e),
((.up 80 [79, 76, 72]), 0x14227c4c891),
((.up 80 [79, 72, 96]), 0x1822844f891),
((.up 80 [78, 72, 96]), 0x1822844e891),
((.up 80 [78, 72, 112]), 0x1c22844e891),
((.up 80 [76, 72, 96]), 0x1822844c891),
((.up 80 [76, 72, 112]), 0x1c22844c891),
((.up 80 [72, 96, 112]), 0x1c230450891),
((.up 81 [82, 65, 113]), 0x1c629451883),
((.up 82 [84, 86, 90]), 0x16a2b4548a5),
((.up 82 [84, 86, 18]), 0x15a2a452825),
((.up 82 [84, 90, 18]), 0x16a2a452825),
((.up 82 [86, 90, 18]), 0x16a2b452825),
((.low 82 [81, 86, 90, 66, 114, 18]), 0x3905a0ac14a28842024),
((.low 82 [81, 84, 90, 66, 114, 18]), 0x3905a0a814a28842024),
((.up 83 [84, 87, 91]), 0x16e2bc548a7),
((.up 83 [84, 87, 19]), 0x15e2a453827),
((.up 83 [84, 91, 19]), 0x16e2a453827),
((.up 83 [87, 91, 19]), 0x16e2bc53827),
((.low 83 [81, 87, 91, 67, 115, 19]), 0x3985b0ae14e28843026)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows22OK : C6Projection.checkRows cut rows22 = true := by decide +kernel
private def rows23 : List C6Projection.Row := [((.low 83 [84, 81, 91, 67, 115, 19]), 0x3985b0a814e28843026),
((.low 83 [84, 81, 87, 67, 115, 19]), 0x398570a814e28843026),
((.up 84 [83, 82, 116]), 0x1d22a4538a5),
((.up 84 [83, 82, 20]), 0x15229c52829),
((.low 84 [82, 88, 92, 68, 116, 20]), 0x3a05c0b015229044028),
((.low 84 [83, 88, 92, 68, 116, 20]), 0x3a05c0b015229844028),
((.low 84 [83, 82, 92, 68, 116, 20]), 0x3a05c0a914c29044028),
((.low 84 [83, 82, 88, 92, 116, 20]), 0x3a05c0b015229852028),
((.low 84 [83, 82, 88, 92, 68, 20]), 0x2e0580a914c29044028),
((.low 84 [83, 82, 88, 92, 68, 116]), 0x3a05c0b015229852088),
((.up 85 [86, 87, 93]), 0x1762bc568ab),
((.up 85 [86, 93, 21]), 0x1762b45582b),
((.low 85 [87, 81, 93, 69, 117, 21]), 0x3a85d0ae1562884502a),
((.up 86 [85, 82, 94]), 0x17a2b4558a5),
((.up 86 [85, 82, 118]), 0x1da2b4558a5),
((.up 86 [82, 94, 70]), 0x17a2b45288d),
((.up 86 [82, 94, 118]), 0x1da2f4568a5),
((.up 86 [94, 70, 118]), 0x1da2f45688d),
((.low 86 [88, 82, 94, 70, 118, 22]), 0x3b05e0b015a2904602c),
((.low 86 [85, 88, 94, 70, 118, 22]), 0x3b05e0b015a2a84602c),
((.low 86 [85, 88, 82, 70, 118, 22]), 0x3b0580ad1542904602c),
((.low 86 [85, 88, 82, 94, 118, 22]), 0x3b05e0b015a2a85202c),
((.low 86 [85, 88, 82, 94, 70, 22]), 0x2f0580ad1542904602c),
((.up 87 [85, 83, 95]), 0x17e2bc558a7),
((.up 87 [85, 95, 119]), 0x1de2fc578ab),
((.up 87 [83, 95, 71]), 0x17e2bc5388f),
((.up 87 [83, 95, 119]), 0x1de2fc578a7),
((.up 87 [83, 95, 23]), 0x17e2bc5382f),
((.up 87 [95, 71, 119]), 0x1de2fc5788f),
((.up 87 [95, 119, 23]), 0x1de2fc5782f),
((.low 87 [88, 83, 95, 71, 119, 23]), 0x3b85f0b015e2984702e),
((.low 87 [88, 85, 95, 71, 119, 23]), 0x3b85f0b015e2a84702e)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows23OK : C6Projection.checkRows cut rows23 = true := by decide +kernel
private def rows24 : List C6Projection.Row := [((.low 87 [88, 85, 83, 95, 71, 23]), 0x2f8580af1542984702e),
((.cycle [87, 88, 95, 96]), 0x1822fc588af),
((.up 88 [87, 86, 72]), 0x1622bc56891),
((.up 88 [87, 84, 72]), 0x1622bc54891),
((.up 88 [87, 96, 72]), 0x1822c457891),
((.up 88 [86, 84, 72]), 0x1622b454891),
((.up 88 [86, 96, 72]), 0x1822c456891),
((.up 88 [84, 96, 72]), 0x1822c454891),
((.up 89 [90, 91, 93]), 0x1762dc5a8b3),
((.up 89 [91, 93, 25]), 0x1762dc59833),
((.low 89 [90, 93, 81, 73, 121, 25]), 0x3c85d0b416628849032),
((.low 89 [90, 91, 81, 73, 121, 25]), 0x3c85b0b416628849032),
((.low 89 [90, 91, 93, 81, 73, 121]), 0x3c85d0b61682cc51092),
((.up 90 [89, 94, 74]), 0x17a2d459895),
((.up 90 [89, 82, 74]), 0x16a2cc52895),
((.up 90 [94, 82, 74]), 0x17a2d452895),
((.low 90 [92, 94, 82, 74, 122, 26]), 0x3d05e0b816a2904a034),
((.low 90 [89, 92, 94, 74, 122, 26]), 0x3d05e0b816a2c84a034),
((.low 90 [89, 92, 94, 82, 122, 26]), 0x3d05e0b816a2c852034),
((.low 90 [89, 92, 94, 82, 74, 26]), 0x2f05c0b51642904a034),
((.cycle [90, 92, 94, 96]), 0x1822f45c8b5),
((.up 91 [92, 75, 27]), 0x1722dc4b837),
((.up 91 [95, 83, 75]), 0x17e2dc53897),
((.up 91 [95, 83, 123]), 0x1ee2fc5b8a7),
((.up 91 [95, 75, 27]), 0x17e2dc4b837),
((.up 91 [95, 123, 27]), 0x1ee2fc5b837),
((.up 91 [83, 75, 123]), 0x1ee2dc53897),
((.up 91 [83, 75, 27]), 0x16e29c4b837),
((.up 91 [83, 123, 27]), 0x1ee2dc53837),
((.up 91 [75, 123, 27]), 0x1ee2dc4b837),
((.low 91 [92, 95, 83, 75, 123, 27]), 0x3d85f0b816e2984b036),
((.low 91 [92, 89, 95, 75, 123, 27]), 0x3d85f0b816e2c84b036)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows24OK : C6Projection.checkRows cut rows24 = true := by decide +kernel
private def rows25 : List C6Projection.Row := [((.low 91 [92, 89, 95, 83, 123, 27]), 0x3d85f0b816e2c853036),
((.low 91 [92, 89, 95, 83, 75, 27]), 0x2f85c0b71642984b036),
((.cycle [91, 92, 95, 96]), 0x1822fc5c8b7),
((.up 92 [91, 90, 96]), 0x1822e45b8b5),
((.up 92 [91, 90, 84]), 0x1722dc5a8a9),
((.up 92 [91, 90, 76]), 0x1722dc5a899),
((.up 92 [91, 90, 124]), 0x1f22e45b8b5),
((.up 92 [91, 96, 84]), 0x1822e45b8a9),
((.up 92 [91, 96, 76]), 0x1822e45b899),
((.up 92 [91, 96, 124]), 0x1f23045c8b7),
((.up 92 [91, 96, 28]), 0x1822e45b839),
((.up 92 [91, 84, 76]), 0x1722dc54899),
((.up 92 [91, 84, 124]), 0x1f22e45b8a9),
((.up 92 [91, 76, 124]), 0x1f22e45b899),
((.up 92 [91, 124, 28]), 0x1f22e45b839),
((.up 92 [90, 96, 84]), 0x1822e45a8a9),
((.up 92 [90, 96, 76]), 0x1822e45a899),
((.up 92 [90, 96, 124]), 0x1f23045c8b5),
((.up 92 [90, 84, 76]), 0x1722d454899),
((.up 92 [90, 84, 124]), 0x1f22e45a8a9),
((.up 92 [90, 76, 124]), 0x1f22e45a899),
((.up 92 [96, 84, 76]), 0x1822e454899),
((.up 92 [96, 84, 124]), 0x1f23045c8a9),
((.up 92 [96, 76, 124]), 0x1f23045c899),
((.up 92 [96, 76, 28]), 0x1822e44c839),
((.up 92 [84, 76, 124]), 0x1f22e454899),
((.up 92 [76, 124, 28]), 0x1f22e44c839),
((.up 93 [94, 95, 77]), 0x17e2f45d89b),
((.up 93 [94, 89, 77]), 0x17a2ec5989b),
((.up 93 [94, 85, 77]), 0x17a2ec5589b),
((.up 93 [94, 77, 125]), 0x1f62f45d89b),
((.up 93 [95, 85, 77]), 0x17e2ec5589b)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows25OK : C6Projection.checkRows cut rows25 = true := by decide +kernel
private def rows26 : List C6Projection.Row := [((.up 93 [89, 85, 77]), 0x1762cc5589b),
((.up 93 [85, 77, 125]), 0x1f62ec5589b),
((.low 93 [94, 95, 89, 85, 125, 29]), 0x3e85f0bc1762c85503a),
((.up 94 [93, 96, 90]), 0x1822f45d8b5),
((.up 94 [93, 96, 86]), 0x1822f45d8ad),
((.up 94 [93, 96, 126]), 0x1fa3045e8bb),
((.up 94 [93, 96, 30]), 0x1822f45d83d),
((.up 94 [93, 90, 126]), 0x1fa2f45d8b5),
((.up 94 [93, 86, 126]), 0x1fa2f45d8ad),
((.up 94 [96, 90, 86]), 0x1822f45a8ad),
((.up 94 [96, 90, 78]), 0x1822f45a89d),
((.up 94 [96, 90, 126]), 0x1fa3045e8b5),
((.up 94 [96, 90, 30]), 0x1822f45a83d),
((.up 94 [96, 86, 78]), 0x1822f45689d),
((.up 94 [96, 86, 126]), 0x1fa3045e8ad),
((.up 94 [96, 86, 30]), 0x1822f45683d),
((.up 94 [96, 78, 126]), 0x1fa3045e89d),
((.up 94 [90, 86, 126]), 0x1fa2f45a8ad),
((.up 94 [90, 126, 30]), 0x1fa2f45a83d),
((.up 94 [86, 78, 126]), 0x1fa2f45689d),
((.low 94 [93, 90, 86, 78, 126, 30]), 0x3f05e8ba1682b04e03c),
((.up 95 [96, 93, 91]), 0x1822fc5d8b7),
((.up 95 [96, 93, 87]), 0x1822fc5d8af),
((.up 95 [96, 93, 127]), 0x1fe3045f8bb),
((.up 95 [96, 93, 31]), 0x1822fc5d83f),
((.up 95 [96, 91, 87]), 0x1822fc5b8af),
((.up 95 [96, 91, 79]), 0x1822fc5b89f),
((.up 95 [96, 91, 127]), 0x1fe3045f8b7),
((.up 95 [96, 91, 31]), 0x1822fc5b83f),
((.up 95 [96, 87, 79]), 0x1822fc5789f),
((.up 95 [96, 87, 127]), 0x1fe3045f8af),
((.up 95 [96, 87, 31]), 0x1822fc5783f)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows26OK : C6Projection.checkRows cut rows26 = true := by decide +kernel
private def rows27 : List C6Projection.Row := [((.up 95 [96, 79, 127]), 0x1fe3045f89f),
((.up 95 [96, 79, 31]), 0x1822fc4f83f),
((.up 95 [96, 127, 31]), 0x1fe3045f83f),
((.up 95 [93, 91, 127]), 0x1fe2fc5d8b7),
((.up 95 [91, 87, 79]), 0x17e2dc5789f),
((.up 95 [91, 87, 127]), 0x1fe2fc5b8af),
((.up 95 [91, 79, 31]), 0x17e2dc4f83f),
((.up 95 [91, 127, 31]), 0x1fe2fc5b83f),
((.low 95 [93, 91, 87, 79, 127, 31]), 0x3f85f8ba16c2b84f03e),
((.cycle [95, 96, 127, 128]), 0x2023fc608bf),
((.up 96 [95, 94, 128]), 0x2023045f8bd),
((.up 96 [95, 128, 32]), 0x2023045f841),
((.up 96 [88, 128, 32]), 0x20230458841),
((.low 96 [94, 92, 88, 80, 128, 32]), 0x400608bc1702c050040),
((.low 96 [95, 92, 88, 80, 128, 32]), 0x400608be1702c050040),
((.low 96 [95, 94, 88, 80, 128, 32]), 0x400608be1782c050040),
((.low 96 [95, 94, 92, 80, 128, 32]), 0x400608be1782e050040),
((.low 96 [95, 94, 92, 88, 128, 32]), 0x400608be1782e058040),
((.low 96 [95, 94, 92, 88, 80, 32]), 0x3045f0bc1702c050040),
((.low 96 [95, 94, 92, 88, 80, 128]), 0x400608be1782e0580a0),
((.up 97 [98, 113, 65]), 0x38c62883),
((.up 97 [99, 113, 65]), 0x38c63883),
((.up 97 [101, 113, 65]), 0x38c65883),
((.up 97 [105, 113, 65]), 0x38c69883),
((.up 97 [113, 65, 33]), 0x38c41843),
((.up 100 [108, 116, 36]), 0x1d236464849),
((.up 100 [108, 68, 36]), 0x1b232444849),
((.low 100 [99, 98, 108, 116, 68, 36]), 0x3a06c0c918c31044048),
((.low 100 [99, 98, 104, 116, 68, 36]), 0x3a0680c918c31044048),
((.low 100 [99, 98, 104, 108, 68, 36]), 0x360680c918c31044048),
((.low 100 [99, 98, 104, 108, 116, 36]), 0x3a06c0d019231862048),
((.low 100 [99, 98, 104, 108, 116, 68]), 0x3a06c0d019231862088)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows27OK : C6Projection.checkRows cut rows27 = true := by decide +kernel
private def rows28 : List C6Projection.Row := [((.low 102 [101, 98, 110, 118, 70, 38]), 0x3b06e0cd1943104604c),
((.low 102 [101, 104, 98, 118, 70, 38]), 0x3b0680cd1943104604c),
((.low 102 [101, 104, 98, 110, 70, 38]), 0x370680cd1943104604c),
((.low 102 [101, 104, 98, 110, 118, 38]), 0x3b06e0d019a3286204c),
((.low 103 [101, 99, 111, 119, 71, 39]), 0x3b86f0cf1943184704e),
((.low 103 [104, 101, 99, 119, 71, 39]), 0x3b8680cf1943184704e),
((.low 103 [104, 101, 99, 111, 71, 39]), 0x378680cf1943184704e),
((.low 103 [104, 101, 99, 111, 119, 39]), 0x3b86f0d019e3286304e),
((.cycle [103, 111, 119, 127]), 0x1fe3bc6f8cf),
((.up 104 [103, 102, 72]), 0x1a233c66891),
((.up 104 [103, 100, 72]), 0x1a233c64891),
((.up 104 [103, 112, 72]), 0x1c234467891),
((.up 104 [102, 100, 72]), 0x1a233464891),
((.up 104 [102, 112, 72]), 0x1c234466891),
((.up 104 [100, 112, 72]), 0x1c234464891),
((.up 105 [106, 107, 109]), 0x1b635c6a8d3),
((.up 106 [108, 110, 122]), 0x1ea3746c8d5),
((.up 106 [108, 110, 74]), 0x1ba3646a895),
((.up 106 [108, 122, 74]), 0x1ea3646a895),
((.up 106 [110, 122, 74]), 0x1ea3746a895),
((.low 106 [105, 110, 98, 122, 74, 42]), 0x7a0dc1aa34862094),
((.low 106 [105, 108, 98, 122, 74, 42]), 0x7a0d81aa34862094),
((.low 106 [105, 108, 110, 98, 74, 42]), 0x6e0d81aa34862094),
((.low 106 [105, 108, 110, 98, 122, 42]), 0x7a0dc1b0354690c4),
((.cycle [106, 108, 110, 112]), 0x1c23746c8d5),
((.cycle [106, 108, 122, 124]), 0x1f23d46c8d5),
((.cycle [106, 110, 122, 126]), 0x1fa3d46e8d5),
((.up 107 [108, 111, 43]), 0x1be3646b857),
((.up 107 [108, 123, 43]), 0x1ee3646b857),
((.up 107 [108, 75, 43]), 0x1b235c4b857),
((.up 107 [111, 123, 75]), 0x1ee37c6b897),
((.up 107 [111, 123, 43]), 0x1ee37c6b857)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows28OK : C6Projection.checkRows cut rows28 = true := by decide +kernel
private def rows29 : List C6Projection.Row := [((.up 107 [111, 75, 43]), 0x1be35c4b857),
((.up 107 [123, 75, 43]), 0x1ee35c4b857),
((.low 107 [105, 111, 99, 123, 75, 43]), 0x3d86f0d71a43184b056),
((.low 107 [108, 105, 99, 123, 75, 43]), 0x3d86c0d71a43184b056),
((.low 107 [108, 105, 111, 99, 75, 43]), 0x3786c0d71a43184b056),
((.low 107 [108, 105, 111, 99, 123, 43]), 0x3d86f0d81ae34863056),
((.low 107 [108, 105, 111, 99, 123, 75]), 0x3d86f0d81ae34863096),
((.cycle [107, 111, 123, 127]), 0x1fe3dc6f8d7),
((.up 108 [107, 106, 112]), 0x1c23646b8d5),
((.up 108 [107, 106, 100]), 0x1b235c6a8c9),
((.up 108 [107, 106, 124]), 0x1f23646b8d5),
((.up 108 [107, 106, 76]), 0x1b235c6a899),
((.up 108 [107, 106, 44]), 0x1b235c6a859),
((.up 108 [107, 100, 124]), 0x1f23646b8c9),
((.up 108 [107, 124, 76]), 0x1f23646b899),
((.up 108 [106, 112, 100]), 0x1c23646a8c9),
((.up 108 [106, 112, 124]), 0x1f23846c8d5),
((.up 108 [106, 112, 76]), 0x1c23646a899),
((.up 108 [106, 112, 44]), 0x1c23646a859),
((.up 108 [106, 100, 124]), 0x1f23646a8c9),
((.up 108 [106, 100, 76]), 0x1b235464899),
((.up 108 [106, 124, 76]), 0x1f23646a899),
((.up 108 [106, 124, 44]), 0x1f23646a859),
((.up 108 [112, 100, 76]), 0x1c236464899),
((.up 108 [112, 124, 76]), 0x1f23846c899),
((.up 108 [100, 124, 76]), 0x1f236464899),
((.low 108 [107, 112, 100, 124, 76, 44]), 0x3e0700d91ac3204c058),
((.up 109 [110, 111, 77]), 0x1be3746d89b),
((.up 109 [110, 125, 77]), 0x1f63746d89b),
((.low 109 [110, 111, 105, 101, 125, 45]), 0x3e86f0dc1b63486505a),
((.up 110 [109, 112, 106]), 0x1c23746d8d5),
((.up 110 [109, 106, 102]), 0x1ba36c6a8cd)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows29OK : C6Projection.checkRows cut rows29 = true := by decide +kernel
private def rows30 : List C6Projection.Row := [((.up 110 [109, 106, 126]), 0x1fa3746d8d5),
((.up 110 [112, 106, 102]), 0x1c23746a8cd),
((.up 110 [112, 106, 126]), 0x1fa3846e8d5),
((.up 110 [112, 106, 78]), 0x1c23746a89d),
((.up 110 [112, 106, 46]), 0x1c23746a85d),
((.up 110 [106, 102, 126]), 0x1fa3746a8cd),
((.up 110 [106, 102, 78]), 0x1ba3546689d),
((.up 110 [106, 102, 46]), 0x1ba3546685d),
((.up 110 [106, 126, 78]), 0x1fa3746a89d),
((.up 110 [106, 126, 46]), 0x1fa3746a85d),
((.up 110 [102, 126, 46]), 0x1fa3746685d),
((.low 110 [109, 112, 102, 126, 78, 46]), 0x3f0700dd1b43304e05c),
((.up 111 [112, 109, 107]), 0x1c237c6d8d7),
((.up 111 [112, 109, 103]), 0x1c237c6d8cf),
((.up 111 [112, 109, 127]), 0x1fe3846f8db),
((.up 111 [112, 107, 103]), 0x1c237c6b8cf),
((.up 111 [112, 107, 127]), 0x1fe3846f8d7),
((.up 111 [112, 107, 79]), 0x1c237c6b89f),
((.up 111 [112, 107, 47]), 0x1c237c6b85f),
((.up 111 [112, 103, 127]), 0x1fe3846f8cf),
((.up 111 [112, 103, 79]), 0x1c237c6789f),
((.up 111 [112, 103, 47]), 0x1c237c6785f),
((.up 111 [112, 127, 79]), 0x1fe3846f89f),
((.up 111 [112, 127, 47]), 0x1fe3846f85f),
((.up 111 [112, 79, 47]), 0x1c237c4f85f),
((.up 111 [109, 107, 103]), 0x1be36c6b8cf),
((.up 111 [109, 107, 127]), 0x1fe37c6d8d7),
((.up 111 [109, 107, 47]), 0x1be36c6b85f),
((.up 111 [107, 103, 127]), 0x1fe37c6b8cf),
((.up 111 [107, 103, 79]), 0x1be35c6789f),
((.up 111 [107, 127, 79]), 0x1fe37c6b89f),
((.up 111 [107, 127, 47]), 0x1fe37c6b85f)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows30OK : C6Projection.checkRows cut rows30 = true := by decide +kernel
private def rows31 : List C6Projection.Row := [((.up 111 [103, 127, 79]), 0x1fe37c6789f),
((.up 111 [103, 127, 47]), 0x1fe37c6785f),
((.low 111 [112, 109, 103, 127, 79, 47]), 0x3f8700df1b43384f05e),
((.low 111 [112, 109, 107, 127, 79, 47]), 0x3f8700df1b43584f05e),
((.up 112 [111, 110, 104]), 0x1c237c6e8d1),
((.up 112 [111, 110, 128]), 0x2023846f8dd),
((.up 112 [111, 110, 48]), 0x1c237c6e861),
((.up 112 [111, 104, 128]), 0x2023846f8d1),
((.up 112 [111, 104, 48]), 0x1c237c68861),
((.up 112 [111, 128, 48]), 0x2023846f861),
((.up 112 [111, 80, 48]), 0x1c237c50861),
((.up 112 [110, 104, 128]), 0x2023846e8d1),
((.up 112 [110, 104, 48]), 0x1c237468861),
((.up 112 [110, 128, 48]), 0x2023846e861),
((.up 112 [110, 80, 48]), 0x1c237450861),
((.low 112 [110, 108, 104, 128, 80, 48]), 0x400708dc1b034050060),
((.low 112 [111, 108, 104, 128, 80, 48]), 0x400708de1b034050060),
((.low 112 [111, 110, 104, 128, 80, 48]), 0x400708de1b834050060),
((.low 112 [111, 110, 108, 128, 80, 48]), 0x400708de1b836050060),
((.low 112 [111, 110, 108, 104, 80, 48]), 0x3846f0dc1b034050060),
((.low 112 [111, 110, 108, 104, 128, 48]), 0x400708de1b836068060),
((.low 112 [111, 110, 108, 104, 128, 80]), 0x400708de1b8360680a0),
((.up 113 [114, 97, 49]), 0x39471863),
((.up 113 [115, 97, 49]), 0x39c71863),
((.up 113 [117, 97, 49]), 0x3ac71863),
((.up 113 [121, 97, 49]), 0x3cc71863),
((.up 116 [124, 100, 84]), 0x1f23a4648a9),
((.up 116 [124, 100, 52]), 0x1f23a464869),
((.up 116 [124, 84, 52]), 0x1f23a454869),
((.up 116 [100, 84, 52]), 0x1d232454869),
((.low 116 [115, 114, 120, 100, 84, 52]), 0x748e61c832054068),
((.low 116 [115, 114, 120, 124, 84, 52]), 0x7c0e91cc39054068)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows31OK : C6Projection.checkRows cut rows31 = true := by decide +kernel
private def rows32 : List C6Projection.Row := [((.low 116 [115, 114, 120, 124, 100, 52]), 0x7c0e91cc39064068),
((.up 117 [118, 113, 85]), 0x1da3ac718ab),
((.up 118 [126, 102, 54]), 0x1fa3b46686d),
((.up 118 [126, 86, 54]), 0x1fa3b45686d),
((.low 118 [117, 114, 126, 102, 86, 54]), 0x3f0768ea1c83305606c),
((.low 118 [117, 120, 114, 126, 86, 54]), 0x7e0ed1d43905606c),
((.low 118 [117, 120, 114, 126, 102, 54]), 0x7e0ed1d43906606c),
((.up 119 [127, 103, 87]), 0x1fe3bc678af),
((.up 119 [127, 103, 55]), 0x1fe3bc6786f),
((.up 119 [127, 87, 55]), 0x1fe3bc5786f),
((.up 119 [103, 87, 55]), 0x1de33c5786f),
((.low 119 [120, 117, 115, 127, 87, 55]), 0x7f0ef1d43985706e),
((.low 119 [120, 117, 115, 127, 103, 55]), 0x7f0ef1d43986706e),
((.up 122 [124, 126, 106]), 0x1fa3e47a8d5),
((.up 122 [124, 106, 90]), 0x1f23d46a8b5),
((.up 122 [124, 106, 58]), 0x1f23d46a875),
((.up 122 [126, 106, 90]), 0x1fa3d46a8b5),
((.up 122 [126, 106, 58]), 0x1fa3d46a875),
((.up 122 [106, 90, 58]), 0x1ea3545a875),
((.low 122 [121, 124, 126, 114, 90, 58]), 0x3f07c0f51e43905a074),
((.up 123 [124, 127, 107]), 0x1fe3e47b8d7),
((.up 123 [124, 127, 91]), 0x1fe3e47b8b7),
((.up 123 [124, 127, 59]), 0x1fe3e47b877),
((.up 123 [124, 107, 91]), 0x1f23dc6b8b7),
((.up 123 [124, 107, 59]), 0x1f23dc6b877),
((.up 123 [124, 91, 59]), 0x1f23dc5b877),
((.up 123 [127, 107, 91]), 0x1fe3dc6b8b7),
((.up 123 [127, 107, 59]), 0x1fe3dc6b877),
((.up 123 [127, 91, 59]), 0x1fe3dc5b877),
((.up 123 [107, 91, 59]), 0x1ee35c5b877),
((.low 123 [121, 127, 115, 107, 91, 59]), 0x3f87b8f21cc3585b076),
((.low 123 [124, 121, 115, 107, 91, 59]), 0x3e07b8f21cc3585b076)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows32OK : C6Projection.checkRows cut rows32 = true := by decide +kernel
private def rows33 : List C6Projection.Row := [((.low 123 [124, 121, 127, 115, 91, 59]), 0x3f87c0f71e43985b076),
((.cycle [123, 124, 127, 128]), 0x2023fc7c8f7),
((.up 124 [123, 122, 128]), 0x2023e47b8f5),
((.up 124 [123, 122, 116]), 0x1f23dc7a8e9),
((.up 124 [123, 122, 92]), 0x1f23dc7a8b9),
((.up 124 [123, 122, 60]), 0x1f23dc7a879),
((.up 124 [123, 128, 116]), 0x2023e47b8e9),
((.up 124 [123, 128, 60]), 0x2023e47b879),
((.up 124 [123, 116, 60]), 0x1f23dc74879),
((.up 124 [122, 128, 116]), 0x2023e47a8e9),
((.up 124 [122, 128, 60]), 0x2023e47a879),
((.up 124 [122, 116, 92]), 0x1f23d4748b9),
((.up 124 [122, 116, 60]), 0x1f23d474879),
((.up 124 [122, 92, 60]), 0x1f23d45c879),
((.up 124 [128, 116, 108]), 0x2023e4748d9),
((.up 124 [128, 116, 92]), 0x2023e4748b9),
((.up 124 [128, 116, 60]), 0x2023e474879),
((.up 124 [128, 108, 92]), 0x2023e46c8b9),
((.low 124 [122, 128, 116, 108, 92, 60]), 0x4007c8f41d03605c078),
((.low 124 [123, 128, 116, 108, 92, 60]), 0x4007c8f61d03605c078),
((.low 124 [123, 122, 116, 108, 92, 60]), 0x3e47b0f41d03605c078),
((.low 124 [123, 122, 128, 108, 92, 60]), 0x4007c8f61e83605c078),
((.low 124 [123, 122, 128, 116, 92, 60]), 0x4007c8f61e83a05c078),
((.low 124 [123, 122, 128, 116, 108, 60]), 0x4007c8f61e83a06c078),
((.low 124 [123, 122, 128, 116, 108, 92]), 0x4007c8f61e83a06c0b8),
((.up 125 [126, 127, 109]), 0x1fe3f47d8db),
((.up 125 [126, 127, 93]), 0x1fe3f47d8bb),
((.up 125 [127, 109, 61]), 0x1fe3ec6d87b),
((.up 125 [127, 93, 61]), 0x1fe3ec5d87b),
((.low 125 [126, 127, 121, 117, 93, 61]), 0x3f87e0fb1e43a85d07a),
((.cycle [125, 126, 127, 128]), 0x2023fc7e8fb),
((.up 126 [125, 128, 122]), 0x2023f47d8f5)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows33OK : C6Projection.checkRows cut rows33 = true := by decide +kernel
private def rows34 : List C6Projection.Row := [((.up 126 [125, 118, 62]), 0x1fa3ec7687d),
((.up 126 [125, 110, 94]), 0x1fa3ec6e8bd),
((.up 126 [128, 118, 62]), 0x2023f47687d),
((.up 126 [128, 110, 94]), 0x2023f46e8bd),
((.up 126 [128, 110, 62]), 0x2023f46e87d),
((.up 126 [122, 118, 62]), 0x1fa3d47687d),
((.up 126 [122, 110, 62]), 0x1fa3d46e87d),
((.up 126 [122, 94, 62]), 0x1fa3d45e87d),
((.up 126 [110, 94, 62]), 0x1fa3745e87d),
((.low 126 [128, 122, 118, 110, 94, 62]), 0x4007e8f41d83705e07c),
((.low 126 [125, 128, 118, 110, 94, 62]), 0x4007e8fa1d83705e07c),
((.low 126 [125, 128, 122, 110, 94, 62]), 0x4007e8fa1e83705e07c),
((.low 126 [125, 128, 122, 118, 94, 62]), 0x4007e8fa1e83b05e07c),
((.up 127 [125, 123, 111]), 0x1fe3ec7b8df),
((.up 127 [123, 119, 95]), 0x1fe3dc778bf),
((.up 127 [123, 119, 63]), 0x1fe3dc7787f),
((.up 127 [123, 111, 95]), 0x1fe3dc6f8bf),
((.up 127 [123, 111, 63]), 0x1fe3dc6f87f),
((.low 127 [128, 123, 119, 111, 95, 63]), 0x4007f8f61dc3785f07e),
((.low 127 [128, 125, 119, 111, 95, 63]), 0x4007f8fa1dc3785f07e),
((.low 127 [128, 125, 123, 111, 95, 63]), 0x4007f8fa1ec3785f07e),
((.low 127 [128, 125, 123, 119, 95, 63]), 0x4007f8fa1ec3b85f07e),
((.up 128 [127, 126, 124]), 0x2023fc7e8f9),
((.up 128 [127, 126, 112]), 0x2023fc7e8e1),
((.up 128 [127, 126, 96]), 0x2023fc7e8c1),
((.up 128 [127, 124, 112]), 0x2023fc7c8e1),
((.up 128 [127, 124, 96]), 0x2023fc7c8c1),
((.up 128 [127, 112, 96]), 0x2023fc708c1),
((.up 128 [126, 124, 96]), 0x2023f47c8c1),
((.up 128 [126, 112, 96]), 0x2023f4708c1),
((.up 128 [124, 112, 96]), 0x2023e4708c1),
((.low 128 [127, 126, 120, 112, 96, 64]), 0x1011fc3f0700c0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows34OK : C6Projection.checkRows cut rows34 = true := by decide +kernel
private def rows35 : List C6Projection.Row := [((.low 128 [127, 126, 124, 120, 112, 64]), 0x1011fc3f07c0e0),
((.extra 10 [9, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63]), 0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83ac750e91ce398728e41c6388700df1bc3706d8da1b235c6b0d51a834c690cc194),
((.extra 19 [9, 10, 11, 17, 18, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63]), 0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83ac750e91ce398728e41c6388700df1bc3706d8da1b235c6b0d51a6348660cb194),
((.extra 21 [9, 10, 11, 17, 18, 19, 20, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63]), 0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83ac750e91ce398728e41c6388700df1bc3706d8da1b235c6a8d41a6348660cb194),
((.extra 35 [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63]), 0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83ac750e91ce398728e31c43806f8de1b836c6d0d91ae3586a8d41a6348660cb194),
((.extra 37 [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63]), 0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83ac750e91ce394720e31c43806f8de1b836c6d0d91ae3586a8d41a6348660cb194),
((.extra 38 [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63]), 0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83ac750e91cc394720e31c43806f8de1b836c6d0d91ae3586a8d41a6348660cb194),
((.extra 42 [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63]), 0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83a8748e71cc394720e31c43806f8de1b836c6d0d91ae3586a8d41a6348660cb194),
((.dbl 9 0), 0xca814),
((.dbl 9 1), 0xca894),
((.dbl 10 0), 0xcb816),
((.dbl 11 0), 0xcc818),
((.dbl 17 0), 0xd2824),
((.dbl 17 1), 0xd28a4),
((.dbl 18 0), 0xd3826),
((.dbl 18 1), 0xd38a6),
((.dbl 19 0), 0xd4828),
((.dbl 20 0), 0xd582a),
((.dbl 20 1), 0xd58aa),
((.dbl 21 0), 0xd682c),
((.dbl 22 0), 0xd782e),
((.dbl 22 1), 0xd78ae),
((.dbl 24 0), 0xd9832),
((.dbl 24 1), 0xd98b2),
((.dbl 25 1), 0xda8b4),
((.dbl 26 0), 0xdb836),
((.dbl 26 1), 0xdb8b6),
((.dbl 27 0), 0xdc838),
((.dbl 27 1), 0xdc8b8),
((.dbl 29 0), 0xde83c),
((.dbl 29 1), 0xde8bc),
((.dbl 30 0), 0xdf83e)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows35OK : C6Projection.checkRows cut rows35 = true := by decide +kernel
private def rows36 : List C6Projection.Row := [((.dbl 30 1), 0xdf8be),
((.dbl 31 0), 0xe0840),
((.dbl 31 1), 0xe08c0),
((.dbl 33 1), 0xe28c4),
((.dbl 34 1), 0xe38c6),
((.dbl 35 1), 0xe48c8),
((.dbl 36 1), 0xe58ca),
((.dbl 37 0), 0xe684c),
((.dbl 37 1), 0xe68cc),
((.dbl 38 0), 0xe784e),
((.dbl 38 1), 0xe78ce),
((.dbl 40 1), 0xe98d2),
((.dbl 41 0), 0x1d5),
((.dbl 42 0), 0xeb856),
((.dbl 42 1), 0xeb8d6),
((.dbl 43 0), 0xec858),
((.dbl 43 1), 0xec8d8),
((.dbl 45 0), 0xee85c),
((.dbl 45 1), 0xee8dc),
((.dbl 46 0), 0xef85e),
((.dbl 46 1), 0xef8de),
((.dbl 47 1), 0xf08e0),
((.dbl 51 0), 0xf4868),
((.dbl 51 1), 0xf48e8),
((.dbl 53 0), 0xf686c),
((.dbl 53 1), 0xf68ec),
((.dbl 54 0), 0xf786e),
((.dbl 54 1), 0xf78ee),
((.dbl 55 1), 0x1f1),
((.dbl 57 0), 0xfa874),
((.dbl 57 1), 0xfa8f4),
((.dbl 58 0), 0xfb876)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows36OK : C6Projection.checkRows cut rows36 = true := by decide +kernel
private def rows37 : List C6Projection.Row := [((.dbl 58 1), 0xfb8f6),
((.dbl 59 0), 0xfc878),
((.dbl 59 1), 0xfc8f8),
((.dbl 60 0), 0xfd87a),
((.dbl 60 1), 0xfd8fa),
((.dbl 61 0), 0xfe87c),
((.dbl 61 1), 0xfe8fc),
((.dbl 62 0), 0xff87e),
((.dbl 62 1), 0xff8fe),
((.dbl 63 0), 0x201),
((.nth 11 17 31), 0x608a513210412819),
((.nth 11 18 31), 0x608a713210413819),
((.nth 11 19 47), 0x708a913218414819),
((.nth 11 26 35), 0x648b71321241b819),
((.nth 11 26 42), 0x6b8b713215c1b819),
((.nth 11 26 47), 0x708b71321841b819),
((.nth 11 29 42), 0x6b8bd13215c1e819),
((.nth 11 29 59), 0x7c8bd1321e41e819),
((.nth 11 30 47), 0x708bf1321841f819),
((.nth 11 31 35), 0x648c113212420819),
((.nth 11 31 42), 0x6b8c113215c20819),
((.nth 11 31 47), 0x708c113218420819),
((.nth 11 31 51), 0x748c11321a420819),
((.nth 11 31 54), 0x778c11321bc20819),
((.nth 11 31 57), 0x7a8c11321d420819),
((.nth 11 31 59), 0x7c8c11321e420819),
((.nth 11 35 42), 0x6b8c913215c24819),
((.nth 11 35 47), 0x708c913218424819),
((.nth 11 35 59), 0x7c8c91321e424819),
((.nth 11 37 59), 0x7c8cd1321e426819),
((.nth 11 38 42), 0x6b8cf13215c27819),
((.nth 11 38 59), 0x7c8cf1321e427819)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows37OK : C6Projection.checkRows cut rows37 = true := by decide +kernel
private def rows38 : List C6Projection.Row := [((.nth 11 42 46), 0x6f8d713217c2b819),
((.nth 11 42 47), 0x708d71321842b819),
((.nth 11 42 51), 0x748d71321a42b819),
((.nth 11 42 54), 0x778d71321bc2b819),
((.nth 11 42 59), 0x7c8d71321e42b819),
((.nth 11 46 59), 0x7c8df1321e42f819),
((.nth 11 47 54), 0x778e11321bc30819),
((.nth 11 47 59), 0x7c8e11321e430819),
((.nth 11 47 61), 0x7e8e11321f430819),
((.nth 11 47 62), 0x7f8e11321fc30819),
((.nth 11 53 59), 0x7c8ed1321e436819),
((.nth 11 54 59), 0x7c8ef1321e437819),
((.nth 18 46 57), 0x7a8df14e1d42f827),
((.nth 19 31 59), 0x7c8c11521e420829),
((.nth 19 42 59), 0x7c8d71521e42b829),
((.nth 20 37 54), 0x778cd1561bc2682b),
((.nth 22 31 47), 0x708c115e1842082f),
((.nth 26 31 42), 0x6b8c116e15c20837),
((.nth 26 31 47), 0x708c116e18420837),
((.nth 26 31 59), 0x7c8c116e1e420837),
((.nth 26 42 47), 0x708d716e1842b837),
((.nth 26 47 59), 0x7c8e116e1e430837),
((.nth 31 35 42), 0x6b8c918215c24841),
((.nth 31 42 47), 0x708d71821842b841),
((.nth 31 42 59), 0x7c8d71821e42b841),
((.nth 31 47 54), 0x778e11821bc30841),
((.nth 31 47 59), 0x7c8e11821e430841),
((.nth 31 54 59), 0x7c8ef1821e437841),
((.nth 31 59 60), 0x7d8f91821ec3c841),
((.nth 42 47 59), 0x7c8e11ae1e430857),
((.pair 4 0 32 1), 0xb),
((.pair 4 1 32 1), 0x8b)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows38OK : C6Projection.checkRows cut rows38 = true := by decide +kernel
private def rows39 : List C6Projection.Row := [((.pair 8 0 32 1), 0x13),
((.pair 8 1 32 1), 0x93),
((.pair 11 0 32 1), 0x4c018),
((.pair 16 0 32 1), 0x23),
((.pair 16 1 32 1), 0xa3),
((.pair 19 0 32 1), 0x54028),
((.pair 21 0 32 1), 0x5602c),
((.pair 21 0 37 0), 0x1982b02602c),
((.pair 21 0 55 0), 0x2b03802c),
((.pair 22 0 32 1), 0x5702e),
((.pair 25 0 32 1), 0x5a034),
((.pair 26 0 32 1), 0x5b036),
((.pair 31 0 32 1), 0x60040),
((.pair 32 1 35 0), 0x64048),
((.pair 32 1 37 0), 0x6604c),
((.pair 32 1 38 0), 0x6704e),
((.pair 32 1 41 0), 0xd4),
((.pair 32 1 42 0), 0x6b056),
((.pair 32 1 47 0), 0x70060),
((.pair 32 1 55 0), 0x70),
((.pair 32 1 59 0), 0x7c078),
((.pair 32 1 61 0), 0x7e07c),
((.pair 32 1 62 0), 0x7f07e),
((.pair 37 0 41 0), 0x3506604c),
((.pair 37 0 55 0), 0x3303804c),
((.pair 37 0 61 0), 0x1f83303e04c),
((.pair 38 0 62 0), 0x1fc3383f04e),
((.hole 5), 0x8304600c),
((.firstc false 2 5), 0x15f20d),
((.stayc false 3 1), 0x1692bf),
((.stayc false 4 1), 0x1732d3),
((.stayc false 5 1), 0x17d2e7)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows39OK : C6Projection.checkRows cut rows39 = true := by decide +kernel
private def rows40 : List C6Projection.Row := [((.stayc false 6 1), 0x1872fb),
((.hole 15), 0x88050020),
((.incc false 7 2 15), 0xc9187a21),
((.stayc false 8 2), 0x19c325),
((.stayc false 9 2), 0x1a6339),
((.stayc false 10 2), 0x1b034d),
((.hole 23), 0x8c058030),
((.incc false 11 3 23), 0xdd9b0a31),
((.stayc false 12 3), 0x1c5377),
((.hole 27), 0x8e05c038),
((.incc false 13 4 27), 0xe81c5a39),
((.stayc false 14 4), 0x1da3a1),
((.stayc false 15 4), 0x1e43b5),
((.stayc false 16 4), 0x1ee3c9),
((.hole 34), 0x91863046),
((.incc false 17 5 34), 0xfc9eea47),
((.hole 36), 0x9286504a),
((.stayc false 18 5), 0x2033f3),
((.incc false 18 6 36), 0x1021f9a4b),
((.hole 39), 0x94068050),
((.incc false 19 6 39), 0x107203a51),
((.incc false 19 7 39), 0x107a04a51),
((.hole 40), 0x94869052),
((.stayc false 20 6), 0x21841d),
((.stayc false 20 7), 0x21941f),
((.incc false 20 7 40), 0x10ca0ea53),
((.hole 43), 0x9606c058),
((.incc false 21 7 43), 0x111a18a59),
((.incc false 21 8 43), 0x112219a59),
((.stayc false 22 7), 0x22d447),
((.stayc false 22 8), 0x22e449),
((.stayc false 23 7), 0x23745b)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows40OK : C6Projection.checkRows cut rows40 = true := by decide +kernel
private def rows41 : List C6Projection.Row := [((.stayc false 23 8), 0x23845d),
((.stayc false 24 7), 0x24146f),
((.stayc false 24 8), 0x242471),
((.stayc false 25 7), 0x24b483),
((.stayc false 25 8), 0x24c485),
((.hole 53), 0x9b07606c),
((.incc false 26 8 53), 0x12b24ba6d),
((.incc false 26 9 53), 0x12ba4ca6d),
((.stayc false 27 8), 0x2604ad),
((.stayc false 27 9), 0x2614af),
((.stayc false 28 8), 0x26a4c1),
((.stayc false 28 9), 0x26b4c3),
((.stayc false 29 8), 0x2744d5),
((.stayc false 29 9), 0x2754d7),
((.hole 60), 0x9e87d07a),
((.stayc false 30 9), 0x27f4eb),
((.incc false 30 9 60), 0x13fa74a7b),
((.hole 63), 0x140100),
((.incc false 31 10 63), 0x14527fa81),
((.capc false), 0x515),
((.hole 1), 0x81042004),
((.firstc true 0 1), 0x295205),
((.hole 2), 0x81843006),
((.stayc true 1 1), 0x29f52b),
((.firstc true 1 2), 0x29f207),
((.incc true 1 2 2), 0x150295a07),
((.hole 4), 0x8284500a),
((.incc true 2 2 4), 0x15529fa0b),
((.incc true 2 3 4), 0x155aa0a0b),
((.stayc true 3 2), 0x2b4555),
((.stayc true 3 3), 0x2b5557),
((.hole 8), 0x84849012)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows41OK : C6Projection.checkRows cut rows41 = true := by decide +kernel
private def rows42 : List C6Projection.Row := [((.incc true 4 3 8), 0x15fab4a13),
((.incc true 4 4 8), 0x1602b5a13),
((.stayc true 5 3), 0x2c957f),
((.stayc true 5 4), 0x2ca581),
((.hole 13), 0x8704e01c),
((.stayc true 6 3), 0x2d3593),
((.stayc true 6 4), 0x2d4595),
((.incc true 6 4 13), 0x16a2c9a1d),
((.incc true 6 5 13), 0x16aacaa1d),
((.hole 14), 0x8784f01e),
((.stayc true 7 3), 0x2dd5a7),
((.stayc true 7 4), 0x2de5a9),
((.incc true 7 4 14), 0x16f2d3a1f),
((.stayc true 7 5), 0x2df5ab),
((.incc true 7 5 14), 0x16fad4a1f),
((.incc true 7 6 14), 0x1702d5a1f),
((.hole 16), 0x88851022),
((.incc true 8 4 16), 0x1742dda23),
((.incc true 8 5 16), 0x174adea23),
((.incc true 8 6 16), 0x1752dfa23),
((.incc true 8 7 16), 0x175ae0a23),
((.stayc true 9 4), 0x2f25d1),
((.stayc true 9 5), 0x2f35d3),
((.stayc true 9 6), 0x2f45d5),
((.stayc true 9 7), 0x2f55d7),
((.stayc true 10 4), 0x2fc5e5),
((.stayc true 10 5), 0x2fd5e7),
((.stayc true 10 6), 0x2fe5e9),
((.stayc true 10 7), 0x2ff5eb),
((.stayc true 11 4), 0x3065f9),
((.stayc true 11 5), 0x3075fb),
((.stayc true 11 6), 0x3085fd)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows42OK : C6Projection.checkRows cut rows42 = true := by decide +kernel
private def rows43 : List C6Projection.Row := [((.stayc true 11 7), 0x3095ff),
((.stayc true 12 4), 0x31060d),
((.stayc true 12 5), 0x31160f),
((.stayc true 12 6), 0x312611),
((.stayc true 12 7), 0x313613),
((.stayc true 13 4), 0x31a621),
((.stayc true 13 5), 0x31b623),
((.stayc true 13 6), 0x31c625),
((.stayc true 13 7), 0x31d627),
((.hole 28), 0x8e85d03a),
((.stayc true 14 5), 0x325637),
((.incc true 14 5 28), 0x192b1aa3b),
((.stayc true 14 6), 0x326639),
((.incc true 14 6 28), 0x19331ba3b),
((.stayc true 14 7), 0x32763b),
((.incc true 14 7 28), 0x193b1ca3b),
((.stayc true 15 5), 0x32f64b),
((.stayc true 15 6), 0x33064d),
((.stayc true 15 7), 0x33164f),
((.stayc true 16 5), 0x33965f),
((.stayc true 16 6), 0x33a661),
((.stayc true 16 7), 0x33b663),
((.stayc true 17 5), 0x343673),
((.stayc true 17 6), 0x344675),
((.stayc true 17 7), 0x345677),
((.stayc true 18 5), 0x34d687),
((.stayc true 18 6), 0x34e689),
((.stayc true 18 7), 0x34f68b),
((.stayc true 19 5), 0x35769b),
((.stayc true 19 6), 0x35869d),
((.stayc true 19 7), 0x35969f),
((.stayc true 20 5), 0x3616af)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows43OK : C6Projection.checkRows cut rows43 = true := by decide +kernel
private def rows44 : List C6Projection.Row := [((.stayc true 20 6), 0x3626b1),
((.stayc true 20 7), 0x3636b3),
((.stayc true 21 5), 0x36b6c3),
((.stayc true 21 6), 0x36c6c5),
((.stayc true 21 7), 0x36d6c7),
((.hole 44), 0x9686d05a),
((.incc true 22 6 44), 0x1bb36ba5b),
((.stayc true 22 7), 0x3776db),
((.incc true 22 7 44), 0x1bbb6ca5b),
((.stayc true 23 6), 0x3806ed),
((.stayc true 23 7), 0x3816ef),
((.hole 49), 0x99072064),
((.incc true 24 7 49), 0x1c5b80a65),
((.incc true 24 8 49), 0x1c6381a65),
((.hole 50), 0x99873066),
((.stayc true 25 8), 0x396719),
((.incc true 25 8 50), 0x1cb38ba67),
((.incc true 25 9 50), 0x1cbb8ca67),
((.hole 52), 0x9a87506a),
((.stayc true 26 9), 0x3a172f),
((.incc true 26 9 52), 0x1d0b96a6b),
((.incc true 26 10 52), 0x1d1397a6b),
((.stayc true 27 9), 0x3ab743),
((.stayc true 27 10), 0x3ac745),
((.hole 56), 0x9c879072),
((.stayc true 28 10), 0x3b6759),
((.incc true 28 10 56), 0x1db3aba73),
((.stayc true 29 10), 0x3c076d),
((.stayc true 30 10), 0x3ca781),
((.stayc true 31 10), 0x3d4795),
((.capc true), 0x7a9)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows44OK : C6Projection.checkRows cut rows44 = true := by decide +kernel
private def rows : List C6Projection.Row := (((((rows0 ++ rows1) ++ (rows2 ++ (rows3 ++ rows4))) ++ ((rows5 ++ (rows6 ++ rows7)) ++ (rows8 ++ (rows9 ++ rows10)))) ++ (((rows11 ++ rows12) ++ (rows13 ++ (rows14 ++ rows15))) ++ ((rows16 ++ (rows17 ++ rows18)) ++ (rows19 ++ (rows20 ++ rows21))))) ++ ((((rows22 ++ rows23) ++ (rows24 ++ (rows25 ++ rows26))) ++ ((rows27 ++ (rows28 ++ rows29)) ++ (rows30 ++ (rows31 ++ rows32)))) ++ (((rows33 ++ (rows34 ++ rows35)) ++ (rows36 ++ (rows37 ++ rows38))) ++ ((rows39 ++ (rows40 ++ rows41)) ++ (rows42 ++ (rows43 ++ rows44))))))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
private theorem rowsOK : C6Projection.checkRows cut rows = true := (C6Projection.checkJoin cut ((((rows0 ++ rows1) ++ (rows2 ++ (rows3 ++ rows4))) ++ ((rows5 ++ (rows6 ++ rows7)) ++ (rows8 ++ (rows9 ++ rows10)))) ++ (((rows11 ++ rows12) ++ (rows13 ++ (rows14 ++ rows15))) ++ ((rows16 ++ (rows17 ++ rows18)) ++ (rows19 ++ (rows20 ++ rows21))))) ((((rows22 ++ rows23) ++ (rows24 ++ (rows25 ++ rows26))) ++ ((rows27 ++ (rows28 ++ rows29)) ++ (rows30 ++ (rows31 ++ rows32)))) ++ (((rows33 ++ (rows34 ++ rows35)) ++ (rows36 ++ (rows37 ++ rows38))) ++ ((rows39 ++ (rows40 ++ rows41)) ++ (rows42 ++ (rows43 ++ rows44))))) (C6Projection.checkJoin cut (((rows0 ++ rows1) ++ (rows2 ++ (rows3 ++ rows4))) ++ ((rows5 ++ (rows6 ++ rows7)) ++ (rows8 ++ (rows9 ++ rows10)))) (((rows11 ++ rows12) ++ (rows13 ++ (rows14 ++ rows15))) ++ ((rows16 ++ (rows17 ++ rows18)) ++ (rows19 ++ (rows20 ++ rows21)))) (C6Projection.checkJoin cut ((rows0 ++ rows1) ++ (rows2 ++ (rows3 ++ rows4))) ((rows5 ++ (rows6 ++ rows7)) ++ (rows8 ++ (rows9 ++ rows10))) (C6Projection.checkJoin cut (rows0 ++ rows1) (rows2 ++ (rows3 ++ rows4)) (C6Projection.checkJoin cut rows0 rows1 rows0OK rows1OK) (C6Projection.checkJoin cut rows2 (rows3 ++ rows4) rows2OK (C6Projection.checkJoin cut rows3 rows4 rows3OK rows4OK))) (C6Projection.checkJoin cut (rows5 ++ (rows6 ++ rows7)) (rows8 ++ (rows9 ++ rows10)) (C6Projection.checkJoin cut rows5 (rows6 ++ rows7) rows5OK (C6Projection.checkJoin cut rows6 rows7 rows6OK rows7OK)) (C6Projection.checkJoin cut rows8 (rows9 ++ rows10) rows8OK (C6Projection.checkJoin cut rows9 rows10 rows9OK rows10OK)))) (C6Projection.checkJoin cut ((rows11 ++ rows12) ++ (rows13 ++ (rows14 ++ rows15))) ((rows16 ++ (rows17 ++ rows18)) ++ (rows19 ++ (rows20 ++ rows21))) (C6Projection.checkJoin cut (rows11 ++ rows12) (rows13 ++ (rows14 ++ rows15)) (C6Projection.checkJoin cut rows11 rows12 rows11OK rows12OK) (C6Projection.checkJoin cut rows13 (rows14 ++ rows15) rows13OK (C6Projection.checkJoin cut rows14 rows15 rows14OK rows15OK))) (C6Projection.checkJoin cut (rows16 ++ (rows17 ++ rows18)) (rows19 ++ (rows20 ++ rows21)) (C6Projection.checkJoin cut rows16 (rows17 ++ rows18) rows16OK (C6Projection.checkJoin cut rows17 rows18 rows17OK rows18OK)) (C6Projection.checkJoin cut rows19 (rows20 ++ rows21) rows19OK (C6Projection.checkJoin cut rows20 rows21 rows20OK rows21OK))))) (C6Projection.checkJoin cut (((rows22 ++ rows23) ++ (rows24 ++ (rows25 ++ rows26))) ++ ((rows27 ++ (rows28 ++ rows29)) ++ (rows30 ++ (rows31 ++ rows32)))) (((rows33 ++ (rows34 ++ rows35)) ++ (rows36 ++ (rows37 ++ rows38))) ++ ((rows39 ++ (rows40 ++ rows41)) ++ (rows42 ++ (rows43 ++ rows44)))) (C6Projection.checkJoin cut ((rows22 ++ rows23) ++ (rows24 ++ (rows25 ++ rows26))) ((rows27 ++ (rows28 ++ rows29)) ++ (rows30 ++ (rows31 ++ rows32))) (C6Projection.checkJoin cut (rows22 ++ rows23) (rows24 ++ (rows25 ++ rows26)) (C6Projection.checkJoin cut rows22 rows23 rows22OK rows23OK) (C6Projection.checkJoin cut rows24 (rows25 ++ rows26) rows24OK (C6Projection.checkJoin cut rows25 rows26 rows25OK rows26OK))) (C6Projection.checkJoin cut (rows27 ++ (rows28 ++ rows29)) (rows30 ++ (rows31 ++ rows32)) (C6Projection.checkJoin cut rows27 (rows28 ++ rows29) rows27OK (C6Projection.checkJoin cut rows28 rows29 rows28OK rows29OK)) (C6Projection.checkJoin cut rows30 (rows31 ++ rows32) rows30OK (C6Projection.checkJoin cut rows31 rows32 rows31OK rows32OK)))) (C6Projection.checkJoin cut ((rows33 ++ (rows34 ++ rows35)) ++ (rows36 ++ (rows37 ++ rows38))) ((rows39 ++ (rows40 ++ rows41)) ++ (rows42 ++ (rows43 ++ rows44))) (C6Projection.checkJoin cut (rows33 ++ (rows34 ++ rows35)) (rows36 ++ (rows37 ++ rows38)) (C6Projection.checkJoin cut rows33 (rows34 ++ rows35) rows33OK (C6Projection.checkJoin cut rows34 rows35 rows34OK rows35OK)) (C6Projection.checkJoin cut rows36 (rows37 ++ rows38) rows36OK (C6Projection.checkJoin cut rows37 rows38 rows37OK rows38OK))) (C6Projection.checkJoin cut (rows39 ++ (rows40 ++ rows41)) (rows42 ++ (rows43 ++ rows44)) (C6Projection.checkJoin cut rows39 (rows40 ++ rows41) rows39OK (C6Projection.checkJoin cut rows40 rows41 rows40OK rows41OK)) (C6Projection.checkJoin cut rows42 (rows43 ++ rows44) rows42OK (C6Projection.checkJoin cut rows43 rows44 rows43OK rows44OK))))))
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
    C6Projection.mkClaims 11 rootWords (by decide +kernel) r
  have good := ReplayFast.good4_fromStore2 (Replay.init claims)
  obtain ⟨i,hi,_⟩ := ReplayFast.finish_target 6 16 good prog cert
  simp at hi
end Case0

end C6R7Projected
open C6R7Projected
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R3_H2_R1_H1_R1.H4 := by
  intro z w d h
  obtain ⟨w',d',hs,hc,sub⟩ := C6Projection.sheetZ z w d h
  dsimp only
  intro h42 h120 h64 h97
  have m42 : Higher.Six.model (C6Projection.ofZ z) d' w' 42 = false := Bool.eq_false_iff.mpr (fun e => h42 ((C6Projection.modelSeenZ z d' w' 42 (by decide)).mp e))
  have m120 : Higher.Six.model (C6Projection.ofZ z) d' w' 120 = false := Bool.eq_false_iff.mpr (fun e => h120 ((C6Projection.modelSeenZ z d' w' 120 (by decide)).mp e))
  have m64 : Higher.Six.model (C6Projection.ofZ z) d' w' 64 = false := Bool.eq_false_iff.mpr (fun e => h64 ((C6Projection.modelSeenZ z d' w' 64 (by decide)).mp e))
  have m97 : Higher.Six.model (C6Projection.ofZ z) d' w' 97 = true := (C6Projection.modelSeenZ z d' w' 97 (by decide)).mpr h97
  apply Case0.close hs hc sub
  intro k hk
  change (0x1000000000008000000000000000100000000001000000000000000000000 : Nat).testBit k = true at hk
  rw [show (0x1000000000008000000000000000100000000001000000000000000000000 : Nat) = (2^84) ||| ((2^240) ||| ((2^128) ||| ((2^195)))) by decide +kernel] at hk
  simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
  rcases hk with rfl|rfl|rfl|rfl <;> simp [m42,m120,m64,m97]
