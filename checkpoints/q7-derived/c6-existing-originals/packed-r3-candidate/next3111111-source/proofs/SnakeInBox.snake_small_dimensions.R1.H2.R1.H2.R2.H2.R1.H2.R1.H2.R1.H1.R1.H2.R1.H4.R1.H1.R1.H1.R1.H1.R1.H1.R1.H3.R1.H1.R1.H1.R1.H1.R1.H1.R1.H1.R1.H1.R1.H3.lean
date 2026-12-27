import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
def rootWords : List Nat := [0x2,0x82,0x1a,0x9a,0x62,0xe2,0x10,0x90,0x10601c02803,0x2041081101201401802003,0x10a20c02803,0x4a03402803,0x4a05402803,0x2082102202402803004005,0x2e03c03803,0x4e03c03803,0x8e03c03803,0x4e05c03803,0x8e05c03803,0x8e09c03803,0x3204404807,0x5204404807,0x9204404807,0x3204404805,0x5204404805,0x9204404805,0x5206408809,0x9206408809,0x920a408809,0x12222408809,0x5a04406805,0x9a04406805,0x5a0740880d,0x9a0740880d,0x9a0b40880d,0x1222340880d,0x9e04407807,0x5e07c0880f,0x9e07c0880f,0x9e0bc0880f,0x12223c0880f,0x1220440780d,0x12204407809,0x1220840880f,0x12204406809,0x1220840880d,0x1220c40880d,0x12208408809,0x1220c408809,0x12214408809,0x1220c410811,0x12214410811,0x12214418811,0x2201401802002203806008,0x14224410811,0x16224418811,0x1a224428811,0x6606c09803,0x740c815,0x640a805,0xd40c815,0x2540c815,0x2540e815,0xd40a805,0x3e0640b807,0x6e07c0c817,0xae07c0c817,0x12e07c0c817,0x6e0640b807,0xae0640b807,0x12e0640b807,0xae0dc0c817,0x12e0dc0c817,0x12e15c0c817,0x22c2582b03603c05c09006,0x8b903,0x720640b815,0x4602c0380400640a008,0x4602c0380400640b008,0x4602c0380320580a008,0x4602c0380400640b014,0x4602c0200320580a008,0x4601c0200320580a008,0x2301601c0200320580a008,0xf21641c819,0x8c905,0x8c911,0x13607c0e81b,0x1360ec0e81b,0x1360ec0f81b,0x13616c0f81b,0x13616c1d81b,0x2341681d01e03806c0900a,0x13a26c0e81b,0x13e26c0f81b,0x1b626c2d81b,0x8d903,0x8d917,0x7a0740d80d,0x2382702e03c0400740a00c,0x3e06c0b80f,0x7e07c0d817,0x23c2782f03e04007c0b00e,0x8f919,0x4207c0c811,0x420740c811,0x820840c811,0xc20840c811,0xc210410811,0xc609c11803,0xc60cc11803,0x6a0b414825,0x5a0a412805,0xca0b414825,0x14a0b414825,0x6a0a412805,0xca0d414825,0x14a0d414825,0x6a0b412805,0xca0d416825,0x14a0d416825,0xca0b412805,0x2482903203405809411004,0x2482903202c05009411004,0x720d414825,0x7a0d416825,0x92903,0x6e0bc14827,0x5e0a413807,0xce0bc14827,0x14e0bc14827,0x6e0a413807,0xce0dc14827,0x14e0dc14827,0x6e0bc13807,0xce0dc17827,0x14e0dc17827,0x24c2983303605c09c11006,0x7e0dc17827,0x93903,0xd20a413825,0x2502a0340380600a412008,0x2502a0340380600a413008,0x2502a03403005209812008,0x2502a01c03005209812008,0xf21a41c829,0x94911,0x94919,0x760bc1682b,0xd60bc1682b,0x2542a83503a0580ac1100a,0x5a0ac1280d,0x7a0b41580d,0x15a0f41682b,0x7a0b41280d,0xda0f416825,0x2582b03603c0600b41200c,0x2582b03603c0600b41500c,0x2582b03603005a0a81200c,0xfa1b41e82d,0x96911,0x96919,0x96929,0x620bc15827,0x7e0bc15827,0x7e0bc1380f,0xde0fc17827,0x25c2b83703e0600bc1300e,0x25c2b83703e0600bc1500e,0x25c2b83703005e0a81300e,0x25c2b81f03005e0a81300e,0xfe1bc1f82f,0x97911,0x97919,0x97929,0x620bc16811,0x620bc14811,0x820c417811,0xe20c417811,0x620b414811,0x820c416811,0xe20c416811,0x820c414811,0xe20c414811,0xe210418811,0x760dc1a833,0xe60dc1a833,0x1660ec1a833,0x2642c83903a06c0cc11012,0x2642c83903a0680cc11012,0x99903,0xea0d412815,0x2682d03a03c0700d412014,0x2682d03a03806a0c812014,0x2682d03a03c0700d419014,0x9a919,0x9a929,0x9a92d,0x7e0dc19817,0x16e0fc1b833,0x6e0cc13817,0xee0dc19817,0x7e0dc13817,0xee0fc1b827,0xee0fc1b817,0x16e0fc1b817,0xee0dc13817,0x16e0dc13817,0x16e1dc1b817,0x26c2d83b03e0700dc13016,0x26c2d83b03e0700dc19016,0xf21dc1c837,0x9b919,0x9b929,0x9b92f,0x720dc1a819,0xf20e41b835,0x1720e41b835,0x820e41b829,0x820e41b819,0xf21041c837,0x720dc14819,0xf20e41b829,0x1720e41b829,0xf20e41b819,0x1720e41b819,0x1721e41c837,0x820e41a829,0x820e41a819,0xf21041c835,0x720d414819,0xf20e41a829,0xf20e41a819,0x820e414819,0xf21041c829,0xf21041c819,0x1721041c819,0xf20e414819,0x1721e41c829,0x1721e41c819,0x1021e420839,0x1822e420839,0x7e0f41d81b,0x7a0ec1981b,0xf60f41d81b,0x7e0ec1981b,0x7e0ec1581b,0xf60fc1d81b,0x760cc1581b,0xf60ec1981b,0x820f41d82d,0xfa1041e83b,0xfa0f41d82d,0x820f41a82d,0x820f41a81d,0xfa1041e835,0x17a1041e835,0x820f41681d,0xfa1041e82d,0x17a1041e82d,0xfa1041e81d,0x17a1f42083d,0xfa0f41a82d,0x17a0f41a82d,0xfa0f41a81d,0x17a1f41e835,0xfa0f41681d,0x17a1f41e82d,0x2782f03e03d0740d01601c,0x2782f03e04007a0e81a01c,0x2782f02003d0740d01601c,0x1021f42083d,0x1822f42083d,0x9e903,0x9e91b,0x820fc1d82f,0xfe1041f83b,0x820fc1b82f,0x820fc1b81f,0xfe1041f837,0x820fc1781f,0xfe1041f82f,0x17e1041f82f,0xfe1041f81f,0x17e1fc2083f,0x7e0ec1b82f,0xfe0fc1b82f,0xfe0fc1781f,0x17e1fc1f82f,0x27c2f83f03f0740d81701e,0x27c2f82003f0740d81701e,0x1822fc2083f,0x9f903,0x9f91b,0x1821041f83d,0x1822042083f,0x1821041e839,0x1821041e831,0x1822042083d,0x18220420831,0x18220420821,0x280300400410780e018020,0x2803004004107c0e018020,0x2803004004107c0f01c020,0x2803004004107c0f01c030,0x2803002083e0780e018020,0x2802002083e0780e018020,0xa0911,0xa0919,0xa0929,0xa092d,0x13424845,0x19424845,0x12422805,0x19426845,0x13422805,0x19422805,0x17426845,0xae13c24847,0xce13c24847,0x9e12423807,0xce15c27847,0xae13c23807,0x28c3183305609011c21006,0x28c3183304e09011c21006,0xbe15c27847,0xa3903,0x1921a424847,0x1921a424845,0x290320340580a012422008,0x290320340580a012423008,0x2903202c05009211822008,0x290320340580a012423044,0x2901a02c05009211822008,0xa4905,0xa4911,0xa4919,0xa4929,0xa492f,0xa4941,0xb613c2684b,0xd613c2684b,0xd616c2684b,0x2943283505a09812c2100a,0xda1742684b,0x2983303605c0a01342200c,0x2983303605c09a1282200c,0x2983303605c0a01342500c,0x2983303605009a1282200c,0x2983302e05009a1282200c,0x2983303605c0a013425044,0x2981b02e05009a1282200c,0xa6911,0xa6919,0xa692d,0xa692f,0xa6935,0xa6941,0xa6949,0xbe13c25847,0xde13c25847,0x9e12c2380f,0xbe13c2580f,0xde13c2580f,0xde17c27847,0xbe13c2380f,0xde13c2380f,0x29c3383705e0a013c2300e,0x29c3383705e0a013c2500e,0x29c3383705009e1282300e,0x29c3382f05009e1282300e,0x29c3383705e0a013c25046,0x29c1b82f05009e1282300e,0xa7911,0xa7919,0xa7929,0xa792f,0xa7941,0xa7949,0xa794d,0xa213c26811,0xa213c24811,0xc214427811,0xe214427811,0xa213424811,0xc214426811,0xe214426811,0xc214424811,0xe214424811,0xe218428811,0x16c2b853,0x1cc2b853,0x2a43483905a0ac14c21012,0xa9903,0xa991b,0x1d42e853,0x17429815,0x3542e853,0x1d429845,0x14c22815,0x1d429815,0x1d42e845,0x1d42e815,0x3543a85d,0x1d422815,0x35422815,0x3543a815,0x5506a0740b816022014,0x5506a0740b816029014,0x5506a0740b816029044,0x5503a05c0b014822014,0xaa919,0xaa935,0xaa949,0xaa94d,0xaa94f,0xee17c2b817,0xee15c23817,0x1ae1dc2b817,0x2ac3583b05e0b015c23016,0x2ac3583b0580ae14823016,0x2ac3583b05e0b015c29016,0xf21dc2c857,0xab919,0xab949,0xab94d,0xab94f,0x1e42c857,0x1642b819,0xc21642b819,0xf21642b819,0x1842c849,0x1e430859,0x1842c819,0x1e42c849,0x16424819,0x1e42c819,0x3643c859,0x3642c819,0xf21842c819,0xf617c2d81b,0xb614c2581b,0xf616c2981b,0x2b43683d05e0b816c2904a,0xad94d,0x1842e85b,0x1742d84d,0x1f42e85b,0xfa1742d84d,0x1842e84d,0x1f43085d,0x1842e81d,0x3743085d,0xfa1842e84d,0x1f42e84d,0x1742681d,0x3742e84d,0x1f42e81d,0x3743e85d,0xc217c2d857,0xc217c2d84f,0xc217c2b84f,0xfe1842f857,0x1be1842f857,0xfe1842f84f,0xc217c2781f,0x1be1842f84f,0xfe1842f81f,0x1be1fc3085f,0xbe16c2b84f,0xfe17c2d857,0xfe17c2b84f,0xfe17c2b81f,0x1be1fc2f857,0x1be1fc2f84f,0x1c237c3085f,0x1c220430821,0x2c0380400610b816028020,0x2c0380400610bc16028020,0x2c0380400610bc1702c020,0x2c03803085e0b816028020,0x2c0380400610bc1702c050,0x2c02003085e0b816028020,0xb0905,0xb0911,0xb0919,0xb091d,0xb091f,0xb0929,0xb092d,0xb092f,0xb0935,0xb0941,0xb0949,0xb094d,0xb094f,0xb0955,0xb0957,0x1c619c32863,0x1c61ac32863,0x1c61cc32863,0x1c61ac33863,0x1c61cc33863,0x1c61cc35863,0x2c41c8350660c818c21022,0xb1903,0xb191b,0xb192b,0xb1933,0xb193d,0xb193f,0xb194b,0xb1953,0xda1a432863,0xea1a432863,0xd219431825,0xda19431825,0x2c83903a06c0d019422024,0xee1a433863,0xee1bc33863,0xde19c31847,0xee19c31847,0xee19c31827,0xf21c434867,0xf21a433849,0xf21a433829,0xf21c434865,0xf21a432849,0xf21a432829,0xf21c434849,0xf21c434829,0x1d21e438869,0xe21a424829,0x1d21c434829,0xf21a424829,0x1d21e434849,0x1d21e434829,0x1d21a424829,0x1021e438869,0x1e23a438869,0xde1b435863,0xf61b435863,0xf61bc35863,0xde1ac3182b,0xf61ac3184b,0xf61ac3182b,0xd618c2582b,0x2d43a83d06e0d81ac2502a,0xfa1c43686b,0xe21b43584d,0xe21b43582d,0xfa1b43584d,0xfa1b43582d,0xda1ac2682d,0xe21b43284d,0xfa1c43684d,0xfa1c43682d,0x1da1f43886d,0xe21b42682d,0x1da1c43684d,0x1da1c43682d,0xfa1b42682d,0x1da1f43684d,0x1da1f43682d,0x1da1b42682d,0x1021f43886d,0x1e23b43886d,0xe21bc3584f,0xe21bc3384f,0xfe1c43784f,0xfe1c43782f,0x1de1fc3886f,0xe21bc2782f,0x1de1c43784f,0x1de1c43782f,0xfe1bc3582f,0xfe1bc3384f,0xfe1bc2782f,0x1de1fc3784f,0x1de1fc3782f,0x1021fc3886f,0x1e23bc3886f,0x1e21c436869,0x2e03c0400710d81a028030,0x2e03c0400710dc1a028030,0x2e03c0400710dc1b028030,0x2e03c03886e0d81a028030,0x2e03c0400710dc1b034030,0x2e03c0400710dc1b034050,0x2e02003886e0d81a028030,0xb8911,0xb8919,0xb891f,0xb8929,0xb892f,0xb8941,0xb8949,0xb894d,0xb894f,0xb8957,0xb8961,0xb896b,0xf61dc39863,0xee1cc31833,0xf61cc31833,0x1e43a873,0xf21d439835,0x1f43a873,0x1f43c875,0xfa1e43a835,0x1e43a865,0x1e43a835,0x3d43c875,0x1f43a835,0x3d43e875,0x1021f43c875,0xfe1e43b873,0xf21dc39857,0xf21dc39837,0xfe1e43b867,0xfe1e43b857,0xfe1e43b837,0x1ee1fc3c877,0xf21dc33857,0xf21dc2b837,0x1ee1e43b857,0x1ee1e43b837,0xee1cc2b837,0xfe1dc2b837,0x1ee1fc3b837,0x2ec3d83f0770e41982b036,0x1021fc3c877,0xbb925,0xf21dc3a869,0x1021e43b869,0xf21dc34839,0x1021e43a869,0x1021e434839,0x5e0400790e81a02c038,0x5e0400790ec1a02c038,0x5e03c8760e81a02c038,0x5e0400790ec1d02c038,0x5e0400790ec1d034038,0x5e0400790ec1d034058,0xbc911,0xbc919,0xbc929,0xbc92d,0xbc92f,0xbc935,0xbc937,0xbc941,0xbc949,0xbc94d,0xbc94f,0xbc955,0xbc957,0xbc961,0xbc965,0xbc971,0xfe1f43d873,0xfe1f43d86b,0xfe1f43d85b,0xfe1f43d83b,0x1f61fc3e87b,0xfa1ec3985b,0xfa1ec3585b,0x1f61f43d86b,0x1f61f43d85b,0x1f61f43d83b,0xfe1ec3585b,0x1f61fc3d86b,0x1021fc3e87b,0x1fa1f43683d,0x2f83f04007d0e81b02e03c,0x2f83f03e87a0e81b02e03c,0x2f83f04007d0f41d02e03c,0x2f83f04007d0f41d03603c,0x2f83f04007d0f41d03605c,0x2f82003e87a0e81b02e03c,0xbe919,0xbe929,0xbe92d,0xbe935,0xbe941,0xbe949,0xbe94d,0xbe94f,0xbe961,0xbe971,0xbe979,0xfe1ec3b86f,0xfe1ec3b85f,0xfe1ec3b83f,0x1fe1fc3d877,0xfe1ec3783f,0xfe1dc3783f,0xfe1dc2f83f,0x1fe1fc3b83f,0x2fc3f83f87a0ec1b82f03e,0x2fc3f84007f0ec1b82f03e,0x2fc3f84007f0f41b82f03e,0x2fc3f84007f0f41d82f03e,0x2fc3f84007f0f41d83703e,0x2fc3f84007f0f41d83705e,0x2fc2003f87a0ec1b82f03e,0xbf919,0xbf941,0xbf94d,0xbf94f,0xbf957,0xbf961,0xbf979,0xbf97d,0x1021fc3e879,0x1021fc3e871,0x1021fc3e861,0x1021fc3c871,0x1021fc3c861,0x1021fc3c841,0x2022043f879,0x1021fc38841,0x1021f43c871,0x1021f43c861,0x1021f43c841,0x1021f438861,0x1021f438841,0x1021f430841,0x1021e438861,0x1021e438841,0x2022043c871,0x1021e430841,0x2022043c861,0x1021c430841,0x21441803,0x21c41803,0x1922a448889,0x15a2744888d,0x19a2744888d,0x19a2b44888d,0x3305609c11a2284200c,0x15e27c4888f,0x19e27c4888f,0x19e2bc4888f,0x3385709e11e2284300e,0x12223c46811,0x12223c44811,0x14224447811,0x16224447811,0x1a224447811,0x12223444811,0x14224446811,0x16224446811,0x1a224446811,0x14224444811,0x16224444811,0x1a224444811,0x16228448811,0x1a228448811,0x1a22c448811,0x340580a012223846088,0x6a09c12a24842014,0x5a09c12a24842014,0x1ea3545a895,0x1ae2dc4f897,0x1ae27c4b817,0x1ae2dc4b817,0x6b09e12e24843016,0x5b09e12e24843016,0x1ee35c5b897,0x13e2744d81b,0x1762744d81b,0x1b62744d81b,0x17627c4d81b,0x1b627c4d81b,0x1b62ec4d81b,0x3685d09e13826c4908a,0x1ba2744d895,0x17a2744d88d,0x1ba2744d88d,0x1ba2f44e89b,0x3705e0a013a2504601c,0x1be2844f89b,0x17e27c4d897,0x17e27c4d88f,0x1be2fc4f89b,0x3785f0a013e2584701e,0x1822844f891,0x1c22844f891,0x1822844e891,0x1c22844e891,0x1c230450891,0x1c629451883,0x16a2b4548a5,0x15a2a452825,0x16a2a452825,0x16a2b452825,0x3905a0ac14a28842024,0x3905a0a814a28842024,0x390560a814a28842024,0x1722d4548a5,0x16e2bc548a7,0x15e2a453827,0x16e2a453827,0x16e2bc53827,0x3985b0ae14e28843026,0x3985b0a814e28843026,0x398570a814e28843026,0x1722dc548a7,0x1d22a4538a5,0x1d22c454829,0x3a05c0b015229044028,0x3a05c0b015229844028,0x3a0580a914c29044028,0x3a05c0b015229852028,0x2e0580a914c29044028,0x1762bc568ab,0x3a85d0ae1562884502a,0x1da2f4568ab,0x1da2f4568a5,0x1da2f45682d,0x3b05e0b015a2904602c,0x3b05e0ad1542904602c,0x3b05e0b015a2a84602c,0x3b0580ad1542904602c,0x3b05e0b015a2a85202c,0x2f0580ad1542904602c,0x1fa3b45e8ad,0x17e2bc558a7,0x1de2bc558a7,0x1de2fc578ab,0x1de2fc578a7,0x1de2fc5782f,0x3b85f0b015e2984702e,0x3b85f0b015e2a84702e,0x3b85f0b015e2a85302e,0x2f8580af1542984702e,0x1622bc56891,0x1622bc54891,0x1822c457891,0x1e22c457891,0x1622b454891,0x1822c456891,0x1e22c456891,0x1822c454891,0x1e22c454891,0x1e230458891,0x1762dc5a8b3,0x3c85d0b616628849032,0x3c85d0b416628849032,0x1722dc5a8b3,0x1ea2e45a8b3,0x1ea2e45a895,0x3d05e0b816a2904a034,0x3d05e0b51642904a034,0x3d05e0b816a2c84a034,0x3d05e0b816a2c852034,0x2f05c0b51642904a034,0x1822f45c8b5,0x17e2e45b897,0x1722dc53897,0x1722dc4b837,0x1ee2e45b837,0x17e2dc598a7,0x17e2dc59897,0x1ee2fc5b8b3,0x16e2cc53897,0x17e2dc53897,0x17e2dc4b837,0x3d85f0b71642984b036,0x3d85f0b816e2984b036,0x3d85c0b71642984b036,0x3d85f0b816e2c84b036,0x1822fc5c8b7,0x1822e45b8b5,0x1722dc5a8a9,0x1822e45b8a9,0x1822e45b839,0x1822e45a8a9,0x1822e45a839,0x1822e454839,0xc01722d854038,0xb916c2d054038,0xc01722d85a038,0x17e2f45d89b,0x17a2ec5989b,0x17a2ec5589b,0x1f62f45d89b,0x17e2ec5989b,0x17e2ec5589b,0x1f62fc5d89b,0x1822f45d8b5,0x1822f45d8ad,0x1fa3045e8bb,0x1fa2f45d8b5,0x1fa2f45d8ad,0x1822f45a8ad,0x1822f45a89d,0x1fa3045e8b5,0x1822f45a83d,0x1822f45689d,0x1fa3045e8ad,0x1822f45683d,0x1fa3045e89d,0x1fa3045e83d,0x1fa2f45a8ad,0x1fa2f45a89d,0x1fa2f45a83d,0x1fa2f45683d,0x3f05e8ba1682b04e03c,0x2023f4608bd,0x1822fc5d8b7,0x1822fc5d8af,0x1fe3045f8bb,0x1822fc5b8af,0x1822fc5b89f,0x1fe3045f8b7,0x1822fc5789f,0x1fe3045f8af,0x1822fc5783f,0x1fe3045f89f,0x1fe3045f83f,0x1fe2fc5d8b7,0x1fe2fc5d8af,0x1fe2fc5b8af,0x1fe2fc5b89f,0x1fe2fc5b83f,0x1fe2fc5783f,0x1fe2fc4f83f,0x2023fc608bf,0x1822fc5c841,0x1822fc50841,0x1822f45c841,0x1822f458841,0x1822e458841,0x1822e450841,0x2023045c841,0x400608bc1702c050040,0x400608be1702c050040,0x400608be1782c050040,0x400608be1782e050040,0x400608be1782e058040,0x3045f0bc1702c050040,0x400608be1782e0580a0,0x38c62883,0x38c63883,0x38c65883,0x38c69883,0x38c41843,0x1b234464849,0x1d234464849,0x1d236464849,0x1b232444849,0x3a06c0c918c31044048,0x3a0680c918c31044048,0x360680c918c31044048,0x3a06c0d019231862048,0x3a06c0d019231862088,0x1c2364688c9,0x1b633c668cb,0x1da3746684d,0x3b06e0cd1943104604c,0x3b0680cd1943104604c,0x370680cd1943104604c,0x3b06e0d019a3286204c,0x1fa3b46e8cd,0x3b86f0cf1943184704e,0x3b8680cf1943184704e,0x378680cf1943184704e,0x3b86f0d019e3286304e,0x1a233c66891,0x1a233c64891,0x1c234467891,0x1e234467891,0x1a233464891,0x1c234466891,0x1e234466891,0x1c234464891,0x1e234464891,0x1e238468891,0x1b635c6a8d3,0x3746c8d5,0x3d46c8d5,0x3d46e8d5,0x1c23746c8d5,0x1ee37c6c8d7,0x1be3646b897,0x1be3646b857,0x1ee3646b897,0x1ee3646b857,0x1b235c4b857,0x1ee37c6b857,0x1be35c4b857,0x3d86f0d71a43184b056,0x3d86c0d71a43184b056,0x3786c0d71a43184b056,0x3d86f0d81ae34863056,0x1c237c6c8d7,0x1fe3dc6f8d7,0x1c23646b8d5,0x1b235c6a8c9,0x1c23646b8c9,0x1c23646a8c9,0x1c236464859,0xe01b235064058,0xe01b235864058,0xd91ac35064058,0xe01b23586a058,0x1be3746d89b,0x1f63746d89b,0x1f637c6d89b,0x3e86f0dc1b63486505a,0x1c23746d8cd,0x1fa3846e8db,0x1ba36c6a8cd,0x1fa3746d8d5,0x1fa3746d8cd,0x1c23746a8cd,0x1fa3846e8d5,0x1c23746a89d,0x1fa3846e8cd,0x1c23746689d,0x1c23746685d,0x1fa3846e89d,0x1fa3846e85d,0x1fa3746a8cd,0x1fa3746689d,0x3f0700dd1a83304e05c,0x3f06e8da1a83304e05c,0x3f0700dd1b43504e05c,0x3806e8da1a83304e05c,0x3f0700dd1b43506605c,0x1c237c6d8d7,0x1c237c6d8cf,0x1fe3846f8db,0x1c237c6d85f,0x1c237c6b8cf,0x1fe3846f8d7,0x1c237c6b89f,0x1c237c6b85f,0x1fe3846f8cf,0x1c237c6789f,0x1c237c6785f,0x1fe3846f89f,0x1fe3846f85f,0x1be36c6b8cf,0x1fe37c6d8d7,0x1fe37c6b8cf,0x1be35c6789f,0x1fe37c6b89f,0x1fe37c6b85f,0x1fe37c6785f,0x3f86f8da1ac3384f05e,0x3f8700df1b43584f05e,0x1c237c6e8d9,0x1c237c6e861,0x1c237c6c8a1,0x1c237c6c861,0x1c23746c8d1,0x1c23746c861,0x2023846c8d1,0x1c236468861,0x400708dc1b034050060,0x400708de1b034050060,0x400708de1b834050060,0x400708de1b836050060,0x400708de1b836068060,0x39471863,0x39c71863,0x3ac71863,0x3cc71863,0x1de39c718a7,0x1e23a4648a9,0x1e23a464869,0x1e23a454869,0x748e61c832054068,0x780e91cc39054068,0x780e91cc39064068,0x1de3ac718ab,0x1fa3c4768cd,0x1fa3c4768ad,0x1fa3c47686d,0x1e23b4668ad,0x1e23b46686d,0x1e23b45686d,0x1fa3b4668ad,0x1fa3b46686d,0x1fa3b45686d,0x3f0768ea1c83305606c,0x3c0768ea1c83305606c,0x3f0780ed1d43905606c,0x3f0780ed1d43906606c,0x2023f4788ed,0x1fe3c4778cf,0x1fe3c4778af,0x1fe3c47786f,0x1e23bc678af,0x1e23bc5786f,0x1fe3bc6786f,0x3f8778ea1cc3385706e,0x3f8780ef1d43985706e,0x3f8780ef1d43986706e,0x2023fc788ef,0x1e23bc768e9,0x2023c4778ed,0x2023c4778e9,0x1e23bc74871,0x1e23bc68871,0x2023c4768e9,0x1e23b474871,0x1e23a468871,0x2023c468871,0x400788ec1d034058070,0x400788ee1d034058070,0x400788ee1d834058070,0x3c4770ec1d034058070,0x400788ee1d83a058070,0x400788ee1d83a068070,0x400788ee1d83a0680b0,0x1ea3cc718b3,0x1fa3d46a8b5,0x1fa3d45a875,0x7a8f21c83505a074,0x7e0f51e43906a074,0x1fe3dc6b8b7,0x1fe3dc6b877,0x1fe3dc5b877,0x7b8f21cc3585b076,0x7f0f71e43985b076,0x7f0f71e43986b076,0x1fe3f47d8db,0x1fe3f47d8bb,0x1fe3f47d87b,0x3f87d8f21d43685d07a,0x3f07d8f21d43685d07a,0x3f87e0fb1e43a85d07a,0x2023fc7e8fb,0x1fa3ec768bd,0x1fa3ec6e8bd,0x1fa3d4768dd,0x1fa3d4768bd,0x1fa3d47687d,0x1fa3b46e8bd,0x1fa3b46e87d,0x1fa3b45e87d,0x4007e8f41d83705e07c,0x4007e8fa1d83705e07c,0x4007e8fa1e83705e07c,0x4007e8fa1e83b05e07c,0x1fe3ec778df,0x1fe3ec778bf,0x1fe3ec7787f,0x1fe3dc778df,0x1fe3dc778bf,0x1fe3dc5f87f,0x1fe3bc6f8bf,0x1fe3bc6f87f,0x1fe3bc5f87f,0x1fe37c5f87f,0x3fc7d0f61dc3785f07e,0x4007f8f61dc3785f07e,0x4007f8fa1ec3785f07e,0x4007f8fa1ec3b85f07e,0x2023fc7e8f1,0x2023fc7e8e1,0x2023fc7e8c1,0x2023fc788e1,0x2023fc788c1,0x2023fc78881,0x2023fc708c1,0x2023fc60881,0x2023f4788e1,0x2023f4788c1,0x2023f4708c1,0x2023c4708c1,0x2023c470881,0x2023c460881,0x20238460881,0x808fe1f838060080,0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83ac750e91ce398728e41c6388700df1bc3706d8da1b235c6b0d51a6348660cb194,0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83ac750e91ce398728e41c6388700df1bc3706d8da1ae3586a8d41a6348660cb194,0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83a8748e71cc394720e31c43806f8de1b836c6d0d91ae3586a8d41a6348660cb194,0x800ff1fc3f47e0fb1f43e07b8f61e83c0770ec1d63a8748e71cc394720e31c43806f8de1b836c6d0d91ae3586a8d41a6348660cb194,0xca814,0xca894,0xcb896,0x199,0xd28a4,0xd38a6,0xd4828,0xd48a8,0xd58aa,0xd682c,0xd68ac,0xd782e,0xd78ae,0xd9832,0xd98b2,0xda834,0xda8b4,0xdb836,0xdb8b6,0xdc838,0xde83c,0xde8bc,0xdf83e,0xdf8be,0xe0840,0xe28c4,0xe38c6,0xe4848,0xe48c8,0xe58ca,0xe684c,0xe68cc,0xe78ce,0xe98d2,0xea8d4,0xeb8d6,0xec858,0xee85c,0xee8dc,0xef85e,0xef8de,0xf0860,0xf4868,0xf48e8,0xf686c,0xf68ec,0xf786e,0xf8870,0xfa874,0xfb876,0x1f9,0xfd87a,0xfd8fa,0xfe87c,0xfe8fc,0xff87e,0xff8fe,0x100900,0x708c112e18420817,0x7e8c114a1f420825,0xf11aa29c38827,0x648c115212420829,0x668c115213420829,0xd51822a420829,0x708c115218420829,0x7a8c11521d420829,0x788c91521c424829,0xf11aa2a438829,0x7e8c11561f42082b,0x708c116618420833,0x7f8c11661fc20833,0x7d8cd1661ec26833,0x708c116e18420837,0x668c918213424841,0xd519230424841,0x6e8c918217424841,0x708c918218424841,0x788c91821c424841,0x7e8c91821f424841,0x708cd18218426841,0xe11aa30430841,0xf11aa30438841,0x788e11821c430841,0x7b8e11821dc30841,0x7b8f11821dc38841,0x7d8f11821ec38841,0x7f8f11821fc38841,0xb,0x8b,0x13,0x93,0x18,0x23,0xa3,0x54028,0x1902a024028,0x2a03c028,0x1682b01a02c,0x5602c,0x1982b02602c,0x1e02b03802c,0x5702e,0x5a034,0x5b036,0x60040,0x64048,0x6604c,0x6704e,0x6b056,0x70060,0x78070,0x78,0x7e07c,0x7f07e,0x3203c048,0x1e03303804c,0x1ac3382b04e,0x1e038038060,0x82044008,0x155209,0x8304600c,0x15f2ab,0x15f20d,0x1692bf,0x8504a014,0x1732d3,0xba169a15,0x17d2e7,0x17e2e9,0x1872fb,0x1882fd,0x88050020,0x192311,0xc9187a21,0x19c325,0x1a6339,0x1b034d,0x8c058030,0xdd9b0a31,0x1c5377,0x8e05c038,0xe81c5a39,0x1da3a1,0x1e43b5,0x91062044,0xf79e4a45,0x91863046,0x1f93df,0xfd1efa47,0x9286504a,0x2043f5,0x1021f9a4b,0x1029faa4b,0x94068050,0x107a04a51,0x108205a51,0x94869052,0x21941f,0x10da10a53,0x223433,0x225437,0x9706e05c,0x117223a5d,0x22f44b,0x23845d,0x23945f,0x242471,0x243473,0x24c485,0x24d487,0x256499,0x25749b,0x2604ad,0x2614af,0x9d07a074,0x26b4c3,0x135a60a75,0x2754d7,0x27f4eb,0xa0080080,0x14527fa81,0x515,0x81042004,0x295205,0x81843006,0x29f52b,0x29f207,0x150295a07,0x8284500a,0x15529fa0b,0x155aa0a0b,0x2b4555,0x2b5557,0x84849012,0x15fab4a13,0x1602b5a13,0x2c957f,0x2ca581,0x8704e01c,0x2d3593,0x2d4595,0x16a2c9a1d,0x16aacaa1d,0x8784f01e,0x2dd5a7,0x2de5a9,0x16f2d3a1f,0x2df5ab,0x16fad4a1f,0x1702d5a1f,0x88851022,0x1742dda23,0x174adea23,0x1752dfa23,0x175ae0a23,0x2f25d1,0x2f35d3,0x2f45d5,0x2f55d7,0x2fc5e5,0x2fd5e7,0x2fe5e9,0x2ff5eb,0x3065f9,0x3075fb,0x3085fd,0x3095ff,0x31060d,0x31160f,0x312611,0x313613,0x31a621,0x31b623,0x31c625,0x31d627,0x8e85d03a,0x192b1aa3b,0x326639,0x19331ba3b,0x32763b,0x193b1ca3b,0x32f64b,0x33064d,0x33164f,0x33965f,0x33a661,0x33b663,0x343673,0x344675,0x345677,0x34d687,0x34e689,0x34f68b,0x35769b,0x35869d,0x35969f,0x3616af,0x3626b1,0x3636b3,0x36b6c3,0x36c6c5,0x36d6c7,0x9686d05a,0x3766d9,0x1bb36ba5b,0x3776db,0x1bbb6ca5b,0x3806ed,0x3816ef,0x99072064,0x38b703,0x1c5b80a65,0x1c6381a65,0x99873066,0x396719,0x1cb38ba67,0x1cbb8ca67,0x9a87506a,0x3a172f,0x1d0b96a6b,0x1d1397a6b,0x3ab743,0x3ac745,0x9c879072,0x3b6759,0x1db3aba73,0x3c076d,0x3ca781,0x3d4795,0x7a9]
def store : Replay.Store := C6Projection.mkStore 11 rootWords
def prog : ReplayFast.Prog := (.seq ((.seq ((.seq ((.seq (ReplayFast.packedGroup 6 0x1f363e287cd0f8d11a643e887f08d1220e441846988d2118422f8a0488d3281c2348a2497b706e427084fe977b1d4c3aa86fb17792f6623a849097af12c42474bd58a460f125e9c22f04b9100620083f097a3130c0c04bcf87360ef25e6c88b11792f2e40a860a9793204c3054bc7846609721fcc3f907e12f1638282470ebd2f0e3828bc18ebe2efe3918bbd8e62182a5ddc7eb1773205442846ef8c3a1bbc003860a9453223c45949318b7216d44988a28976f11e40a74bb58ea61d0c3ae4bb3894a124254bc7390d052a4e54b8a92818f02ec0634bb18e0a2e725d7c4b107752e6e314892b17352eb643888b097571c2c5ce4b7992562de22c5c2df0b1615e25d4c06300be0eec29184fe8c8b04443224ba7896212425d2c68d0c66197a5d1c72d0d052e86253848e8c8b19145044b9f8d2e24a43a94b9d8c5224ac3a94b9b900221325ccc69510ca19621e6c7050ebd031e06383cd07752e5e3948754972b0e6c16f4b938d2a218432c4b9192322142323c64714192e3e1098544971b1c043a94b8b916e22744584b899052213a444c8b3111222da5c3c0e70062046a5c2c8110c152e0e06f81388187030c05c4b818056040408e4b7f81fe04725bec91d16f7206c4274b798fea21325bbc45909351fbe3d487ef11aa1f9a436c86d07e12dce23982ff09212dbe1df8aa98b1e15e233bc6710cee19d23f2c7e516f1215e42b8b6e954f2aa455348bf884a10c445845ff812617fa436c3f30025217e294852b07e121761ce84d90af10dbe06b836f0779216e5098a030f2a21662e2878490af2dcc5bb87e596f62df45c08b7e801722fc00547e390da002a3f0c85f00150026005885d00111e9e005885b00111e96005885900111e8e00588570011001e3f280068f431f8c003479f8fc2001a007c7a7001d1e763d2800e8f371e8c00747998f42003a3cbc79f001d1e563ce800e8ed31e6c00747678f32003a3b2c797001d1d8e3ca800e8007002c3b480028ec3002c3b380028deb002c3b280028de7002c3b180028de3002c3b080028ddf1bd400346ed8de6001a375c6f1000d1ba637780068d3b1bb4003469b8dd6001a34cc6e9000d1a5e34e800e8d2b1a6c00746938d32003a348c697001d1a3e34a800e8d1b1a4c007468b8d22003a318c68f001d18be346800e8c5b1a2c007462b800618c400546298c5e003a313c62d001d188e315800e8c4318a4007461f8c4e003a30ec623000d186631080068c2f187c00346158c3a001a309c619000d184630b80068c1f1854003460d8c26001a305c611000d0016003860f00091826003860d0009181e003860b000918160038609000917c60038607000917be0038605000917b62f8800e801b003c2f7800c8bd7003c2f6800c8bd3003c2f5800c8bcf003c2f4800c8bcb003c2f3800c8bc7003c2f2800c8bc3003c2f1800c8bbf003c2f0800c8bbb003c2ef800c8bb7003c2ee800c8bb3003c2ed800c8baf003c2ec800c8bab003c2eb800c8ba7003c2ea800c8b9f003c2e9800c8b9b173c00745cb8b9a003a2e3c5cb001d17162e3800e8b87171400745c18b86003a2dfc5c1001d000600185bf000116f600185bd000112e625c8008896f12dc00444b5896a0022222c4450011110e221800888831104004443f887e002221ec43d001110ee21d8008887310e40044415882a0022209c413001110462088008881f103c004440d881a0022204c4090011101e2038008880b10140044403880600221f8c3f100110fbe00483ef00150fb600483ed00150fae00483eb00150fa600483e900150f9e00483e700150f9600483e500150dd61ba800486e70dcc002437186e20012185c30b00190c26184800c860f0c1c0064305860a0032181c30300190c06180800c85ff0bfc00642fd85fa003217dc2fb00190be617c800c83e707cc00241f183e200120f7c1ef000907b60f6800483d707ac00241e983d200120f3c1e7000907960f2800482e305c4006416f82de00320b6c16d001905ae0b5800c82d305a4006416782ce00320b2c1650019058e0b1800c82c30584006415f82be003206ec00101ba002206dc00101b6002206cc0d90019035e06b800c81ab035400640d381a60032068c0d10019032e06580048193032400240c5818a001205fc005017e001a05ec005017a001a05dc0050176001a05cc0b9000902de00280b7000d02d600280b5000d02ce00280b3000d02c600280b1000d02be00280af000d01ce0028073000101c60068071001d01be006806f001d01b6006806d001d01ae035800c80d30034034800e80cf0034033800e80cb0034032800e80c70034031800e80c30034030800e80bf003402f800e80bb003402e800e80b7003402d800e80b3003402c800e80af003402b800e80ab003402a800e80a70034029800e80a30034028800e809f013c006404d809a0032025c04b00190126024800c808f0034023800e808b0114006404380860032020c041001900fe01f800c807b00f4006403b801a00ec00740398072003201bc037001900d601a800c806700cc006403180620032017c02f001900b6016800c805700ac006402980520032013c0270001009601280008047008c00040218042000200fc01f0001007600e8000803300640004017802e000200ac001002a000a009c0130001004600080110005) ((.seq (ReplayFast.packedGroup 6 0x15123e6c7cd142d237e29888de9127224c2438a0899ef284c43a878299eb18646384c5998ee22f445c879918b133ce63b86f50de2116422b88ad19e3280c42c8a1299df156c2a24ced845e08ac6618a2114121a2c6194ceb911a22ca5e0c47308ea332a3c4ca1b0f12123c037817102d62ed43858a028f13246c50d89f313de11a43c4878308ba280c38588f511aa1a3c5e047838dea1bc43c14bbd92362ef216cc30b0a32148c29383bb0786017c032829505b21242674c1391405339e1ce83c28f131bd4378845708b61e0e50987830bc21e22326c10b0c99338637a86f319c133963478a0299b7336c50d4ce38bc231ba670c47308ee33763c68a1499b733742484cd78f361d9c66d4427884e335a66fc815104e2efc651875699bb286c37a86f316e611d463dc477142a28243b38c7a87d30fa42708a1699b72fd450a4c9382ce046a1cfc39f0dea1bcc1ce839b1925336650e886319af108c63e4cd5845e15e2215c78f142910a6214842b18f92fd65fa8a1099a71d8c3c385cf0f21334663a8a14999f0ef41f18346999b235c47b4ccb991e2822664c5b70775324e6498a20991f323c50a4cb98d2e286c34989fb197210ac219c4331421331e46a88f6998b283c4f989ef177e283c4f989ef0eaa1d6c37b8c2e998708bc1158a21198322345044cbf8cc2182a10fc263043e097265ec0ff034532ee13e804f05bd32e6349869713f610a450d4cb7941618cc4fd4cb58ece248c659c82110a132c6293849a995f01145014c718dea1bcc6384b8d8dba2e32656c88d1865323e4488c8e99571c043ae4ca9808a04e2267c4ff099e140234cc7530d321d52653ca110de61bc4430879d0ee9329644a878c994727cc4f78c049943283c4f989ef0eb61d4c3118bbe8223282400087a513f204443254bb794121b260b28bb68c2f185c3644c9f855621b264eca1b116622e43cc8a13056611944398a1e9937284c3cc86f50de2114443b8859140532663198a02992f1c2c3ab40f781e203da64aca1f14361e9c3d188b9116631dc3cc888098ff1e6443a88b68f27245c63f478d8f2617643c6482f8dea1bcc50a882f1921324e50a8c9191161da43c94c8f8dea1bcc50a876918f532362e987908eef1bcc378877690c728742138a1b085f218c432842e8eef01c418387771421322e218865a8fdf02fc41687ee99131b74380875e990332045074c87840a05a412d4c85923e320e396875e9903058c115825c98ff21c445c4c7d8de61bc43b98a1098f717343c74c798ed2224445a4c7790ee1194509469993e627bc34c8c6698eb1bd4378845708b2116c5098a030ec62162616c6930d1e27ec50180df18590c4e189801298e31e4450a47798cb227ea3b9c7730bce1de2364c6c918e131ce50886f30de200342f2877698e300044f9860098df1bd43788a130f2e1e1a636c787142531ae22c848e98d3195c4fd4c678c3a182a632c5df0f09318e1d2839b0f9131862ed878698bf0e6c1e04c5d9412316e4fd8b7f82c22dfa2acc5590a89316622b8a1298af19ac5014c5593e627bc629c7210e56182a242c483090a282434588b298a3283c4968754989f0d7460e48558b7e1dda429c8550bd6214a626c06d0135312e5b98a1a87d31d8437984db09c213941f48a2096e318a4496800f109d1806048860087d3206c3e443e787ca0f9c1f48b6116d22dd45b28b6d0fcb1f945b849158eaa24544888007185d2fce1808bf2989300b41408294983b13840478c1d09fd2c5e1a1834105bd2c3658a8b171619311e21184270ee917de35885f70d6519c6338869d0cd53116310882710a10d6e06b835a988711d42cb849298831d9c410885497a3073c5e84c3f839e30f626384fc8873123c21c8490987705c42d182648913123c2448494987312ac25482b300b20a4a060c0b90182004a61bc5290a5614b429783f587e20fd405c4c35801e24b44594c33801e24744594c31804a21b25bec1ff01b215142b083ba84c3245c43888b484bf097c032826094471bdc381860a93ff1a3c49589fd8e161d7a31dc00f16f918d627084d9141a1ca45104433801a179421940f18c6a03c4501462b8bc2176c219c6f10de61dd2218c62b1406282c078863a885f10c44fe842f13fd10c62188433144530be30f86230c1530b60b78429023530ae21288bf113a22da614c0d706c6309e03c809a984b09f416f4bb3976e11e45d94c23906e20841de4c21898213f260fc8cb09fd3076285809c851b0a340094c1b8fd21fec5df4b7b8fa62dea60cc4fd182f149c2474c15809e053a609c11d1823143427e4c0f86be2fca606c293059a0aca1adc35b011e02725dbc04f176d302e3828a0a981320844274c0789460472602c6fb0e1e182a601c38509821512600c697123e1d525ffc8710d2222fa461c8c309f92ff62db80d902da07541324bfb87160c0c1dd4bf988c62fde102854497eb09f414a4bf384de0a4a5f8c59d07420f121dfc3bf00ce0f0a08ac11502a52fbe46b860a97db1d5434c875297d70aac15b4be981ae0e0c03c83c10796026a5f3c0bf0fcd2f965658ad515be2b42092c12500d52f8e38f87270c152f86476885097bf01e406f809b028604e2503ca0701352f7606f8a258302062408d4a07830e0602502c07b0be5113622683d3096204f421f849290ff23e447b878b1105) (ReplayFast.packedGroup 6 0x2d82544ca8916b1215e42b8b58951b2a345ac4ac395862d62542ca8515c52a0e5418ae294ff29fc5714a7d94fa2b8a53dca7b15a929ce5398ad4958f2b6c56a4a7b94f62b2a53cca79159529d653a8aca95432a8458a4a9d953a2c5255ecabd16952ae655c8b4a95132db45444ac596da2d92561cb5d16a92afe5a88b48957b2d4c5a34abb969a2d1a55ccb4f16892ad65a18b3c95672d0459d4ab1967e2ce2557cb3716612ab659a8b2e95572ccc5964aa796562c92552cb2916452a8e5938b2095432c7c5884a9f96322c4254ecb1b161d2a665898b0a952b2c1c57f4a91960a2bf2547cb0315f52a2e5808af8950f2bd45764a8595e62baa541caf115d129fe5778ae694fb2b9456b4a7b95c22b4a53ccadd15a529d656c8ad094e72b7c5674a6f95b22b3a536cac7158529065438a4094d72a1c5534a6795422a7a532caa11539298654c8a94947f2a4451f4a3d951e28f252eca8514fd296e5418a7c94b329ec53a4a5594f229ca529ca6f14cd293e5358a66949b29b45324a4b94c22972524ca5b14b1291e52a8a529477293c5264a399496292251aca4b148d28ce5198a3a946328c451c4a2b946a28aa517ca35145d215e42b8a8a951b2dac545cb6716bd2a265b18b5e94872b245628a42950f2af455c4a43954a2ab45554a4195622aaa516ca2d154528fe5468a88947b2a2c5434a33948628fa518ca41147928ae5188a2a945f28cc5174aad956a2aba553cab3155d2a9655f8aba945b2a9c5524a2b945a28aa555caad15552eee48c8bba98eb1a5c6424c4b8c5232d25bec76719651df650e8d9114360c2c1b08a1f070a036426085ad02e21df41dd85610a4612c46258a1110b62df42a2848f141608144318425140627ec36e85bf1add312e50f84c1143616b42118d8f09fa31d422d81b903aa28542ec8a0d189627ea6c8ca1d0efa2862652cba513f51df62e28a1b143e363437986f11b1e2844327877d194a362e2128c470b7e27ea652ca1b143e36342e28d8f0c9e28444fa81d70fae13042d681710dea1bcc6c584fd05fe149c50a8ca5092d363e26083650612108c6c545c59436287c6c687a70f460e341ca8a1318de1e0c2e288849b1b115c22d87971425362e2d68171091e158c293854504a213f26c4c1b706b5361e394872d02230444506480f94221e546a94807900e18144074d858e02346a678c7011405116e37a86f108b6115c22c8cf09b0727ec394872d1b03283450481b518b535fe06a89f49afb1d5c38881389af721c4335429f853e01aa6bcca1310de1e0a133c26700d535de63b8875056535d639e86cc99231bd43798a15104232426b9c5cf0f1d33e64fa81d103ae282c382875a87170e2c67c4d718d7e1aca46fca21143e1e9c00488de8d9f04143674d6f8c6631a26b6c9fb0f4616f42f585e70ebe195c6b5c70b086135a637a86f30de201c418382fd0606284450a8a130f061e1c2e7862b113e1e3a2c5ca0914420ecc4098a1504fa0bec241804f0b15359e2e78c7085d70bac0354d6593e627bc4288c451795358e6ac83bf05fa0ea46384d6181ae28626afcd0f140535762e78784812b283450b85fd13ee000c4f689f101292f1e0b18bc69ab7058c5044d59877628626a6c56b0a0518f648b88711a990fce50b88c90ec21bcc2fc88330f8502064fb800313da27c431e8c3707e602040094b938b7e2e4a653cca71421355e2e986829aab2824027848302c608cc0a74d538de61bc43ba8a109aa3090c124c2490025353e3218649023a27ea6a6c8d70dfe23e2654c4631951352e2df86f30de221843bd4d498bd617546a3c6f50de628546a2c88b0f1d217e03786970d16217c12e4d43986e16026a0c7070eb534fe37a86f31126120c66e4d3d8a5a152269dca1504fa285a42fc233141118f64fb800310bd03ae4fd8a0b0f4616f44fc80eb0c7910de21b86f30de2108c2128a1113f61e742df877482ff27d40ef86d50db2026c50589fb02de05fa69cc729180102560098097012934de27e8d358a16026a0bfc6d9143a13f40bf8d32994f16fc6534d33823627ea698c03b006e00d465389fa9a27344c5054d2f8f0a284a42ec85d0af20ecc4284d2d8002285c4fa89f30bfd34ae50a88210f1934a62c885789a4f283c3aa8759185a1c145054d2593f6324c5014cb783a2076c65b4d238c861c943664d21942a286c37a86f30922336c6528a209a3f283c36d81d103b6282c4fd8693176134760e884fc9a3718cc3354d1989be3462652c82119493466269886c9a2f176c3354d15809e2822689c2050416280c31986aa9a2317343414d0f8c661c043554d0d8c661c4c3554d0b8bfa0252684ca0f0daa01bc0b7816b02ca27ec5018a090c861c946844c43941205946214d098e022e942f1875c90b71bd4378845708b6116442d4c7b8c92047242ac47508e631ea327ca1b19b21e8c3d286f30de2284463e879b10aa21a2082ca0913f600043d289f9020a193a625ca19143605c406c83bb09621244625847b08f22884683ca0919a31ce4668468588f611e450486610d0934164f989ef17c533463218682891312246258cd08f9b1d8437987cc8c9b27ec00087a513f21932649c0df1925337e50789f313de337a3c9c88d0f25340e62d8cca9a030aa415b4cff90e2280a67ec7610de61f2450b4cfb94161c145cf4cf988c6))))) ((.seq (ReplayFast.packedGroup 6 0x20146ac8bc30a461d224dfc9fb1436286418580d9143a0d842d984b3123605c41c18d590a4612c4247845d137d1d1e0bf8a11143628742d984b30de61bc432786290f360dac3e98a1713ea075c06a8d8b13ea246c6278a0d0e521d7c3828ab7141505fe50d8a1d0b6612cc0b8842306ca0c240bf8a1901b21d1c0f18789153629a46ac83890f060fec247849f0a4e13f4192809b13e929a64fd83cb0a460f44567474782fe286406c8a1b143a16cc25981710dea1bc43a381d514d217742f58a9b1583284c3c5c7850f161e1a534c74702fe286406c8a1b061228741b284230b6612cc48d817115822b243af87330e5a1ca45048a0d01fe29a43c183fb091e12c425286c914a929a650c80d9070629a46ac89b907a2071a560ca1d0e8e07544f9817f1432036450d830906ca108c2d984b3123605c44f783891ab2148c1e884b1187e13f40e3848f141613044e089b907f61c1447c8a690ebe1e845098a5b900a2efa3a3c17f1432036450d8a1d0b6612cc48d81710dea1bc45608a5b0bba17ac3a38cf918da2a6e4fa8a1914360c241b2842313ee000c4f689f1070609bc6ac83cb0a460f6c258809b013a13fc27e829b092210e403b840f098a12ec6184a5b958205fc50c80d914360c2450e8365084616cc25981710f461e9454d878314c60fec247852709620ef452d8a55074a285c56583cd10d61dbc67e8c1f119206e45064acb94261bd437885e718c12a6e0bf8a1901b2286c1848a1d06ca108c2d984b302e20e0c6ac852309622a6c2474ac182fe286406c8a1b061228741b284230b6612cc48d817113ee000c4f689f1071235641e5852307b612c4247849108722b043a389f519f2026c04e84ff09fa01dc20784c509760ca4436802505352b061b289f3143203642d98309071235642918423123627bc54d8a13100a1fc45df8bc319f21d2254dc9fb143203641848365084616cc48d8a6908ba16fc4dfca030e161d7c3948d87141a2e940dc8749987a282a0bfca1b061228741b284230b6612cc0b886f50de205fc06c89d70e92078c3c489fb15a22fcc1498295142618ac3cb87f907f61e1c24780470a4e12c403584fd14aa0b6c19183c48f13078c36e89f51416131c54d89328e931e943d18a1b143a108c0bf89d710d618a418483650b6612cc0b88a710c8a128c2548bf318de298c2ed83cd137e071a1e6c91b0f4616f44fd865918d2361c1e684308c8b18a448d8a1b092234843c484790e1e320c504417f8c5228741b28a1b084616cc259891b02e22b040ea8acb0e92191456a8ad702fe03544fa4ad794360c241b28423142618ac637879707f6170c2478d650a4e235c27e84c1099223da56ac1d50dba27d450580d515a730fc03c8d348c8b286c0b884b3143a16cc5608acb03aa0d94211891b0ff2284c322817f01aa27d20bfc26f0c52286c184836508462b445f9829b0f3605fc427881b104234ea0bfca1b06120d9421187d313ea285c13e8c4f1a42283424f8527094605fa568c2a10a320a8c567c4ff187e047450586d513ea28340ce809c8c8b26e436e8bf313ea282c1508644959718a450d83090846246c5388c4b142a2b243af87330e5a1ca45048a0d01fe2eca564ca1b06120d94211870f0e0a1e245058527187d2b0650e83651436108c2d989fb1502078c36e89f51416035455bc079098e34da54dc50b09f92a064fd862914360c2450e8365084616cc259891b02e229c46258a150b5a1cb43948d871412283423c84910a4e1bec5ed8659142e179c53bc81b10a11bee3d187a510d61e6c3b7884c8b5b18a448d87a30f4a16b43af886b0df61c3c3cd8d6494e318a450d830906ca108c48d89f313de1fac3fc87ff0c8e2f0c5098cf913ff27fc5058a03098e117460c41c79236071a534c38317e60f6c6ac4a5b9ab2296c1de4a63942621ec3c14a5f8e521d7a52dc3830736295252cc7651429071e6c181c70ebd295e50186331415071e382870b1416280c0e38c9294ab284c37a86f30de228546118cd29267072461449318e0a35aa3bec0450565193637a86f31a55191e4f989ef0fd61ffc5df464581aa309a315ca130ff21e0a2d6ca190c52246c3af86fb0e1e1c146b68d648a4b285c284c0d5011e06dc04e44b39436287c2d681710f4e1e8c37a86f10efa00342ef868f1972116c5018885040a128450e84c10a8a158c24783051a5d12862ef800d0dea1bc41c6839518d912763268a0c88d318ac508444793f60ffe322864687fb24cc49843fb90e611a21f8c3ff07e10fde1fe83f0862b0fec1f8424b87ee0fc205cc3150171089612580b88447089405c40138446004a0bec17d0025045e08b801281fb03f40094097812e004a205c4b3088d0de6292840a86ef0de41bb40cd894203321e7c3cf0199033e06780cc80d712740354141828201aa0acc15900d50f261e4806a85830b04035429d8a1201aa056c0ad00d5006e14e801a878f0f1c00d40ab8156006a529ca7714b229c2528ca5514e1293e5278a68949b29345344a4f94a6298a525ca4f14c529265258a5e948f292452b4a45948e294251cca5b150128de51c8a44946728cc51b4a6794ce2a6a521ca43158129b65368ac09487290c55b4a4194822ada535ca6b156d1f963f28b7490af215c5b44ac5958a2da2544ca8916d1215e42b8b60951b2a345b04ac5958a) ((.seq (ReplayFast.packedGroup 6 0xfec3d187a510d219142ee84e69383286450d8a1d084619e401c85b302fe05c43b64883943628742d981711b1a130425987b98a4e13f233cc679006e27d233cca19110624644fd8a1d06ca286c21185b302fe05c44f989ef13ea03540eb8885141627043b68d21091e124466d841308ba0fec23c847b1406139c50487130c6617742f085db0b9e1704339865b177633443308679141a182c60e80bd104e285c42789110f7218923b6ca1d13ea075c06a8365093e149c254809b013a13fc27e832905261db414d87d30686285a4e0ca1d143616cc211836513ea22145058a19110627ec0bf81710f461e94435876f0c8a1774406826f0eda123c4dfc45d137b0fec4ddc4e71405221606a86fb0a1607223b6ca1d13ea075c06a8365094e127c29384a904ba026c04e84ff053601dc01280cb07d20d0c04a46fb839630f2322ca19123228741b28a1b084616cc0b887a30f4a27cc4f7886b0ede1db437d8645109e2eec3fc87ff104e206c509860b142e09bc13e829b0a3212a45ed848f0922283422e83fb0e6a280c37f81e2910728741b28a1b084616cc0b88a1f1b1a1304259852709fa075c4fa47498dea1bcc3a44789870a0e0c3c4487b972a2852406c5dd0bd6071a3c5c1c7110a1e123c4c1c7143d1d2e0ff820514ad191650a88210ece1912021c03f008603023a4c47d08f210aa3a3c7f910020aca342c5d7001a28544108c708c8b31c42ea884e8393072461344e78e26346a187c30f09ce0d22306c63901d516b650986f50de628543b188951ae6071a259ca1b091e125c17f8a15112a1932209cd8d143e0fec31543cd97e6284216dc9f313de07ee3f587ff0c15078e23c8a0914061a1433085cf0cdd05fe50d81710f4e1e8c3d284b3123605fc00685df0d1e32e43a58693140627ec0e3830508ba011450e88690b660754219848f007209bc1b28527095612a427e8bf3098213244e888830566275447941c78dea1bc4560417f8966286c0b889f7000627b44f88a1d0b6605fc01d805f00c6071c0f182db10c6109c211841d084a354c407836b142227ec509879b0dba1b6450c89f5141628341c1802f0052131c03c8d5901fa0f641e5852307ae02842818199032609940c181fb01ed0b6e01d87a30f4a0b6c50c841313f621a401c802b0062203c1e683831425104e16d8a1906c2018c50d86dd13ea282c0178029098e0f3427e83890706149c3c183fb091d0b6e16d89fb006a27d216dc05f0dba1b644fa8a0b141a0da401b84c700f2284432784fd0fa6142c50b808f0141071e0bf803b143a12cc48d8a1b038e218c211842505b6354a0e3c17f038e00d44fa43cd94320d84031805f143627dc00189ed13e22ea46ac852309620a620e3c1c70966287451f817f00c6017c01d8a1b0b6605c437a86f10b5a284c1e685dd0bd61e2a1e6ca1313e628641b0891b14361e8c3d289ef0dea1bc43a4878314c60fec1e6848f10d6149c3ca84fd0f0e130426384c90b86104a2d6ca1d038e28641b084b3147e05fc031805f143616cc0b889f7000627b44f88383175235644fa8523096200bc014829989fa124421c84c50976103c43641c782fe071c01a89f4838f18a42598a1d147e05fc031803b143616cc48d81710f461e944f989ef0dea1bc40e38a130c561e5c3fc887b0f0e19141e685c30a4e21ac14c84fd0982131c264841394161c146638bc285330d843eb884c838f18a42598a1d147e05fc0318a1b0b66246c0b881c71422193c3cd836b0fa6285c14c88470c8a149c27f84fd0c6a131c605875e853318a45dd82990c8a16b4293863509fd0a66314891b143627cc4f787ff0c8e2f0c4ff41c78966287451f817f00c6286c2d9817113ee000c4f689f106ca00cc0168a71150209bc32289d70706277429384a9187213fc27e82990896115425d841310d905fe50d8a1d0b661bcc378817f1422071c0f1860d10c6109c212836b13f61b742df89f51416311c40780d500f201c43cd8a13013628641c183cb1ab118360f18a1b0b6605c43d187a50c1a28641b080d906161e244348a691ab20e241c18a131596203a306c1e31422286c2d9864f06d61f4c50b89f501aa313c50686d90daa27ec5698a0a838f05fc5088a1d0966246c50d86f30de2071c431842513f616fc62382db8ef217ac6c389fd0799071e2598a1d147e1d1c50c80d902fe286c2d981710f461e9437a86f1038e17742f185eb1aa6293c43441c78966287451f8a1b0e8e286418580d902fe28442d98171038e284c3ca874905b62b2c5228a2b147628dc51841c7937e12cc50e8a3f14361d1c50c830b01b20d842d9891b02e20e0c6ac852307a212c461f84fd038e123c50584c1138226f44dd83fb08ba1c1447988f914061e84687860d101926fe2598a1d147e1d1c50c80d9143616cc0b886f50de227ec4df85dd0bd6293e56089f5143628641858361070635641e58523096230a404d84fd091e282c03d84c908ba357a4dfc17f142227ec2df8a2b146212cc50e8a3f0e8e286406c8a1b0b6605c451b89bf1476284c522879505b528fe48d81b9064733e43948a0c85b7284c50d8a1906160d8448d8a2d14ca298451f8a5d0dea1d8437986f1148e1d243c1878707f6011c247806b0a4e12c427e8d59077a2954191831705b60b545248a53149d1d264f98a1906c2246c4f783890fe2) (ReplayFast.packedGroup 6 0xd456b4adf8c621c943aa4add8be21bf434f8a050d5d12b654f8b0915162a0c56684ad17c9007e00f802705bd2b6e0298150899b002c26686aa869b123c293834c95af06ec5bf47d78daa2b5a224c4490fae153225fc4bf0a52153256cc035039a324a56bc7050eb112b656380b109592b5635686a50d550c7634f86fd0d610c5e18b831d05652b4e22e877c95a3170465f4411882221b2142c08b050a0d1a567c07704ee0cba564c0d300ea026a560c37f1a792a6e04280d1013907e62a2854d03f214b40604319813e0c641a54a8196fe06ac11e4a7180f22892534c1af0a1627fa532c8110fd6214a411c8231791298636e8a0b035e27d21dac81f07690de603b80c081e703cc1bc4a5d83a201e40c04a578382313a529c16b18d5293e2d286788cab169432a4a3f838219e203ec4e106ba01f2144c28d051128de296852f0181028e0698075014528c603c81cd013d27fe0e889fe944f110c436468982de2e0a329c6830d121f8c32943b5904a0ed451345058ffe1fac629434d89fa0d342824a2b97c6288c3ae40e58c7203945014a0181c6038443640cd81a203324ffc36913fb131c28046d38b2a1b4a4eac7d516f106be03c8359035d27464098850835f06bc047809e938301e404f400b8d561acc00588c691b3131c1b48d1c815314140548506919f03fc60a48c583b619e244dc37f061a0cc2275c4eb11a10d5e26c83570a0d220e1068b8290ff037c5e848418be62fb463341038dba2ec2080c101020621b22e8c6190ba120f610b870d1401207602d80d101a604ec09480c08faf14a4436477585562b123b6c62912561c7638581fc8df7204440e8a228da713641ab86558982141a015c02b020e0472224c4490ca919e61b48c208cab14ac2a6465388ee226a322cab3155902860b28bd8813f027c02f80a0814b02ac052462d89b20d7427f440b8c86102a11ec23d197917ce3aa871d0eb912ce392875c895b29fc225ca9d152a2bda205c7250d0507f63a986d30ead078e01f8045029703f407a413580920b7a099c38d0a8904ae26d807d838213fa035ca1d14361bcc3788a1900d601c417f830506122854508864f10421f5c63889f50ba6173c0eb8c47038e220c50f406b943a286c095800d0bca01ac43184231aa501ae50c812b0d0a177c2f2800d143628742d9817f02e21e8c3d28133142210cc63987d310d21f5c4fa8a170caa18bc34681d71412280c4418479009e287c24881c700d61174017802900f904ce50c812b0d0a177c0068a1b143a16cc0bf817106ca04cc4fd803903aa220c50f81c70eda123c248845d08f2280c3168a088267286409586850bbe00342f48a1b143a16cc0b8862f0d1a28245018479009e12442b184ab095a04cc48c81c704de011422e874716fa214440d8829184a285a099ca1b0b66287c2e28d8d09822fda095ca19143a286c37986f10c8a28443cd8d8b143a16f40008a190c8a284432789f503ae03543e98a170faa1f5c3cd8a1b0b6605fc0b889f70f4e1e8c00189ed0f4a27c400489f313de27e44418a1f1232052c01d8055006a00bc01489fb148601f4209845d07f6112c22a8a030256145c293825b04ba34842488cdb0e320794238847908f6215c4368a0916ae12ec269873f157e078c55a8aaf154e2a845848a8b150604cc27381350bba17044678d65107a2442099ca1f0f46002450588c503fa23cc3ff8a78825728744fb800313da27c427e84ff097602d626f886c80fb27dc4fc80010b7a27c44f989ef13da290c5378a7f15ee2a540018249002627ec50c8a1d1422193c4fa81d70fae220c50f891901aa1f4c50b87d50f36286c2d9817f02e21e8c3d280090966129c293825b04ba1bec27e84ff17b607942ba8a0b0992131425d84e309be283438b87e510da1b5c5468b5700fa02d4509880d038e1fe42e18ccd1ac902d6506873d1432287c48c812b0baa2104638891311aa02d2095ca0d0e7a286450f891913e627bc5dd80b5142a20845be8c7112261ffc2e58bee816b283439e8a1f0e2e07942528a1b0f4e1e8c155846f026621fc46b88d9153a102c552812b155a090c55980b5157904ce4fd86d702663294223864302a6282203eca1f0b7a282c38b89f31406086468680bb00fa17ca0a5ca1d1422193c4fa81d70fae220c50f80d50fa6285c3cd8a1b0b6605fc0b889f70f46000c4f687a513e21bcc3788885189e282c506806b1a42123c2488439082611741fd845508e211e423d8a0314121c4c39c813513f621a423487750cd6174c3068683023619240938c130136027425d8077011621b209ac4e70b9e3342035ca1d13ea075c06a8c4f141a22145058a1f13ee000c4f689f1094e127c29384a304b6097404d809d09fe230c38b81e50e7a15d403b807500f6032c045809309c6004c12482190486194c4fd811d1a66052c09a806a8ca728345058a110b7e1b5c6a986ab0ca61b32322ca19143628742d9817f02e21bcc378842306ca19e401c81d51106287c48c89c11a42123c24884390826117422a847104de19144e88bf305361e6c13e8a1710361f4c42785e30ef527465018a1f143a27d44428a0b0e2603544fb8003054e0a8428c825b04ba026c27e81e500ea12ec18a82188c8b287450d85b308460d9433c803913ea22145058a1902e22704247841308ba280c0ea8883143e))))))) ((.seq ((.seq (ReplayFast.packedGroup 6 0x2822429c03f028e28440198273001a01c42f589f313de0d7c0358a19141e248c57c8a0d16ce0e442e288531036209c40a8a17180a09f45da8297054229825b3c5eb141e248c57c8a0d1436284400685e100e2287466c83e90526303428c845708ba117c50f8a0309ce282c4ff89f486bf286c01f8a11006609cc00685e100e20e0c50e8cd905263034150845708ba117c50f8a0309ce2d3a0a3c00d0bc21764038879d0f361e5450d8a1914260e0c13b803f06be218c5b3814700be018401889fb143a16c46ac852307ba12c456982b30922280c22b845f08f211ec50f84e7141233445058a0d098e06c60d884fc96cf1e6c50c83611439051e3ce8a1b0f361e540a3879d1436218c3cd8a190f2a2d9c2d88a1c828f01940b8814696cf286403885bb01ae27d2337ca1315a60acc501845716cd16ee50c8a130706286c5d98d5886bf1e54509803f04ee1e6c50c83830f3a286c0388c7d06be00cc337817101b216ec6ac8cd917670f7425883c905760b5c248466f8f36286463e835f0f3a286c3ca814701ae27d20a3ca1914260e0c0388147077616c450e4147941e284c00685e100e217ac3d389ef13f20f741ea8ad30566280c22b845f143e246c38587570cde2c9c39187331412198c3648147175b013c1e44ba9957a2acc5568aa5153e2c245458a8317ca29b4008c5bd000200424ccc99907f6265a00ac01500fe039c00d4ba584fa013c17d829f05351f8e044802b024e0272376c7e30cfa1bb43314b5582da06d45aa41d582da0754216811a972f1a4463f4b8780ca01a41dd41cf839e2e1a5cac2fb189129c601a8a7094bf246c52f450592561d5c28288f2964f1cb45934b91845e05a41324b8386c21952052c015014907360e68c2896ff0fec437848e96f321bc5bb43738a36148415d837306950b7e17582de96ef003c49388b0897b12f42688502889f01a402e844f17d5052e0b68b77123e283a00cc6390032052a5bbc16f14352dd62ee8d8496db15e42c3826485cb0aa417241bb811e06ec2844b6b8bfa02725b4c7ff0c4e003c493884c8cdb19b42ef867296cf1c2c50f4b65942a0bec65d4b6393fe13bc46c4b6189c206bc28584ce96bf057424340ab808a01dc07082770156027a0ddc34f068d041e0dd8089020e068c0d5812096bb2dfc5064b4385820aca579c2a90085220e3cc8b428fdb0e8417e83bc8f53059c441477f90561fb43d4877f17cd29ae28c8bf2948306f45798b58802329ac0088a4096b306f45bf4a71839a29c2544cbf307060f6c1df41238246141a064c0550192027221dc02d0066290a1f6ca8907da1f92201c403087621b25aac0ff02412d4e35a8756919f34a427f424b81be281a096c24b02590ec605e805b00a602141d84155826205521e7c23b143d0ec61d883ce890f233c504436f85fa0e842bc858f06dd11d624384750906286c50a86970ed222ca5a8c473142a11d423b8a090b9a1bcc37a878e8ff3225444584908c031aac56a86e284771fe45c84129941a18044fa40dd847604a40aa407380e603744364b4f94162c6c4fa4b2f8ed22cba5a6c88b0ed209825a2c35f16892d2e43a879911612d260b88a1a968f05c450d490f8332140a470c33d05651bfe48788e1122119d633086ff0ce92d16034806500c20e0c60783db07752d0e43788b0952f223454b46518cb6194432b40db81b6044a5a0c4d7083613fa59fc65b0cb219043734b3d8d1622446884b3b885e10944444b398f3a1a5443088888fc310bc430811c8c971f8433f864a86bb0d742844181898e01fc0c04b3782ce01141e44b358bc217744918bb896670bf406b8807815a026a3c8c7910fce1d8c40345998b32339a2d1c2fd179d087e2d18bd2814f023c1ac80a6836f08ac0db821e8b93183c2e4484f81b216dc12e46118bba2134427861117952cc646a8bee965f22444594b2d89b2130436981238246140a595c70b1af52ca60078afc964f246c3ab4b2585020a5a591c88d19a12c863968c00963f1c2c5cf4b1b83a230a258cc06900ca169c5754b15911a0982589c00f124e2eb2588c6430dae2e92587c22f09b6068a45cc91f111a22e2585c4db0a052c1e1cd827d077a0f6c14a4b058c8631ea581c7570d6a1d524e0c1d113812c064918af895ff18c43968756944b07f436a8a230e4e1d524e8c68f0daa32aa2bfc76713a10dc62bf83710af122fe36387c28217042c223487f898e119a261c1eb02a1119e2858502835b068c0d6814f0d92223c61943f981be130c032805f00b621fc512818b117e119c09c417987f205e2235c06700ca11aa1aac06700ae0d1c1aa82de847b03fc11e81ad029d2bf64278ae110992bee3b3892318112be634986d9172d239649187ff0fd62efc3ab88e512252bd62c8850295e71434267446b892211ac24a4ae18f3e2b82578c8610d2a195a059c0b3016202bc57940b3963a2a645478a8514f629e40598af095e729cc578caa115062c245454adb8f42001c42845978b2e2dda08fcadb027503e608e80f9023d2bbe54f8b0915162a0c5378a7314fe02cc22548418c522eec4138c04902718a43a9870f10262102576c82703f522ee45d800d11712bae1b0838507752ba63b486971116247c4594ae7811e068a2a0c5790a8215da572c68f0e0207f2571c07909960cba570c7530eaa2fb43098c6695af) ((.seq (ReplayFast.packedGroup 6 0x6b6394872d14121cc422b81ad143d115e0008729142e1cc44f9845702521f3222bc72d0e52283450489fb00be06f462d82a30e861c8c398836b08ae035c4fa445780be01b44f989ef1432206c3e981fb14222fcc6718850885300044f98128835b00044f981ad02521f320d6c4c1000228344fd81bd01fe285c032805f13e61d84379836b1482304c27285a71432206c09487c2835700043948a0d0e62017c036891f13e61d8437986dd0dbe28744fd89f50252035c1b48a19001e068c3e68a1710361f4c42887c31422191c465842d1482287a0d1c0d7143232443948a0d13f603fc50e873300ca015c02f8635011e06b40d188630356316a200c91f0e5a2d4c59043c393f6286c00a85a903c2287c08d826101c2280a1afca0f0c521ca436a8c5083bb317c50c4181941e18a4628875703ba1ad43868a0b01ce0602169c06f14362e2c45a8861111a27ec0b08a08859f1bcc3788425188e16fc4fd414787f6119450f407f942201c40078769143228541cd827d07820f6c14b403385420b0c1e5829705760b3c1e04031801e1e6450c8383142500560a3800d0bc201c42f58a1d06d60054508879d0f361d943ca8a1b1432285450985b104ee00fc1c1801b07960f741e882b315a6115c22f8a03143e00cc273871313f619ac0b78031084a18342dd811b01b207745da8a0e806727d40178b4e803728641dd80d713e900560a38a1d06d600342ec807113ee000c4f887610ed609cc019801b1436003c3b4879914322854509803f070600542178419083e10b44fd8bc3052e09f45e480d9177216dc1f0852307ba0aec15582a9059e0b4c24683c9122e22740b18a1f141213046688a0d0372140c26a840106220cd403b89f4802b006c50d800f14321e645098383007e00cc13981470ed628741b580710526303415083db1772283c48f8015169e283c00685eb171a1b745018bb508c61c1450f40158036286c0388147143a0dac0078a190f32284c1c180330ed609cc14983db1772283c48f82a3059a00fc00685eb0f461e944fd8867002a3274505888d14122d6450686d51a71006e0198273028e1dac50e836b00e2108c14983db0952006c42585b106be2a24509879910a5006e01981470ed601c450e836b04e6108c14982cd001a179c2f587a30b7a1e9450c8797001e2124509886b00d600fc50783c3141601fc00a8429003627ec2d280f101da287c32d8a031b0e325a1e1ca19001e01ac50787971426003403885eb16ba0f0c5c685c515a6280a214c519143a23644fa43c39432003c0358a0f0f2e284c006810316b90d7e01981470ed601c450e836b04e6108c14984a907b6212c2d882d506be1e641e1842902d62e1c58c8a030712298c50f4429943a16c421483850712287c5bf8782885328742d8836b0776035c4fa43c38b62108c00680710bd60e0c5a28bb9091e2ecc248435f8b6200cc038827308460a4c1ed8a1307060eec06b89f485ab01c437a86f3142a1d8c41b8a130f1a2d143fc414780e21bd43798147142a1d8c3b287670ed2284c5088a19143609dc0198b6707060d7c4fd816f08520a4c50e83db095216c41e187f9106e1e320a3c00d0bce01c42f587a30f4a051c508827300662d9c16a8a130f321e5c50d8a19143a33642d8829310d614641ed84a90b46285c42987c91192307c4658a0d038a06f45c181b90ef2287c5078d870be5214e50c8a1b1426214c1de45a39432286c509839b0b46214e1df8065070a0e242478a1f10fa1e0a3e4c7610de6318a246c42f001e28641c18799001a01c406c83c107ba0acc15d848d05a632741e48793911a356a16ac853001e28641c18799007e051c5088b67006609cc00685d900e200044f987610de6287445682d5085e10b44fd8bc3052e09f43e68a17179203642db8bb90a460f7415d82d30792058c0b48a0914061e4c4468a1f19a2130450681b90a0613943e4883302512f264fd8799001e00342f380710bd6283c48f8af9141a2f243aa8d8717312f2650c8383038a1b744fa8a0b169e2fa416182cf05752f0e4fd800f143200342f380710bd60a8416683db1772283c48f8c9d15f2223408886590dba2d3a16aca1d10a6003c50c8383028e28445b3803304e601c414983db05aa2ee606c8cc885ab051c5088273007e214c0078a1907061e64038803316ce0a4c16682bb07b6146450e85eb0ec21bcc507891f1772169c50f8bc307820e6c1d282d50f9a285c3e4829f119623245068bc916422c7c504815f14052f265078a1d001a17ac0e28501098e282c38287570c2e27d25e1c00f1432035c4fa4bb994320e0c5088b6700e2356406b89f4915b003c50c83830f3228445b3800d00e217ac3b086f3086e229c45688af0b620a4c6068c59151214641ed845d143e0e6c1d28d591406285c3e480d91192307c5078b1f038a2832429c14714222d9c0198273001a01c42f58a1b10a61e5c50c8383143a33642d88293168a0f6c2548d590922123c06c8bb388f2115c22e8a0f1412287c501870b164d2d9e1b28a1c90a7286c01f8147142200cc139800d0bc201c42de885313f610a414982cd002a282c5ae8383181a2b4c22b845f1406287c389866b0c72006c03b89f496bb284403882930546286c0358a1916ba171450f845718192d76507892313f600342f5870517622c9c0fe86df16ba) (ReplayFast.packedGroup 6 0x5fc086806d1606282c0d9875705aa28445b3806700ca017c02d89f7000627b44f88a1d098e12ac501822b041e05144fa81bd00f212bc285850f0a261464293809f027204ec0c28295092a022407780ed087e05d420844af942e206c4fa8a1d124628445b387610de6040c5b18a4f09ca244c50f87c311c6024431589c105422fca0a2ca0300be016c4fd8c93028a1a22255ca1d0e161c3450f85c51b1a16942a2856509f9123650c80d713e90b5616a8a1901ae27d216ac2d5123e01b44fa80d708c2070c50b44618d2e247c086806d01aa2c0c50581b114390b8e48f8697021a01b406a8b0314161d5c06b879d00ca27cc4f78d4b16e221344fd8827102a21043098a1f0c16132c10986f905b329c406f8a0285ab01b44fa80d71432248c0e18a17037b27d40d18a1d037a06c436e8a0a83871e6c5bd41bd943a27d406b8a191246068c0e1817f021a01b43b086f3037a2c0c50586e503621aec35e82cf942e206c3e141bd93f6017c34786311406282423584a316b106c62708a688347068c5b381b114360b3c0de836d13e906f63d187a510d231f20d1c10d00da068c50d8c0101aa27d20d8c10d00da300406a89f48347043403681bd034606c4501848d0ac6128c10b86310d2628244fd8ad713e9085e2f98755176a287c491892510b6085c50e8c03143106c60d1810d00da06f4600806700ca1a3c0d885f30eaa149c50f892510b6123a0d1c10d00da06f460081a300ce01941718a1908c21234501868f036217cc3aa8523143e24941c2848f077e0b6416a845a891b04340368c0100ce11ac2f98755143e2494529446b80ce019400685d70bbe18c4504874908d6125450f845d038d11861718a19037a068c086805f00da1bd437885630a4e12a45f98a13091a06c4501845908c2287c2f9800d18c906c634785f30eaa2ed450f89250e02287450584c103611236255868f0be61d545da8a1f124a1c3424644ab9802280c22b85f30eaa2ed450f8925042e12366018a1c88af284c3d387a30dea1bc400685df0f150b8e086806d037a3004033806512461d5434786310d261a145018a0913f611e4115849509462b5c4fa422b88ba104a0dec0d513e9068e0d180d513e9068e0d18631059e27ec508810d00ce019403685f318021d5450f892510b6287424781bd09821ee20d1c2cf021a017c03687a30f4a28241718a1f034608ac2f98c01061f21a421941a3859e068a171c9fb143a2d640de85a509823042167ca11021a019c032806d0d26329c0bf85f30eaa2ed450f8923124a287442d84c11432123c1c28563056315140d6c2130e0e20f20d1c4cf13e9043603687310e521cb43a18733141a28240d689f501ae03541ac8a190346286c22b84cf0d26043423c82cf05620c3c3a982e3143e11ac50e85270b4a28fa187c35903861b745308a0b0a160cea171ca1913e627bc5dd8c0485631a4c50d806700ca015c02f805b00da17843b387970f36211466b8c6f14220a8416682f5095209bc13e8a6105c612543a982b10cdd0b3e086872d0e661ca450689f50346286c267869308ae035c50c81ad06b2361c033805f10c6123416785e10bce1e6c4228c6f0ef228441378a6104fa0a8414b42cf8346286c50e828988460b3c508410d8e5a1ccc3948a0d13ea068c50d845701ae28640d6808f06b21d0c033806500da2854326876710422df444a845f0c8e287c2e2845b021a12542498435143904365098a0900ce019402b805b13ee000c4f689f10de612ac25284af05660adc0a7815104ee09d4137810d021e1114508828910da1f4c18744cf81ae2864504806500ae27ec07f848d15ae0574364814f08fb11f4326448d884a2872232cc050e1e2cc466f8be688af068c50d872d141227d406b8a1900da2bec50a847913de000402b85d1035a1ca450687330e861c8c398806513e6287466c8635038206ac34984570b7e1e6c30885ec835728244fd8b5f15ad068e4fa80d7143206b41ac80d50e5a28243948a0d0e8601b44f989ef0d2e003c2328afd109a2dc40e181ab0c8e20545058a1f177e06bc03c84cb072a1fdc3fd8337065e284c1378ca7034511964fa80d71432324434b81ad0e522834047835901aa1cb4504806700be287431a81c10346329c13e84650206115c28585190a421f4c04f829b063e0d22232c6970e5a28244fa81ad0e52283450e81c10346329c06b8a19001e023c1ac80d50e86019c02d806d0f4e1e8c432842318662e2c483885108be191c5098a1f071a1194137888105662e3416189c11415115e50e80d714320d6406a806700be2fd428c8102885f10bc2168a110f3a354a1f6c9fb143a18d452043918f4e1e8c3d2800916b60f9c1f6885686d7071c50f433d80da03640bf863b14310cee50e863513f906b650e89f508ae06b43988729142e10a41b58a0d0e86017c03687610de6035c06a81c11432206c3e787d30f862844465890308be284c19d8851001e286c2118a6b02050cee5088a1304de035c50c80d50d261d0c033805f00b601b43238391143e0cec5718a0b171a280c2318c0d10c6108c64a433b9422019c02f805b06760cf414988630846327222fca190e8627cc4f7879718362142081c69313fe133c5058103143d115e00087290e6227cc09487cc835b27ec50b86f30de206b4431842d14221dcc3e98d6113e9))))) ((.seq ((.seq (ReplayFast.packedGroup 6 0xe240a242e38fe235e216cc9f313de2ca450c42d583ae074467d42cf8b3a0e741c28bd50da501fe3ce807e84ff329c4fd425993f6190c3bc4213944213643d280090f76234a0f5ca091432287c1c28a210f4e1e9437a87610de61bc4509879910ee22dc3c1878503d6224c44b880b008e173c5d6879083e3159c2b5814e83d7284c50c8a1f070a1bd437887830f0a1e7c2e1880a8347068c509414587060e140a241c58f461e9434b869319720c3a0dfca8113f5068e437862a814f0bec50e8a1704fa2fd404784e1054214641a88349014e0c8428041898c621cb43aa417594320c2c2d88d5915d60e241c181459af2287a085ca0d11921b4203fc7990062284c137807e8173035406b810d0eaa248c50c405f80be03544fa406d94361e8c3d28a1110ce2fcc5a58a1280bf02e45068145143606fc50c891f02ea2874032806d06be2be40fe89f5141627ec263805f0e161c4416c40e781be29c202fca1d017228340a28a1b037e28640ba835f1416131c4fa807901a60344036891f15f227ec0868c010db607f40078c910216019402b89f313e227bc4f6801114da27dc3d180030f4a27e450f821314e2039c06f8a030e121be453a8a7f15ee2a540d189ff119a017c45a8b8b1116223444788671412041417181c30faa285c0c481c51462049c0ad83371702226c06081f10985071603c80d301a22834033805713ee000c4f689f1162e022c049833f0d96226c0bb80c08313282c26389f500f2283400489f313f21a8c0c286cb030e024c4e0405f93f6282c263806513ea29c406f8a0301ce03a450f80791922042c033805f00b627dc00189ed13e221d443c8a13071a07ac0c28557030e0b240c4854713820adc07c84b5038907ae50f8a13071a131c4fa80d301a227ec033806500be016c3d387a30f4a002425b87e503d6151c0f98a9d154a2ab45598abb1586083c5188127058603e415b84150ee9083e50688cd0ec21bcc05a808d01160b3a05ac9f7000627b44f880c1012a14d405a41eb942627ec4fa806700ca017c02d89f7000627b44f885510aa615744e080f9056e07160118415193d068e03681451436247c05c8a0d15f227ec0df8a1902ea0d7c5058a1d098e01944fa81fd143e084c53880df1406039c03c80d301a2043460086db001e3244085806700be27dc00189ed13e21594285851f0a1a14442898519138203e40c28023012a2fd417187d5113603040f981f103d6068c45a887510f2284c1c685468347019402b888d111e05460a88a08828b05d450e80b9141a043403681a3123e06fc50c81c5041e30041af81fd028a1b6c4fa8a0b0e1a06cc2638a1f0b4a19e42b28545071a0e5467b420f81aa27d20e2c0b9141a068c0df8a19123e05d403681bd143e08ac50181b301aa27d20dfc0d713e906f6679845b114e31620d1c17501722834036817f034606cc50f81bd1b1a286406b89f4837b287403680b9141a05d40bf81a30366287c2d2810d13a2282c0338065091e149c46c89f48367246c38e41a39406068c1158a1901ae27d20d1c17f028a248c50c80d713e90516501817501722834086806d0eaa2be40fe8b030db6282c107814482eb287405c8a0d021a01b434b868f0d26286c0bf8a0313f611ac29384a313ea035c0ed8ad91432293c50589230fae287a077c45d08b20daa05cc0b91432035c4fa40b981de286c50e810b0172206c50b846113e9042e1b489f4817303bc50d800f034628740e28697123e043403689f313de042c0ba84db09aa13941f4891309c2285c3e789f501ae03540698851160623945058a1f072a27d403c84c7143e1e9c00189ed13e200243b086f30f861aec21486070c1202f42fd88dd138214e429d833701720c441984175943a01b428084ff098e09645818a0a821703bc50d810b142e11844fa410b8a32144c28f856501de286c0078c91034628740e28697123e0434033805f00da27dc00189ed13e21d840d98a13021609641dc8b030eae070c5b888510476282c5088293052a2fd44fa87b10ffa287c2638b9504e609c413f807904260c4c198818502ea01cc1888c9b06ea151a0d9c51900be0f340778a1b0fa60b8c4fa410b8a1a03bc50d800f034628740e28697123e043402f806d1426042c3e9833d1a962c0c4fd8c5b14162824649888d140621d445a410b8a3214340778a1b1922068c50e81c50d2e019c02f87a30f4a28441498295172a09cc138827f0216219c62d8cad1411042e50985130a16159400781c50d2e247c086805f00da000c4f686dd141627d45a784c701aa01e4428823b0eae1ff450f8213030a15140ba8c9b00e503be0d1810d00be01b416a8a1116ce123449180ef0d2e003c08586e10dba282c4fa8a1d098e035c06a81b10eae285c257881b0aca14644288bf31426104c0d9823b0ffa2e3c50f410b891a03bc0078c9112460b545088b6703460434033806500be27ec0df810b0a1a0a8c2518bf317ea284c2098a17103628740d984ff0936307c26d848b122106ce03685a507720f3a085c1a313f606fc24680ef001e1a5c49182d5021a019402f806d0f461e9462d8d33023a2824085888d0d0e06cc50580df140606f43ab866510ce22f20dec0d513e906ce34b806d1afe1002077c1a300ca017c077868f0c621a4c5018a0913f611ac07f81bf180d03be0d1848d1246) (ReplayFast.packedGroup 6 0xfc43f28ac5158600143c6827d052e09cc137886d055e0124174478d941e27d469886f50de62854638878d0baa01442e788a113a20f2465785968f6f27d44fb800313da27c413e8285052e09cc436400595762acc5568aa5141e090450689fb143205144fa80d706c6329c18383bb079634c45a786dd0ac21a544f889f313da27bc0088a6d13ee27e414885e30c2a188c00282590f7e1f0450486d10f2f08fc34f84ac8523287c2608a0f13ee27e44f889f313da27bc0088a6d159a29f45438a9113a21d7450187070dee300c1c58b0d18ee2a8c3c18aab0f3e2ae4558400593e227cc4f689ef002229b44fb89f90bc61854311825910762824002823f0959026650d89f5061e247c57484cf116500f650e89f5143628640a280d706c627ec65383070776148c50f84c109b2140c0e08a0d061e0f2c6988b4f0dba158434a88630426026444988b718ee12fc2a6843d007a1ef43db8d231a7e282204cca1d042627d450c814501ae0d8c4fd8ca7060e0eec29184c109b2140c0e08a0d079634c45a786dd083e10641ef858f13e227cc4f689ef002229b44fb87a70f46000c3d2800913f22dbc2c082410a5614a43f28ac515862aec5598aad154a00f43de87b71a461b44504869f16ca08fc61b80bb095a187c2e58624807b28640a289f501ae0d8c4fd8ca7060e0eec1e58d310b7a28745a7841f083227dc00189ed13e21f6c3b88af105220a3c31b8633199e280c0458099007a21b206cc0d907891e564fd82050e96280c3468c6889d313a466a479187060e243c1478b8ed22f323baca150ff219323a1c22b137911ee23d84791a0d16b62d6847b08f228243178cd10bb21c8e2e785968c8b1d0c322429f8d2a0a7a370c0d90e45168e4fb800313da27c42d145078976134428341bd837a22bc22d442b8dea1bcc215444b992209f417d800f123a112a0dac16d036a00aa2d7c0d90b5e1c8a21dc2cd04de0bec5b383fb10de21c45018169008a0ae43a18ab3155a2a942dd843b053f2e9414f8a0900a22c8a225c88d1116223c504804f0dc110ee00085bd13da27c44f989ef087502c64fb89f9153e2c245458a8314de29e45398a7f0162181c22543ef808e01144dd43eb87d60fbc3f28a8c8ee727dc00189ed13e234620dcca0f037232023b5ca130f32287c2d783cf0f06280c63b820518051d0e15582a907222d5c55e472f93ee27e44f889f313da27bc0088a6d159a2b1c53f8af7152a14bc296852b07222d5c55e8ba9156617c45568aa5153919b650189f313de19b4568866a8e4705141cf83c486cb0d9450c8145060e2ee21e3c86f0e1500f601e83c68bbf1bd43798893090610aa250c6911406287c10284a10bbe00345fc854518ee165a163ca1b110605b45c588b30e162234445888f19860b1c2438a148e3b28641838a0f01b2286c0a283bb07b20f7412e870b198622ea386ca1304de0c044fb800313da27c41598af3057900b60168b248503284c137830113ee000c4f689f105660af402c80c505520a5c14080c08397283c3a5825b0396282c31b86331952280a385ca1304de0c040a38871195e0aca265cb67143628640a280d9060e0e7c1dd807f07be22cc446888b09951b865b2887b17111b7e1c58c988db7224c45b46c98b3e06e458545ab8c3a33d21b0cb9510d9069e50c85ab143a0d842608aeb0a46069c32a46a3941203fc0b086f50de6121c0a78a1500a21da46a241a7834e13f2344c6f50de62152343c4c7141519be6828c551b01198655483c48c630f3c5014619860e051450f800f125a1a5c63b8545035a0e743a98a0313ae0f3c43a826f181e016415942d185a20aea308ca1d1b1a32c432a460f93e627bc5098d7905c6296a2ccc5990a461b4a232c6470e6227cc4f786f50ec211945ce45ed966a288a2e8cbed13e627bc50a881318e2214430c81fa8b7727dc4fc8a9f16122a2c5418aef0be229e22d1c4c5097621b22cbc6f50de234ba2aec1ad0e961d4a080c9f7000627b44f8810085c70b8c50945579ace071a2a9ca19028a0efc6ac839f05fa20bc50b4539983e20b43e1446b942e27cc4f787610de6136c26e8a0d0f8611ac5f144cf911a132e44784ca848309043978a0889972d9450444c3943612445b98a5916a112de50f8a1b0b8a36342a244b393f61a4c5da843f0be6361c32f403994362864185816f0dea1bcc24880a116e6338423b8a09142a0ea42e6878f0ec61d945098a1100722a22244ca1b143216c41858aeb09621222255c635142d0c4e5da8a1913e627bc37a876115d60eec1de8a1f07120e0c2f9870f14aa1cc45de8b31074a2f9a077ca1b14320c2c00685df0d1e0c4c0778a02892b1bd437983a1075233721fec3fd0b3616945108a1f0e521f5a16dca0305b621c4330866c891b2fcc1e7446b8dde1e7c47b4461828a20bc6488a17073e0f0222cca0b17ba27ea21fc7a30b7a24c2214c9fb123e1a5c3af8c750e52282456b8a0c85b31a5c2ce85a10b3e0b620dfc1bf141910465f98a12879f284c37a86f110ea21621dcca1d0b3604aa003c00711b50e760d682050ea50dae4f989ef17e62fd46378a170c1e2e121acca150ece1734638435194a605ac5e08596867b18c425940a18142286a198ca1d03ae18b2189ca1b00de177c65c848f0f122eba188ca1d03ae19e2187cd3106b2003c6b0807e828b))) ((.seq (ReplayFast.packedGroup 6 0x148c564809b013a2d3c5968123043a01dc50b84dd141a02042fe87c30daa055c2a683a9121a090463b86db0af5001650d8a19028a27d406b836310c634c44fd8ca7060e0eec1e583dd07b600141e383e31266282c02e8a1b194e05141e383070d2a27d41b18d3111262ce444487990ed2284c50a826f07de0b4414b405d93ea286c6988a19028a035c1b189fb194e0c1c1dd83cb07ba0f1c1f18a1d03ae026c03d8077013a2b244998a0b07b6148c2c783d90d2a0abc36e86d7178e283450486c9045e136c647832904ba0dbc02e8917111a3272157c9f5143a075c50589fb01ae0d8c50d89f7000627b44f882af141a1b2411784db0112020c26084c91a1a280c0b48b9103ea213c38880c1125223e41b888ff11750abe4fa81d7143627ec65383070d2a035c1b18d31055e2f1c5048c8f0c860fc412c8b93109e179c2ed822f046e071c1378297005a09f404a43f193f605a411f8a030bb6139a157ca1b13f61a54494870511620abc2f58a5e87c7286450d89fb0d2a27d46988a0f125222c42f58291169e2872148c7050dba2e7a002ca1b143205144fa80d706c627ec65383070776148c1e58561052200121d8c9f7000627b44f88a36861f0ffc3218d5485d3174c2f3842a855f286c4fd86950f4e1e9445d88b10bce1da412c8896852327d469889331416287c4fd8695194e051406b836310c628740eb84c10832107c564809b013a1b2403b8a0d01021b5c2a6854918ee1e54102820b0e96176c62b4005941e287c50d8a19028a27d406b836313f6329c18383bb07aa148c1e585610d2a218c6988a1d09822d3c36e821d141a00141d483a1092a285464788930ed2282463885d300a22e6411f83ff029e09043c681ea800b27d450c83631436051406b89fb194e0c1c1dd8523143a287c260821d141a283c1e58d31169e1b7420f84190b1e158434a8863000a08fc2f385d302ae1ca4120872502aa177c504423f93f6096432b8a090c66057c5014157943e130450786f50de2178c2f385db0eba27443838a0318060e2c63b8d2e82ab27d406b83630cc215ec27b80c7959200f604d809d00ee0202002c9f514320d8c50d814501ae27ec65383070776148c50e8a1f098208745068a0f079634c45a786dd07a6158434a8863000a285c063803d123e031639480c503d5031e4fa83630a46287450f84c1043a283450789fb0796286c6988b4f0dba218c0aa80c702ae282210ec4db0382140a063ca0f13f60f2c4fa8a1b1a622d3c36e886302aa28240638d3e82ab224c4fd8695191e1c9412c86430906355a063ca1b1126283c4fd83cb13ea34c45a786dd1636329c20f8419143e13041ea8561060e1a540a280d710c627dc00189f313de2824241847f142a1da44158831116e177c5118c770baa174c02884bf180615345158b9907920c540f480bb07fe055410e403d941e27ec50d8a19028a27d406b8363194e0c1c1dd83cb1a6228745a786dd083e106450f84c10b1e158434a803d09ee2b2404d809d00ee02042a685490af631dc0d6813f048201063ae8b75140500f60028a17141e27ec50d8a19028a27d406b8363194e0c1c1dd83cb1a6228745a786dd083e106450f84c10a46163c2b0869510c61e9c3d187a500121d84379850316de16040e0824103de14ac298852d0a5228343f28ac5158600f402085e30522026667e86030f8d01064fd89f51432035c1b189f7000627b44f882590cae2824319823f140630dc03a82150082031a01ec8631432286c4fd8695028a27d406b8363194e0c1c1dd8561079634c45a78a0f0dba09041e98a1f141a03140f5803d013107ae5078a1f055e286a062ca0f13f61b7434a85eb0bce1e643ae89d10cae284c3838a030c6e32a204cca0f13f6286c50c814513ea035c1b18ca7060e0eec1e58d31169e1b7450f84c10ac21a54431878d0132300c63b80c50bba178c2cb86df0cad031650d8a1f143205144fa80d706c627ec6538307077615846018c77141e0f2c6988b4f0dba130434a86f50de21d744e8870314060e2c50987850f06176c3d5825903d5026650789fb0dba0f5434a886313ea34c40d6875d0bc609645cc865714120ffc319804f02a6280c09883c8807b2aec5598aad154a283450782410dba1a544f889f313da27bc0088a6d13ee27e43d987b50522348c36886150c461e5c5044005941e27ec50d8a19028a27d406b8363194e0c1c1dd83cb1a6228745a786dd083e106450f84c107be148c2b0869510c60c3c26c85030382026401e8d4b018a2dbc0028241055f22c43ad8c770e0e300a062ca1b13f6329c34a8a19028a27d406b8363060e0eec1ef8a0f0132283426c830f079634c45a786dd143e13042b08893116e31dc25f8c030a9a031469f8a090816174c12c40c5887a15bc50781ad112628344fa8ca7061e2864183869501ae34c415787bf0f82348c50484830bbe285402885cb10560f2406283b10e5d0abe3d187a50f4e00243f28ac515862aec5598aad154a283c1f183db14320c1c4fa80d706c627c44f989ed13de004453689f70dea1bcc4fc87b7142a1e3c2ea80510b961d741e4883b0e3e0ec430284ac800b283426c89f513f6329c1878a19028a035c1b1830707760f2c6988b4f141e287c1ed83df0b1e27dc3d387a3000627b43d289f100121bd45b78581048207bc295852d0a52) (ReplayFast.packedGroup 6 0x282c58186d504822b9c50642c593ea28741b483c7085a146c136c9fb043a088e36c8a0c843727d450e8369141e18a444989271a6227b44f8871103d207f43ab8a0d0482242c10e84db0b22142c28d837115920f1c5088c7d0fa6285c0d78a9b0446086a09dca1d141e18a40d18a03008a249c516800f10c627d42de89f313de2e746288bb105aa10fc388870f11da23a42e48a0b145e01e426385f514ce28cc5498a35147a28ec51c813b02ce057c4fd865d0cfe282209dca1d1416131c501804510e627d45228a470276329c4fd818b81be29740c581388277287450584c713ea01e41b48a03008a21cc00189ed0dea1bcc378826f06020f1c20c841f14922944161851b058a0b245268a4b138212f409d8139030a111401280ed00e5020650d886301021a5421989fb085a2872040ca1b000a00f40d18927001e218c4fa8d31162622cc458887311e20d9c501820502d227d406a8a1d06d213040eb847f0a9e020412d8265172218a411c856b141a1d7c28186d50a1607245054081943a13044fa8369140609a413685171592026c04e8ca90a0601dc203840d01010d9e47888ef1126249c00789f5141e18a40fe8757141a09044858617141a27d43d280090ec21bcc50e84eb06d2130410e84db0b22150442e8345942e0ed43e142518dea1d843f4881717cd05564fd869513ea03541b38d31000227e412881ff041608142ae8a0b0ebe280c32e83cf07fe192c35f826f02aa17dc03d809b066e0cba063c9f113e627b44f7801114da1cbc3028be4807b287c50d8a1d007a10bc1f88a1d007a10b4508800510c631f43e98a1713ea0d140eb8a1b1a620da406a8a1f165a142c04e808b013601dc54d841b0842031c564859109b2130423f84a1001e27dc00189ed13e215342a48c7703ee22dc5c580c111260eb42c0403d93ea286c6988005143e2874260834501aa075c23f8369001e27dc00189ed13e227ec6538419083e00f41c6839507260f3c3c18a0318ee05a4102854b018e30dc134823704c900f650e8a1b13f6329c20f84190d2a27d46988005143e13041a280d503ae11fc1b4800f10c600f463b88b1116e24b42568549018e09a42858d4d04bd031e06389f4895b27ec10582050e96280c339866b0bb6194432d867b022111fe4fa8a1d06d21d8437985510aca027410e8503141a136426e8a17019f17f4029c7c30f961f1201ec9fb0d2a329c4fa8a1d03ae035450f84c106d234c44fb800313da27c425f854d0a8a14bc295852d0412082c102874b07ea280c11b83cf04de0c0401e82c30a1608742818a0d0ad2194402985db1aee19aa029c0bd13ea014c01f8081019d00f601e89f4868b287c50e84c113ea0da450d8005001e218c69889f7000627b44f88a0f0d2e30d449688b118ee0d14216842f03b6106c2108a1118fa1f4c50b8b2d0aca142c5648a9b186e15341f8c38d072a2b2a1a2ca1f18ee224c507892d0c521a5c50e800f13ea34c43d387a513e627bc4fd8ca70832107c1a28145071a0e541c98a1318de213442885c30f96242450b83b307e2283436c8adf17da208c44b43f1943a136426089f506d227dc00189ed13e208740e085910a162a6c6a14345941e18a450f8a1d098227d41b483450aa2142c2a2821d035a07f4506434593f6283c3148a1f143a13044fa836910c61e9c3d287610de607340d685450aaa15942c9821d141a1b6457c8adf0eaa225c1a2850309b2137450b88190f8617f4363809d1382197402d8065141618dc3198ce8868b283c31486d90eaa090457c8bed11be27d43d387a313e627bc37a876109ee07441b88579141620945c68a2511021fa43f341cd941e18a44fa8a1d06d21e9400487610de607f43a98757141a0904485821d09b6298430b84eb0b2215e450b881f0f85055650589fb04161d2c3af8d710cb9025e5e38a08800b218c50d8a19028a0f8c0aa83df07ba148c1e5858f07b200144fa80d706c634c450e841b085a10bc0ed8c7d08d210cc2f38ac9013602740e38b3b00ee0c0c0e6832b10e621c443780971406283402283f10d910cae0b68a1b112627d450e81db01ae0d8c4fb800313da27c44588b8b12522f1c12e8a09045e08a411b8c8f11220e8409a80950182136409185810a7a168a09ac0250269025e50c830313ea34c41e5836301ae28740ed809b00ee02741ee8523028a27dc00189ed13e221cc438886f14062cdc022801d01920acc04b832b06521f7c3648123068a342a0e6ca19000a286c50e842f0bce218c0a283e302aa10b423481c7060627d469883cb06c6035c0ed809b0bc610cc0e68a0b07ba148c50789290e0a220c4588bff03fa21cc5018a0d008a08741f8c32905650f8e4fa8a1901ae0d8c37a86f307761fb41df8071060e28541d48c8d1aa501fe17e89f501ae0d8c69887990f3a284c508807f04de00b404a42af81160ec20aac9f5143634c400282af03a628641b180d70796026c03b809d1592148c2c78561143e051443187610de628745a08b2d084210b421784c1142e020423484330bce1b24091854d0a92283426e8c770bfa22c45c588b70b2e1f0c49a889306060ea4126815485a30c841a542af800a286c50c814513ea035c1b18863143a106c210842f0bce174c6b185e7143e287426089f503b6286c5078697028a035c1b18d310ec21bcc2b0858f0796))))))))) ((.seq ((.seq ((.seq (ReplayFast.packedGroup 6 0x285c28380a909ae012c052803d048215ac2a6854918ee06b409f8040814b286c0028ca70096287c4fa8d311126159c2a6854918ee04fc45b8a0310c21232025c9f51a621e643ce8410807b0f6c2c78a1b13ea076c4fd8ca7060e283c48f8a1f06d2001469889f7000627b44f8803d10c2228c4548bf3052612542cb827304e215ec2e7852b06c210aa01ec3db143627d40ed89fb194e074450581c1141a077c1b48a0f0d2e0014698803d140632dc1e78c690b7e2fca01eca1b0ac2033c50483d513f6329c1838a1f098205144fa80d706d2283c34b8d31014a012c01e88b7010231dc1e4815102621512025c3db07c2158450d8ca7060e287c0a289f501ae001469889f7000627b44f88bf304de0e2c02284631a961f4414d821507922b3c010804b03f1033e50786970e4a055c12c40a5941e1a5c0af823f14121c940ab408180a210ac027840b141100f65098a0f123e1a5c4fa8d310f4e1e944f989ef1142165c3c185dd008e176c2e785c304b208fc50488970792013c638879f106228aa002ca1b10c6001434a843313f610b450e40059436218c01e80051626280c040800f124e22cc458887301da05a44fa80d5034601144498801028a34c450e836903ae02943148b9b0376214448487cb142e13641d9817d09d215e4506824d0db21b544fd80c397be282a052c9f5143634c40028081007a218c589800f124e22cc458887301da035450e81d7019e08941b48a0302d2068c022889316f20df41c7827b071a20044fb800313da27c412d825d178e081c0fa8ced046e28246568c8f165e0be40f3817b014a140c20284bb064a0fd404d82ab05860ae2052ca1705f228344f889ed018627d41b489f7000613442b98245058602b415c80490556030468583f500ee101c052424593ea026c04e8077012a009400e82de82f727d450e836913ee000c4f689f109b20ebc0be85030b02132420284bb11ee14fc1fa40cf93ea28741b487610de609a40bd809d09b2136c26e8a17019e2832112c419083609fa0f3c9f513ee000c4f689f10a160a7404d804906f105ee4fa8a1d06d209a428b817a837727d450e81d706d2035440086291736214448487cb142e13640be885d178a282c43f81c882fb27d450e83690b0a16440bdc09b064a140a076c1a306fa0e3c4008145124e003c4fa8a0f0c522e6c428836d12121f2c50b83b3141e18a44498a03124e003c4fa8d3113ee000c4f689f1143a1364091817b05a2140c2c8850b0a1e144c42e8581153609040f7822516061d5c505871100f227040d78a5d0136022c12280ed00ca20720bdca0f0c5228740918c51176209045058579098e2bd2091c9f503be0b52040ca1b10c6020434a843313f610b450e40819436218c01e80051626280c040816913ea03540d18045001e249c459889311622de469889f7000616f44f689f1143a0da40eb8123098e13cc25d8a0b04ee0ab436a86dd141a27ec117842d085e284463e85d30fa6285c10d8509011e06ec134858503522c3c05581a5004e2e442bc817d03ce272c0bd4277943a286c4318005007a2de40078927116222cc44981a31626280c022808102d2048c27989f503ae0da406a887306ce28446538c7d1aa61f4c4fd85d3142e106c10d82b504d20b0c1a7825d04b62f1c11b82031412323c17c8285056609dc16242b593ea075c1b480d51a6227dc00189ed13e20274564809b1536022c03b83290642168c15a8233045228240608c8f017e0aa429e82f906ee0af215ac25d0596161c15a84410b050d9e50d8863000a00f45bc800f124e22c4459889303462c4c5018045010205a409189f5143a075c1b480d510e634c44fb800313da27c41378301078e10645a182cb0586032412e8bc7013a2b2404d8ced0452282400e80770642323c2d180c1012a0aac29e80bf075a0dda156ca1d10c6224c0d1804502d2048c2638a0b09e627d40eb836901aa21cc493800f1a6227dc00189ed13e218a43828bc50ebe242c1b38a11194e31f46a987d313f6174c50b841b04362db42bc820303ea16142c4809d01362a6c04580770652168c06082ad05690d9e0b489f501aa01144398d3113ee000c4f689f104de0c041e38b430596162416180c904ca0dc404e8ac9013607d400e8378824727d450e81d706d2035443981a3124e003c6988123142231f46a987d30faa178c2e98a1709b2086c28185170b22142c28f851b03920274564835d15362b3c505808b141a0b1436a813a858b27d406a89f7000627b44f8825d178e08a450480c1191e0aa417c82b682771c145e28a5f0af1048e4fa8a1d03ae0da406a88731a6209bc18083c716860b0c28d80c9013a026c3648503003a01dc26c80948103286c002803d10c62c4c0078927116222cc5bc8081141e18a40d18a03008a21cc4498927001e218c4fa8a1d06d204ec0ef82d1058a048c5088ca718fa354c3e989fb0ba6285c0b384d90436140c2c8850f0a2a16042c182c90e6635f2168c9f503be0da450786291126249c0078863098e13cc5058b0305221b54120890b13f62834216842f142231f42e987d3142e023c10d85790b0a1634168809e84370ecc1d78c70824728744fa81df06d2283c31481a314060114439892710c6086c1628a11194e31f43e989fb142e1364091850f0a2a0b240b381388593283c4fa80df0232) ((.seq (ReplayFast.packedGroup 6 0x440a2800f0c52287c1ca8851071a284c37a86f10f0e170c42687cb142e00ac00284c106ae164426c86971606043c120890d1166224c42e404193ea286c6988a1d06d200f40088145141e18a4496800f143e0e5442688510f96285c00284c106ae142c1c68a130dea1bc43c385c300562a6c29085910aca13641d9878318ee0f3c501839306fe1a5c4fb87a3000627b44f889f313de31445f6839d04822434411854b10ba2854297852b0a52120414283f5076209e4079402b89b2283c49686290d2e27d40ef81db0382314434c89fb141a09044868ca715be162a008ca0f143600f4496862913ea28741b48697000a34c400881a3024601740158a0b11b201e4263850b0a1a146428d809b00ca01cc07686e50082329a076c9f5141601e4507862903fa1b643b6871108b2280a039ca1b001e27d469888b116260f1c5018ca7192627ea015c005007a004402e8a1b141e18a450e8123034624b400789f506d21a5c69889f70f46000c4f687a513e200244f989ef05222c0c36a89fb0482283409584db0c2e1644285850d0a2a146c56480991412323c200872b0e420be427581fb01da219c0638a571536023c1d7835b10ba016c032809f034a15f44268893090210f4015807703e612e43e988b500e60304437827506e503b650d800f116212141e3885d018e284202eca1b141e18a450e8123034627d41b486971a622e745d58bb10e22280c50588d900f2131c28585190a36026c0328459194e0f1c5f9886116ed004601e89f5143a0da45078005143634c43d280090ec21bcc50f805d0cf2142c0768011021e282c03c89c10136017c0988a0d01222d842758053142d04c64fa8a1b1a62017450e8369000a287c33c850b01da00440878a0b00f2026c068806513822b2428685650982283c01e892d0c521a5c0fe86d9035a27ec0e78c130a92008c1d8410f93ea286c6988a1d06d2001433c850b159214342c88a0f007a24b431486970f461e940048b030dba1b5404c824113f6219c5068a0909b6185c647840111a2031c52b8a9b011e0ebc04f857d00ca01dc01583b0818f1d843798a170fa61f12008c9f5143634c402e8a1d06d2001450f86790a162b2428985110aca1304507803d125a18a4007869713ee000c4f689f113f21d4c6288bed035a09042a28549158231dc297852b0a5222d41c8889316ae2afc55a8aaf154e2a845848a8b150600445058a5d00f2102404d805700ca034406383f50e561c9c504814f021e2832008c9f113e627b44f7801114da27dc4fc87010e06280c53a846314fe284c3c18af70fd22a5455e8a9d15662ab455240ed943a00144fa8a1f00ba19e4286850b0aca13045078a1b007a24b4314800f06d21a5c69887a500121d8437988b31162224c63b8545035a07f43ab81cd0ea62834120890b0dca026427584db0c2e28244678c8f075e0d1202ec05d143a287c2608a0f143600f4496862913ea0da434b80051a6227cc4f781df03b607040e8875318a22fb44fd8a0d141606b43808ca706be289456f87271406237c0768861027e284c09887e905f615fc50a413f88c633bc5f94131943e27d469886f50ec2284c3f4878317ce15fc63b8a150a8a156c1b540ed9412287c50d892d0c52003c34b87a70f461e9445988b108ea225c63b857f0fd2220202eca1b007a003c02e8d6905fa211c41f8c710ba61dda02eca0f143600f449686970c5228744fa8d31000a287c02e86790a162d3c58185230a1a130406b847f001e0da44f989ef078a2fc46478c910b56282404c875317da06b43808a2311be1514501825108c6284a04cc6dd0daa316c506405d93ea035c50f8a0f125a18a450e83690d2e27cc4f786f50ec21bcc0ef81db038207443a98c5117da27ec5068a0b0e52237c6538a25060e02fc1678a170df61f9c4238098807b27d450e83691436286406b8145007a01741dd87ed077e0c0c1d480710aad0176507803d00ba286c49489f51432035c50e83690d2e001469883cb0a4602745a7812b0cf213fc31688c30e0a283450b81fd0daa17f4311846b0eb5029650d8a19028a27d406b8a1d06d2001469883e31162220c1e5852307ba21cc4388a13013613f4501830306521df202eca1b125228640a289f501ae28741b48697000a34c40ef8cf903b6070409189fb141a17542f5880d194e1c941818a091ab2177c1ed805d008321845f9403d943628640a289f501ae28741b48005143e130401e84fd0a460eec3f683bf17f60f8c03884950752227c3918c70807b00f450e8a1f0982286c50c814513ea035c1b48a0f0d2e001469889f7000627b44f881df03b607040e889fb141a282c65383071ab216642b0852307b6141c054804b09ae1374052804110c22fcc14983cf04e609c450180cf116a31dc2a685450a560e7443685d5172a10aa067ca1310c2285c4fa8a1d06d2283c34b87a70f4a27cc4f7889f0b2e1e0c2ee8ae115be289457c8cfd112e1e843bf87d88083285c4fd8a1f0982286c0a28a0f0d2e1e9c3d289f313de1d8437981eb019e22cc458890b0e3e225c63b8545035a1d4c2f18c2f0cb220ac45f403d943a287c2608a1b143205144fa8369000a00f427e8523077e0f8c4518494807b287450f84c1143628640a289f501ae0da45078697000a077c0ed81d113f6282c65383071ab216642b0852307b6) (ReplayFast.packedGroup 6 0x1a820bdc6eb0c52003c49489f313de1c9439386c30d8228240fd80c710a2136442e84830bbe28542e7861b104505464fa801101aa286c00489f313f20c0c1e289c90dc20e9c35089cf012904fe50d800b034618a4007892913ea004450e81d706d2035400289f313de04ac27f862d141a137450b87270e3e1f4c0fd8cfd109a0ea418183c4827702940058a1b12521a5c50e800513ea34c40088369110a282c38286290ebe012c0878131001e035461a8d5318fa224c2e987d3142e0cc452b84d90436164409d8a0c826318a450d800f001624a434b89f5143a0da400880051a62275c09888610ede27ec5b48b71109a1e7c3378d050a1a04ac50641319436002c0d1830113ea004450e81d706d203540028d3116262ddc50183c7008a05a4161851b0582026c04e812b0c5a0326064801d00ee0252087ca1b0016068c50e800513ea34c40088369110a282c382892903ae03544f989ef0ec21bcc50883cd05421464166809d025613fc31688c3078e283426e8a1711e623e42fe87c30ffe1bba052c011000a286c05e879d1436001400880bd1432002c50e89f51a620da44428a0b0e0a24a434b81d701aa029443089fb02da03b4079cbb9077e1fb418183a90aad03b64fd8a0b13ea0da41e5852307a2026c4618d3300f6039435540bd943227d450e81d706d203546988a1106ca0c1c1e5852307b60a4c04d832909f9012e0058a1d000a27d450d8d3100220da44428a0b0e0a24a434b81d701aa27bc4fc83110a2e142c28685190a46026c015807b009618a40d18bc50ebe0f344ed8ca713f605b46998265136a08143558a0311d622d433989c70dd9002e50e800513ea286c698801106d2221450581d701aa27dc00189ed13e2287c18885170a16143428c809b013a00ac03b800b017a321c5e38a0314120f3c1e680ed10c227ec371816d0fc22c146998023033e006408b83e5022503b64fa8a1d06d2287c00880050622148c50d85190056145c0eb80d5017a321c50183cf071a012c69883cd178e2824005850b013a217c2868885141632b40128ca718fa27ec37187d302da1a945828a1704ba1424049821304721b2a05ec00b13ea286c698801101aa28741b481d7000a287c188850b013601dc28c802b013a2b2428685650a2e13044428a0b13ee000c4f689f10dba1b544fd8a0d02da08bc0da80831a66099407e83b101ca08140fb80f51406030420483cf07021532005c9f5143634c400880d5143a0da40eb8005143e0c44285809b00ee1464015809d159214342b285170982221450589f7000627b44f880bd190e280c1e7838d079a002c43089fb02da1f8412e8d33004608dc00c83b108121532005c9f5143634c40028a1d06d2004450f83110a3200ac28b81d701aa02f46438a03079e0f34291838d0096142c04d807b0a1a13044428a0b0f4600946538c7d13f61f540b68d3304b618e4105800a804b27d450d8d31000a0da428c83cd002203540eb8517178e282464782f90a16026c03b802b013a09bc14d802504fa285c3e98d4b13f605b412e8ced046e025205ec9f5143634c400880d5143a0da40eb8005143e0c44285809b00ee1464015809d1592145c42f8565098202f40a2838d072a28641e787830c5224b45018c77109a21441ce81690a961f2c1328a17046e0aba05ec9f5143634c400880d5143a0da40eb8005143e0c44285809b00f601dc28c802b013a2b2428b885f0a4614342b284c1110a282c3d1804b0c5224b403980bd1422329c4fd816d0fc234cc01180e501e603b410584cd0d561f543d7884c81db287c4fa80d50a9203b413240f3943a287c2608a0b0f46277c00582210a922ff4076c237076102f60028011143627d406a8a1d03ae287c188851710be0da429185190056012c039892d0c5234c4285809b00f601dc04e8ac90a1a1594260888514161e8c4f989ef01da03cc4e988610ede27ec0ea884d16e205b43f080e50f3e008c0058a23044202f41d8854881e7286c00289f506d200ac00880d503ae217c50f84c11a6227dc00189ed13e22fcc1e78a03073a05a42a48ac104ca14bc1198237018228245ca8c8e81db27d41b48a1f14360014015804b0022035469887610de626cc18389d70b5e0f145f98a1707521dac42387c680e7286c496862913ea34c406a8a1d06d2075c50f83110a16026c03d8519005614342b284c1110a282c3d18c35116231dc2a2820b040a094c50180731422329c63e8d330c1a1f54005407393ea28741b4802b143e081450183cf04a6082c2608a0b03ae34c43d1815517e6274c4dc84cd0c1a34ca025c9f50022035450d86f50de228643f683bf07c62fec24a83a91426227c6ae8c7080831bd43788a13079e1c6c30985c30f0d00f61e388b080571e740258a108023286c5078697000a27d46988a1d06d200f40078629125a00440a2802b024620045cd88510f96285c31683b309b21644285850d0a42010402e808f141a1b5436c876d1a4a282a02eca17063227d2020ca1d09b20ecc507862913ea27cc4f78b9d0be62ec442082410ba2282c2bc81b10906283456f8a088057286c0088145141e00f44968629001e287400289f50dea1bc450f838d09820e5450983cf0f061e1c4268851140631dc02387cb142e0d5c28780410056282c3d481b1044627ea015c0411436287401e8a0f125a))))) ((.seq ((.seq (ReplayFast.packedGroup 6 0x32434480a3143e363400f80a50a4e009c6988a1d03be142c1b480f3013601e45058a0f0c521a5c49686d51606043e5068617019a295c02940f380ca019c24d40cd943a283426d87a50012241446840c98146007c50f800513ea28641b1830b01ae0e146ac8523014b27d450e81df0cf1028e00280a3012e2872051c01f143e00144fa8a1906c60c2c06b83851ab20f640518a0f02e2076412d821f03fe283450586d713f6109450e40a393ea286406b8363143e0e14002830b1ab2148c00f8a1d098210941364081941e09642f1833c80430814501820b13f61e543a58d16803f287c00289f5143a007c034802101aa05c401286891b1a025c01385270621009650e84c113ea0da40028a1909120c2c57588630846148c2588433043a00945064069943e17141c28a188043007c50e8a1f000a00c43448d8d012e0084013c49900d2125a010ca1f003e00c4010879b000a287404b8a0f0c52363434484c113ea0da43d387a50ac6127c29384b70a9a087432a88c50da606b450684dd0ad615b42b489fb142e0cf402986930fa622642fe85f90c9e33f4040803710220334051872e8043001450e8a1f003e00c404b8a0f0c52363434484c113ea0da44fb800313da27c45088309006e12642b18527094a12a425b854d043a2d8c32a8293052a06b45068a0b09ae09cc138833d1a1211245048027004207c204bc42305121e6c5084031941e287426089f506d2001450c830b01ae3564077852309620874506802509122d8c6848a0a804b218c2128423051228442f3885b04b2310a00fc9f5143a0da450f8005178210dc00f80d502e2075c18885170a32149c42f802b037a126c17f8305191e0f3c5048a030466081461d401f800a287421b8bc1143e13044fa836913e627bc37a86f1141e1a5c0de8011001e18a44968bed0ea606b400f854518060e341ca8a13079e01043c1878710a2280c45584690df605ac1848a1709b2184200fc005141e1a5c0de8a1d086e2f044fa83690ac615945b1812b118a282c50689fb1a12329c184849a8023283c34b81bd143a10dc4fa8d3106d2286418580d7028a35640d383cb096228345a78d090935002e07280f4800b27d400880d5000a286c69889f7000616f44f689f1143a0da40eb88851416002c01880970346009409584ff0c5a283426b84dd142e014c2fe85f9014a1b5c35c86b7013a27ec134812705420bb40b6811d10be2f1c1e6825d04b634cc5048b3d0fa615cc2b8871701ca323c67e82f91022007c08981170156280c438866c814b001450e89f50022075c012862d142e0da40958a0d012e13fc26e80530bf2286c69888851416002c46184fd0346249c06a85bd13e627bc0528327028a0c9456e809b05420f343e98b6914ca182a012ca1b0016025c0d1803113ea004450e81d706d203540028d3113ee000c4f689f10a2e142c286851d178e026c564809d141201dc64782f9004a27ec0b6811d04ba008c11c8229046e0304154822f000627c44f689f70046045c5048c8f13ea34c45068b05167a025406d83ad09020a0c173402593ea286c6988005143a0da40058097034614641e68031194e218401240a59436002c04b81a3001e00c450e800513ea34c40088369110a282c0eb80d513e627bc09584ff0c5a230c50684dd142e014c2fe85f9013a09a409382a107962f1c1e68a090fa6323c6a58cfd05f22fc44fd881116d205b43058d3301ca0c72029ca170ec21bcc0294097801627d450e8369002203540028a1b143202f40a2879d01e6004450e800513ea286c6988369110a282c05280970256283436b89fb02da1a940eb862d142e13fc26e803101aa0f641e583d1178e097404e811d141208e42fe86490d95031e50c89f503ae0da406a8d3106ca0c1c1e583c90136032404e40a5806227d40088a1d03ae0da406a8a1b0a2e148c5e3804b1995025e50d8a19028a00c44fa8011143a075c1b480d5000a34c409584ff0c5a283426e8a17012e0c0c6ac83d907960f445e3809d141217f40528ca713f605b4582825d04721b32052ca1d13ea0da4002801103ae13fc26e862d142e1d84379812b141a286c69880d51432051404b83031ab20f2c04e85fd0f8a026c03b803107b22f1c5048ac910be0f7c1ee858f09ae02f43ce800b0ee21dbc1e382590656222204bc005143a27d400881d70c5a285c1b484ff09ba04ac5068a1b1a622214505800b118602f43ce8a19028a00c406a85bd13e627bc3b086f314260b8c6bc83cf100620145018add02d2182c2fc87c3075218741df86cd07b20f446a780968063002c50e800513ea286c698801106d2221450581d701aa1e9400480310daa28340958a5709b6142c28685190a46285c04e809901222824647804b03460f343e980c70f9a2342025c7ed143100c60058a1d000a27d450d8d3100220da44428a0b0e0a24a434b81d701aa00044f9804b028a00c450c8629034620045cd8bc50ebe0e3c42887cb0c3a243450b85ff0662295c26c82130b22142c28c8a0d10ba026c1e68725112601ec59c817b0d9d012e0058a1d000a27d450d8d3100220da44428a0b0e0a24a434b81d701aa00244f989f90096029431481a3178a1d7c0878131194e27ec0b680ed027604fc2c8850b0a1a026c564809d0fc234cc214807700f6008c07286b30dd605440bd8a0d0322) (ReplayFast.packedGroup 6 0x24698801f141a08bc0958a570a2e142c12e809d13d602442758052803f009450e89f506d2001400880971a622214505801f03460c14344817101aa001c0ef89f7000627b44f886d50dae27ec01c85170a161434293825b013a026c699811d0936102409b8023009700645014039804a28744fa8369000a004404b8d31110a282c00386d713f61b5400f81a3060a249c344817101aa077c188833109fe230c50b84dd00a617f42fc809d04d2049c24f8bc704b634cc24d8a090e2e039409b846d05b623ca008c005004a05c44fa80d5143a001c0ef83691432012c008830b07b20f2c29183d1096209745e3821f0472282450680390662236427f8a17141613742b886a5092234c404e8d4f0bfa1b2a01cc9f5143a0da402583d9004a03540028171000e077c008821f141a2f1c504825d0472148c3d28863086e0a2421184250866176450889fb0eca1b5c3218a0b0ca6131c2ba8502804b27d450e8369003e001450780110d12025c495862900720094506812b0a4e009c064822b00c201940378a030102325a012c039000a28745078011012e1a24003801f13ea1b540128a0b00de236429380c88073283c0088629003e24ac0028a1d012e27d400381df06d234c400781a30d2e0094506812b0a320f3401c8b0314161b940d88d4b019b1f4c50b403993ea28741b480050022025c506812b0a1a142c2c884db1a621a2400381df04820204066861700be014c2bc8a61075e340a012ca0f0c5224ac04b89f50daa1b643b681fd141627ec5018711098e05bc0734011800e27d450e8369000a286402583cb0a4612c4008802513f6109401c4025800e27d450e83690dba1b645058a0d098e0872008c9f5143a0da46988437169e0ee436a8a0c800f27d450e8369000a00943448097000e004406a817103ae044e064849f0a4e0cc427f8a1709ba014c08783b9006e2dac506410f94221f4c32740c98922009c18284128023001c0028a1d004a025c34489f506d2007c5078031140608ac01380110a4e0ee450640318d1e2eaa008ca1d13ea007c0128d1f141e18a44958007000a025c34483690f461e9437986f1004e149c25488d90c5a282c50b8bb115ca00342f28693038a115c434803717e61f4c3bd4007800a2874012809713ea0da401880d502e2075c0038011141a087c28b812a802327d450e803103ae00140b880d5004a007c0d183051a62025c34483690022126c24f8527013a0cc427f8a1709ba02862fe8052802327d46988a1d06d2001401280970062221450581d702e2035400f81a313ee000c4f689f10456115450180a113f60044285850d013a026c699811d00460062008c01f13ea34c450e8369000a009404b8031110a282c1158a030e2611b40eb8927002216f44f989ef066213fc4618a1709ba23cc02987eb0ffe1fd42fc8add0c150286002822b14061a4450589f503ae007c0d1800f1a62025c1b485bd13e6329c3a185db0b9e170405089c3138a0f34502851911863432050c6330d2227d46988af118d2197c58883cd114a111c1528d550855001e4fa8d31143a0da40028025012e00c44428a0b02e2035400f81a3060a249c0078689002227cc4f789eb13c618a434b87050ebe0204393871f000e07ec2368851109a126c3e585270662285a040c005143a025c08789f4800f18a44f18927001e1e9c00489f313de1c9c38f81fb10a223d44f4800680630014012801f03460c1450e80970d1227d450786290d2e2c7c5d88a03141605ac1158cb111b100964fa8a1d06d2001450c830b01ae012c1ec8523096200940b881d7006202041dc80a116e613fc01c8491141a282450a89fb08ee15c431785cd08160972040c9f503ae00140b8836900960f541ec8a1901ae218c1448423084a179c0068a1113f6203c3bc8765142628541c1847307420c3c506822f043e136c0bf8b6e806327d450e802503ae00140b8836900960f4429183cb07b2286406b8d31086e02f44428b4f013a0cc41dc84ff142e283426e85fd006209745e382391412353c3664031800a10dc4fa8d3103ae05c400f89d90e0a329c076402593ea28741b4804b0962148c50c80d7000a0c2c00f87a30f4a283c01280ef006223641dc80390142282c5068a090e0a3424261886b0101012e4fa8a1901ae0014185801f00960eec1de8a1507060ea450987630aad00c650789f51432035c1b4801f000a218c1448423084a17ac2f38a1113f6195c2f984b30ef21d9421f8241088e2854239804b06de0f5426d8a0d067a2eda012ca0f13ea286406b8005061628741b4801f1a622f0421b81750d2e0f2c29183d109622d3c1dc8705141a2e7c68485dd101a126c236845d14062cac273860d196e34ca008c01f000a27d4064801102e20c4429380250d123634013849b060a068a012c9f5019200441888523000a05c406a8a1d06d205d401240118192287400f800513ea00443448d8d0062009c2938679147e03ce68f8a0c8063283c00886290192287400f800513ea048c0d18b1f0cf20c14501852706a100460028a19070a00c45e080108193287400289f5086e025c50c80d7070a00940b88030814717ec094401f943e00140648d8d0d12028c00f89f5143a02941b481df0a2e142c2868527004e34c4079809b00f2282c089817109360bfc6478a0901322f1a089c9f5000a))) ((.seq (ReplayFast.packedGroup 6 0x35c50e836910c610dc1448423084a179c0068a11101e27ec6348765142628541c1801b07960f742588b4f0c66280c22e804509260adc16b83c8804327d450e801f03ae286406b8369000a288450d855307b20f2c29183db169e00e401080bd09fe0c440158a1f01ce096c01e87170d2a02a2073ca1b122e05a467f82d2807b27d450c80d706d2075c0028a211436154c1e5809d169e0f6412e825b03321c5c05488610079008601c8a1b003e287401080c7019f179434a842f13f5031e50d80051442245c43189f506d2286406b855307ba05144418a13060603144fd8ca7078e031c3c988ba818f286c65380051442245c44189f503ae0da438e803c818b218c50d89171106284c21785e70ba622245ff8d47111a280c504804f166d00f650d80051442245c4418a13143227d41b480d70aa60f2c5a783dd028a329c1e384cb07de031a010c863007227d450c80d7143a0da400f81d7000a288450d8553079602741ee85230ac20f640a28a1f0982321c28184a1140600f45068d89010602240cc8a17109e097c417816d004227ec43a80b580fe329a01ec01f13ea286406b8005144228741b48a1b0aa60f640eb8039143e321c501856109821284291850310c60f2c04d8077159202745a781c907b60f441ef83dd028a02d45a58a13060600f40b6816313f608fc50485d3164500f60028a21119a068450d89f503ae1d84379825d007a032c446888b111e282450a804f162e285c04a85fd0f8620d409a40b5800a28844fa8a1d06d2286406b8a1b0aa6158400f8a1f098212840eb85230a06218c01c83cb013601dc564809d169e07241ed83d107ba0f640a2889d007a052c0b189fb047e28242e98cd0807b286c43189f503ae287c6438a03172e284c0028a21119a068426084a1044a27dc12e825b0196079401e8a11194e1e744fd8b8b0842051c005c54d096a02d4045802309da0484278800a807b284c43189f506d210b44fd80210f2a051c2df828105d100e650e8a19000a28844fa836901ae286c2a983cb169e0f6c1ee8523028a007c34b891f007202f4188802b143e1c140548ca710c200f2054c9f506d20f2c0e481d713f605b40764039800a288450d891f0d2e287450c89f506d2035c2a983cb169e0f441ee8145003e218c5748a1505fa00e438288831426020452f8c75141a28240b1804f0792011c0228a03165618cc31c8b5513f5020650d85e30bd600f46a94039943200145108a1b10c62ba450a82fd143a08944fa8369003e075c06b85530796026c03b8ac9013a2d3c1ef83dd0a4615840a289f7000627b44f887610de6287c2608503007228346c480830122022427284d5142e1f0c41a80810a8a100c2a44081800627c44f689f7051a286c4318ae9142a089448f86970de608140fb8a0301822d2c50982a900fe2844143879d14520b9a03fc1f710c610b43868c77004100e60028a2114362ba450a891f0d2e27d450c80d70aa60f2c04d8077013a0f6c39481a1119a00e426580931536329c366807f19d6041201cc72913e627bc3b086f3142e0fcc2fe810b0f861a7c4168a23185e1d7a00fc9f51432035c50e8369000a2884507801f007601840318037006a34c450881c513f6286c01c8081143e12cc2ee85eb101a1e246ac85230962236424789bf1415020650d89f51432035c575885b17ad00e65088a0f13ea286406b8369000a28844318289101e17ac5098bb5062612cc1c18561143e130442d82b0803f283c4fa8a1901ae28741b4801f007203bc04080a914162d3c28588d88153287400f8a0f13ea286406b8369007203bc040830b000a28840548a1f12361c143a9875b0baa17742f5872d0f1228246ac81650e922e9a054ca190616283c4fa80d7143a001451081a715d6283425887291a12123c529845b140617ac4e8408194320c2c50789f501ae0da40028a2110c60a2421184250bd6179c5088779176a0c4c6c385610796085c6788b4e8073007c50789f51432035c50e8369000a288421b8175028a1a5c48f85610796148c1e883d507b62d3c01580390e0a2e7c3ad85d5101a352439987290e5a361c1e68a0d141207040b2874918b6121c5c94039800a2884507891f0d2e287421b89f5143e130451f81bd141a15143948d40803f283c4fa8a1901ae28741b48005144200044f987610de6286c2a98697123e15841e5852307a62d3c00f80390e0a2e7c3ad8ca10c3e1ca40948a0d00fa070429c8a168073001451089f5143a0da450c80d71436154c1ed85610796148c1e9801f00562d3c507891f0d2e27cc4f78a1f098228fc46280a9141a27ec4668729194e2be43ad81eb060e352437b8861122a303c583888f019d007e50e8b4f000a28845078a1b123e1a5c431801f0e0a2e7c3ad85e31b0e00962178778803f218c50e8b4f000a28845078a1b123e1a5c50f84c1004a28343948157085e08fc00f4025943a2d3c50789f501ae0da40028a2113e627bc3b086f303820d6c04e8503142e024427287c3106620b45118ca0803f287c0028a21141e286c48f8697018900464fa80d50392282c4fb800313da27c44fd81d30136027408d811d04b601dc0728409026e03d401180fc800f204c44b4005800a27d450e8369000e077c01280d502e2004434480970226001450e8011012e00940b889f501aa001c0ef83690f4a) (ReplayFast.packedGroup 6 0x32c17d82fd05f21d7c65383cf13f6304c6998a03032a008c0718137000627c44f689f70492287c00285450a9211440f780c1048614cc080413b82da05a40b189fb140628243968c88826b18a450d85650942145c50f89f501aa00145108c91123a003c4f989ef04ca091c3af8701140604d40a28137872a04ac62285ec826b286c2b284a1143e27d406a8d31000a28842a28bf918ee22d42cb888d008e2824027829c814727d46988221040a10a45018861079a0f3a039ca1d143e130450d802113ea00641888565094203540028a21003e32446988cad00e628240958163009e028a010c019003e00145108a1b123a003c4fa8d31143a0da400089f3141e18a434b805f18021ca42328731141a04a450f81c114ae1f342608679142e014c2b285190a36206c3e9890314220f3445a8a130c32117a00cc0051442007c50d8c91123a003c4fa8d31143a0da4431802101aa075c06788b3116232b400c888b111e21cc438886f1412068c5018163009e0be4022829d015a0bac04d809d00fe140c05ac32506522d0a03fcb17007100fe4fa8d3101aa0724505891d000227cc31487050ebe297c3988903141a04a42848052803301fc50e8a1f098227d4431802103ae03540028a21003e286c648891d001e34c41b489f7000627b44f888b1195a31dc5048163009e021401f85030a2e1594285850d0a32146c14e825d04b6321c0e4809b013a2b2402382270462280c505807702562d2c05a854d1422329c63e87d313f6285c210808b0032030409085330a6a0402042ca1f13ea03540028a211922003c17d82f908d20f3c0958a03190e08142ac403f800a288400f8a1b1922218c6568a09009e00840b18a1f123a003c4588c7700fe27d450e81d701aa34c41b4808504d20a8416183cb015a097412d8c871902011c11382350462280c506812b16960f3c466803f016a28446538c7d0fa604143ea8a170d9a1b84098cd2d0bde18244048c44816b218c4fa8369085a0a044fd85bf0f2902160028a21003e286c6488863195a2824027802102c6247400788b3111e222c03f8a1f13ea28740eb80d51a620da404e803909c2138c54d8b170126022c50682f305ee0bac12e825b190e011c6ba8a03025604145a580b480ff287450f84c113ea218c01081d701aa0014510801f1436324448e800f1a620da4314869715d222cc4588cad18ee28240b1804f00fe140c2b28511010a04ac051c04708d20bec14e40859412058c0028a21111e1a5c50f84c10a8a088412681310ebe329c39489fb090e283203fca1d143e13040028a21111e028c00f862913ea075c06a8863192224740078d3106d227cc4f7807f010a0bec17c8a11194e11a450983cf18de070c082812b0fd21fec5018a17177e081427084e30a8a2834366855101260272042ca1d143e13040028a21111e028c03f801f1922282402781630d2e18a44fa80d5123a003c69880850aa202b4023812b0a8a04c41108a110ebe070c25541318982218c216815482570e341ca8c6e810b0014510801f1922282402781630d2e18a450e8a1f098227d40eb80d5123a34c41b4809b013a2b2403b803906ba024c042863509c6134c58b8a0d0d9a1d7c2af82f1020a0ffc1108ca7029e152c20f8227041d01fe34b8a1f13ea28740eb80d5000a288400f8c911a620da40a282fd13ca036437083b70746285c01c8cfd013a211c3e9855105420b0c3b58a1118062774137802d00fd028e0028a21003e3244504804f13ea28740eb80d51a620da41e5852307be0274281803906ba024c31a84e3162e283436682fb194e041201cc00113e61d843798a171036232c3e185fd0145008600f80051442286c48e800f13ea34c450e8369000227cc50786290d2e02e460088b30e5211943988903141a287c09481c10982014c047863508ce027200fc9f5143a0da40028a2113ee000c4f689f11432035c00f81d700420184031802f005234c450d817f007202a450f803d02272ee41de838307120dec1c38a1314aa298c3c183a314062dfc06084a703ea096a01eca1b13ea28741b489f7000627b44f8852309620a6427f4039800a288400f89f5004234c40bf8a1b006a27ec01b8a11005200bc031806100aa00ec02c8a1d03ae286406b836910c60a2420e8417101e10cc63485d90eca284c50a83831ab20f641e5852307be097401c8a0b098e270428180cb0332283404a847b162d00e62588523143627d450e8369000a28844fb800313da27c431986371406113422e886d0b46124c281847b09aa2832010c9f5143a007c0eb8a1901ae0da4010830b02e200e401e80a9143e03b45dc810b87060e24509878316fe127c293809b064a13f2076ca1f000a28840bf8a1d13ea0da44428a0b02e2075c4fb800307b20f2c29183d10962097412d809d159213fc27e8491091e10e40f281990e2e131425d840f07f6004418a8a0d0b5a117410c40a993ea286406b8a1d15d6148c188403d803e28744fa836900722214505802102e2286418581d701ae001451087610de605d40a280bd07b20f2c29183dd07b61e7404d809d149e13fc27e807b143e1324194832d122e00f412e825b03321c5c50680a90d5e23346538695138621845c98d4b0d8a0f1c14d87df11f222f41a188fb0f8500f64ec8705194e02a201cc01f004205c450c830b13ea))))))) ((.seq ((.seq (ReplayFast.packedGroup 6 0x2832039ca1d000a28844fa8311147e23145078a0d13f618a45804049803e287400c809713ea0da40028a211a62003c64882ff00e603540eb888502e2282c05181a30092145c2868519079a036c12e825b03ca1c5c09f8137994e352c137829b02371f4c070c27d142d036e4fa86290e0a276465384288093007c05181a3143a006404b89f506d234c403988851416075c0028a21192213fc27e80db009204dc34880e0809305c44fa81d701aa0bfc04b83690e261c5c501825b0456011413484a70936099c04d846f08e2012403b85a281c300145108a1d003e0064039809713ea0da469888851416028c0eb84ff01b6230c527817101aa24742de89f313de03844fd813710e218f447987ff0fea07ec5768a050d56039408d826b024e0bbc12e809d02961d0401c88a509c61bfa0a5cc9105fe2474007878b117a122c4468a09009e01fa09bc0e113f628744fa807303ae0da400f8019012e13f425d80a31a62221450588c309fe068c0b880d5000a288464882ff13ee000c4f689f1140608ac02281010d5601ec04d8127093e02b4699811d0936012420a846f140101360cb804c820327ec3d185bd13f2039431f40e1800a288450e801f003201cc04b89f506d234c44428a0b0146075c27f80db1186293c0d1817101aa324417f891d194e09bc09b8a0304560114070825d054e129c0808266826f282c4fa85bd13e621c468688f30ffe045e3fa8a0481c3329c13780051442324417f89f51a6208ac02280e1013a0a8424f80ad02030a6c16e849a81c3329c64889f51a6200e40cc827d141a0a7c14d40db923a00044f986290d2e1c144f3875f14be1cc431a812900a5028e00f8a1d0032025c4fa83691a6201cc4428a0b02e2075c06a80051442324417f800f13ee1e8c00189ed13e2287c2608d8d0622145c285850d0a32149c04d809d093601dc03d847108f20384105820514060f3c1e680a313f634cc60980e50046133408b89e1136e09740ca80da81c327d42858ac901aa02742b28517143e1514132854b06fe04ac06581ef008e079a039c019000a288400f8c9105fe24744fa8d31143a025c1b4800113e6283c314869700be3004590872908ca1cc45048a0d0252287c0b2847914ae1844010c4e500a5006600f89f5143a0da40028a21143634c40078c910032008406a81d7110a282c03981a30202038428b8519079a039c12e825b03ca1c5c09f869510c204da09fc9f5143a0da4285809d0196026c03d80771592143428f82f9141628844fb800313da27c44fd8d33023a039401181950c02092404a80c1141a1324460830d06fa1cf4199824304ea013c0f1829c826f286c64881a305f227d46988cad16262824501804f008a0a72070c101000a288400f8a1b192201cc0d182f9003228744fa83691a6200844428a0b03ae035446180e100de1a54348868b13f6280c5048045009e049405682671a66026c12d80e500f61c5c30040e180e6008400f8a1b001e001451080e102d2058c5018b15141103860028a2113ea28741b4801f0042075c039801909fe04d427e81011436068c06a8d31026e0c9404d82690542096c1e6886101c104de0028a2113ea28741b4801f0042075c039801909fe04d427e84c5143634c44428a0b1186040464881a305f203544fb800313da27c409b89fb01c2096c134826b0596026c04e813f1a66047403b832900461c4c07284150b46078c50182ab028f114c15f40e193f601cc4fa8a1d06d2006450d8d310042221450581d7118613f427f8101003e068c06a80051442324400787a713de27e438b813f04d2049c12e8d33023a079407281970d62283434f804d140621c41308673111a198c0a48a08809b2884506873d05f227dc00189ed13e2011407080ad009a01240278d50827f27ec50d8c9103460be4505800f13ea34c41b487a30b7a27e404d809d00ee01ec01c86ab0116137c1a1834101ca168c08d863f05560bbc5a68261111e0b9a09bc005144232440d182f913ea03546988ca710c209bc1e682a705420b3412e809d078e066401c83ef053e283209aca1b1922068c17c89f501aa24740078d31116632b4589888b111e28245018163009e011405682eb00fe0272080c01f143601cc0d18019143a27d41b48d310042221450581d701aa0014510891d0c521a5c3828a5f0ebe283452b8617142e014c3e68c1f01c71f4c05fc519079901ce00c8a1d13ea0da450d8d310042221450581d701aa0014510801f1922247400789f70f46000c4f689f113e627bc50f83110a2e142c28685190a46026c04e8ac900ee01ec0398c8714060f3c17c83cd01c621844fd816d0236047412e825b01ca065401180cb03ca082c26686010d66283404a80c10faa1ebc34f86e1017e311442686270c15038e50f8a1b003e003c01089f501aa28740eb80190622145c0398c8714060f3c1c683691a6214641e6850b013601ec04e84c10aca128428d850d110a282c0028a21192224743d188b1195a2d2c63b8a090a8a058c10581f704ba032c05189fb1a662e04072870d099a1f5463e40a3943a287c26087a30012344c6a587ad118d01ce4fa8a1d06d200840eb8a1b1a62035400c8a1f0622142c04d8077159202742608565094214642868517110a282c0028a21003e324448e800f13e627bc3148073014604ec1328135048e) ((.seq (ReplayFast.packedGroup 6 0x284463e87d30faa285c02c83cb0a1616bc28188cd02621b2a02cca1f143a13044fa8369000a28846488d310032009c0ec80d513ee000c4f689f1013a026c045813300ee153406085350a6621b2025c9f5143a0da40028a21192234c400c81d901aa09a4179851700fe027200eca1f143a033c005800514422474431800f012e22c463b84c113ea0da46988019004e076402585510a16140c00e89fb085a284463e84690fa604ac50b854509c207fc50686d514150076013800b13ea34c40258269000a28840678863012e32b450481630032076406a8a1f0dba1b645058a0d03fe0072025c9f506d200640ec80d5000a28840e4809d14161b5436e8a0d13f61424048842d142e1f343e98a108017218c4fa8019004e076406a8a1f0f4e1e8c50c8363070a012c0058a1b168e0c2c50e83bb0512108c21283d907a617842f3800d1422203c4fd8c8704b6216c50988870396280c105866a8017009c50f804b13ea00640ec80d5000a288450c83630aa60f646438a030d22218c50e8437001601643cc88751715002e4fa8019004e076450c8363143e287426080d5000a28842a985230a0610dc112804b07b2321c50186911a620f2c04d80770392282c04e8ac907a215841c2886313ee27ec371816d085e10840d088cd109e096c2f380cb03ca2e2c63b800a80b3284c4fa8019004e076450c8363143e287426080d5000a28842a985230a06089469883cb013601dc0e48a0b013a0f741ec804b070a27dc00189ed13e2329c36b841f141a06e4044819909aa2824436825d089e323a025c9f514320d8c00c802703b2035450f8005144227dc00189ed13e21d343a7875102fe34c42a983d90796148c1e881c9013a026c50e8a0b0982140c36a86dd027628344fd8089033206745fe842102420814025404995fe2822013c0491436287c507806900b203646c68629000a28844918a1d00e613042b28527096e009c0d68aff141211e423e40d9800a288402f801913ea28641b1830b0776148c05240598092286c02c809714390166431804900d2286c5078a1f0032001451089f513ee000c4f689f114320d8c06b830b077615841e583dd143a0a2421184c1084a179c00a8a11101e27ec42d876514261b7436c854d0a8a28545058b4f141a07a410889c100b200a40418d010181012650f8049141e036431480051442017c34b89f51a62006450e807306d2077c285850d013601e450584010132282206cc0051442017c4fa801914320d8c2a98523014901265078a1f009218a40028a211922003c4318697123e00644fa87a30b7a28741b481df012e130461a8ae9195a22c44478a0918ee013c06c80c900ce04345818757141606b44e0813301b615143728111071a0e5465383cf159610b46454133803227d450e81df06d20014510855f0aca01fe03f850281b3287c5078697000a288448f88630092003c50e8097116231dc61a888f195a130400c89f503be0da4314800113e615440ad850b0a06036406d8a0d09c21394029861702521d5c30381ad0266010206dca1f141e1a5c0028a21123e218c024800f012e22c463b84c10c52006436c81fd13f606b4216854508d204aa06cca0f0d2e0014510891f00321b5436e8b03141a27ec39986a28193283c3148697000a288448f89f51a62006404e809b00f2282c36a8b03141a240c051c091011e014a024c863141e1a5c0028a21123e27d469880190ec21bcc50c836301ae154c1e58523143a077c21b8b4f0982027436a86dd0a0628344fd84e50122023c2178a170bc6179c3e18b03120e22ca01fc6971922068c17c89f51a6203546198cad162600fc5048a0302c600c602780450159007e50786290d2e1194600401d99da099200cc005144227d450e8369003e006404b80490146148c29380c900620354035817102fe0c2c247822b1b1a104c1c183c5002200dc0878a1707361dd2008c51713ea28740eb80d504b6280c38c83fb109e0794286850b06d227dc00189ed13e2026c04e8ac9110a2d3c008807704321a3400983ef003a0a72018c0c90146149c2858049003e287400c809713ea0da40028a21141e00c4037805f1406282c0b5822b00f2074424780630135032605185270aca012400f8a1d0032025c0028a21143e01a42608d8d0a8a009c064806b02e20c2c24740c9941e18a449181ad176a062400685d70e922822051c049003e287400c809713ea0da40028a2113ee1e8c00085bd13da1e944f8800913e627bc4fc88d9141601cc50f891900de035403581d702e205fc18584ff09fa230c26284bb0fca028c0578037005e00a4327810f148600f44238a1714de23dc26f877314fe235446b8a8d08722bdc5ab84a7152a213c12d81e5153a2a945568ab3157a0e5c1bd83c4815f287404b8a0b143e27d40eb80a3097613140028a2100d60c2c0bf817101aa24641b489f7000603b406d80d904d2127c427825b0192123c21c81e508e211e411583fb062a0fdc50488f304321cfc42380af07d2090a06cc9f501aa0014510809b013a0c9406c40db861605c44fa80d5000a288450a864d10421d9c3fc8557093e0e0c04e80d981b20d0401c40a3800a2884035830b02fe05c44fa80d50e261c5c501825b04562e82037c91913ea283c3148705176206243ac800d00de175c349868514121ccc39487490356) (ReplayFast.packedGroup 6 0x49c1e58099077628241c1880d164d004e00e8a1b14320c2c006801913ea28740ef8369001601dc01e83bb07060e241928a130f0613f42938b7e801b00644fa8a1d03be0da400e8a1b000a28844318289012e108c21280710bb2179c0068015143228444fd880f0eca284c50a838300360f641e5852307be008c5078b49109e013402a80290026282c37389c1098e11ec0cd80cb0a062c5c04a4013803a286c50e8097143200644fa81df051201c41b4842310c6179c4078a130706006c1ec8023141e2d244278523079610944fd86d7141a004c4e084c7121d004e00c8a1d003a286c21289fb0dae27d40ef82890bce008c0068863167e044404b8a1900e2109c1b485bd084628443b28a15101e284c1c1801b07b2283c5a4884f141a08b400580d704b61c5c32080051442005400189f113da27dc0268029051a01540f283df0a460f2c2f08417001227cc37989f90026285c14387d10096030405d80750406281404f8a030cea06340cc86a10a061324356404b87320b92009c019143a007450d842513f61b5c506800b051201c44fa8369012e108c50c88630bce203c509838300360f640ef8023141e035c5a4825b0e2e00145108015000627c44f689f7009a00a4009884f03ca0f7429183cb011e138404f850300ea012a026ca1d003a286c144807113ea0da404b84231432218c2f3880f14260e0c00d83d90032077c0118a0f01ae2d2412d884f03ca0f7429183cb084a27ec0028a21002a002c4fb800313da27c45a78b1b1592027404d86d70e2e283404481990026140c025c4c106522b4c10c4023943a007450d828900e227d41b480970846286443185e7101e284c1c1801b07ae148c1e5842513f600145108015083a00640ef89f7000627b44f886dd0db2282c5a78a0d00f2270426380290a0603f40c98185030603ec07b401d80160014510891713ea34c400c85bd13e628741b481df003a008c0d18c91009603544428a0b00b2283436a86d713f605b403980a509fe230c0348269024e097412d8d33023a0794026871701ca280c56a88710d2219ac47985c1022d01ce4fd816d143a27d41b488851416035400c81df0016001428b825d04b6079438b813e80d327d450e83690032077c06a809b00ee027456488851416016450686d713f605b436a82f90016001451089f7000627b44f880a509fe13f401c84c5064a0ca454d808b0ee603f40098249055601a413582cb1a6603940f1814701e901a615582f904ba096c0f2873d0e2e0864121804508a6013c16082be80b300644fa8a1d03be0da452b8a1700b20274150850b079a13fc3e983e880b3285c00c89f5143a077c1b480051442024401c87cd01c613fa025c023003a00644fa8a1d03be0da400580051442245c6988a0f0c521a5c02f802714161b5436e840116062834504861714ae316c50b80530a1a307a013c01913ea28740ef8369156d008e00e801913ea28740ef83691a62002c0028a211432035c0a2855307b20f2c29183dd07a20f6c04d8c29169e230c015807b004602f4013804b13f61b8c0b68d3304b6039438b8ad48097002c0028a21122e006465386950dae21841e38a0d117a32046604027804627d450e8369003a00640ef80051442286406b85530a4613fc69883cb169e02741e8800b122e1d343a786d50dba04ec50689fb033a0472011ca1d143227d4698800514420da406b855307962d3c1e8801d0032077c507869701321b5436e8a09093a223420085d51745007600c89f5143a077c1b4800b000a288448b8d3110c6033c21b8883142600746488b77162632b417c887314062824022815f009e008c06a8135053a02b428180b50135008e21b800b019e218c00e8b77001e0014510891713ea283c314802301ae04345dd875711da31146514023800a288400e8c91019e10dc4318cad1412013c0058b131406057c48b88831426011417c8c33003227d40ef83691a6202b4064401d80160014510891710c6033c21b8883142627d41b48d310032286406b814506060eec06283cb13f62d3c36e80c7141d002e0028a21143e009c005801d0046286c0358b470616363460b807280470014510801d1922003c4fa8d310016006401381d901aa287c50e807306d2145c28c804b190e280c1e783cd05f204dc0028a21003a32440078027143e002c039851713ea00640ec80d50096321c50183cf05f228741b485191a620f34285809b00f601dc4428a0b013a2b24291851d0a1a130448e89f70f46000c4f689f1001227ec371816d0d4a0474699825d04b6008c0cf80e503ca032c39e820b012a0924356824301821b84463804f029a0eac15487d50f5e3104170404b8016287401389f51a620da44428a0b01aa00640ec801d143e01cc285809d0aca130425085190a1a145c0078005144224743a786d50dba04ec50689fb023a295c0488195142e1f3413287d3040a0f34318401d8016009c50f8a19003a286c18580a8803b27d450c83630016006401380d5143e001451085530a460292005c00b003a286c04b8a1c803b0014510800b1922003c48e886313ea006401381d901aa287c50e8369044a033c04b84c1186632b4458888b111e282463b8163009e0074042804b190e097412d81b7140607941188235041207fc50683cf1696282c36b86a5071a27ec082842d0842))))) ((.seq ((.seq (ReplayFast.packedGroup 6 0x4c008810d16061d5c50581ad00f200544fd86e50d761af402981af02b6061c351818f030900564fa8a0f001618a450e8005086a286c067892f143e16545108013002204345818a0b00f21d5c0d6896d01a60344033805b06d2218c27d800f116622c42d38cad001a324463b896f044a13e44fb800313da27c465386d9083e00541c6826f003215440c382c3066e151c0c282bf066a0dd425c8173003900664fa807906d227040d78091142e1f3440d87cf10a20cbc3c088e0802b001450e84351436033c0058863143e16545108cad02222524653842d1296258c4fa8a0b00f224fc4b3895f125e003c459888f1336222c4bf8957116231dc4cb85a7132226b44d589b109f2267c27a89a109f625944ce899506d2261c4d189450dea25e43b089810de625cc37889710f4600042de89f312f6284c1e7804112a610c4303869d0d361ba44a3865b0252253c4ad89a70bb616fc5658943025625dc3f98989130624f449d89851036263a008c9f506d2218c00284fb086a286c067892f001e22cc4588a1f0b4e16545108cad001a3244504804f111e31dc5078629044a34c427c801513f610842168a1108d2070c0958a17011e02740ad86a30e662c0c3ab81ad002100566488a09009e223c314800f13ea34c465386dd05f6282c03c809b05420bb419b8015079e0e34137832f0032285c3e7863a8033324417d89f51a62112c13e87d5052d00564fa8a0b00f2026c0ad81431412280c0af820d015a281c0978115023d004e0058005143a10d450d8a1f0b2a288464880cf10c632b4504804f125e003c459888f111622c463b8a0f0c5225bc11289f51a6213e427d836913ee000c4f689f112c228341af872903fa2be44af8a0b12da06b44a689fb01d6041403c8967084210b44a3894912ea28442348c7d0fa61f540958985142e260c4c4801100b6019c06880d3002619a41e78b4b0cca25444be894f002a006400d89c10aa2061c1618547030a0adc25c81f3003b0aac1fa401b93ea01e449f8005143a10d450d800b125e218c067800f1166287c2ca8a21111e266c445897f195a255c4588c77132e169c4c889ad135626c427c899f09ea268427d8965133a26541b489871346251437a89790ec2260437989730de225c44fb800313da27c4049808b1286030400d893d12b605dc4ac401b934e14ec4d2401991360eac154833f05c1005600783cf000a24bc4fa836903020ce4567401393ea282c03c89fb07f2280a008ca0902c227d45058079143e27dc00189ed140e026c08c80df0aa2056c0c381531406151c0a7818503da110c33284b9025900364478a1f18ee283c31489f51a621e9c3d1800113e630045da80b90e661ca43988d871206241c506812908be014c440808f0cce02740ad86a30cba27ea005ca1d000a10d450d80cf13ea34c427c84fb10c60da44fb800313da27c450c85b70b4e167406b81450b72283c50f8a2115d2220c50a8a1305fa0034506800b0022282c5a786e500f22fa40c382a10586329c1cc83a3085a09bc38588b11172179c3ce81110cb600b401980f1008605cc0c140119432002c0068a0d000a16745108863086a286c2db8a0f15d2285417e85a7143e16e40a289f501ae033c69883690ec21bcc36e89fb085e03142f185e70782077458188b3074a285c30b89030f85002e002859d1442169c50f85b7141e16e421a8a1b019e218c37a876100161cc46c380110bc6179c5cf88b31162328c48388fd11da2f9a008c005086a286c06788630049003650c80050b3a28844318435143616dc5078ae9142a0bf42dc80cf0b4e287c4418a13028a27d469884fb06d21ca400586d50db2282c5a789fb17d20b0c217839f074a02042f38a1703fa30ac46488e31225002e00285a7143e16dc50785b9086a286c06788630be61d6c2f1843f085e31a2002c01d143600640028a2113ea28741b481df001a004c06a806b02fe2d1c1858011006e00d4017802913f600f400a810f0c9e285c421800b07060f141cd8a150c9a0d643fc8a09094e149c64088d90035002e4fa8011006e007400a810f142e00d44fd8a1b000a2884009806b06162d1c0068019143a077c0058a130c56104c5bf834d0a4e131c03e801b94161b5c5064015803a286c0028a21002601ac185801913ea28740ef8011005e05fc5a3800d005200f406a8369001627dc00189ed13e2044a008c01d14360014510801300d60c2c0bf8b4713ea03540068019143a077c00580150036145c293825b091e150c11580110825006e00a89f50026035400680271416006450e81df06d2007450d800b014a13fc27e88c3015d005600a801d14360014510801300d60c2c4fa80d5001a28741b480a901da2ee200ac01d14360014510801300d60c2c5a389f501aa003400c8a1d03be0da4085800a8027003400c89f5143a077c1b4801d1436002c0028a21141e017c009806100c600dc01a802f005227ec01e86dd0db2282c50688d90362149c50b848f021e0fec50c87911ab1004e00680051442283c02f800b123600644fa8a1d03be007450d802714161b7436a86b513f628340b78a57142e004c3148059021e2bfc509862b061228245bf84a318b5004e4fa801d14360064507800d000a288402f802714161b744fd816f143a0da40ef86d5141a1f8c35a800b143203bc18580130136) (ReplayFast.packedGroup 6 0x48c006801300ca00544688a0d001e166c00589f313de1c14581861700a6023c0df8a09191e1cac39083af03f6214442687cb003231e447a8adb107100660028a1d1442167450c859f141e18a42d0800f13e6165450f89ef09de27d46988697024600340098065002a002c50687a50012234430b8053011e06fc50487210e5607ec42688510f96323c1d7806700b6068c1b4887310de0064161834f0a160d2c18b85008033002c4fa8a1d06d2027c00c8501064a0ca419082b306a60d2a00cc9f5013e146c290805d06960c7c1594015941e18a40058a1d13ea1db40fe8a030e221c145058079098e1162009ca1d000a28842ca8a1f0b3e283c2ce8a190c52048c4fa8d3100160da40098a0b00f234d45b140138f4a002450e8005144213bc4fa8d310b42167c2ca8a1f0b3a286450786970c52048c00689fb00222344506800f0346002c1b489f313de1c14581861700a6023c0df809d14120b0c1a7850b191e1cac390850105f20ebc0fd84c910a2213428287cb10e621c4437834b1406011418b4011941e18a44fa83690eda07f450187110e0a282c03c84c7049500360038a1d000a28842ca8a1f0b3e283c2ce8a190c52048c0d184ef13ea34c400583690206218405f4007943a00145108595143e167c507859d143218a40918965001e068c4cc8697132213bc4d089a912de16844d8859b133a26bc4fa8d310016264c1b489871346251437a89790ec2260437989730de225c43d2800913e627bc61a888316ee2c4c449897d10e6254c501899b008a001c4fd8167001a015c0088969173a07f43ab8963141a1b9424e88d10482185c080894900a625ac4a189470362023c4ae81bf003a25546478b2f0e561c8433e83af12fe07ec4a7898d1316214442687cb107226141aa8adb04fa269c47b897509921aa446086a7133e25044c1895b126d00460028595143e167c50787050d0e0052006ca1d000a28842ca8a1f0b3a28642cf8a0f0d2e166c5898a03000e27ec0b381a3008a2ddc4398c35112618a409184ef0b4227d4698800b06d216f43d2800913e627bc00681fd0eae283446882410c2e1f8c029808f037e02ac04e8a090b0a049c2858c8f0e561c8408e8501075e07ec08484c90b4615dc29f88f6801b280c0b389f50e221c1406140079442001450e859b0b3a28642cf8a0f0d2e30d44498595143e2ddc3148123001e13bc2d0800b13ea0da43d280090522040c0038a0b0a16283446889c1035e004a005c9f5143a0da400289f313de218c21a84fb143634c4067800b125e003c45988b1001a03542cf85a90b6e288450f8cad1922223c4418b13034621cc50482f91406058c027804500320b0417580ad00ea01ec03c809d1416004401180251422329c2348c7d1aa61f4c08281010bc6285c5dd850901262834013860111ce311430d88510c162404483869f0d95009e4f989ef0dfa1c544768c450c1500960d18c9105f221cc0078005125e27dc4f689f113e627bc37a876113f209bc385801b05721d1c1be885105563114313839116622d5c5f38ba8804727d454d8083010e285c02988c91419006e44588291036133c50b401193ea035450d81a3140601146988c9105f228240b1804f028205644318005049e095401f814f02721b7408c89fa801b001450e84351436002c4978863019e003c45888b313ea34c427d8369141e18a40068b130346280c0228011195a007c648888f14120be4027815f003601e450586dd0daa2c0c4fd8a0d0e6604340ac86a28037283c31489f513e627bc5998019021a1d5c4208be08033201c4fa4011800a287421a8a1b001600340d18863019e2c4c5018045125e003c4588873141e18a4459822513ea34c427c84f509f60da42de89f313de2884449801113f61084216842f02ce284463e85d30fa6285c10d8015173a07f43ab8a0d0482023c0558019013a015c00e872b0e42006c0fd898a803b283411e8a08803727d450e83690016218c00889fb085a31f450887d3142e283c3148005086a286c49780cf09f20034589800f116221cc0d18a03008a00540fe8a0d011e13ec27a8d31044a22cc5108893084210bc2e9821b173a1d5c12085bd0156006404f807b128228c44ae8ac90dca04044a38617128625ac24e894912c625a44c689850b3a27544c1846912ea25344cd89910b2a26a44d78953110625f44cc896f1362267c4d08965133a26544c389a3128a1bd44bc876113021bcc4b986f112e227cc4f78681165e1cac390867d12aa25fc0fd894f10a2186c49c86ef134d00664fa8a0d011e280c4fd8167144227dc00189ed13e216140a181a90aee0b240d284b9027a041c51340159406059c4fa87110e0a062c5054011800a287421a8a1b001624bc43180cf001e22cc51088930b3a00345078629116213d44fa83690f4a00241488a0b002227040038a0d11a2028a009c09100a5001e507862903fa001c5f04011800a287421a8a1b001600340d18ca704de0c044978863019e003c4598a21112616745898a03008a22c44398883141e18a427a89f506d20b0c1a7870b0e8e2e6c42887cb142e0ecc0038a0d011e0d2c1a3831b051e1f72003ca0f0c521e9c3d289f313de1b6456f8006801b002c5078629000a287421a8a1b125e218c067800f116222cc27c84fb13ea0da450f85950b4e2884656888f001a))) ((.seq (ReplayFast.packedGroup 6 0x20042e3870b14120fbc0b18ba4802b0bd450c800f17761a546538c91034627d406a8005124227dc4fc802916ae2afc55a8aaf154e2c7454c8a8f150a10ec53d88b50ffe006c428400d93ea28741b48d31000a00240f080d5013601ec56485b71432003c00385a9143e2eec0d1826f1922248400589f313de1ce439d8735141207ec305816310a21c5430d881b008e2e9450b4003800e287400280090b6e286464885a9143e068c17c800f03c216cc4fa80d51a62002c1b4869704aa095c0068003141603ac03c81c9098e11645018b2b04c2011c009c88d1a2a02b2001c00d13f6287400280090b6e286431482570d2e001c64885a9143e068c17c81e113ea03544908d3100160da44fb800313da27c43828013141a12743f180150ebe006450b850903621384093850b013234cc2808a0901ca131444681e30d0601440564019801a27ec50e8005001216dc50c86290d2e003c2d48a1f0b66001c490800b0f461e9440d81c310a228444338801058d00560038005143a00242d48a1f0d2e16dc50c862900262834382800d001e24844fa8d3100160da43a2864708522144093881b0a49004e38286d514bd003634b8a1d000a00242db8a190b52287c0d181e10b6627d406a80071a62002c1b4800d14160724150850b079a27fc4308134801b329c50e8005001216dc50c86290d2e001c648800f0b52287c0f085b313ea03544908d3100160da438286dd007e297c3af8861141a191c53b80a680130014003892113ea34c40058a1d141e1a5c02f800d0012007c0098015003227ec00886e4803327d450e8369001a00240d18d310016001c0028921141e1a5c009805f002a282c03c809b05420f34314800f15f2352c50687d30362285a00ac007001a324400481a305f228740028921141e1a5c00986290016017c4fa8d3106d20d7c200870505222c0c5068a0913f61cc43238c5b009e058409381251592026c015804700f6186a004ca0f001a18a4007800b000e017c34b8005124227d46988a1d06d227dc3d3800313e200244f989ef143e13042d285950b4e00544fd81db0032282c03c809b024e061c150850b15b2140450183cf00da0e340e18a1703620cec26f84e309a61d5c0d687090df2281c0c280e9003a182c4138c4516e2244c3d8880911ba07cc29b89cd02f1007640a8adb1225006600a89fb143e283c00686290d2e0014003892113ea34c40058a1d06d20d7c2008b03141a282430b8a4107da008200ac005143a287c2d38a0f001a18a4007800b000e017c34b892113ea34c41b4800113e62be450681c1002a282c03c81b10136285c150850b1036070c08183cd09ca284c1e7805308be280c0948757041a181c0204015800a2484507862915f228346488ca705f61a5c4fa8d3113e627bc2008b03171a1b74504873114062ed4027815f0e06288c0158815015a117c0228a12801b002c0038a0f00be1a5c002892113ea34c450e8369000227cc50c800d002a16c42d381450baa17742f586230c3e35244fd801d143e071c17c81db0e0a0064506849d02520094013875b0056049c04c8a09111a2e8a015c9f713f200a45ab8abf156a2abc5538b1d15322a3c54289f5000216f44f689f113e627bc564809d0136020c044807714f6290a014c7a70f461e940048b5b07220f9c1f54027942e27ec02f869713ea34c44f989ef0ec21bcc3968bbf141220b462d804f02c21f0c0928903008a098450140198e52006200ec9fb143a001c00289210d2e169c50f801313ea34c40058a0b01d62d3c0938c931656280a00cc7050daa1d6a00aca1d000e00144908a0f0d2e28642d38a1f0026003440683031a92187c0a2800b00be27d46988369000227cc653826f002a00645068129004a285c3e6801d14162d3c03c84c705420cdc19787d1079900764fa8a1d06d234c40058007141e017c50c8145001a352400285a7143e203418189210d2e004c30f8ca704de005400c8a0d004a27cc00081290c461b74662801d0eb5009650c89f503ba0f2c1ad401d800a287450c85a7143e16c400389f506d21bd43b086f3142e1f343f7882d0fb21f0c4818b3880331ca436c875a802b001449086971432169c50f8013060605144fa8d3106d21bd43828ca314162d3c03c84c717d20cdc197839f0fde285a009c9f50382077c191400d800a287450c85a7143e283c003892113ea34c40058123001a004c50680150dca2d3c0c4812718b9005650c800d002628344fd8a1d000a169c50f8a0f024605142d8800b000e017c34b892113ea34c41b489f7000627b44f8840116062824399860f18b6058407f8303024e0f440ae82a30fc62b2404e809b08c20f04351802b010601dc0278399111e030413080dd1405004e4fd8a1d000a169c50f8a0f02461a5c003892113ea34c4005872903662c0c5018a0b169e049c649400d800a287450c85a7143e05142d8800b000e283c02f8697124227d46988369194e0a4457c830714162d3c50681b105420b0c1e5850b00560f1c23083c113fe22c41d284e510c233f41e687d91426200c6bc400793ea34c40058a1d000a1e8c3d28a210b42167c2ca859d141e287c50c86970c52048c003800d10ce004c0328015141a006450586e50362033416c40198f4a002450e8005144213bc4fa8d310b42167c2ca8a1f0b3a286450786970c52) (ReplayFast.packedGroup 6 0xa27d450e800b0002286c2d985a50b62166c5078a1f143228843148003007600dc01a84b3021e27ec36c8a170dba28340d88a0a8007000c0028a1d0002286c2d88a190b66283c314859b1442169450f85b5001627d400381270a160024506800d141627fc0d884e5142e014c08781c30c2e349c61686e5095e1d5a006c007024e000c0028a1d0002286c2d88a190b66283c314859b1442169450f85b5001601bc38280990091002600381270006001450e8001143616c450c85b3141e18a4005859b1442017c2d28a1f0b6a27d41fe8af9141627ec56c8ce50021001e00380030016001450e80011436166c51085b3141e017c2d88a1913ea0da404e801d002a02245064007800a28740008a1b0b3628842d88a190b4a287c37a87610fd6205446a8be68007001450e8001143616c450c85a5143e16cc4fa81c101e5000600589f5143a0da400287a713de27e46988007001203542d981e10b5216dc50f8a190346003c64882f90006000450581c904d2049c15083cd0036039c4fd80eb15b203e450188710d2209844468a09009e02b402386770cd619c410086630292098a000c007143a001400485b7143232442d48a1f034607844fa80d51a62002c1b4802916ae2afc55a8aaf154e27dc00085bd13da27c44f989ef13f200344fd816d003e17542f486210c4e006409380131a66039400b8a0d093a1f8c5ac8a43141202cc44687370d05006631386210031007e004800d13f605b40038a1d000a16dc50c8c910b52287c0d182f9001e07842d989f501aa2484698800b06d22eec00f8a0d0fc6007409382a105860d3c2858b59079a28240e1868b111a285c13088b5011e1384501887310de1404022831706960a2c1a4401d93ea00042de89ed13e227cc4f78ac9013a026c0118077003a290a00fc009001a27ec0b68007143a00142db8a19192216a450f81a305f207844fa80d51a62002c1b48015024e34cc07280170d221a2c50180311411005e09382f913ea34c400b80ad008e011450188710e2619aa00bc9f51a6201440278a09160a2a5a009c005143a00240f0800b13ea34c44fd816d024e34cc00385b7143232442d48a1f03460be42d980d50786005c009401593ea00042de89ed13e227cc4f78ac9013a026c0118077002a00760148b57157e2ad45578aa713ee27e400f86070bde02c400e8a78803f27dc4fc802916ae2afc55a8aaf154e2c7454c8a8f150a29ec53985bb0be200765418aa515162ab45848ab3154202dc55e400d943a001400485b7143207844fa80d5000e34c41b4800d0c42189c00d82a1003300ac00c8a0c8037287400280090b6e28642d48a1f0346329c137800719220be400789f51a62002c1b483cd0536046c6a540198c4e18844fb89f900522d5c55f8ab5155e2a9c58e8a99151e2a144fa80010b7a27b44f889f313de2b24626809d00ee008c53d80159486022c0468a171192014a006ca1d000a00242db8a190b52287c0d18ca704de1a540038c9105f2003c0f089f501aa2484698800b06d200042de89ed13e227cc4f78bbb002a0a8428c82cd013a026c006802300ee28342848089142e00e4521881b0a02214411d83250ffe1c2c05883ef154a191415d4015943a001400485b7143216a450f81a304de001c64882f9124227d4698800b06d20f3414d81c301c1003650e8005001216dc50c81e113ea03540038d3106d202740068a1711920282006cca7001a27d450e83691a62001400481e101aa026c03b85b71432001c04e8023159216a450f81a304de1a5464882f9001e16cc490800b000216f44f689f113e627bc13e809301160a6c52182cd002a209c62286250476))))))))))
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
def cut : Nat := 0x100000000000008000000000100000000000000002000000000000000000000
private def rows0 : List C6Projection.Row := [((.pin 0 0), 0x2),
((.pin 0 1), 0x82),
((.pin 12 0), 0x1a),
((.pin 12 1), 0x9a),
((.pin 48 0), 0x62),
((.pin 48 1), 0xe2),
((.pin 7 0), 0x10),
((.pin 7 1), 0x90),
((.up 1 [2, 3, 65]), 0x10601c02803),
((.low 1 [2, 3, 5, 9, 17, 33]), 0x2041081101201401802003),
((.cycle [1, 2, 65, 66]), 0x10a20c02803),
((.up 2 [1, 6, 18]), 0x4a03402803),
((.up 2 [1, 10, 18]), 0x4a05402803),
((.low 2 [4, 6, 10, 18, 34, 66]), 0x2082102202402803004005),
((.up 3 [1, 7, 11]), 0x2e03c03803),
((.up 3 [1, 7, 19]), 0x4e03c03803),
((.up 3 [1, 7, 35]), 0x8e03c03803),
((.up 3 [1, 11, 19]), 0x4e05c03803),
((.up 3 [1, 11, 35]), 0x8e05c03803),
((.up 3 [1, 19, 35]), 0x8e09c03803),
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
((.up 6 [8, 2, 22]), 0x5a04406805),
((.up 6 [8, 2, 38]), 0x9a04406805)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows0OK : C6Projection.checkRows cut rows0 = true := by decide +kernel
private def rows1 : List C6Projection.Row := [((.up 6 [8, 14, 22]), 0x5a0740880d),
((.up 6 [8, 14, 38]), 0x9a0740880d),
((.up 6 [8, 22, 38]), 0x9a0b40880d),
((.cycle [6, 8, 70, 72]), 0x1222340880d),
((.up 7 [8, 3, 39]), 0x9e04407807),
((.up 7 [8, 15, 23]), 0x5e07c0880f),
((.up 7 [8, 15, 39]), 0x9e07c0880f),
((.up 7 [8, 23, 39]), 0x9e0bc0880f),
((.cycle [7, 8, 71, 72]), 0x12223c0880f),
((.up 8 [7, 6, 72]), 0x1220440780d),
((.up 8 [7, 4, 72]), 0x12204407809),
((.up 8 [7, 16, 72]), 0x1220840880f),
((.up 8 [6, 4, 72]), 0x12204406809),
((.up 8 [6, 16, 72]), 0x1220840880d),
((.up 8 [6, 24, 72]), 0x1220c40880d),
((.up 8 [4, 16, 72]), 0x12208408809),
((.up 8 [4, 24, 72]), 0x1220c408809),
((.up 8 [4, 40, 72]), 0x12214408809),
((.up 8 [16, 24, 72]), 0x1220c410811),
((.up 8 [16, 40, 72]), 0x12214410811),
((.up 8 [24, 40, 72]), 0x12214418811),
((.low 8 [7, 6, 4, 16, 24, 40]), 0x2201401802002203806008),
((.cycle [8, 16, 72, 80]), 0x14224410811),
((.cycle [8, 24, 72, 88]), 0x16224418811),
((.cycle [8, 40, 72, 104]), 0x1a224428811),
((.up 9 [13, 1, 25]), 0x6606c09803),
((.up 10 [12, 14, 42]), 0x740c815),
((.up 10 [12, 2, 42]), 0x640a805),
((.up 10 [12, 26, 42]), 0xd40c815),
((.up 10 [12, 42, 74]), 0x2540c815),
((.up 10 [14, 42, 74]), 0x2540e815),
((.up 10 [2, 26, 42]), 0xd40a805)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows1OK : C6Projection.checkRows cut rows1 = true := by decide +kernel
private def rows2 : List C6Projection.Row := [((.up 11 [12, 15, 3]), 0x3e0640b807),
((.up 11 [12, 15, 27]), 0x6e07c0c817),
((.up 11 [12, 15, 43]), 0xae07c0c817),
((.up 11 [12, 15, 75]), 0x12e07c0c817),
((.up 11 [12, 3, 27]), 0x6e0640b807),
((.up 11 [12, 3, 43]), 0xae0640b807),
((.up 11 [12, 3, 75]), 0x12e0640b807),
((.up 11 [12, 27, 43]), 0xae0dc0c817),
((.up 11 [12, 27, 75]), 0x12e0dc0c817),
((.up 11 [12, 43, 75]), 0x12e15c0c817),
((.low 11 [9, 15, 3, 27, 43, 75]), 0x22c2582b03603c05c09006),
((.endpt 10 0), 0x8b903),
((.up 12 [11, 10, 28]), 0x720640b815),
((.low 12 [10, 16, 4, 28, 44, 76]), 0x4602c0380400640a008),
((.low 12 [11, 16, 4, 28, 44, 76]), 0x4602c0380400640b008),
((.low 12 [11, 10, 4, 28, 44, 76]), 0x4602c0380320580a008),
((.low 12 [11, 10, 16, 28, 44, 76]), 0x4602c0380400640b014),
((.low 12 [11, 10, 16, 4, 44, 76]), 0x4602c0200320580a008),
((.low 12 [11, 10, 16, 4, 28, 76]), 0x4601c0200320580a008),
((.low 12 [11, 10, 16, 4, 28, 44]), 0x2301601c0200320580a008),
((.cycle [12, 28, 44, 60]), 0xf21641c819),
((.endpt 11 1), 0x8c905),
((.endpt 11 7), 0x8c911),
((.up 13 [14, 15, 77]), 0x13607c0e81b),
((.up 13 [14, 29, 77]), 0x1360ec0e81b),
((.up 13 [15, 29, 77]), 0x1360ec0f81b),
((.up 13 [15, 45, 77]), 0x13616c0f81b),
((.up 13 [29, 45, 77]), 0x13616c1d81b),
((.low 13 [14, 15, 9, 5, 29, 45]), 0x2341681d01e03806c0900a),
((.cycle [13, 14, 77, 78]), 0x13a26c0e81b),
((.cycle [13, 15, 77, 79]), 0x13e26c0f81b),
((.cycle [13, 45, 77, 109]), 0x1b626c2d81b)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows2OK : C6Projection.checkRows cut rows2 = true := by decide +kernel
private def rows3 : List C6Projection.Row := [((.endpt 12 0), 0x8d903),
((.endpt 12 10), 0x8d917),
((.up 14 [13, 6, 30]), 0x7a0740d80d),
((.low 14 [16, 10, 6, 30, 46, 78]), 0x2382702e03c0400740a00c),
((.up 15 [13, 11, 7]), 0x3e06c0b80f),
((.up 15 [13, 11, 31]), 0x7e07c0d817),
((.low 15 [16, 11, 7, 31, 47, 79]), 0x23c2782f03e04007c0b00e),
((.endpt 14 11), 0x8f919),
((.up 16 [15, 12, 8]), 0x4207c0c811),
((.up 16 [14, 12, 8]), 0x420740c811),
((.up 16 [12, 8, 32]), 0x820840c811),
((.up 16 [12, 8, 48]), 0xc20840c811),
((.up 16 [8, 32, 48]), 0xc210410811),
((.up 17 [19, 1, 49]), 0xc609c11803),
((.up 17 [25, 1, 49]), 0xc60cc11803),
((.up 18 [20, 22, 26]), 0x6a0b414825),
((.up 18 [20, 22, 2]), 0x5a0a412805),
((.up 18 [20, 22, 50]), 0xca0b414825),
((.up 18 [20, 22, 82]), 0x14a0b414825),
((.up 18 [20, 26, 2]), 0x6a0a412805),
((.up 18 [20, 26, 50]), 0xca0d414825),
((.up 18 [20, 26, 82]), 0x14a0d414825),
((.up 18 [22, 26, 2]), 0x6a0b412805),
((.up 18 [22, 26, 50]), 0xca0d416825),
((.up 18 [22, 26, 82]), 0x14a0d416825),
((.up 18 [22, 2, 50]), 0xca0b412805),
((.low 18 [17, 22, 26, 2, 50, 82]), 0x2482903203405809411004),
((.low 18 [17, 20, 22, 2, 50, 82]), 0x2482903202c05009411004),
((.cycle [18, 20, 26, 28]), 0x720d414825),
((.cycle [18, 22, 26, 30]), 0x7a0d416825),
((.endpt 17 0), 0x92903),
((.up 19 [20, 23, 27]), 0x6e0bc14827)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows3OK : C6Projection.checkRows cut rows3 = true := by decide +kernel
private def rows4 : List C6Projection.Row := [((.up 19 [20, 23, 3]), 0x5e0a413807),
((.up 19 [20, 23, 51]), 0xce0bc14827),
((.up 19 [20, 23, 83]), 0x14e0bc14827),
((.up 19 [20, 27, 3]), 0x6e0a413807),
((.up 19 [20, 27, 51]), 0xce0dc14827),
((.up 19 [20, 27, 83]), 0x14e0dc14827),
((.up 19 [23, 27, 3]), 0x6e0bc13807),
((.up 19 [23, 27, 51]), 0xce0dc17827),
((.up 19 [23, 27, 83]), 0x14e0dc17827),
((.low 19 [17, 23, 27, 3, 51, 83]), 0x24c2983303605c09c11006),
((.cycle [19, 23, 27, 31]), 0x7e0dc17827),
((.endpt 18 0), 0x93903),
((.up 20 [19, 18, 52]), 0xd20a413825),
((.low 20 [18, 24, 28, 4, 52, 84]), 0x2502a0340380600a412008),
((.low 20 [19, 24, 28, 4, 52, 84]), 0x2502a0340380600a413008),
((.low 20 [19, 18, 24, 4, 52, 84]), 0x2502a03403005209812008),
((.low 20 [19, 18, 24, 28, 4, 84]), 0x2502a01c03005209812008),
((.cycle [20, 28, 52, 60]), 0xf21a41c829),
((.endpt 19 7), 0x94911),
((.endpt 19 11), 0x94919),
((.up 21 [22, 23, 29]), 0x760bc1682b),
((.up 21 [22, 23, 53]), 0xd60bc1682b),
((.low 21 [22, 17, 29, 5, 53, 85]), 0x2542a83503a0580ac1100a),
((.up 22 [21, 18, 6]), 0x5a0ac1280d),
((.up 22 [21, 30, 6]), 0x7a0b41580d),
((.up 22 [21, 30, 86]), 0x15a0f41682b),
((.up 22 [18, 30, 6]), 0x7a0b41280d),
((.up 22 [18, 30, 54]), 0xda0f416825),
((.low 22 [24, 18, 30, 6, 54, 86]), 0x2582b03603c0600b41200c),
((.low 22 [21, 24, 30, 6, 54, 86]), 0x2582b03603c0600b41500c),
((.low 22 [21, 24, 18, 6, 54, 86]), 0x2582b03603005a0a81200c),
((.cycle [22, 30, 54, 62]), 0xfa1b41e82d)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows4OK : C6Projection.checkRows cut rows4 = true := by decide +kernel
private def rows5 : List C6Projection.Row := [((.endpt 21 7), 0x96911),
((.endpt 21 11), 0x96919),
((.endpt 21 19), 0x96929),
((.up 23 [24, 21, 19]), 0x620bc15827),
((.up 23 [21, 19, 31]), 0x7e0bc15827),
((.up 23 [19, 31, 7]), 0x7e0bc1380f),
((.up 23 [19, 31, 55]), 0xde0fc17827),
((.low 23 [24, 19, 31, 7, 55, 87]), 0x25c2b83703e0600bc1300e),
((.low 23 [24, 21, 31, 7, 55, 87]), 0x25c2b83703e0600bc1500e),
((.low 23 [24, 21, 19, 7, 55, 87]), 0x25c2b83703005e0a81300e),
((.low 23 [24, 21, 19, 31, 7, 87]), 0x25c2b81f03005e0a81300e),
((.cycle [23, 31, 55, 63]), 0xfe1bc1f82f),
((.endpt 22 7), 0x97911),
((.endpt 22 11), 0x97919),
((.endpt 22 19), 0x97929),
((.up 24 [23, 22, 8]), 0x620bc16811),
((.up 24 [23, 20, 8]), 0x620bc14811),
((.up 24 [23, 32, 8]), 0x820c417811),
((.up 24 [23, 8, 56]), 0xe20c417811),
((.up 24 [22, 20, 8]), 0x620b414811),
((.up 24 [22, 32, 8]), 0x820c416811),
((.up 24 [22, 8, 56]), 0xe20c416811),
((.up 24 [20, 32, 8]), 0x820c414811),
((.up 24 [20, 8, 56]), 0xe20c414811),
((.up 24 [32, 8, 56]), 0xe210418811),
((.up 25 [26, 27, 29]), 0x760dc1a833),
((.up 25 [26, 27, 57]), 0xe60dc1a833),
((.up 25 [26, 29, 89]), 0x1660ec1a833),
((.low 25 [27, 29, 17, 9, 57, 89]), 0x2642c83903a06c0cc11012),
((.low 25 [26, 29, 17, 9, 57, 89]), 0x2642c83903a0680cc11012),
((.endpt 24 0), 0x99903),
((.up 26 [18, 10, 58]), 0xea0d412815)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows5OK : C6Projection.checkRows cut rows5 = true := by decide +kernel
private def rows6 : List C6Projection.Row := [((.low 26 [28, 30, 18, 10, 58, 90]), 0x2682d03a03c0700d412014),
((.low 26 [25, 28, 18, 10, 58, 90]), 0x2682d03a03806a0c812014),
((.low 26 [25, 28, 30, 10, 58, 90]), 0x2682d03a03c0700d419014),
((.endpt 25 11), 0x9a919),
((.endpt 25 19), 0x9a929),
((.endpt 25 21), 0x9a92d),
((.up 27 [25, 31, 11]), 0x7e0dc19817),
((.up 27 [25, 31, 91]), 0x16e0fc1b833),
((.up 27 [25, 19, 11]), 0x6e0cc13817),
((.up 27 [25, 11, 59]), 0xee0dc19817),
((.up 27 [31, 19, 11]), 0x7e0dc13817),
((.up 27 [31, 19, 59]), 0xee0fc1b827),
((.up 27 [31, 11, 59]), 0xee0fc1b817),
((.up 27 [31, 11, 91]), 0x16e0fc1b817),
((.up 27 [19, 11, 59]), 0xee0dc13817),
((.up 27 [19, 11, 91]), 0x16e0dc13817),
((.up 27 [11, 59, 91]), 0x16e1dc1b817),
((.low 27 [28, 31, 19, 11, 59, 91]), 0x26c2d83b03e0700dc13016),
((.low 27 [28, 25, 31, 11, 59, 91]), 0x26c2d83b03e0700dc19016),
((.cycle [27, 28, 59, 60]), 0xf21dc1c837),
((.endpt 26 11), 0x9b919),
((.endpt 26 19), 0x9b929),
((.endpt 26 22), 0x9b92f),
((.up 28 [27, 26, 12]), 0x720dc1a819),
((.up 28 [27, 26, 60]), 0xf20e41b835),
((.up 28 [27, 26, 92]), 0x1720e41b835),
((.up 28 [27, 32, 20]), 0x820e41b829),
((.up 28 [27, 32, 12]), 0x820e41b819),
((.up 28 [27, 32, 60]), 0xf21041c837),
((.up 28 [27, 20, 12]), 0x720dc14819),
((.up 28 [27, 20, 60]), 0xf20e41b829),
((.up 28 [27, 20, 92]), 0x1720e41b829)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows6OK : C6Projection.checkRows cut rows6 = true := by decide +kernel
private def rows7 : List C6Projection.Row := [((.up 28 [27, 12, 60]), 0xf20e41b819),
((.up 28 [27, 12, 92]), 0x1720e41b819),
((.up 28 [27, 60, 92]), 0x1721e41c837),
((.up 28 [26, 32, 20]), 0x820e41a829),
((.up 28 [26, 32, 12]), 0x820e41a819),
((.up 28 [26, 32, 60]), 0xf21041c835),
((.up 28 [26, 20, 12]), 0x720d414819),
((.up 28 [26, 20, 60]), 0xf20e41a829),
((.up 28 [26, 12, 60]), 0xf20e41a819),
((.up 28 [32, 20, 12]), 0x820e414819),
((.up 28 [32, 20, 60]), 0xf21041c829),
((.up 28 [32, 12, 60]), 0xf21041c819),
((.up 28 [32, 12, 92]), 0x1721041c819),
((.up 28 [20, 12, 60]), 0xf20e414819),
((.up 28 [20, 60, 92]), 0x1721e41c829),
((.up 28 [12, 60, 92]), 0x1721e41c819),
((.cycle [28, 32, 60, 64]), 0x1021e420839),
((.cycle [28, 32, 92, 96]), 0x1822e420839),
((.up 29 [30, 31, 13]), 0x7e0f41d81b),
((.up 29 [30, 25, 13]), 0x7a0ec1981b),
((.up 29 [30, 13, 61]), 0xf60f41d81b),
((.up 29 [31, 25, 13]), 0x7e0ec1981b),
((.up 29 [31, 21, 13]), 0x7e0ec1581b),
((.up 29 [31, 13, 61]), 0xf60fc1d81b),
((.up 29 [25, 21, 13]), 0x760cc1581b),
((.up 29 [25, 13, 61]), 0xf60ec1981b),
((.up 30 [29, 32, 22]), 0x820f41d82d),
((.up 30 [29, 32, 62]), 0xfa1041e83b),
((.up 30 [29, 22, 62]), 0xfa0f41d82d),
((.up 30 [32, 26, 22]), 0x820f41a82d),
((.up 30 [32, 26, 14]), 0x820f41a81d),
((.up 30 [32, 26, 62]), 0xfa1041e835)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows7OK : C6Projection.checkRows cut rows7 = true := by decide +kernel
private def rows8 : List C6Projection.Row := [((.up 30 [32, 26, 94]), 0x17a1041e835),
((.up 30 [32, 22, 14]), 0x820f41681d),
((.up 30 [32, 22, 62]), 0xfa1041e82d),
((.up 30 [32, 22, 94]), 0x17a1041e82d),
((.up 30 [32, 14, 62]), 0xfa1041e81d),
((.up 30 [32, 62, 94]), 0x17a1f42083d),
((.up 30 [26, 22, 62]), 0xfa0f41a82d),
((.up 30 [26, 22, 94]), 0x17a0f41a82d),
((.up 30 [26, 14, 62]), 0xfa0f41a81d),
((.up 30 [26, 62, 94]), 0x17a1f41e835),
((.up 30 [22, 14, 62]), 0xfa0f41681d),
((.up 30 [22, 62, 94]), 0x17a1f41e82d),
((.low 30 [29, 26, 22, 14, 62, 94]), 0x2782f03e03d0740d01601c),
((.low 30 [29, 32, 26, 14, 62, 94]), 0x2782f03e04007a0e81a01c),
((.low 30 [29, 32, 26, 22, 14, 94]), 0x2782f02003d0740d01601c),
((.cycle [30, 32, 62, 64]), 0x1021f42083d),
((.cycle [30, 32, 94, 96]), 0x1822f42083d),
((.endpt 29 0), 0x9e903),
((.endpt 29 12), 0x9e91b),
((.up 31 [32, 29, 23]), 0x820fc1d82f),
((.up 31 [32, 29, 63]), 0xfe1041f83b),
((.up 31 [32, 27, 23]), 0x820fc1b82f),
((.up 31 [32, 27, 15]), 0x820fc1b81f),
((.up 31 [32, 27, 63]), 0xfe1041f837),
((.up 31 [32, 23, 15]), 0x820fc1781f),
((.up 31 [32, 23, 63]), 0xfe1041f82f),
((.up 31 [32, 23, 95]), 0x17e1041f82f),
((.up 31 [32, 15, 63]), 0xfe1041f81f),
((.up 31 [32, 63, 95]), 0x17e1fc2083f),
((.up 31 [29, 27, 23]), 0x7e0ec1b82f),
((.up 31 [27, 23, 63]), 0xfe0fc1b82f),
((.up 31 [23, 15, 63]), 0xfe0fc1781f)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows8OK : C6Projection.checkRows cut rows8 = true := by decide +kernel
private def rows9 : List C6Projection.Row := [((.up 31 [23, 63, 95]), 0x17e1fc1f82f),
((.low 31 [29, 27, 23, 15, 63, 95]), 0x27c2f83f03f0740d81701e),
((.low 31 [32, 29, 27, 23, 15, 95]), 0x27c2f82003f0740d81701e),
((.cycle [31, 32, 95, 96]), 0x1822fc2083f),
((.endpt 30 0), 0x9f903),
((.endpt 30 12), 0x9f91b),
((.up 32 [31, 30, 96]), 0x1821041f83d),
((.up 32 [31, 64, 96]), 0x1822042083f),
((.up 32 [30, 28, 96]), 0x1821041e839),
((.up 32 [30, 24, 96]), 0x1821041e831),
((.up 32 [30, 64, 96]), 0x1822042083d),
((.up 32 [24, 64, 96]), 0x18220420831),
((.up 32 [16, 64, 96]), 0x18220420821),
((.low 32 [30, 28, 24, 16, 64, 96]), 0x280300400410780e018020),
((.low 32 [31, 28, 24, 16, 64, 96]), 0x2803004004107c0e018020),
((.low 32 [31, 30, 28, 16, 64, 96]), 0x2803004004107c0f01c020),
((.low 32 [31, 30, 28, 24, 64, 96]), 0x2803004004107c0f01c030),
((.low 32 [31, 30, 28, 24, 16, 96]), 0x2803002083e0780e018020),
((.low 32 [31, 30, 28, 24, 16, 64]), 0x2802002083e0780e018020),
((.endpt 31 7), 0xa0911),
((.endpt 31 11), 0xa0919),
((.endpt 31 19), 0xa0929),
((.endpt 31 21), 0xa092d),
((.up 34 [36, 38, 42]), 0x13424845),
((.up 34 [36, 42, 50]), 0x19424845),
((.up 34 [36, 42, 2]), 0x12422805),
((.up 34 [38, 42, 50]), 0x19426845),
((.up 34 [38, 42, 2]), 0x13422805),
((.up 34 [42, 50, 2]), 0x19422805),
((.cycle [34, 38, 42, 46]), 0x17426845),
((.up 35 [36, 39, 43]), 0xae13c24847),
((.up 35 [36, 39, 51]), 0xce13c24847)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows9OK : C6Projection.checkRows cut rows9 = true := by decide +kernel
private def rows10 : List C6Projection.Row := [((.up 35 [36, 39, 3]), 0x9e12423807),
((.up 35 [39, 43, 51]), 0xce15c27847),
((.up 35 [39, 43, 3]), 0xae13c23807),
((.low 35 [36, 33, 43, 51, 3, 99]), 0x28c3183305609011c21006),
((.low 35 [36, 33, 39, 51, 3, 99]), 0x28c3183304e09011c21006),
((.cycle [35, 39, 43, 47]), 0xbe15c27847),
((.endpt 34 0), 0xa3903),
((.up 36 [35, 52, 100]), 0x1921a424847),
((.up 36 [34, 52, 100]), 0x1921a424845),
((.low 36 [34, 40, 44, 52, 4, 100]), 0x290320340580a012422008),
((.low 36 [35, 40, 44, 52, 4, 100]), 0x290320340580a012423008),
((.low 36 [35, 34, 40, 44, 4, 100]), 0x2903202c05009211822008),
((.low 36 [35, 34, 40, 44, 52, 100]), 0x290320340580a012423044),
((.low 36 [35, 34, 40, 44, 52, 4]), 0x2901a02c05009211822008),
((.endpt 35 1), 0xa4905),
((.endpt 35 7), 0xa4911),
((.endpt 35 11), 0xa4919),
((.endpt 35 19), 0xa4929),
((.endpt 35 22), 0xa492f),
((.endpt 35 31), 0xa4941),
((.up 37 [38, 39, 45]), 0xb613c2684b),
((.up 37 [38, 39, 53]), 0xd613c2684b),
((.up 37 [38, 45, 53]), 0xd616c2684b),
((.low 37 [38, 33, 45, 53, 5, 101]), 0x2943283505a09812c2100a),
((.up 38 [37, 46, 54]), 0xda1742684b),
((.low 38 [40, 34, 46, 54, 6, 102]), 0x2983303605c0a01342200c),
((.low 38 [37, 34, 46, 54, 6, 102]), 0x2983303605c09a1282200c),
((.low 38 [37, 40, 46, 54, 6, 102]), 0x2983303605c0a01342500c),
((.low 38 [37, 40, 34, 54, 6, 102]), 0x2983303605009a1282200c),
((.low 38 [37, 40, 34, 46, 6, 102]), 0x2983302e05009a1282200c),
((.low 38 [37, 40, 34, 46, 54, 102]), 0x2983303605c0a013425044),
((.low 38 [37, 40, 34, 46, 54, 6]), 0x2981b02e05009a1282200c)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows10OK : C6Projection.checkRows cut rows10 = true := by decide +kernel
private def rows11 : List C6Projection.Row := [((.endpt 37 7), 0xa6911),
((.endpt 37 11), 0xa6919),
((.endpt 37 21), 0xa692d),
((.endpt 37 22), 0xa692f),
((.endpt 37 25), 0xa6935),
((.endpt 37 31), 0xa6941),
((.endpt 37 35), 0xa6949),
((.up 39 [37, 35, 47]), 0xbe13c25847),
((.up 39 [37, 35, 55]), 0xde13c25847),
((.up 39 [37, 35, 7]), 0x9e12c2380f),
((.up 39 [37, 47, 7]), 0xbe13c2580f),
((.up 39 [37, 55, 7]), 0xde13c2580f),
((.up 39 [35, 47, 55]), 0xde17c27847),
((.up 39 [35, 47, 7]), 0xbe13c2380f),
((.up 39 [35, 55, 7]), 0xde13c2380f),
((.low 39 [40, 35, 47, 55, 7, 103]), 0x29c3383705e0a013c2300e),
((.low 39 [40, 37, 47, 55, 7, 103]), 0x29c3383705e0a013c2500e),
((.low 39 [40, 37, 35, 55, 7, 103]), 0x29c3383705009e1282300e),
((.low 39 [40, 37, 35, 47, 7, 103]), 0x29c3382f05009e1282300e),
((.low 39 [40, 37, 35, 47, 55, 103]), 0x29c3383705e0a013c25046),
((.low 39 [40, 37, 35, 47, 55, 7]), 0x29c1b82f05009e1282300e),
((.endpt 38 7), 0xa7911),
((.endpt 38 11), 0xa7919),
((.endpt 38 19), 0xa7929),
((.endpt 38 22), 0xa792f),
((.endpt 38 31), 0xa7941),
((.endpt 38 35), 0xa7949),
((.endpt 38 37), 0xa794d),
((.up 40 [39, 38, 8]), 0xa213c26811),
((.up 40 [39, 36, 8]), 0xa213c24811),
((.up 40 [39, 48, 8]), 0xc214427811),
((.up 40 [39, 56, 8]), 0xe214427811)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows11OK : C6Projection.checkRows cut rows11 = true := by decide +kernel
private def rows12 : List C6Projection.Row := [((.up 40 [38, 36, 8]), 0xa213424811),
((.up 40 [38, 48, 8]), 0xc214426811),
((.up 40 [38, 56, 8]), 0xe214426811),
((.up 40 [36, 48, 8]), 0xc214424811),
((.up 40 [36, 56, 8]), 0xe214424811),
((.up 40 [48, 56, 8]), 0xe218428811),
((.up 41 [42, 43, 45]), 0x16c2b853),
((.up 41 [42, 43, 57]), 0x1cc2b853),
((.low 41 [43, 45, 33, 57, 9, 105]), 0x2a43483905a0ac14c21012),
((.endpt 40 0), 0xa9903),
((.endpt 40 12), 0xa991b),
((.up 42 [41, 46, 58]), 0x1d42e853),
((.up 42 [41, 46, 10]), 0x17429815),
((.up 42 [41, 46, 106]), 0x3542e853),
((.up 42 [41, 34, 58]), 0x1d429845),
((.up 42 [41, 34, 10]), 0x14c22815),
((.up 42 [41, 58, 10]), 0x1d429815),
((.up 42 [46, 34, 58]), 0x1d42e845),
((.up 42 [46, 58, 10]), 0x1d42e815),
((.up 42 [46, 58, 106]), 0x3543a85d),
((.up 42 [34, 58, 10]), 0x1d422815),
((.up 42 [34, 10, 106]), 0x35422815),
((.up 42 [58, 10, 106]), 0x3543a815),
((.low 42 [44, 46, 34, 58, 10, 106]), 0x5506a0740b816022014),
((.low 42 [41, 44, 46, 58, 10, 106]), 0x5506a0740b816029014),
((.low 42 [41, 44, 46, 34, 58, 106]), 0x5506a0740b816029044),
((.low 42 [41, 44, 46, 34, 58, 10]), 0x5503a05c0b014822014),
((.endpt 41 11), 0xaa919),
((.endpt 41 25), 0xaa935),
((.endpt 41 35), 0xaa949),
((.endpt 41 37), 0xaa94d),
((.endpt 41 38), 0xaa94f)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows12OK : C6Projection.checkRows cut rows12 = true := by decide +kernel
private def rows13 : List C6Projection.Row := [((.up 43 [47, 59, 11]), 0xee17c2b817),
((.up 43 [35, 59, 11]), 0xee15c23817),
((.up 43 [59, 11, 107]), 0x1ae1dc2b817),
((.low 43 [44, 47, 35, 59, 11, 107]), 0x2ac3583b05e0b015c23016),
((.low 43 [44, 41, 35, 59, 11, 107]), 0x2ac3583b0580ae14823016),
((.low 43 [44, 41, 47, 59, 11, 107]), 0x2ac3583b05e0b015c29016),
((.cycle [43, 44, 59, 60]), 0xf21dc2c857),
((.endpt 42 11), 0xab919),
((.endpt 42 35), 0xab949),
((.endpt 42 37), 0xab94d),
((.endpt 42 38), 0xab94f),
((.up 44 [43, 42, 60]), 0x1e42c857),
((.up 44 [43, 42, 12]), 0x1642b819),
((.up 44 [43, 48, 12]), 0xc21642b819),
((.up 44 [43, 60, 12]), 0xf21642b819),
((.up 44 [42, 48, 36]), 0x1842c849),
((.up 44 [42, 48, 60]), 0x1e430859),
((.up 44 [42, 48, 12]), 0x1842c819),
((.up 44 [42, 36, 60]), 0x1e42c849),
((.up 44 [42, 36, 12]), 0x16424819),
((.up 44 [42, 60, 12]), 0x1e42c819),
((.up 44 [42, 60, 108]), 0x3643c859),
((.up 44 [42, 12, 108]), 0x3642c819),
((.up 44 [48, 60, 12]), 0xf21842c819),
((.up 45 [47, 61, 13]), 0xf617c2d81b),
((.up 45 [41, 37, 13]), 0xb614c2581b),
((.up 45 [41, 61, 13]), 0xf616c2981b),
((.low 45 [46, 47, 41, 37, 61, 109]), 0x2b43683d05e0b816c2904a),
((.endpt 44 37), 0xad94d),
((.up 46 [45, 48, 42]), 0x1842e85b),
((.up 46 [45, 42, 38]), 0x1742d84d),
((.up 46 [45, 42, 62]), 0x1f42e85b)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows13OK : C6Projection.checkRows cut rows13 = true := by decide +kernel
private def rows14 : List C6Projection.Row := [((.up 46 [45, 38, 62]), 0xfa1742d84d),
((.up 46 [48, 42, 38]), 0x1842e84d),
((.up 46 [48, 42, 62]), 0x1f43085d),
((.up 46 [48, 42, 14]), 0x1842e81d),
((.up 46 [48, 42, 110]), 0x3743085d),
((.up 46 [48, 38, 62]), 0xfa1842e84d),
((.up 46 [42, 38, 62]), 0x1f42e84d),
((.up 46 [42, 38, 14]), 0x1742681d),
((.up 46 [42, 38, 110]), 0x3742e84d),
((.up 46 [42, 62, 14]), 0x1f42e81d),
((.up 46 [42, 62, 110]), 0x3743e85d),
((.up 47 [48, 45, 43]), 0xc217c2d857),
((.up 47 [48, 45, 39]), 0xc217c2d84f),
((.up 47 [48, 43, 39]), 0xc217c2b84f),
((.up 47 [48, 43, 63]), 0xfe1842f857),
((.up 47 [48, 43, 111]), 0x1be1842f857),
((.up 47 [48, 39, 63]), 0xfe1842f84f),
((.up 47 [48, 39, 15]), 0xc217c2781f),
((.up 47 [48, 39, 111]), 0x1be1842f84f),
((.up 47 [48, 63, 15]), 0xfe1842f81f),
((.up 47 [48, 63, 111]), 0x1be1fc3085f),
((.up 47 [45, 43, 39]), 0xbe16c2b84f),
((.up 47 [45, 43, 63]), 0xfe17c2d857),
((.up 47 [43, 39, 63]), 0xfe17c2b84f),
((.up 47 [43, 63, 15]), 0xfe17c2b81f),
((.up 47 [43, 63, 111]), 0x1be1fc2f857),
((.up 47 [39, 63, 111]), 0x1be1fc2f84f),
((.cycle [47, 48, 111, 112]), 0x1c237c3085f),
((.up 48 [64, 16, 112]), 0x1c220430821),
((.low 48 [46, 44, 40, 64, 16, 112]), 0x2c0380400610b816028020),
((.low 48 [47, 44, 40, 64, 16, 112]), 0x2c0380400610bc16028020),
((.low 48 [47, 46, 44, 64, 16, 112]), 0x2c0380400610bc1702c020)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows14OK : C6Projection.checkRows cut rows14 = true := by decide +kernel
private def rows15 : List C6Projection.Row := [((.low 48 [47, 46, 44, 40, 16, 112]), 0x2c03803085e0b816028020),
((.low 48 [47, 46, 44, 40, 64, 112]), 0x2c0380400610bc1702c050),
((.low 48 [47, 46, 44, 40, 64, 16]), 0x2c02003085e0b816028020),
((.endpt 47 1), 0xb0905),
((.endpt 47 7), 0xb0911),
((.endpt 47 11), 0xb0919),
((.endpt 47 13), 0xb091d),
((.endpt 47 14), 0xb091f),
((.endpt 47 19), 0xb0929),
((.endpt 47 21), 0xb092d),
((.endpt 47 22), 0xb092f),
((.endpt 47 25), 0xb0935),
((.endpt 47 31), 0xb0941),
((.endpt 47 35), 0xb0949),
((.endpt 47 37), 0xb094d),
((.endpt 47 38), 0xb094f),
((.endpt 47 41), 0xb0955),
((.endpt 47 42), 0xb0957),
((.up 49 [50, 51, 113]), 0x1c619c32863),
((.up 49 [50, 53, 113]), 0x1c61ac32863),
((.up 49 [50, 57, 113]), 0x1c61cc32863),
((.up 49 [51, 53, 113]), 0x1c61ac33863),
((.up 49 [51, 57, 113]), 0x1c61cc33863),
((.up 49 [53, 57, 113]), 0x1c61cc35863),
((.low 49 [50, 51, 53, 57, 33, 17]), 0x2c41c8350660c818c21022),
((.endpt 48 0), 0xb1903),
((.endpt 48 12), 0xb191b),
((.endpt 48 20), 0xb192b),
((.endpt 48 24), 0xb1933),
((.endpt 48 29), 0xb193d),
((.endpt 48 30), 0xb193f),
((.endpt 48 36), 0xb194b)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows15OK : C6Projection.checkRows cut rows15 = true := by decide +kernel
private def rows16 : List C6Projection.Row := [((.endpt 48 40), 0xb1953),
((.up 50 [49, 52, 54]), 0xda1a432863),
((.up 50 [49, 52, 58]), 0xea1a432863),
((.up 50 [49, 52, 18]), 0xd219431825),
((.up 50 [49, 54, 18]), 0xda19431825),
((.low 50 [52, 54, 58, 34, 18, 114]), 0x2c83903a06c0d019422024),
((.up 51 [52, 49, 59]), 0xee1a433863),
((.up 51 [49, 55, 59]), 0xee1bc33863),
((.up 51 [49, 55, 35]), 0xde19c31847),
((.up 51 [49, 59, 35]), 0xee19c31847),
((.up 51 [49, 59, 19]), 0xee19c31827),
((.up 52 [51, 56, 60]), 0xf21c434867),
((.up 52 [51, 60, 36]), 0xf21a433849),
((.up 52 [51, 60, 20]), 0xf21a433829),
((.up 52 [50, 56, 60]), 0xf21c434865),
((.up 52 [50, 60, 36]), 0xf21a432849),
((.up 52 [50, 60, 20]), 0xf21a432829),
((.up 52 [56, 60, 36]), 0xf21c434849),
((.up 52 [56, 60, 20]), 0xf21c434829),
((.up 52 [56, 60, 116]), 0x1d21e438869),
((.up 52 [56, 36, 20]), 0xe21a424829),
((.up 52 [56, 20, 116]), 0x1d21c434829),
((.up 52 [60, 36, 20]), 0xf21a424829),
((.up 52 [60, 36, 116]), 0x1d21e434849),
((.up 52 [60, 20, 116]), 0x1d21e434829),
((.up 52 [36, 20, 116]), 0x1d21a424829),
((.cycle [52, 56, 60, 64]), 0x1021e438869),
((.cycle [52, 56, 116, 120]), 0x1e23a438869),
((.up 53 [54, 55, 49]), 0xde1b435863),
((.up 53 [54, 49, 61]), 0xf61b435863),
((.up 53 [55, 49, 61]), 0xf61bc35863),
((.up 53 [55, 49, 21]), 0xde1ac3182b)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows16OK : C6Projection.checkRows cut rows16 = true := by decide +kernel
private def rows17 : List C6Projection.Row := [((.up 53 [49, 61, 37]), 0xf61ac3184b),
((.up 53 [49, 61, 21]), 0xf61ac3182b),
((.up 53 [49, 37, 21]), 0xd618c2582b),
((.low 53 [54, 55, 61, 37, 21, 117]), 0x2d43a83d06e0d81ac2502a),
((.up 54 [53, 56, 62]), 0xfa1c43686b),
((.up 54 [53, 56, 38]), 0xe21b43584d),
((.up 54 [53, 56, 22]), 0xe21b43582d),
((.up 54 [53, 62, 38]), 0xfa1b43584d),
((.up 54 [53, 62, 22]), 0xfa1b43582d),
((.up 54 [53, 38, 22]), 0xda1ac2682d),
((.up 54 [56, 50, 38]), 0xe21b43284d),
((.up 54 [56, 62, 38]), 0xfa1c43684d),
((.up 54 [56, 62, 22]), 0xfa1c43682d),
((.up 54 [56, 62, 118]), 0x1da1f43886d),
((.up 54 [56, 38, 22]), 0xe21b42682d),
((.up 54 [56, 38, 118]), 0x1da1c43684d),
((.up 54 [56, 22, 118]), 0x1da1c43682d),
((.up 54 [62, 38, 22]), 0xfa1b42682d),
((.up 54 [62, 38, 118]), 0x1da1f43684d),
((.up 54 [62, 22, 118]), 0x1da1f43682d),
((.up 54 [38, 22, 118]), 0x1da1b42682d),
((.cycle [54, 56, 62, 64]), 0x1021f43886d),
((.cycle [54, 56, 118, 120]), 0x1e23b43886d),
((.up 55 [56, 53, 39]), 0xe21bc3584f),
((.up 55 [56, 51, 39]), 0xe21bc3384f),
((.up 55 [56, 63, 39]), 0xfe1c43784f),
((.up 55 [56, 63, 23]), 0xfe1c43782f),
((.up 55 [56, 63, 119]), 0x1de1fc3886f),
((.up 55 [56, 39, 23]), 0xe21bc2782f),
((.up 55 [56, 39, 119]), 0x1de1c43784f),
((.up 55 [56, 23, 119]), 0x1de1c43782f),
((.up 55 [53, 63, 23]), 0xfe1bc3582f)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows17OK : C6Projection.checkRows cut rows17 = true := by decide +kernel
private def rows18 : List C6Projection.Row := [((.up 55 [51, 63, 39]), 0xfe1bc3384f),
((.up 55 [63, 39, 23]), 0xfe1bc2782f),
((.up 55 [63, 39, 119]), 0x1de1fc3784f),
((.up 55 [63, 23, 119]), 0x1de1fc3782f),
((.cycle [55, 56, 63, 64]), 0x1021fc3886f),
((.cycle [55, 56, 119, 120]), 0x1e23bc3886f),
((.up 56 [54, 52, 120]), 0x1e21c436869),
((.low 56 [54, 52, 64, 40, 24, 120]), 0x2e03c0400710d81a028030),
((.low 56 [55, 52, 64, 40, 24, 120]), 0x2e03c0400710dc1a028030),
((.low 56 [55, 54, 64, 40, 24, 120]), 0x2e03c0400710dc1b028030),
((.low 56 [55, 54, 52, 40, 24, 120]), 0x2e03c03886e0d81a028030),
((.low 56 [55, 54, 52, 64, 24, 120]), 0x2e03c0400710dc1b034030),
((.low 56 [55, 54, 52, 64, 40, 120]), 0x2e03c0400710dc1b034050),
((.low 56 [55, 54, 52, 64, 40, 24]), 0x2e02003886e0d81a028030),
((.endpt 55 7), 0xb8911),
((.endpt 55 11), 0xb8919),
((.endpt 55 14), 0xb891f),
((.endpt 55 19), 0xb8929),
((.endpt 55 22), 0xb892f),
((.endpt 55 31), 0xb8941),
((.endpt 55 35), 0xb8949),
((.endpt 55 37), 0xb894d),
((.endpt 55 38), 0xb894f),
((.endpt 55 42), 0xb8957),
((.endpt 55 47), 0xb8961),
((.endpt 55 52), 0xb896b),
((.up 57 [59, 61, 49]), 0xf61dc39863),
((.up 57 [59, 49, 25]), 0xee1cc31833),
((.up 57 [61, 49, 25]), 0xf61cc31833),
((.up 58 [57, 60, 42]), 0x1e43a873),
((.up 58 [57, 60, 26]), 0xf21d439835),
((.up 58 [57, 62, 42]), 0x1f43a873)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows18OK : C6Projection.checkRows cut rows18 = true := by decide +kernel
private def rows19 : List C6Projection.Row := [((.up 58 [60, 62, 42]), 0x1f43c875),
((.up 58 [60, 62, 26]), 0xfa1e43a835),
((.up 58 [60, 50, 42]), 0x1e43a865),
((.up 58 [60, 42, 26]), 0x1e43a835),
((.up 58 [60, 42, 122]), 0x3d43c875),
((.up 58 [62, 42, 26]), 0x1f43a835),
((.up 58 [62, 42, 122]), 0x3d43e875),
((.cycle [58, 60, 62, 64]), 0x1021f43c875),
((.up 59 [60, 57, 63]), 0xfe1e43b873),
((.up 59 [60, 57, 43]), 0xf21dc39857),
((.up 59 [60, 57, 27]), 0xf21dc39837),
((.up 59 [60, 63, 51]), 0xfe1e43b867),
((.up 59 [60, 63, 43]), 0xfe1e43b857),
((.up 59 [60, 63, 27]), 0xfe1e43b837),
((.up 59 [60, 63, 123]), 0x1ee1fc3c877),
((.up 59 [60, 51, 43]), 0xf21dc33857),
((.up 59 [60, 43, 27]), 0xf21dc2b837),
((.up 59 [60, 43, 123]), 0x1ee1e43b857),
((.up 59 [60, 27, 123]), 0x1ee1e43b837),
((.up 59 [57, 43, 27]), 0xee1cc2b837),
((.up 59 [63, 43, 27]), 0xfe1dc2b837),
((.up 59 [63, 27, 123]), 0x1ee1fc3b837),
((.low 59 [57, 63, 51, 43, 27, 123]), 0x2ec3d83f0770e41982b036),
((.cycle [59, 60, 63, 64]), 0x1021fc3c877),
((.endpt 58 17), 0xbb925),
((.up 60 [59, 58, 52]), 0xf21dc3a869),
((.up 60 [59, 64, 52]), 0x1021e43b869),
((.up 60 [59, 52, 28]), 0xf21dc34839),
((.up 60 [58, 64, 52]), 0x1021e43a869),
((.up 60 [64, 52, 28]), 0x1021e434839),
((.low 60 [58, 64, 52, 44, 28, 124]), 0x5e0400790e81a02c038),
((.low 60 [59, 64, 52, 44, 28, 124]), 0x5e0400790ec1a02c038)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows19OK : C6Projection.checkRows cut rows19 = true := by decide +kernel
private def rows20 : List C6Projection.Row := [((.low 60 [59, 58, 52, 44, 28, 124]), 0x5e03c8760e81a02c038),
((.low 60 [59, 58, 64, 44, 28, 124]), 0x5e0400790ec1d02c038),
((.low 60 [59, 58, 64, 52, 28, 124]), 0x5e0400790ec1d034038),
((.low 60 [59, 58, 64, 52, 44, 124]), 0x5e0400790ec1d034058),
((.endpt 59 7), 0xbc911),
((.endpt 59 11), 0xbc919),
((.endpt 59 19), 0xbc929),
((.endpt 59 21), 0xbc92d),
((.endpt 59 22), 0xbc92f),
((.endpt 59 25), 0xbc935),
((.endpt 59 26), 0xbc937),
((.endpt 59 31), 0xbc941),
((.endpt 59 35), 0xbc949),
((.endpt 59 37), 0xbc94d),
((.endpt 59 38), 0xbc94f),
((.endpt 59 41), 0xbc955),
((.endpt 59 42), 0xbc957),
((.endpt 59 47), 0xbc961),
((.endpt 59 49), 0xbc965),
((.endpt 59 55), 0xbc971),
((.up 61 [62, 63, 57]), 0xfe1f43d873),
((.up 61 [62, 63, 53]), 0xfe1f43d86b),
((.up 61 [62, 63, 45]), 0xfe1f43d85b),
((.up 61 [62, 63, 29]), 0xfe1f43d83b),
((.up 61 [62, 63, 125]), 0x1f61fc3e87b),
((.up 61 [62, 57, 45]), 0xfa1ec3985b),
((.up 61 [62, 53, 45]), 0xfa1ec3585b),
((.up 61 [62, 53, 125]), 0x1f61f43d86b),
((.up 61 [62, 45, 125]), 0x1f61f43d85b),
((.up 61 [62, 29, 125]), 0x1f61f43d83b),
((.up 61 [63, 53, 45]), 0xfe1ec3585b),
((.up 61 [63, 53, 125]), 0x1f61fc3d86b)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows20OK : C6Projection.checkRows cut rows20 = true := by decide +kernel
private def rows21 : List C6Projection.Row := [((.cycle [61, 62, 63, 64]), 0x1021fc3e87b),
((.up 62 [54, 30, 126]), 0x1fa1f43683d),
((.low 62 [64, 58, 54, 46, 30, 126]), 0x2f83f04007d0e81b02e03c),
((.low 62 [61, 58, 54, 46, 30, 126]), 0x2f83f03e87a0e81b02e03c),
((.low 62 [61, 64, 58, 46, 30, 126]), 0x2f83f04007d0f41d02e03c),
((.low 62 [61, 64, 58, 54, 30, 126]), 0x2f83f04007d0f41d03603c),
((.low 62 [61, 64, 58, 54, 46, 126]), 0x2f83f04007d0f41d03605c),
((.low 62 [61, 64, 58, 54, 46, 30]), 0x2f82003e87a0e81b02e03c),
((.endpt 61 11), 0xbe919),
((.endpt 61 19), 0xbe929),
((.endpt 61 21), 0xbe92d),
((.endpt 61 25), 0xbe935),
((.endpt 61 31), 0xbe941),
((.endpt 61 35), 0xbe949),
((.endpt 61 37), 0xbe94d),
((.endpt 61 38), 0xbe94f),
((.endpt 61 47), 0xbe961),
((.endpt 61 55), 0xbe971),
((.endpt 61 59), 0xbe979),
((.up 63 [61, 59, 55]), 0xfe1ec3b86f),
((.up 63 [61, 59, 47]), 0xfe1ec3b85f),
((.up 63 [61, 59, 31]), 0xfe1ec3b83f),
((.up 63 [61, 59, 127]), 0x1fe1fc3d877),
((.up 63 [61, 55, 31]), 0xfe1ec3783f),
((.up 63 [59, 55, 31]), 0xfe1dc3783f),
((.up 63 [59, 47, 31]), 0xfe1dc2f83f),
((.up 63 [59, 31, 127]), 0x1fe1fc3b83f),
((.low 63 [61, 59, 55, 47, 31, 127]), 0x2fc3f83f87a0ec1b82f03e),
((.low 63 [64, 59, 55, 47, 31, 127]), 0x2fc3f84007f0ec1b82f03e),
((.low 63 [64, 61, 55, 47, 31, 127]), 0x2fc3f84007f0f41b82f03e),
((.low 63 [64, 61, 59, 47, 31, 127]), 0x2fc3f84007f0f41d82f03e),
((.low 63 [64, 61, 59, 55, 31, 127]), 0x2fc3f84007f0f41d83703e)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows21OK : C6Projection.checkRows cut rows21 = true := by decide +kernel
private def rows22 : List C6Projection.Row := [((.low 63 [64, 61, 59, 55, 47, 127]), 0x2fc3f84007f0f41d83705e),
((.low 63 [64, 61, 59, 55, 47, 31]), 0x2fc2003f87a0ec1b82f03e),
((.endpt 62 11), 0xbf919),
((.endpt 62 31), 0xbf941),
((.endpt 62 37), 0xbf94d),
((.endpt 62 38), 0xbf94f),
((.endpt 62 42), 0xbf957),
((.endpt 62 47), 0xbf961),
((.endpt 62 59), 0xbf979),
((.endpt 62 61), 0xbf97d),
((.up 64 [63, 62, 60]), 0x1021fc3e879),
((.up 64 [63, 62, 56]), 0x1021fc3e871),
((.up 64 [63, 62, 48]), 0x1021fc3e861),
((.up 64 [63, 60, 56]), 0x1021fc3c871),
((.up 64 [63, 60, 48]), 0x1021fc3c861),
((.up 64 [63, 60, 32]), 0x1021fc3c841),
((.up 64 [63, 60, 128]), 0x2022043f879),
((.up 64 [63, 56, 32]), 0x1021fc38841),
((.up 64 [62, 60, 56]), 0x1021f43c871),
((.up 64 [62, 60, 48]), 0x1021f43c861),
((.up 64 [62, 60, 32]), 0x1021f43c841),
((.up 64 [62, 56, 48]), 0x1021f438861),
((.up 64 [62, 56, 32]), 0x1021f438841),
((.up 64 [62, 48, 32]), 0x1021f430841),
((.up 64 [60, 56, 48]), 0x1021e438861),
((.up 64 [60, 56, 32]), 0x1021e438841),
((.up 64 [60, 56, 128]), 0x2022043c871),
((.up 64 [60, 48, 32]), 0x1021e430841),
((.up 64 [60, 48, 128]), 0x2022043c861),
((.up 64 [56, 48, 32]), 0x1021c430841),
((.up 65 [66, 97, 1]), 0x21441803),
((.up 65 [67, 97, 1]), 0x21c41803)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows22OK : C6Projection.checkRows cut rows22 = true := by decide +kernel
private def rows23 : List C6Projection.Row := [((.up 68 [72, 84, 100]), 0x1922a448889),
((.up 70 [72, 78, 86]), 0x15a2744888d),
((.up 70 [72, 78, 102]), 0x19a2744888d),
((.up 70 [72, 86, 102]), 0x19a2b44888d),
((.low 70 [69, 66, 78, 86, 102, 6]), 0x3305609c11a2284200c),
((.up 71 [72, 79, 87]), 0x15e27c4888f),
((.up 71 [72, 79, 103]), 0x19e27c4888f),
((.up 71 [72, 87, 103]), 0x19e2bc4888f),
((.low 71 [69, 67, 79, 87, 103, 7]), 0x3385709e11e2284300e),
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
((.low 74 [73, 76, 78, 66, 106, 10]), 0x6a09c12a24842014),
((.low 74 [73, 76, 78, 66, 90, 10]), 0x5a09c12a24842014),
((.cycle [74, 90, 106, 122]), 0x1ea3545a895),
((.up 75 [79, 91, 107]), 0x1ae2dc4f897),
((.up 75 [79, 107, 11]), 0x1ae27c4b817),
((.up 75 [91, 107, 11]), 0x1ae2dc4b817),
((.low 75 [76, 73, 79, 67, 107, 11]), 0x6b09e12e24843016)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows23OK : C6Projection.checkRows cut rows23 = true := by decide +kernel
private def rows24 : List C6Projection.Row := [((.low 75 [76, 73, 79, 67, 91, 11]), 0x5b09e12e24843016),
((.cycle [75, 91, 107, 123]), 0x1ee35c5b897),
((.up 77 [78, 79, 13]), 0x13e2744d81b),
((.up 77 [78, 93, 13]), 0x1762744d81b),
((.up 77 [78, 109, 13]), 0x1b62744d81b),
((.up 77 [79, 93, 13]), 0x17627c4d81b),
((.up 77 [79, 109, 13]), 0x1b627c4d81b),
((.up 77 [93, 109, 13]), 0x1b62ec4d81b),
((.low 77 [78, 79, 73, 69, 93, 109]), 0x3685d09e13826c4908a),
((.up 78 [77, 74, 110]), 0x1ba2744d895),
((.up 78 [77, 70, 94]), 0x17a2744d88d),
((.up 78 [77, 70, 110]), 0x1ba2744d88d),
((.up 78 [77, 94, 110]), 0x1ba2f44e89b),
((.low 78 [80, 74, 70, 94, 110, 14]), 0x3705e0a013a2504601c),
((.up 79 [80, 77, 111]), 0x1be2844f89b),
((.up 79 [77, 75, 95]), 0x17e27c4d897),
((.up 79 [77, 71, 95]), 0x17e27c4d88f),
((.up 79 [77, 95, 111]), 0x1be2fc4f89b),
((.low 79 [80, 75, 71, 95, 111, 15]), 0x3785f0a013e2584701e),
((.up 80 [79, 72, 96]), 0x1822844f891),
((.up 80 [79, 72, 112]), 0x1c22844f891),
((.up 80 [78, 72, 96]), 0x1822844e891),
((.up 80 [78, 72, 112]), 0x1c22844e891),
((.up 80 [72, 96, 112]), 0x1c230450891),
((.up 81 [82, 65, 113]), 0x1c629451883),
((.up 82 [84, 86, 90]), 0x16a2b4548a5),
((.up 82 [84, 86, 18]), 0x15a2a452825),
((.up 82 [84, 90, 18]), 0x16a2a452825),
((.up 82 [86, 90, 18]), 0x16a2b452825),
((.low 82 [81, 86, 90, 66, 114, 18]), 0x3905a0ac14a28842024),
((.low 82 [81, 84, 90, 66, 114, 18]), 0x3905a0a814a28842024),
((.low 82 [81, 84, 86, 66, 114, 18]), 0x390560a814a28842024)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows24OK : C6Projection.checkRows cut rows24 = true := by decide +kernel
private def rows25 : List C6Projection.Row := [((.cycle [82, 84, 90, 92]), 0x1722d4548a5),
((.up 83 [84, 87, 91]), 0x16e2bc548a7),
((.up 83 [84, 87, 19]), 0x15e2a453827),
((.up 83 [84, 91, 19]), 0x16e2a453827),
((.up 83 [87, 91, 19]), 0x16e2bc53827),
((.low 83 [81, 87, 91, 67, 115, 19]), 0x3985b0ae14e28843026),
((.low 83 [84, 81, 91, 67, 115, 19]), 0x3985b0a814e28843026),
((.low 83 [84, 81, 87, 67, 115, 19]), 0x398570a814e28843026),
((.cycle [83, 84, 91, 92]), 0x1722dc548a7),
((.up 84 [83, 82, 116]), 0x1d22a4538a5),
((.up 84 [88, 116, 20]), 0x1d22c454829),
((.low 84 [82, 88, 92, 68, 116, 20]), 0x3a05c0b015229044028),
((.low 84 [83, 88, 92, 68, 116, 20]), 0x3a05c0b015229844028),
((.low 84 [83, 82, 88, 68, 116, 20]), 0x3a0580a914c29044028),
((.low 84 [83, 82, 88, 92, 116, 20]), 0x3a05c0b015229852028),
((.low 84 [83, 82, 88, 92, 68, 20]), 0x2e0580a914c29044028),
((.up 85 [86, 87, 93]), 0x1762bc568ab),
((.low 85 [87, 81, 93, 69, 117, 21]), 0x3a85d0ae1562884502a),
((.up 86 [85, 94, 118]), 0x1da2f4568ab),
((.up 86 [82, 94, 118]), 0x1da2f4568a5),
((.up 86 [94, 118, 22]), 0x1da2f45682d),
((.low 86 [88, 82, 94, 70, 118, 22]), 0x3b05e0b015a2904602c),
((.low 86 [85, 82, 94, 70, 118, 22]), 0x3b05e0ad1542904602c),
((.low 86 [85, 88, 94, 70, 118, 22]), 0x3b05e0b015a2a84602c),
((.low 86 [85, 88, 82, 70, 118, 22]), 0x3b0580ad1542904602c),
((.low 86 [85, 88, 82, 94, 118, 22]), 0x3b05e0b015a2a85202c),
((.low 86 [85, 88, 82, 94, 70, 22]), 0x2f0580ad1542904602c),
((.cycle [86, 94, 118, 126]), 0x1fa3b45e8ad),
((.up 87 [85, 83, 95]), 0x17e2bc558a7),
((.up 87 [85, 83, 119]), 0x1de2bc558a7),
((.up 87 [85, 95, 119]), 0x1de2fc578ab),
((.up 87 [83, 95, 119]), 0x1de2fc578a7)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows25OK : C6Projection.checkRows cut rows25 = true := by decide +kernel
private def rows26 : List C6Projection.Row := [((.up 87 [95, 119, 23]), 0x1de2fc5782f),
((.low 87 [88, 83, 95, 71, 119, 23]), 0x3b85f0b015e2984702e),
((.low 87 [88, 85, 95, 71, 119, 23]), 0x3b85f0b015e2a84702e),
((.low 87 [88, 85, 83, 95, 119, 23]), 0x3b85f0b015e2a85302e),
((.low 87 [88, 85, 83, 95, 71, 23]), 0x2f8580af1542984702e),
((.up 88 [87, 86, 72]), 0x1622bc56891),
((.up 88 [87, 84, 72]), 0x1622bc54891),
((.up 88 [87, 96, 72]), 0x1822c457891),
((.up 88 [87, 72, 120]), 0x1e22c457891),
((.up 88 [86, 84, 72]), 0x1622b454891),
((.up 88 [86, 96, 72]), 0x1822c456891),
((.up 88 [86, 72, 120]), 0x1e22c456891),
((.up 88 [84, 96, 72]), 0x1822c454891),
((.up 88 [84, 72, 120]), 0x1e22c454891),
((.up 88 [96, 72, 120]), 0x1e230458891),
((.up 89 [90, 91, 93]), 0x1762dc5a8b3),
((.low 89 [91, 93, 81, 73, 121, 25]), 0x3c85d0b616628849032),
((.low 89 [90, 93, 81, 73, 121, 25]), 0x3c85d0b416628849032),
((.cycle [89, 90, 91, 92]), 0x1722dc5a8b3),
((.up 90 [89, 92, 122]), 0x1ea2e45a8b3),
((.up 90 [92, 74, 122]), 0x1ea2e45a895),
((.low 90 [92, 94, 82, 74, 122, 26]), 0x3d05e0b816a2904a034),
((.low 90 [89, 94, 82, 74, 122, 26]), 0x3d05e0b51642904a034),
((.low 90 [89, 92, 94, 74, 122, 26]), 0x3d05e0b816a2c84a034),
((.low 90 [89, 92, 94, 82, 122, 26]), 0x3d05e0b816a2c852034),
((.low 90 [89, 92, 94, 82, 74, 26]), 0x2f05c0b51642904a034),
((.cycle [90, 92, 94, 96]), 0x1822f45c8b5),
((.up 91 [92, 95, 75]), 0x17e2e45b897),
((.up 91 [92, 83, 75]), 0x1722dc53897),
((.up 91 [92, 75, 27]), 0x1722dc4b837),
((.up 91 [92, 123, 27]), 0x1ee2e45b837),
((.up 91 [89, 95, 83]), 0x17e2dc598a7)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows26OK : C6Projection.checkRows cut rows26 = true := by decide +kernel
private def rows27 : List C6Projection.Row := [((.up 91 [89, 95, 75]), 0x17e2dc59897),
((.up 91 [89, 95, 123]), 0x1ee2fc5b8b3),
((.up 91 [89, 83, 75]), 0x16e2cc53897),
((.up 91 [95, 83, 75]), 0x17e2dc53897),
((.up 91 [95, 75, 27]), 0x17e2dc4b837),
((.low 91 [89, 95, 83, 75, 123, 27]), 0x3d85f0b71642984b036),
((.low 91 [92, 95, 83, 75, 123, 27]), 0x3d85f0b816e2984b036),
((.low 91 [92, 89, 83, 75, 123, 27]), 0x3d85c0b71642984b036),
((.low 91 [92, 89, 95, 75, 123, 27]), 0x3d85f0b816e2c84b036),
((.cycle [91, 92, 95, 96]), 0x1822fc5c8b7),
((.up 92 [91, 90, 96]), 0x1822e45b8b5),
((.up 92 [91, 90, 84]), 0x1722dc5a8a9),
((.up 92 [91, 96, 84]), 0x1822e45b8a9),
((.up 92 [91, 96, 28]), 0x1822e45b839),
((.up 92 [90, 96, 84]), 0x1822e45a8a9),
((.up 92 [90, 96, 28]), 0x1822e45a839),
((.up 92 [96, 84, 28]), 0x1822e454839),
((.low 92 [91, 96, 84, 76, 124, 28]), 0xc01722d854038),
((.low 92 [91, 90, 84, 76, 124, 28]), 0xb916c2d054038),
((.low 92 [91, 90, 96, 76, 124, 28]), 0xc01722d85a038),
((.up 93 [94, 95, 77]), 0x17e2f45d89b),
((.up 93 [94, 89, 77]), 0x17a2ec5989b),
((.up 93 [94, 85, 77]), 0x17a2ec5589b),
((.up 93 [94, 77, 125]), 0x1f62f45d89b),
((.up 93 [95, 89, 77]), 0x17e2ec5989b),
((.up 93 [95, 85, 77]), 0x17e2ec5589b),
((.up 93 [95, 77, 125]), 0x1f62fc5d89b),
((.up 94 [93, 96, 90]), 0x1822f45d8b5),
((.up 94 [93, 96, 86]), 0x1822f45d8ad),
((.up 94 [93, 96, 126]), 0x1fa3045e8bb),
((.up 94 [93, 90, 126]), 0x1fa2f45d8b5),
((.up 94 [93, 86, 126]), 0x1fa2f45d8ad)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows27OK : C6Projection.checkRows cut rows27 = true := by decide +kernel
private def rows28 : List C6Projection.Row := [((.up 94 [96, 90, 86]), 0x1822f45a8ad),
((.up 94 [96, 90, 78]), 0x1822f45a89d),
((.up 94 [96, 90, 126]), 0x1fa3045e8b5),
((.up 94 [96, 90, 30]), 0x1822f45a83d),
((.up 94 [96, 86, 78]), 0x1822f45689d),
((.up 94 [96, 86, 126]), 0x1fa3045e8ad),
((.up 94 [96, 86, 30]), 0x1822f45683d),
((.up 94 [96, 78, 126]), 0x1fa3045e89d),
((.up 94 [96, 126, 30]), 0x1fa3045e83d),
((.up 94 [90, 86, 126]), 0x1fa2f45a8ad),
((.up 94 [90, 78, 126]), 0x1fa2f45a89d),
((.up 94 [90, 126, 30]), 0x1fa2f45a83d),
((.up 94 [86, 126, 30]), 0x1fa2f45683d),
((.low 94 [93, 90, 86, 78, 126, 30]), 0x3f05e8ba1682b04e03c),
((.cycle [94, 96, 126, 128]), 0x2023f4608bd),
((.up 95 [96, 93, 91]), 0x1822fc5d8b7),
((.up 95 [96, 93, 87]), 0x1822fc5d8af),
((.up 95 [96, 93, 127]), 0x1fe3045f8bb),
((.up 95 [96, 91, 87]), 0x1822fc5b8af),
((.up 95 [96, 91, 79]), 0x1822fc5b89f),
((.up 95 [96, 91, 127]), 0x1fe3045f8b7),
((.up 95 [96, 87, 79]), 0x1822fc5789f),
((.up 95 [96, 87, 127]), 0x1fe3045f8af),
((.up 95 [96, 87, 31]), 0x1822fc5783f),
((.up 95 [96, 79, 127]), 0x1fe3045f89f),
((.up 95 [96, 127, 31]), 0x1fe3045f83f),
((.up 95 [93, 91, 127]), 0x1fe2fc5d8b7),
((.up 95 [93, 87, 127]), 0x1fe2fc5d8af),
((.up 95 [91, 87, 127]), 0x1fe2fc5b8af),
((.up 95 [91, 79, 127]), 0x1fe2fc5b89f),
((.up 95 [91, 127, 31]), 0x1fe2fc5b83f),
((.up 95 [87, 127, 31]), 0x1fe2fc5783f)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows28OK : C6Projection.checkRows cut rows28 = true := by decide +kernel
private def rows29 : List C6Projection.Row := [((.up 95 [79, 127, 31]), 0x1fe2fc4f83f),
((.cycle [95, 96, 127, 128]), 0x2023fc608bf),
((.up 96 [95, 92, 32]), 0x1822fc5c841),
((.up 96 [95, 80, 32]), 0x1822fc50841),
((.up 96 [94, 92, 32]), 0x1822f45c841),
((.up 96 [94, 88, 32]), 0x1822f458841),
((.up 96 [92, 88, 32]), 0x1822e458841),
((.up 96 [92, 80, 32]), 0x1822e450841),
((.up 96 [92, 128, 32]), 0x2023045c841),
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
((.up 100 [104, 108, 36]), 0x1b234464849),
((.up 100 [104, 116, 36]), 0x1d234464849),
((.up 100 [108, 116, 36]), 0x1d236464849),
((.up 100 [108, 68, 36]), 0x1b232444849),
((.low 100 [99, 98, 108, 116, 68, 36]), 0x3a06c0c918c31044048),
((.low 100 [99, 98, 104, 116, 68, 36]), 0x3a0680c918c31044048),
((.low 100 [99, 98, 104, 108, 68, 36]), 0x360680c918c31044048),
((.low 100 [99, 98, 104, 108, 116, 36]), 0x3a06c0d019231862048),
((.low 100 [99, 98, 104, 108, 116, 68]), 0x3a06c0d019231862088),
((.cycle [100, 104, 108, 112]), 0x1c2364688c9),
((.up 101 [102, 103, 109]), 0x1b633c668cb)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows29OK : C6Projection.checkRows cut rows29 = true := by decide +kernel
private def rows30 : List C6Projection.Row := [((.up 102 [110, 118, 38]), 0x1da3746684d),
((.low 102 [101, 98, 110, 118, 70, 38]), 0x3b06e0cd1943104604c),
((.low 102 [101, 104, 98, 118, 70, 38]), 0x3b0680cd1943104604c),
((.low 102 [101, 104, 98, 110, 70, 38]), 0x370680cd1943104604c),
((.low 102 [101, 104, 98, 110, 118, 38]), 0x3b06e0d019a3286204c),
((.cycle [102, 110, 118, 126]), 0x1fa3b46e8cd),
((.low 103 [101, 99, 111, 119, 71, 39]), 0x3b86f0cf1943184704e),
((.low 103 [104, 101, 99, 119, 71, 39]), 0x3b8680cf1943184704e),
((.low 103 [104, 101, 99, 111, 71, 39]), 0x378680cf1943184704e),
((.low 103 [104, 101, 99, 111, 119, 39]), 0x3b86f0d019e3286304e),
((.up 104 [103, 102, 72]), 0x1a233c66891),
((.up 104 [103, 100, 72]), 0x1a233c64891),
((.up 104 [103, 112, 72]), 0x1c234467891),
((.up 104 [103, 120, 72]), 0x1e234467891),
((.up 104 [102, 100, 72]), 0x1a233464891),
((.up 104 [102, 112, 72]), 0x1c234466891),
((.up 104 [102, 120, 72]), 0x1e234466891),
((.up 104 [100, 112, 72]), 0x1c234464891),
((.up 104 [100, 120, 72]), 0x1e234464891),
((.up 104 [112, 120, 72]), 0x1e238468891),
((.up 105 [106, 107, 109]), 0x1b635c6a8d3),
((.up 106 [108, 110, 42]), 0x3746c8d5),
((.up 106 [108, 122, 42]), 0x3d46c8d5),
((.up 106 [110, 122, 42]), 0x3d46e8d5),
((.cycle [106, 108, 110, 112]), 0x1c23746c8d5),
((.up 107 [108, 111, 123]), 0x1ee37c6c8d7),
((.up 107 [108, 111, 75]), 0x1be3646b897),
((.up 107 [108, 111, 43]), 0x1be3646b857),
((.up 107 [108, 123, 75]), 0x1ee3646b897),
((.up 107 [108, 123, 43]), 0x1ee3646b857),
((.up 107 [108, 75, 43]), 0x1b235c4b857),
((.up 107 [111, 123, 43]), 0x1ee37c6b857)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows30OK : C6Projection.checkRows cut rows30 = true := by decide +kernel
private def rows31 : List C6Projection.Row := [((.up 107 [111, 75, 43]), 0x1be35c4b857),
((.low 107 [105, 111, 99, 123, 75, 43]), 0x3d86f0d71a43184b056),
((.low 107 [108, 105, 99, 123, 75, 43]), 0x3d86c0d71a43184b056),
((.low 107 [108, 105, 111, 99, 75, 43]), 0x3786c0d71a43184b056),
((.low 107 [108, 105, 111, 99, 123, 43]), 0x3d86f0d81ae34863056),
((.cycle [107, 108, 111, 112]), 0x1c237c6c8d7),
((.cycle [107, 111, 123, 127]), 0x1fe3dc6f8d7),
((.up 108 [107, 106, 112]), 0x1c23646b8d5),
((.up 108 [107, 106, 100]), 0x1b235c6a8c9),
((.up 108 [107, 112, 100]), 0x1c23646b8c9),
((.up 108 [106, 112, 100]), 0x1c23646a8c9),
((.up 108 [112, 100, 44]), 0x1c236464859),
((.low 108 [106, 112, 100, 124, 76, 44]), 0xe01b235064058),
((.low 108 [107, 112, 100, 124, 76, 44]), 0xe01b235864058),
((.low 108 [107, 106, 100, 124, 76, 44]), 0xd91ac35064058),
((.low 108 [107, 106, 112, 124, 76, 44]), 0xe01b23586a058),
((.up 109 [110, 111, 77]), 0x1be3746d89b),
((.up 109 [110, 125, 77]), 0x1f63746d89b),
((.up 109 [111, 125, 77]), 0x1f637c6d89b),
((.low 109 [110, 111, 105, 101, 125, 45]), 0x3e86f0dc1b63486505a),
((.up 110 [109, 112, 102]), 0x1c23746d8cd),
((.up 110 [109, 112, 126]), 0x1fa3846e8db),
((.up 110 [109, 106, 102]), 0x1ba36c6a8cd),
((.up 110 [109, 106, 126]), 0x1fa3746d8d5),
((.up 110 [109, 102, 126]), 0x1fa3746d8cd),
((.up 110 [112, 106, 102]), 0x1c23746a8cd),
((.up 110 [112, 106, 126]), 0x1fa3846e8d5),
((.up 110 [112, 106, 78]), 0x1c23746a89d),
((.up 110 [112, 102, 126]), 0x1fa3846e8cd),
((.up 110 [112, 102, 78]), 0x1c23746689d),
((.up 110 [112, 102, 46]), 0x1c23746685d),
((.up 110 [112, 126, 78]), 0x1fa3846e89d)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows31OK : C6Projection.checkRows cut rows31 = true := by decide +kernel
private def rows32 : List C6Projection.Row := [((.up 110 [112, 126, 46]), 0x1fa3846e85d),
((.up 110 [106, 102, 126]), 0x1fa3746a8cd),
((.up 110 [102, 126, 78]), 0x1fa3746689d),
((.low 110 [112, 106, 102, 126, 78, 46]), 0x3f0700dd1a83304e05c),
((.low 110 [109, 106, 102, 126, 78, 46]), 0x3f06e8da1a83304e05c),
((.low 110 [109, 112, 106, 126, 78, 46]), 0x3f0700dd1b43504e05c),
((.low 110 [109, 112, 106, 102, 78, 46]), 0x3806e8da1a83304e05c),
((.low 110 [109, 112, 106, 102, 126, 46]), 0x3f0700dd1b43506605c),
((.up 111 [112, 109, 107]), 0x1c237c6d8d7),
((.up 111 [112, 109, 103]), 0x1c237c6d8cf),
((.up 111 [112, 109, 127]), 0x1fe3846f8db),
((.up 111 [112, 109, 47]), 0x1c237c6d85f),
((.up 111 [112, 107, 103]), 0x1c237c6b8cf),
((.up 111 [112, 107, 127]), 0x1fe3846f8d7),
((.up 111 [112, 107, 79]), 0x1c237c6b89f),
((.up 111 [112, 107, 47]), 0x1c237c6b85f),
((.up 111 [112, 103, 127]), 0x1fe3846f8cf),
((.up 111 [112, 103, 79]), 0x1c237c6789f),
((.up 111 [112, 103, 47]), 0x1c237c6785f),
((.up 111 [112, 127, 79]), 0x1fe3846f89f),
((.up 111 [112, 127, 47]), 0x1fe3846f85f),
((.up 111 [109, 107, 103]), 0x1be36c6b8cf),
((.up 111 [109, 107, 127]), 0x1fe37c6d8d7),
((.up 111 [107, 103, 127]), 0x1fe37c6b8cf),
((.up 111 [107, 103, 79]), 0x1be35c6789f),
((.up 111 [107, 127, 79]), 0x1fe37c6b89f),
((.up 111 [107, 127, 47]), 0x1fe37c6b85f),
((.up 111 [103, 127, 47]), 0x1fe37c6785f),
((.low 111 [109, 107, 103, 127, 79, 47]), 0x3f86f8da1ac3384f05e),
((.low 111 [112, 109, 107, 127, 79, 47]), 0x3f8700df1b43584f05e),
((.up 112 [111, 110, 108]), 0x1c237c6e8d9),
((.up 112 [111, 110, 48]), 0x1c237c6e861)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows32OK : C6Projection.checkRows cut rows32 = true := by decide +kernel
private def rows33 : List C6Projection.Row := [((.up 112 [111, 108, 80]), 0x1c237c6c8a1),
((.up 112 [111, 108, 48]), 0x1c237c6c861),
((.up 112 [110, 108, 104]), 0x1c23746c8d1),
((.up 112 [110, 108, 48]), 0x1c23746c861),
((.up 112 [108, 104, 128]), 0x2023846c8d1),
((.up 112 [108, 104, 48]), 0x1c236468861),
((.low 112 [110, 108, 104, 128, 80, 48]), 0x400708dc1b034050060),
((.low 112 [111, 108, 104, 128, 80, 48]), 0x400708de1b034050060),
((.low 112 [111, 110, 104, 128, 80, 48]), 0x400708de1b834050060),
((.low 112 [111, 110, 108, 128, 80, 48]), 0x400708de1b836050060),
((.low 112 [111, 110, 108, 104, 128, 48]), 0x400708de1b836068060),
((.up 113 [114, 97, 49]), 0x39471863),
((.up 113 [115, 97, 49]), 0x39c71863),
((.up 113 [117, 97, 49]), 0x3ac71863),
((.up 113 [121, 97, 49]), 0x3cc71863),
((.up 115 [113, 119, 83]), 0x1de39c718a7),
((.up 116 [120, 100, 84]), 0x1e23a4648a9),
((.up 116 [120, 100, 52]), 0x1e23a464869),
((.up 116 [120, 84, 52]), 0x1e23a454869),
((.low 116 [115, 114, 124, 100, 84, 52]), 0x748e61c832054068),
((.low 116 [115, 114, 120, 124, 84, 52]), 0x780e91cc39054068),
((.low 116 [115, 114, 120, 124, 100, 52]), 0x780e91cc39064068),
((.up 117 [119, 113, 85]), 0x1de3ac718ab),
((.up 118 [120, 126, 102]), 0x1fa3c4768cd),
((.up 118 [120, 126, 86]), 0x1fa3c4768ad),
((.up 118 [120, 126, 54]), 0x1fa3c47686d),
((.up 118 [120, 102, 86]), 0x1e23b4668ad),
((.up 118 [120, 102, 54]), 0x1e23b46686d),
((.up 118 [120, 86, 54]), 0x1e23b45686d),
((.up 118 [126, 102, 86]), 0x1fa3b4668ad),
((.up 118 [126, 102, 54]), 0x1fa3b46686d),
((.up 118 [126, 86, 54]), 0x1fa3b45686d)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows33OK : C6Projection.checkRows cut rows33 = true := by decide +kernel
private def rows34 : List C6Projection.Row := [((.low 118 [117, 114, 126, 102, 86, 54]), 0x3f0768ea1c83305606c),
((.low 118 [117, 120, 114, 102, 86, 54]), 0x3c0768ea1c83305606c),
((.low 118 [117, 120, 114, 126, 86, 54]), 0x3f0780ed1d43905606c),
((.low 118 [117, 120, 114, 126, 102, 54]), 0x3f0780ed1d43906606c),
((.cycle [118, 120, 126, 128]), 0x2023f4788ed),
((.up 119 [120, 127, 103]), 0x1fe3c4778cf),
((.up 119 [120, 127, 87]), 0x1fe3c4778af),
((.up 119 [120, 127, 55]), 0x1fe3c47786f),
((.up 119 [120, 103, 87]), 0x1e23bc678af),
((.up 119 [120, 87, 55]), 0x1e23bc5786f),
((.up 119 [127, 103, 55]), 0x1fe3bc6786f),
((.low 119 [117, 115, 127, 103, 87, 55]), 0x3f8778ea1cc3385706e),
((.low 119 [120, 117, 115, 127, 87, 55]), 0x3f8780ef1d43985706e),
((.low 119 [120, 117, 115, 127, 103, 55]), 0x3f8780ef1d43986706e),
((.cycle [119, 120, 127, 128]), 0x2023fc788ef),
((.up 120 [119, 118, 116]), 0x1e23bc768e9),
((.up 120 [119, 118, 128]), 0x2023c4778ed),
((.up 120 [119, 116, 128]), 0x2023c4778e9),
((.up 120 [119, 116, 56]), 0x1e23bc74871),
((.up 120 [119, 104, 56]), 0x1e23bc68871),
((.up 120 [118, 116, 128]), 0x2023c4768e9),
((.up 120 [118, 116, 56]), 0x1e23b474871),
((.up 120 [116, 104, 56]), 0x1e23a468871),
((.up 120 [128, 104, 56]), 0x2023c468871),
((.low 120 [118, 116, 128, 104, 88, 56]), 0x400788ec1d034058070),
((.low 120 [119, 116, 128, 104, 88, 56]), 0x400788ee1d034058070),
((.low 120 [119, 118, 128, 104, 88, 56]), 0x400788ee1d834058070),
((.low 120 [119, 118, 116, 104, 88, 56]), 0x3c4770ec1d034058070),
((.low 120 [119, 118, 116, 128, 88, 56]), 0x400788ee1d83a058070),
((.low 120 [119, 118, 116, 128, 104, 56]), 0x400788ee1d83a068070),
((.low 120 [119, 118, 116, 128, 104, 88]), 0x400788ee1d83a0680b0),
((.up 121 [122, 113, 89]), 0x1ea3cc718b3)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows34OK : C6Projection.checkRows cut rows34 = true := by decide +kernel
private def rows35 : List C6Projection.Row := [((.up 122 [126, 106, 90]), 0x1fa3d46a8b5),
((.up 122 [126, 90, 58]), 0x1fa3d45a875),
((.low 122 [121, 124, 114, 106, 90, 58]), 0x7a8f21c83505a074),
((.low 122 [121, 124, 126, 114, 106, 58]), 0x7e0f51e43906a074),
((.up 123 [127, 107, 91]), 0x1fe3dc6b8b7),
((.up 123 [127, 107, 59]), 0x1fe3dc6b877),
((.up 123 [127, 91, 59]), 0x1fe3dc5b877),
((.low 123 [124, 121, 115, 107, 91, 59]), 0x7b8f21cc3585b076),
((.low 123 [124, 121, 127, 115, 91, 59]), 0x7f0f71e43985b076),
((.low 123 [124, 121, 127, 115, 107, 59]), 0x7f0f71e43986b076),
((.up 125 [126, 127, 109]), 0x1fe3f47d8db),
((.up 125 [126, 127, 93]), 0x1fe3f47d8bb),
((.up 125 [126, 127, 61]), 0x1fe3f47d87b),
((.low 125 [127, 121, 117, 109, 93, 61]), 0x3f87d8f21d43685d07a),
((.low 125 [126, 121, 117, 109, 93, 61]), 0x3f07d8f21d43685d07a),
((.low 125 [126, 127, 121, 117, 93, 61]), 0x3f87e0fb1e43a85d07a),
((.cycle [125, 126, 127, 128]), 0x2023fc7e8fb),
((.up 126 [125, 118, 94]), 0x1fa3ec768bd),
((.up 126 [125, 110, 94]), 0x1fa3ec6e8bd),
((.up 126 [122, 118, 110]), 0x1fa3d4768dd),
((.up 126 [122, 118, 94]), 0x1fa3d4768bd),
((.up 126 [122, 118, 62]), 0x1fa3d47687d),
((.up 126 [118, 110, 94]), 0x1fa3b46e8bd),
((.up 126 [118, 110, 62]), 0x1fa3b46e87d),
((.up 126 [118, 94, 62]), 0x1fa3b45e87d),
((.low 126 [128, 122, 118, 110, 94, 62]), 0x4007e8f41d83705e07c),
((.low 126 [125, 128, 118, 110, 94, 62]), 0x4007e8fa1d83705e07c),
((.low 126 [125, 128, 122, 110, 94, 62]), 0x4007e8fa1e83705e07c),
((.low 126 [125, 128, 122, 118, 94, 62]), 0x4007e8fa1e83b05e07c),
((.up 127 [125, 119, 111]), 0x1fe3ec778df),
((.up 127 [125, 119, 95]), 0x1fe3ec778bf),
((.up 127 [125, 119, 63]), 0x1fe3ec7787f)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows35OK : C6Projection.checkRows cut rows35 = true := by decide +kernel
private def rows36 : List C6Projection.Row := [((.up 127 [123, 119, 111]), 0x1fe3dc778df),
((.up 127 [123, 119, 95]), 0x1fe3dc778bf),
((.up 127 [123, 95, 63]), 0x1fe3dc5f87f),
((.up 127 [119, 111, 95]), 0x1fe3bc6f8bf),
((.up 127 [119, 111, 63]), 0x1fe3bc6f87f),
((.up 127 [119, 95, 63]), 0x1fe3bc5f87f),
((.up 127 [111, 95, 63]), 0x1fe37c5f87f),
((.low 127 [125, 123, 119, 111, 95, 63]), 0x3fc7d0f61dc3785f07e),
((.low 127 [128, 123, 119, 111, 95, 63]), 0x4007f8f61dc3785f07e),
((.low 127 [128, 125, 123, 111, 95, 63]), 0x4007f8fa1ec3785f07e),
((.low 127 [128, 125, 123, 119, 95, 63]), 0x4007f8fa1ec3b85f07e),
((.up 128 [127, 126, 120]), 0x2023fc7e8f1),
((.up 128 [127, 126, 112]), 0x2023fc7e8e1),
((.up 128 [127, 126, 96]), 0x2023fc7e8c1),
((.up 128 [127, 120, 112]), 0x2023fc788e1),
((.up 128 [127, 120, 96]), 0x2023fc788c1),
((.up 128 [127, 120, 64]), 0x2023fc78881),
((.up 128 [127, 112, 96]), 0x2023fc708c1),
((.up 128 [127, 96, 64]), 0x2023fc60881),
((.up 128 [126, 120, 112]), 0x2023f4788e1),
((.up 128 [126, 120, 96]), 0x2023f4788c1),
((.up 128 [126, 112, 96]), 0x2023f4708c1),
((.up 128 [120, 112, 96]), 0x2023c4708c1),
((.up 128 [120, 112, 64]), 0x2023c470881),
((.up 128 [120, 96, 64]), 0x2023c460881),
((.up 128 [112, 96, 64]), 0x20238460881),
((.low 128 [127, 126, 124, 112, 96, 64]), 0x808fe1f838060080),
((.extra 19 [9, 10, 11, 17, 18, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63]), 0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83ac750e91ce398728e41c6388700df1bc3706d8da1b235c6b0d51a6348660cb194),
((.extra 24 [9, 10, 11, 17, 18, 19, 20, 21, 22, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63]), 0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83ac750e91ce398728e41c6388700df1bc3706d8da1ae3586a8d41a6348660cb194),
((.extra 42 [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63]), 0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83a8748e71cc394720e31c43806f8de1b836c6d0d91ae3586a8d41a6348660cb194),
((.extra 46 [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63]), 0x800ff1fc3f47e0fb1f43e07b8f61e83c0770ec1d63a8748e71cc394720e31c43806f8de1b836c6d0d91ae3586a8d41a6348660cb194),
((.dbl 9 0), 0xca814)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows36OK : C6Projection.checkRows cut rows36 = true := by decide +kernel
private def rows37 : List C6Projection.Row := [((.dbl 9 1), 0xca894),
((.dbl 10 1), 0xcb896),
((.dbl 11 1), 0x199),
((.dbl 17 1), 0xd28a4),
((.dbl 18 1), 0xd38a6),
((.dbl 19 0), 0xd4828),
((.dbl 19 1), 0xd48a8),
((.dbl 20 1), 0xd58aa),
((.dbl 21 0), 0xd682c),
((.dbl 21 1), 0xd68ac),
((.dbl 22 0), 0xd782e),
((.dbl 22 1), 0xd78ae),
((.dbl 24 0), 0xd9832),
((.dbl 24 1), 0xd98b2),
((.dbl 25 0), 0xda834),
((.dbl 25 1), 0xda8b4),
((.dbl 26 0), 0xdb836),
((.dbl 26 1), 0xdb8b6),
((.dbl 27 0), 0xdc838),
((.dbl 29 0), 0xde83c),
((.dbl 29 1), 0xde8bc),
((.dbl 30 0), 0xdf83e),
((.dbl 30 1), 0xdf8be),
((.dbl 31 0), 0xe0840),
((.dbl 33 1), 0xe28c4),
((.dbl 34 1), 0xe38c6),
((.dbl 35 0), 0xe4848),
((.dbl 35 1), 0xe48c8),
((.dbl 36 1), 0xe58ca),
((.dbl 37 0), 0xe684c),
((.dbl 37 1), 0xe68cc),
((.dbl 38 1), 0xe78ce)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows37OK : C6Projection.checkRows cut rows37 = true := by decide +kernel
private def rows38 : List C6Projection.Row := [((.dbl 40 1), 0xe98d2),
((.dbl 41 1), 0xea8d4),
((.dbl 42 1), 0xeb8d6),
((.dbl 43 0), 0xec858),
((.dbl 45 0), 0xee85c),
((.dbl 45 1), 0xee8dc),
((.dbl 46 0), 0xef85e),
((.dbl 46 1), 0xef8de),
((.dbl 47 0), 0xf0860),
((.dbl 51 0), 0xf4868),
((.dbl 51 1), 0xf48e8),
((.dbl 53 0), 0xf686c),
((.dbl 53 1), 0xf68ec),
((.dbl 54 0), 0xf786e),
((.dbl 55 0), 0xf8870),
((.dbl 57 0), 0xfa874),
((.dbl 58 0), 0xfb876),
((.dbl 59 1), 0x1f9),
((.dbl 60 0), 0xfd87a),
((.dbl 60 1), 0xfd8fa),
((.dbl 61 0), 0xfe87c),
((.dbl 61 1), 0xfe8fc),
((.dbl 62 0), 0xff87e),
((.dbl 62 1), 0xff8fe),
((.dbl 63 1), 0x100900),
((.nth 10 31 47), 0x708c112e18420817),
((.nth 17 31 61), 0x7e8c114a1f420825),
((.nth 18 41 55), 0xf11aa29c38827),
((.nth 19 31 35), 0x648c115212420829),
((.nth 19 31 37), 0x668c115213420829),
((.nth 19 31 41), 0xd51822a420829),
((.nth 19 31 47), 0x708c115218420829)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows38OK : C6Projection.checkRows cut rows38 = true := by decide +kernel
private def rows39 : List C6Projection.Row := [((.nth 19 31 57), 0x7a8c11521d420829),
((.nth 19 35 55), 0x788c91521c424829),
((.nth 19 41 55), 0xf11aa2a438829),
((.nth 20 31 61), 0x7e8c11561f42082b),
((.nth 24 31 47), 0x708c116618420833),
((.nth 24 31 62), 0x7f8c11661fc20833),
((.nth 24 37 60), 0x7d8cd1661ec26833),
((.nth 26 31 47), 0x708c116e18420837),
((.nth 31 35 37), 0x668c918213424841),
((.nth 31 35 41), 0xd519230424841),
((.nth 31 35 45), 0x6e8c918217424841),
((.nth 31 35 47), 0x708c918218424841),
((.nth 31 35 55), 0x788c91821c424841),
((.nth 31 35 61), 0x7e8c91821f424841),
((.nth 31 37 47), 0x708cd18218426841),
((.nth 31 41 47), 0xe11aa30430841),
((.nth 31 41 55), 0xf11aa30438841),
((.nth 31 47 55), 0x788e11821c430841),
((.nth 31 47 58), 0x7b8e11821dc30841),
((.nth 31 55 58), 0x7b8f11821dc38841),
((.nth 31 55 60), 0x7d8f11821ec38841),
((.nth 31 55 62), 0x7f8f11821fc38841),
((.pair 4 0 32 1), 0xb),
((.pair 4 1 32 1), 0x8b),
((.pair 8 0 32 1), 0x13),
((.pair 8 1 32 1), 0x93),
((.pair 11 0 32 1), 0x18),
((.pair 16 0 32 1), 0x23),
((.pair 16 1 32 1), 0xa3),
((.pair 19 0 32 1), 0x54028),
((.pair 19 0 35 0), 0x1902a024028),
((.pair 19 0 59 0), 0x2a03c028)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows39OK : C6Projection.checkRows cut rows39 = true := by decide +kernel
private def rows40 : List C6Projection.Row := [((.pair 21 0 25 0), 0x1682b01a02c),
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
((.pair 32 1 42 0), 0x6b056),
((.pair 32 1 47 0), 0x70060),
((.pair 32 1 55 0), 0x78070),
((.pair 32 1 59 0), 0x78),
((.pair 32 1 61 0), 0x7e07c),
((.pair 32 1 62 0), 0x7f07e),
((.pair 35 0 59 0), 0x3203c048),
((.pair 37 0 55 0), 0x1e03303804c),
((.pair 38 0 42 0), 0x1ac3382b04e),
((.pair 47 0 55 0), 0x1e038038060),
((.hole 3), 0x82044008),
((.firstc false 1 3), 0x155209),
((.hole 5), 0x8304600c),
((.stayc false 2 1), 0x15f2ab),
((.firstc false 2 5), 0x15f20d),
((.stayc false 3 1), 0x1692bf),
((.hole 9), 0x8504a014),
((.stayc false 4 1), 0x1732d3),
((.incc false 4 2 9), 0xba169a15),
((.stayc false 5 1), 0x17d2e7),
((.stayc false 5 2), 0x17e2e9)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows40OK : C6Projection.checkRows cut rows40 = true := by decide +kernel
private def rows41 : List C6Projection.Row := [((.stayc false 6 1), 0x1872fb),
((.stayc false 6 2), 0x1882fd),
((.hole 15), 0x88050020),
((.stayc false 7 2), 0x192311),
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
((.hole 33), 0x91062044),
((.incc false 16 5 33), 0xf79e4a45),
((.hole 34), 0x91863046),
((.stayc false 17 5), 0x1f93df),
((.incc false 17 6 34), 0xfd1efa47),
((.hole 36), 0x9286504a),
((.stayc false 18 6), 0x2043f5),
((.incc false 18 6 36), 0x1021f9a4b),
((.incc false 18 7 36), 0x1029faa4b),
((.hole 39), 0x94068050),
((.incc false 19 7 39), 0x107a04a51),
((.incc false 19 8 39), 0x108205a51),
((.hole 40), 0x94869052),
((.stayc false 20 7), 0x21941f),
((.incc false 20 9 40), 0x10da10a53),
((.stayc false 21 7), 0x223433),
((.stayc false 21 9), 0x225437)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows41OK : C6Projection.checkRows cut rows41 = true := by decide +kernel
private def rows42 : List C6Projection.Row := [((.hole 45), 0x9706e05c),
((.incc false 22 8 45), 0x117223a5d),
((.stayc false 22 9), 0x22f44b),
((.stayc false 23 8), 0x23845d),
((.stayc false 23 9), 0x23945f),
((.stayc false 24 8), 0x242471),
((.stayc false 24 9), 0x243473),
((.stayc false 25 8), 0x24c485),
((.stayc false 25 9), 0x24d487),
((.stayc false 26 8), 0x256499),
((.stayc false 26 9), 0x25749b),
((.stayc false 27 8), 0x2604ad),
((.stayc false 27 9), 0x2614af),
((.hole 57), 0x9d07a074),
((.stayc false 28 9), 0x26b4c3),
((.incc false 28 9 57), 0x135a60a75),
((.stayc false 29 9), 0x2754d7),
((.stayc false 30 9), 0x27f4eb),
((.hole 63), 0xa0080080),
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
((.stayc true 3 3), 0x2b5557)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows42OK : C6Projection.checkRows cut rows42 = true := by decide +kernel
private def rows43 : List C6Projection.Row := [((.hole 8), 0x84849012),
((.incc true 4 3 8), 0x15fab4a13),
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
((.stayc true 11 5), 0x3075fb)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows43OK : C6Projection.checkRows cut rows43 = true := by decide +kernel
private def rows44 : List C6Projection.Row := [((.stayc true 11 6), 0x3085fd),
((.stayc true 11 7), 0x3095ff),
((.stayc true 12 4), 0x31060d),
((.stayc true 12 5), 0x31160f),
((.stayc true 12 6), 0x312611),
((.stayc true 12 7), 0x313613),
((.stayc true 13 4), 0x31a621),
((.stayc true 13 5), 0x31b623),
((.stayc true 13 6), 0x31c625),
((.stayc true 13 7), 0x31d627),
((.hole 28), 0x8e85d03a),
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
private theorem rows44OK : C6Projection.checkRows cut rows44 = true := by decide +kernel
private def rows45 : List C6Projection.Row := [((.stayc true 20 6), 0x3626b1),
((.stayc true 20 7), 0x3636b3),
((.stayc true 21 5), 0x36b6c3),
((.stayc true 21 6), 0x36c6c5),
((.stayc true 21 7), 0x36d6c7),
((.hole 44), 0x9686d05a),
((.stayc true 22 6), 0x3766d9),
((.incc true 22 6 44), 0x1bb36ba5b),
((.stayc true 22 7), 0x3776db),
((.incc true 22 7 44), 0x1bbb6ca5b),
((.stayc true 23 6), 0x3806ed),
((.stayc true 23 7), 0x3816ef),
((.hole 49), 0x99072064),
((.stayc true 24 7), 0x38b703),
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
((.stayc true 31 10), 0x3d4795)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows45OK : C6Projection.checkRows cut rows45 = true := by decide +kernel
private def rows46 : List C6Projection.Row := [((.capc true), 0x7a9)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows46OK : C6Projection.checkRows cut rows46 = true := by decide +kernel
private def rows : List C6Projection.Row := (((((rows0 ++ rows1) ++ (rows2 ++ (rows3 ++ rows4))) ++ ((rows5 ++ (rows6 ++ rows7)) ++ (rows8 ++ (rows9 ++ rows10)))) ++ (((rows11 ++ (rows12 ++ rows13)) ++ (rows14 ++ (rows15 ++ rows16))) ++ ((rows17 ++ (rows18 ++ rows19)) ++ (rows20 ++ (rows21 ++ rows22))))) ++ ((((rows23 ++ (rows24 ++ rows25)) ++ (rows26 ++ (rows27 ++ rows28))) ++ ((rows29 ++ (rows30 ++ rows31)) ++ (rows32 ++ (rows33 ++ rows34)))) ++ (((rows35 ++ (rows36 ++ rows37)) ++ (rows38 ++ (rows39 ++ rows40))) ++ ((rows41 ++ (rows42 ++ rows43)) ++ (rows44 ++ (rows45 ++ rows46))))))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
private theorem rowsOK : C6Projection.checkRows cut rows = true := (C6Projection.checkJoin cut ((((rows0 ++ rows1) ++ (rows2 ++ (rows3 ++ rows4))) ++ ((rows5 ++ (rows6 ++ rows7)) ++ (rows8 ++ (rows9 ++ rows10)))) ++ (((rows11 ++ (rows12 ++ rows13)) ++ (rows14 ++ (rows15 ++ rows16))) ++ ((rows17 ++ (rows18 ++ rows19)) ++ (rows20 ++ (rows21 ++ rows22))))) ((((rows23 ++ (rows24 ++ rows25)) ++ (rows26 ++ (rows27 ++ rows28))) ++ ((rows29 ++ (rows30 ++ rows31)) ++ (rows32 ++ (rows33 ++ rows34)))) ++ (((rows35 ++ (rows36 ++ rows37)) ++ (rows38 ++ (rows39 ++ rows40))) ++ ((rows41 ++ (rows42 ++ rows43)) ++ (rows44 ++ (rows45 ++ rows46))))) (C6Projection.checkJoin cut (((rows0 ++ rows1) ++ (rows2 ++ (rows3 ++ rows4))) ++ ((rows5 ++ (rows6 ++ rows7)) ++ (rows8 ++ (rows9 ++ rows10)))) (((rows11 ++ (rows12 ++ rows13)) ++ (rows14 ++ (rows15 ++ rows16))) ++ ((rows17 ++ (rows18 ++ rows19)) ++ (rows20 ++ (rows21 ++ rows22)))) (C6Projection.checkJoin cut ((rows0 ++ rows1) ++ (rows2 ++ (rows3 ++ rows4))) ((rows5 ++ (rows6 ++ rows7)) ++ (rows8 ++ (rows9 ++ rows10))) (C6Projection.checkJoin cut (rows0 ++ rows1) (rows2 ++ (rows3 ++ rows4)) (C6Projection.checkJoin cut rows0 rows1 rows0OK rows1OK) (C6Projection.checkJoin cut rows2 (rows3 ++ rows4) rows2OK (C6Projection.checkJoin cut rows3 rows4 rows3OK rows4OK))) (C6Projection.checkJoin cut (rows5 ++ (rows6 ++ rows7)) (rows8 ++ (rows9 ++ rows10)) (C6Projection.checkJoin cut rows5 (rows6 ++ rows7) rows5OK (C6Projection.checkJoin cut rows6 rows7 rows6OK rows7OK)) (C6Projection.checkJoin cut rows8 (rows9 ++ rows10) rows8OK (C6Projection.checkJoin cut rows9 rows10 rows9OK rows10OK)))) (C6Projection.checkJoin cut ((rows11 ++ (rows12 ++ rows13)) ++ (rows14 ++ (rows15 ++ rows16))) ((rows17 ++ (rows18 ++ rows19)) ++ (rows20 ++ (rows21 ++ rows22))) (C6Projection.checkJoin cut (rows11 ++ (rows12 ++ rows13)) (rows14 ++ (rows15 ++ rows16)) (C6Projection.checkJoin cut rows11 (rows12 ++ rows13) rows11OK (C6Projection.checkJoin cut rows12 rows13 rows12OK rows13OK)) (C6Projection.checkJoin cut rows14 (rows15 ++ rows16) rows14OK (C6Projection.checkJoin cut rows15 rows16 rows15OK rows16OK))) (C6Projection.checkJoin cut (rows17 ++ (rows18 ++ rows19)) (rows20 ++ (rows21 ++ rows22)) (C6Projection.checkJoin cut rows17 (rows18 ++ rows19) rows17OK (C6Projection.checkJoin cut rows18 rows19 rows18OK rows19OK)) (C6Projection.checkJoin cut rows20 (rows21 ++ rows22) rows20OK (C6Projection.checkJoin cut rows21 rows22 rows21OK rows22OK))))) (C6Projection.checkJoin cut (((rows23 ++ (rows24 ++ rows25)) ++ (rows26 ++ (rows27 ++ rows28))) ++ ((rows29 ++ (rows30 ++ rows31)) ++ (rows32 ++ (rows33 ++ rows34)))) (((rows35 ++ (rows36 ++ rows37)) ++ (rows38 ++ (rows39 ++ rows40))) ++ ((rows41 ++ (rows42 ++ rows43)) ++ (rows44 ++ (rows45 ++ rows46)))) (C6Projection.checkJoin cut ((rows23 ++ (rows24 ++ rows25)) ++ (rows26 ++ (rows27 ++ rows28))) ((rows29 ++ (rows30 ++ rows31)) ++ (rows32 ++ (rows33 ++ rows34))) (C6Projection.checkJoin cut (rows23 ++ (rows24 ++ rows25)) (rows26 ++ (rows27 ++ rows28)) (C6Projection.checkJoin cut rows23 (rows24 ++ rows25) rows23OK (C6Projection.checkJoin cut rows24 rows25 rows24OK rows25OK)) (C6Projection.checkJoin cut rows26 (rows27 ++ rows28) rows26OK (C6Projection.checkJoin cut rows27 rows28 rows27OK rows28OK))) (C6Projection.checkJoin cut (rows29 ++ (rows30 ++ rows31)) (rows32 ++ (rows33 ++ rows34)) (C6Projection.checkJoin cut rows29 (rows30 ++ rows31) rows29OK (C6Projection.checkJoin cut rows30 rows31 rows30OK rows31OK)) (C6Projection.checkJoin cut rows32 (rows33 ++ rows34) rows32OK (C6Projection.checkJoin cut rows33 rows34 rows33OK rows34OK)))) (C6Projection.checkJoin cut ((rows35 ++ (rows36 ++ rows37)) ++ (rows38 ++ (rows39 ++ rows40))) ((rows41 ++ (rows42 ++ rows43)) ++ (rows44 ++ (rows45 ++ rows46))) (C6Projection.checkJoin cut (rows35 ++ (rows36 ++ rows37)) (rows38 ++ (rows39 ++ rows40)) (C6Projection.checkJoin cut rows35 (rows36 ++ rows37) rows35OK (C6Projection.checkJoin cut rows36 rows37 rows36OK rows37OK)) (C6Projection.checkJoin cut rows38 (rows39 ++ rows40) rows38OK (C6Projection.checkJoin cut rows39 rows40 rows39OK rows40OK))) (C6Projection.checkJoin cut (rows41 ++ (rows42 ++ rows43)) (rows44 ++ (rows45 ++ rows46)) (C6Projection.checkJoin cut rows41 (rows42 ++ rows43) rows41OK (C6Projection.checkJoin cut rows42 rows43 rows42OK rows43OK)) (C6Projection.checkJoin cut rows44 (rows45 ++ rows46) rows44OK (C6Projection.checkJoin cut rows45 rows46 rows45OK rows46OK))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z w d h
  obtain ⟨w',d',hs,hc,sub⟩ := C6Projection.sheetZ z w d h
  dsimp only
  intro h42 h76 h97 h124
  have m42 : Higher.Six.model (C6Projection.ofZ z) d' w' 42 = true := (C6Projection.modelSeenZ z d' w' 42 (by decide)).mpr h42
  have m76 : Higher.Six.model (C6Projection.ofZ z) d' w' 76 = false := Bool.eq_false_iff.mpr (fun e => h76 ((C6Projection.modelSeenZ z d' w' 76 (by decide)).mp e))
  have m97 : Higher.Six.model (C6Projection.ofZ z) d' w' 97 = true := (C6Projection.modelSeenZ z d' w' 97 (by decide)).mpr h97
  have m124 : Higher.Six.model (C6Projection.ofZ z) d' w' 124 = false := Bool.eq_false_iff.mpr (fun e => h124 ((C6Projection.modelSeenZ z d' w' 124 (by decide)).mp e))
  apply Case0.close hs hc sub
  intro k hk
  change (0x100000000000008000000000100000000000000002000000000000000000000 : Nat).testBit k = true at hk
  rw [show (0x100000000000008000000000100000000000000002000000000000000000000 : Nat) = (2^85) ||| ((2^152) ||| ((2^195) ||| ((2^248)))) by decide +kernel] at hk
  simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
  rcases hk with rfl|rfl|rfl|rfl <;> simp [m42,m76,m97,m124]
