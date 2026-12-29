import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^1004-1)/3)).log2 / 2
def combine (x y : Nat) := merge x y (pivot x y)
theorem sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) : Sat f (combine x y) :=
  correct a b _
theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i,a,_⟩ := h
  simp at a
end Replay
namespace Replay
inductive Store where
 | tip : Nat → Store
 | fork : Store → Store → Store
def get : Store → Nat → Nat
 | .tip v, _ => v
 | .fork a b, i => if i%2 = 0 then get a (i/2) else get b (i/2)
def put : Nat → Store → Nat → Nat → Store
 | 0,_,_,x => .tip x
 | n+1,.tip v,i,x => if i%2 = 0 then .fork (put n (.tip v) (i/2) x) (.tip v) else .fork (.tip v) (put n (.tip v) (i/2) x)
 | n+1,.fork a b,i,x => if i%2 = 0 then .fork (put n a (i/2) x) b else .fork a (put n b (i/2) x)
def Good (f : Nat → Bool) (s : Store) := ∀ i, Sat f (get s i)
theorem insert {f : Nat → Bool} (n : Nat) {s : Store} (h : Good f s) (i : Nat) {x : Nat} (a : Sat f x) :
    Good f (put n s i x) := by
  induction n generalizing s i with
  | zero => intro; exact a
  | succ n ih =>
    cases s with
    | tip v =>
      have t := ih h (i/2)
      intro k
      simp only [put]
      split <;> rw [get] <;> split <;> first | exact t (k/2) | exact h 0
    | fork l r =>
      have L : Good f l := by
        intro j
        simpa [get] using h (2*j)
      have R : Good f r := by
        intro j
        have e := h (2*j+1)
        simpa [get,show (2*j+1)%2=1 by omega, show (2*j+1)/2=j by omega] using e
      intro k
      simp only [put]
      split <;> rw [get] <;> split <;> first | exact ih L (i/2) (k/2) | exact ih R (i/2) (k/2) | exact L (k/2) | exact R (k/2)
def run : Nat → Store → Nat → Nat → Store
 | 0,s,_,_ => s
 | n+1,s,i,code => run n (put 15 s i (combine (get s (code%32768)) (get s ((code/32768)%32768)))) (i+1) (code/1073741824)
theorem safe {f : Nat → Bool} (n : Nat) {s : Store} (h : Good f s) (i code : Nat) :
    Good f (run n s i code) := by
  induction n generalizing s i code with
  | zero => exact h
  | succ n ih => exact ih (insert 15 h i (sound (h _) (h _))) _ _
end Replay
namespace Replay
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
theorem finish {s : Store} {f : Nat → Bool} (h : Good f s) {i : Nat} (e : get s i = 0) : False := by
  have v := h i
  rw [e] at v
  exact refute v
end Replay
namespace Replay
def readBits : Nat → Nat → Nat
 | 0,_ => 0
 | n+1,v => if v=0 then 0 else (2^(v%8192)) ||| readBits n (v/8192)
def val (a : Nat) := readBits 7128 (a/32768)
def fits (s : Store) (a : List Nat) := a.all fun n => get s (n%32768) == val n
def carry (s : Store) : List Nat → Store
 | [] => s
 | n::a => put 15 (carry s a) (n%32768) (val n)
theorem splice {f : Nat → Bool} {s : Store} (h : Good f s) {idx code n : Nat} {a : List Nat}
    (ok : fits (run n s idx code) a = true) : Good f (carry s a) := by
  have r := safe n h idx code
  unfold fits at ok
  induction a with
  | nil => exact h
  | cons b t ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨p,q⟩ := ok
    apply insert 15 (ih q)
    rw [←eq_of_beq p]
    exact r _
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
  let st := stepTok depth mask st (w &&& 131071)
  let w := w >>> 17
  let st := stepTok depth mask st (w &&& 131071)
  let w := w >>> 17
  let st := stepTok depth mask st (w &&& 131071)
  stepTok depth mask st (w >>> 17)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 131071)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 17) &&& 131071)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 17) >>> 17) &&& 131071)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 17) >>> 17) >>> 17)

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


-- Existing packedGroup decoder, adjusted from 60-bit words to 68-bit words, no change to Prog.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 295147905179352825855
    .w4 (x &&& mask) ((x >>> 68) &&& mask)
      ((x >>> 136) &&& mask) (x >>> 204)
  | d + 1, x =>
    let n := 272 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Replay.Sat f m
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

def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 128 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 128 v)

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
namespace C6SharedPacket
open Replay ReplayFast
def refAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 20 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x2d641ee07b41ea2b1c67323588cf233063418cc658195c8ba22e462d196865922f08bb18b9c6e0c083040c183070c6430d1eb88121e907a31e88818078c1dd077081107687b103e40f103b40e91ecc7b2039c0e603907ac0388678099827109fc49f06f81ba1470518145c1b506d01b2 else 0x72bdca37239c732838a0f3494a33286cac23c70fc03edccfe2740fba2754cfc33ecf5123bc8ee30448ed3000bff23a89192ff9ca17235c711d78b0c1d7c7661f20d757281c8c71c04d22cb04d4139c4dd2d7452d31fc53431f4b5a722dc6f304833d0d00349304cb1a2d50b512d34b17) else (if page < 3 then 0x7399cde734dcb27299c9171d90f913d450313e854014ed1117375cd272fdcb17295c7511f849412210df48592154851cd17291c8f71d11f7472c3760de038d0f003bf479d1cc47150dc436d0d5443510c442d0ca443d10a080c2024415104437811904610da04590d304550d0433dcbd else (if page < 4 then 0x50412fd4ad09b84ef52a351909bb4ac89b74abd3ba4edd2a24ab54444ab0965258d42f25e91e525891e225c495f47413ae473c961477940c47751ce73a10fa1ffc82571dc7dd43a47dc4eed0e81f493af4eb47301ca86ff47286fd47192a01c486f446c11af1c7d1bd1bf11bb4a651ad else 0x38b5644390d3c4549ce4258adcfc73c1cea7389cd772a5c9571e8d493528d53352d53d54fd56f3414d143411574344d3123440c5630d0c3231411f230bcc4c47b8c3031391f073e5cef73a5ce17359cc372d1ca87251c792a4d3262a54aa92a88a9b2a58ad15219488520d30a4c21306))) else (if page < 7 then (if page < 6 then 0x53f56e1540d09354216135b75d0773fdced7395cda71f54783e6cf973e50fc355e4fc8522d48d55ddd06740dcfe73e1cf273b1ce47365cc672adc7c3db8f783dccf6f3dc144855716307409cfd73adce37315caa71ecf163c44f0f50cd4325521c8639b9418596552f3688e2f38b93c9 else 0x222888b22708922678994661d98666a482f20b187261c07e61f887e160887e51f9198a1f81820607d9846531891178c5e4184c5e71d4c74c1d3c7511d2874e64c454761a1867152592e64ac5466195864618d805421108d53fd07d541507f42214f9420508a53ed08e540560d420d08c) else (if page < 8 then 0x6868fa23f4cfd73f49ac167f9b1e3c5cf183cf99ce3d019d66a3d9cd3cfd9d26a35aed6745a8c6bb8de03784de56648cc8337ccca334d9396a0193569f0be72f24c7031c98c369998812dc9a7961f5a1e2ac4add652cadf672194565119ec652194766fd9be67f194a65259c367099c9 else (if page < 9 then 0x6e0995f6579bbd6e15b846569ba76e99b816f15bbe4b892eb4ba93194c7d93f64f1b7a64f5b75645d26c49b52c848952236e69b996e61b8862b1184461518648051ff483520c481d2094815b7962218876dcd88643cd0f760d5b5960d10f660cdb5241390624151050427509b4271a1d else 0x51c5bad51d99f851c99f36ec147467d5bf46eb1bab6eb9bf27041439676943f6781b8f50f59dd675db8b6fc1b8a677d9d86e39c04676dbed6e2540066d99b86f91bf56fc53a34e393964e3d3924f453d04f5d99c4f593d56f81bdf4cb13494d4196065659586e1d95c656dba96559b83)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x587dbd3589dbd571016216f59c416f51c4c714556855ed57f6b15ac36b11aca6f25ac66f19c3a6b21bc7712153655455536a51b946e41a996e49a1753cd4e453b54e8539950e6889a1f689da20545da21689147c5241a076815bc152594926819bc45251c086f01bc2701947351d59f6 else 0x70b1c557159c636cc17bd5edd7b66ccdc235f097c46cddc246ce5c2671497765dc57735bad6f46c91b25712dc5d5b696d25b2d6cf5b35b1a6c6dc135985c0a5981c097035c3d5991c0b716daf56be1afa6fdd64c5939af76be5bf65949afe6fe9af66bf1bf96fe1ad057e95f257d95f4) else (if page < 13 then 0x3884c5d316cc2c3064c053008bed2d98ace259c960253c8e920787d41cf473b1ce87221c6070c1c2c70a1c247081c1c7061c106fb1bcc6e71b786d41b486c61a9069e1a7068e194c64b191c63b18a862618917cf5f49b3e5f4db3f5f59b4270a1b406d0dc296d15c2b7151b416d11b46 else (if page < 14 then 0x12d04a802f44a402e01f407881df06f01b806dc10b03c80bc083012900edd2a74a5d263a14e8239fce7939d8e7139b0e6b399ce633ac0e5b3964d8d3238b7c3ab4b0320fce9915e4e9710f950247651d8475d1d547511d347491be46cd1a841d906f41b906d41b0fc13c94f243c8ce22 else 0x602980960198045f6d7e7360cd884b095264b0555f3210c86556911d4471632557553054a09b63870f80386cf503d3cd7e3200c811af8d5d2fcc68d2fc4cef2fb15633e24d6812ccf8812c0b2912b0b2712bcd592c84c8812b8c832c7cc8a31f0b2a04241082c6452327307ba5128f5a))) else (if page < 17 then (if page < 16 then 0x6c7dae26555ad36551a8b6541a8a6ae19526adda8964499276cb192669c592269b9ad76495ad269b1ab2648daae69adaa96aa1aa760bda6d60b5a6a60b1a68681193364c99ad64bd9fd67ed92166418dc6c89a0a67a59206065817647591b605587661d186b61a58666171859608d818 else 0x37b58b062d157a569ca856388d522a3c2773e7d8f3538caed5d84a3957a035541712936ba1ae76fa5c5c7169c586ed1bb170cdbb37135c326ec9c477119ba46e8dc496e89a836a19a8570edb7d6d95a5170e5c3170b9ba16e79ba06f99b9f67c9af26c9d9f06bc5b1d6bbdb1c6b91aaa) else (if page < 18 then 0x5a34f77379d279609d5e711a846e42f0322415d7752f406ea53218ec5818bb52ec05ea62d506164a032422643082f3cbc72848a520c7183e40ed05365e835a0d718f25b4144c0a70f6b62cc0384bcd27129f8dca29ad8b2692560962c44866965a3e5ea8b285e40b2e68e85f11340a94 else (if page < 19 then 0x749dd25748dd22747dd1e746dd1a7465d14744dd1274417c90a612f70b7163c49fc0c618514ce5854690236963f18842b11e510be2eec6f640fc29b456892741294c44114ccf53c4bd213d13fd2eb4d4e25085e858114bc1ad8ddb1905d2452894e557ec30a53b14b624255e21745975 else 0x51397135c596a1236cf34108caf62bc8af02ba442531d804511a446c11bc15805441570558154054c1520570058014c04c0148051013405501593334cc910144010c43ea0fa73bb4f7c3decd5850a142931ecc7a31e4b142c4cb12557880c1e7c274270402404c4eb33ac90ae42b1441))))) else (if page < 30 then (if page < 25 then (if page < 22 then (if page < 21 then 0x5fe0dfc1204f105d5502b63b58e7219455345e17622854a8a17fceff6120a142278a7b57d581b15a8a025fb086b5ce84f735855f329f0a5d29c0cd7563cfbd6a7d5d129c5a6422b5a581e09a522ef55b169505ab319089169d17e86959a631dd0ccb693177221a06016351a44635976e else 0x56c8f6d22c03f2538422e623c18706182a057c43a10c403a310a1a321f7d2e738a0d45417932854756c7296176f19f42a62a651060d658d018e0ce13dd4f3a1d90600513c5ae3865a5a13995da372d84122a036418215f06008f4645f08a762a43f457f15b01190ac457290ee120cf06) else (if page < 23 then 0x1be08a62f602d0383c6d55075a3c4e953f956b190d5378d2d0f9d040467905a579132219f88b740e919d63c503c61345ed075d75e65dd39354a45d917086e9036007c416103938e16d822c577c60f4a8c0a142610e940cd12557b129c83321aa57fa01a85fe09506162f78bc84c3439d else (if page < 24 then 0x5de4d0321c8a0701d57815d817785da4a6f48b8bb103f16b80740d39315436f018128f34c82bb28b123a53894cf68480725b5c56849bc66e174c0db37a9758625ca21284489b223176803ed80e5d082d40c603e12f6d8d55ffd7f9696d675109ca2f692ccd53c003e20e8816c27993ec else 0x2860e0e389035d34cccc42fbd0512d142c70c052f15d90a38141c39416cd04d5fbd25035117535a95af417285fc49d407309bc69109f02ed0e912820cb83fa5324e295aa0dce355580d0b882b861e087b3d94d0102456bb5b003296231a47299158b6bcc30c231575c59ed5ee5d8c121))) else (if page < 27 then (if page < 26 then 0x26c96c65da8e3f5c491e434308ae45c1041577886c56448a03eb4ba6413d6a92d106fa63d02cc0b386f93d8056d2e0cdb62e946b453190495738f011ae54ea2f454eb53605dd3dd88d85d446405a897ab5341266532d51f5a602e834f0df537e164659f04c22d615dc51a18a05b30df7 else 0x5a90a4a29b02ba1bdc6ca27d0dcf0f700cf455c0fe56614d61408e8d39a971419806450a1c6835f2cd3535301a648b4d2c13614890be42d7350ce723a251e139989e351084595f3447b37c4e6963ad1e05fa40b727dc2f068bc02d65a841410444040ff84081e9980149382ef32c410f) else (if page < 28 then 0x2490d6312493951b24abf4df467c35b03e00f918ee0b8c28908403ef638c2eb64516b951712b10f4c5de11d45f21400e8a3a2c5f528d45f435405fa0ac14dc12304935d1589310b92f622918421aa800c0f20367563037f34b87242cf14ef61515f80b68b331bb00dc19b55a12a01896 else (if page < 29 then 0x4a28e485fc0afc26c14ae18c409f010d84903b8a4859619c128e9748082c92140b8e70397007823744031e0cd1f049c12604959f93f317e35cf092049482ca031c0be5c317092a604ff5e3132019a0be417114ba05e13880af4cfd07e0d6419a448055855d3572d7572a98cea3de44ad else 0xfa00d237701690184efc27acdad581c2d11da0e7553807006bfc90833716683d7c863586c28f01096bf30406b81ded0330248d3721e977a0a298e60db07de0a452bc182c1d638301920ba902c0b7843702080c11cb4d1508a810762410ea62b8be30b218ad0f5973b4cf8f680ce1777)))) else (if page < 35 then (if page < 32 then (if page < 31 then 0x3ccd8ff3c8564935bd58169dcc8b18f888435a4a3d1ac045718f49f118a529b41ac8f629a14cd46dd1bf21f15db56ad89232e013b00c49e957f98614844b4335c10c1143450b144c80a20347a020219ba142982620f8c451de85ee1b2ca1057a4a2a4a955bd0a0816b39a0e5a020c239 else 0x3d9800e0838b7a0f7c08d60a173f5d0c12414042a43c097bc0d348d4092c21214ac317386031f299d7f529105af4a502460068348043832037e435b19ed89449cc0790214bc00929589334167d1b1422b1144646234d1f85664316406d6ce5e244da1000c6c4d4cd6e69f8ad85504007) else (if page < 33 then 0x466425a22348592a7d6c424c8420094977d094d2dd1844a2d097d71f10842213c4806f63291f963443fc12112b655f425909617af05884f909f421e19088ce40c0d40578d4562a215875a3170a0a7832a16c525e053500c1c6814c09f8a7a566c24308f971d40c423d29a406c0ff4f92 else (if page < 34 then 0x3ea90595b142c10b0cbb2484824d5c6569100f83f50904214007047469d4baf027924d0861786073823f0f5c263102574629997a156d036d08e086016442495a50d345e34aab4a1c2365619014324843262395b3626c21763340b30d3928402295d000446ad53290074c2c2920fec88f else 0x76f1d777861ea97a61d887760c8501001f70ceda0e531d91601f46ed13904e50fac5b05b5901c2ed903436f8c6108c116757f581a04303d149754870914baa56bc31a09752b32a0cc313338a1d52d55d743f58cb3f354a940b42a807082482970506143809d01a1692402409a52c0637))) else (if page < 37 then (if page < 36 then 0x8e0219e87ce33e8a8626784920ed815e05e812a06481fa099816e09680a201d80e60e9831204f820e07b7bedf4b7dcdf548029ffe7dd1ed87ffdffb7fa9ee37df9f397b21f307d99ed77f09f817dfdddc76f9e3c79d5d9e75a9d98771dd7278edd9a7aa9df975c5dfd7aede827889df5 else 0x87322858a562ac8bb219284ae29f865e2c986e6369864e2c1878a2dc870a2b289fe2e8864229386ba1d6876e22f8c0e2418746302881623e87fe1e18bce26b89aa2698c8614a8bae1fd856a1b1857213f859215f8d6228286da25888de32d891a3778b4613785d61ef869616188da348) else (if page < 38 then 0x92063968eba3d390ae422909e452929a41f91ba4ee932239390c64b291e64a092163dd90ca48a90724ae8e663a68ebe4e68eaa3ad8e52397922248f8ea63bf8f0e48d93163f18f5642a8fb23cc92324f687aa2e3875e1488c3e2a58b162a688ba300872a2128ba623a88ee3058b92339 else (if page < 39 then 0x966e5c695d253b97725d6953a5ff94125de962e53e957a5d7973a57b94825da95ce5f696325f596365e696aa58f96a65c2964252c940e60a96d65bc974a514977e607976e56195e6576961256e945657797e65588ef63d88f923e58f7e496937e3f993964e491d63d190564a391f23c4 else 0x983e57595ea5dd957652d94325d9966a5ca))))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 3 then (if page < 1 then 0xa80d61021fc10c1721712a30d90ef00b54b31b01c13500a1750ba0ae01d0861300b30070b714d07a03916202108d09708008e0510c409c14f01920a00e01219119b16701805d2111120d107402806005c07302201708f17e1d90ad06104a054 else (if page < 2 then 0x20010031330db03d14504d0b10bd02b15a1360d507113b2070a00f70b805912413e21e1f001e01a03400806a10d06911c11701b1ab16f06b0380be0320dc13d1101dd18818a13f15f0a503704b1831c12042ba1c60520af0550441b9111033 else 0x4007b0ee33a04e0c00260312b80d89ab0b41191500eb1901960561490e802409b16a17d0981d114402d02302e01500903501300f12b12a01f08912c0bc06d0a307507601405e2640c514e11e0460fb12512600d06f0450360e70c62b903f005)) else (if page < 4 then 0xff09e03b06631812901118908207216008b1390c82bc09a0632141da13c1551681481530d20791930200901920d704121d3b65970e40ca2002c40041980de03e0cb0160b212f02c21705b1321230c110a0a704705014b04908c03c1f8223064 else (if page < 5 then 0x21c1762bb1951400d015115416e0581211b005a0883142610bb1690e00c303a05f2a504206204802708a11f50e00c04c1840cd1521630061e30c92160ce0aa0ab31a1fa09105712205310513702914702f17017304307e1eb1772120ed106000 else 0xc724a0b60990fa18b0cf06c0bf0e51af04f14a0f62a014c0101790c20940810d416407f0d30920ec02502a2201650301040671581780a6)))
  (v >>> (12*(i%64))) &&& 4095
def newAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 20 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x40b54f4c37ecac485926a153e642015d71458528948d03ad22180c92ae692ab5182044e44d19858322e994321203b4d42924f059f3544e85d11211a8c140631446d00d83e9fcfd00 else 0xa6c1acb655f095cd65b2a4d280d04bd8e36543d952d5d2d188c165a1bf2cac077c9c040b95244220a674ccd73688ab88800879183ac7acaecf120260058b26642310c4383ca1c0bf) else (if page < 3 then 0xae160ec97978baca6c13d8acab414b48ef65228b407658ac5aca3f64d009d654ad96ca6eb2bfaca1b553c2c2a710596cb51b2d2e24e30307842c47a4913332b28aecb65b2bdea01f else (if page < 4 then 0x7fd96cb6545d82cb6536d5ecb65b2d96cb651b2f6054a58d96caac42596b6dcb2d96cb2db2b5aca563dd946eb6708f8e54fa639c1d3aaf45e3d656a36e32f2b220d1e1c9654996ba else 0x281a4aaec38595e765869cc63653e336ca2a68d96ca984e26df565b2a25146a664426b6591a36ca5fb2d9567652f596cb65b283c8254b2d94c23bb2b2acb65b2c061d44b28f6cb65))) else (if page < 7 then (if page < 6 then 0xb28155165b2d96a741824f85f65840e873092dcdecb65b2aa65cea09d968d4e8e08ecaf527d96cb65b29d2cb42b2d95d7387447672b20d2384d55635615ae985d94f2a5b2d96cb3b else 0xb2d96cb65b2d948565b2d96cb65b2d96cb34ad596cb652e596cb65b2d96cb65b2d96cb65b2d96cb650a596cad7b2abe796572b882ab0b2d96cb65af945f052b2d96cb1f25d96cb65) else (if page < 8 then 0xb2d96ca3cb2c4ecac2b2d96cb65b2d96ca67b2d96cb6582d96cb65b2d96cb658d596cb65b2d94a765b2bb40965b2d96cb65b2d954d65b2d96cb65b2d96cb65b291ecb65b2d949565 else (if page < 9 then 0xb2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb6560d96cb47b29a1bf3fb2d96cb6567c62caeeb2c0c2165b2d96cb65b2862cb6537d96ca49b2d96cada else 0xb2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96ca90b2d966165b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d8ecb65b2d96cb65b2d96cb65)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0xb2d96caf19e92104b7b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d9653651c596cb56b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65 else 0xb2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cad9b2d96cb65) else (if page < 13 then 0xb2d96cb65b2af2cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb6519c52cafbb2d96cb31b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65 else (if page < 14 then 0xb2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65 else 0xb2d96cb65b2d96cb65b2b7acb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65))) else (if page < 17 then (if page < 16 then 0xb2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65 else 0xb2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65) else (if page < 18 then 0xb2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65 else (if page < 19 then 0xb2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65 else 0xb2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65))))) else (if page < 30 then (if page < 25 then (if page < 22 then (if page < 21 then 0xb2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2c8acb65b2d96cb65b2d96cb65b2d96cb65 else 0xb2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb651a596cb65b2d96cb65b2d96cb65) else (if page < 23 then 0xb2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb656ed96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65 else (if page < 24 then 0xb2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65 else 0xb2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65))) else (if page < 27 then (if page < 26 then 0xb2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65 else 0xb2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65) else (if page < 28 then 0xb2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65 else (if page < 29 then 0xb2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65 else 0xb2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65)))) else (if page < 35 then (if page < 32 then (if page < 31 then 0xb2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65 else 0xb2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65) else (if page < 33 then 0xb2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65 else (if page < 34 then 0xb2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65 else 0xb2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65))) else (if page < 37 then (if page < 36 then 0xb2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65 else 0xb2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65) else (if page < 38 then 0xb2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65 else (if page < 39 then 0xb2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb655ad96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65 else 0x2cb65b2d96cb65b2d96cb65))))))
  (v >>> (9*(i%64))) &&& 511
def seedCode (i : Nat) : Nat := let page := i/64
  let pair : Nat × Nat := (if page < 20 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then (0x1520a7014809e9c052027003e7014809c00f780a404e00781030810404384082021008d08184042019a102080840338408202100ce1010806402304042019008e101080740230404201d008e101080740330404201d00cc201d00c80470808403e0118202100f80470808403e0198202100f8066100f806402319088c600b0038010006402c014004460130038010006402c014004460130058010006402c01400446013005801c006402c01400446013005801c008003201600446013005801c00800320140047202100c8056c8084032017b201900b8057900c805c02b0806402e0159904b806402f2e05700b801e5c032017003d700c805c00f5c03e01900bfc032017003f203500c8056540aa015002ca80d402a005aa03500a8016a807402a0059501a806402b5406a01900aca806402a005aa01900a8017500c805400ba8074032015e806402a005c2051010804620050018008002200e00600222009002800c002200e00600222009002800c004001100600221008803c01b1e04f007801e780bc01e0079e02f008803e7807c02200fbc03e011007cf008803c00f7804401e007f804401e007,0xd490d1a0ceb0cbd0c900c610c330c040bd50ba70b790b4b0b1d0aef0ac10a930a660a380a0a09dc09ae0981096b090708a3083f07db0777071306e606b8068a065d0630060105d205a305750547051b04ee04bf049004620434040503d703a8037a034d032002f402c6026201fe019a016d013e011000e200b400870059002c0000) else (0xa084be82129a0846682111a0020008203e01e00e0060020a0030008203e01e00e0060020a0030010004101f00f0070030a0030010004101f00f0060020a0030010004101e00e00600208102080fc0430204101f80e70417e04101fc081fc08203fbf03f80fc05ffc07e02f00fdf81fc08203ffe04101f807efc08203f017ff02080fc05ffc08203f01ddc80e4052019f20390148066e4082039014c101c80a40337203901a80a7c80e406a029e406a02900cc101c80d403304072035014cd42533508ccd42233405a00f007003501900900293405a01d007803801a80c80493405a01d007803501900900293405a01d007803801a8090029d407203500af301d80d40672f094cbc2332f088cb815c03e01800bc0540260074b815c06e01f00c005e02a0134b815c06e01800bc0540260074b815c06e01f00c005e02a0074b815c06e01f00c005e0260076f01f80bc04ff80bc04e00faf03780bc057bc05e02b007ef01f80bc057f80bc05602794846652111f206901c80a65006801c00c00520260120022500a801c00c00520260120022500a803400e00600290120022a40d2039014e901c80a404b52069014809f480e4052027d2031014809f480a404e025,0xe000dea0dd40dbe0da80d440ce00c7c0c180bb40b850b560b270af80ac90a9b0a6c0a3e0a0f09e109b309840956092708f908ca089c086f0841081307fd07e707d1076d070906a50641061305e505cf05b905a3053f04db0477041303af03810354032502f702c9029c02860270024201de017a011600e700b9008a005c002e0000)) else (if page < 3 then (0xa785369e149a785069e12fa784a69e119a784469c0ce03701780a004f025011a9c0ce037014009e04a023003a9c0ce03701780a004f025003a9c0ce03701780a004f023003af813c09600f9e04b023803f7813c096047a685269a141a684d69a12fa684a69a111a603300d8050026812808800ca603300d805c028013409400ca603300d805c028013408800cba04d02581172c09e04d025eb02781340976c09e04d025d2428349094d2423349088f483240d2049e206902881269006802c01400920460220022900c802c01400920460220022900c803401600a00490230023240d2049004e48164092009c90348164093920690288127481640a2049c9034812408ba40b2049022e9028812408b92069024811f240b2049023e902c812408f9204902381172418e049023e3815c092047ae049023801e7812408e007ce04f024811eb813c092047c9062812408b5409a045002e2812408a005c502a812408b54092045002e281340920459a049022801728134092045aa04d024811682135,0xbfc0be60bd00bba0ba40b8e0b780b620afe0a9a0a3609d209a4097609480932091c090608f008da08c4086007fc0798076a073b070d06df06c906b3069d06870658062a05c6056204fe04cf04a004710442041403e503b70389035a032b02fd02ce029f02700242021401e601b80189015b012c00fd00cf00a00072004400160000) else (if page < 4 then (0x7f030817c0af840be057027ee81f40ba04dfa05d0268077740fa05d02afd02e815409bba07d0308177e81840ba01ddd030817409b840ba04d00efd030817409bba06102e8157e81840ba055c205d02a8137e81740b604dfa06102e816f081740b604dd902c8124033e40b204900cec81e40c2059f206102c8067640c2059024e102c8124033e40c2059024f902c8154033640aa04900cf902c8154093e40c205902ae102c8154093640ae04900cf902c815c093e40c205902be102c815c093640ae055024d5c29b5606b01d80bc05802b814808d5606b01d80bc05802b811802d7c0ae04700bd54223aa07502a8057540ea055022ea81740aa015d503a81740abaa05d02a8116e815408a015d503a81640abaa05d02c8157440c2051008f10308144023c40a2049008e881840a2049c20510248047881840a2049d1030814409b840a204d008d10268124023c40a204d024e10288134093840a204f008e8814409e049a204f02480470814409e049c205102781368813c09a049,0xbcf0ba10b730b440b160ae70ab90a8a0a5c0a2d09ff09d109a209740946091808ea08bc088d085f0830080207d307a507770749071b06ed06bf069106630635060705d905ab0595053104cd049f0489045a042b03fc03cd039e03700341031202e302b502870258022a01fc01cd019f01710143011500e700b8008a005c002e0000) else (0x3c81d40aa035f503e81e40ebf40f207501afd03c81d40abf40f2075032fd03a81cc06bf40f2075039dc42c3710a7dc429b710a4dc428371094dc423371088dc010007103701b00d00500185c01e007103701b00d00500185c01e008003881b80d80500185c01e008003881b00d00500184081c40da0698103881bc0d30207f03881bff81bc09e02fef03881bc05fc40de04f017f781fc0e206ffe07103780bff81c40de04fe206f03580bfa40f2069014f90348124053c40d2049014f903881a4053e40e2069024e90328124053e40d2065014f10348194093a40ce049014f9034819c053c40d2067024d842af610a7d8429b610a4d842836109ad8425f61094d8423361088d8010006102f01700b00500105801c008003081780b80580285801c006102f01700b00500105801c008003081780b80580105801c008003081780b80500105801c008003081780b00500105801c008003081700b00500106102e8164043c2081030817f841be06102fc081fc0c205fdf03f817c09fbe06102f813ff81840be04f,0xc2e0c000bd10ba30b750b470b190aeb0ad50abf0aa90a930a7d0a670a510a3b09d70973090f08ab087c084d081e07f007c1079307640736070806da06ab067d064f062105f305c505970569053b050d04df04c904b3049d04870471045b0445042f04190403039f033b02d70273020f01ab0147011900ea00bb008c005d002e0000)))) else (if page < 7 then (if page < 6 then (0x2040fe071030c0410207f03cc081fc0f20618103f81f40830207f03e8186040fe07d038c081fc0fa079bf85e6fe161bf8536fe149bf8506fe111bf03f810007f03d01d80dc05ebf03f810007f03d01b80bc03ebf03f810007f03b01b80bc03ebf03f80fe07a03b01b80bc03efe07702f80fffc0fe07b037ff03d81bc07ffc0f606f02fff03d81dc0bffc0f6077037df42f37d0b8df42c37d0aadf429f7d0a6df42937d0a0df426b7d094df42237c04001f40f407403601700797c07e02000fa07a03a01b00797c07e02000fa07a03601700797c07e01f40f407403601700797c07e02000fa0740360170079fc0fa07b02dff03e81ec0d7fc0fa07b039de42e3790b0de429b790a4de426b79094de42237807c02000f207603a01a00717807c02000f207603401600717807c02000f20740340160071f20790348167c81dc0d2059f207703a81a6ee115bb03d80fc07703901980ac036f703f81dc0afee07f03c81dff81e40ee067ba03d00f007503901900a8034f503a815406bf40ea05501afa81e40ea055,0xc2a0bfb0bcb0b9c0b6d0b3e0b0f0ae00aca0ab40a9e0a880a720a5c09f80994093008cc089e086f0841081307e507b707a1078b0775075f07490733071d070706f106db06c5066105fd0599053504d104a3047504470431041b040503ef03d903c303ad034902e502810252022401f601e0017c014d011e00f0008c005d002f0000) else (0x6c028013209604a0220031b00b804c825812808800c6c02e014009904b0220031b00b8050026412808800c5c8284132019a104c8224033b20a104c8256e414209904adc8284132097d704c825c02f32097043805f5c132097043cf826412e087d505a825402baa0950428056d412a08500aea82d412a085d504c825402b6a09904a80575416a09904acc825410a015d504c825410b6a09904a8216d413a09904af08344142091d0058028012208e0460222c01400910470230110010d0058024411c08c0440043401600a00488238118010d0058028012208c044004344142091008e88244112011a104882340234209104780464411e089008c8823c11a011cf057827c11f5e08f043803f3c13e08f043d7827c11e087cf048823c01f9e0af048823ebc13e091047c8823c10e00fcf048823c10f5e091047821e7c12208f043e482441120858082040c20418082040e20418082040e20618103881840830104081e40c3020790308106040f2071020c081e40e20618103e81840830207d0388106040fa071030c081f40f20418103e81e40c30207d03c81c6040fe061020c081fc0e2041,0xd230ccd0c770c210bcb0b9c0b6d0b3e0b0f0ae00ab10a820a530a2409f509c6099709680939090a08db08ac087d084e081f07f0079a074406ee06980642061305e405b505860557052804f904ca049b046c043d040e03df03b003810352032302f402c4029402640235020501d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 8 then (0xc105f82e4143fc0c005f82d815c09e01f7f82fc15e03fff06082fc07f820bf05780fffc1820bf057e082fc15e09fff06082fc177800b905b02d015009801c7c02e416c0b40540260071f20b905480e7e41720a904cfc8304172039f906082e4133f20c105c82a7041720a904cfc82e416a039f905c82d4133f20b905a82a7e41820b905ae082e416a099c105c82d4153f20f505c82d6f01700b50590290128034f405e02d41640a404a00d3d01780b805a8290128034f505c82d412b7c0b005782a814c08e0177702f81600af055029805ddc0b005782a814c08e0177702f81600af055023805dde0bf057823fbc17e0af053df82bc14e08fbf05782ac14fd00b805802a414c0a40147402e01600a90520220051d20a905280a7a41520a7014dc82a414e089b9054829c14bce0af053821ebc1520a7013f382bc1520a7af054829c10f010708304143800a104f0270130090010708284122021e10608284123c20a104c8087841820a104cf08284132091c10508264123c20c105082778414209d048e0828413a091e10508274133820a104e8267841820a104ff0828413e091c1050827c123c20a104f82670414209f04cf08364142099,0xdbc0d8d0d370d080cd90caa0c7b0c4c0c1d0bc70b710b420b130ae40ab50a860a570a2809f909ca099b096c093d090e08b80862080c07dd0787073106db06850656062705f805c90573051d04ee04bf049004610432040303d403a50375031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 9 then (0x70834419a0c9f1068833c123c20d10678247c41c20d1067f8834419e0c9e1068833c193a20cf0668247c41a20cf066f0834419e0cdd10678334193fe0ef06f833fc41de0d1067ef034019e0ca063023809ddc0de068033c19408e0277703781a00cf063023809dde0cf047813fbc1be0cf027f7837c19e08fef067831c11fde0df067831f7c19e0cb047ef833c1960c7ec06e034019a0ca0620233b01a00cd065031011804cec06e03341940c404601337419a0c5026ed833c19604bdb066832c097d60db066832fac19e0cd065ed833c19a0cbf10748344193d00d8068032418c0c40446c03401920c60620220091d00d006483181880880247403601920c60620220091d20c9044812744192089024f48344192049d90688324093b20c90628127441920c7024e4831c18a049e706b833c18fce0c9063821f5c1920c7043f3835c1920c7cf064831c10faa0c504281175419a0c5022ea833418a085e506a833418bca0c90628217541920c5022ea832418a085d5066832418b820be05e02e01600a00204001820be05e02e016004080030417c0bc05802800810006082f01700b00500102020c105081070417a0a1020e082fc14204180830417e0a1,0xde70db80d890d5a0d2b0cfc0ccd0c9e0c6f0c400c110be20bb30b5d0b070ab10a820a530a2409f509c609970968091208bc08660837080807d907aa077b074c071d06c70671061b05c5059605670538050904da04ab047c044d041e03ef03c0039103620333030402d502a602770248021901c3016c011500be008e005f00300000) else (0x3741aa0cd02efe83741aa0cdfd07083740bbfa0e106e8277841ba0cd02ef0837419a09dfd070837419bc20dd06a8177841ba0d504efe83841ba0d5e106e835419bba0db06a8337841ba0db066f083741b60d58083e41c20d9f906c82640b3f20d90648267e41c20d902cfc83841b2099f90708364193f20d906a8167e41b20d504cec8354192099f906c8354193f20e106c8357841b20d5064fc83641ae099d906b8324133f20d906b8327e41c20d906bec835c1aa099f906c835c1abb20d706a8327d81bc0d806b834812c056f706b831c12fee0d7069825fdc1be0d7069fe83d41ba0d5f907a83641abe80dc06c03541a40c402a6e03601aa0d206202500a9e80dc06c03541a409402a7a03601aa0d206202500a9e80dc06c035418809402a7a835412a055dd06a82540abea0dd06a8157d41ba0d504afa83641aa055dd06c83540abe60d706a834f6c1ae0d5069f0034419c0cc06402400a1e20d10488147c41c20d1028f883841a2091f10688324123c20d10648247c41c20d1064f8834419a091e10688334123e20e106883374419a0c9048f8834419a0c9,0xcd20ca30c740c450c160be70bb80b890b5a0b2b0afc0acd0a9e0a6f0a400a1009e109b209830954092508f608c708980869083a080b07dc07ad077e074f072006f106c2066c063d060e05df05b00581052b04d5047f042903d303a403750346031702e802b9028a025b020501d601a701780149011a00eb00bc008d005e002f0000))))) else (if page < 15 then (if page < 12 then (if page < 11 then (0x3c41d20d1038c041e20e9068c041e20ed038c041e20ed068c041e20ed074f883bc1a20718083c41de0d18083c41de0e9f107783b41a30107883bc1db0107f83c41dffc0ef075039819c0ae03777833c15e06fff077833c0dffe0ef06782bfbc1d60cf057f883bc19e0afff07883bc15ffe0f1077833fc41de0e7057f883bc1ce0cfff07883bc1cfe20ef07582bfc41de0eb067ff83c41de0ebf807483981c80c805401a3c41d20a9034f883a4192069f10748324153f20f10748327c41d20e5064f883a41ce0a9f1074839c1930007083781b80d80680282000e106f03701b00d00307083781b80d806802800c10007083781b80d80500182000e106f03601a00a00304001c20dc06c0340140060e106882840c3010708344143c20d90688286020e106e8287841ba0d1050f083741b2061e106f8344143c20df06c8287f81c00df06d033813c05eff06f827c0bffe0df067827f7c1ae0cf04fff837c1ae0cfff070837c0bfc20df067817f841be0cf04fff83841be0cfe106f835c0bffe0e106f835f841be0d7067f0837c1b60cfe106f836c1affa0dd0668177f41ba0d502efe83741aa09d,0xd2e0cff0ccf0c9f0c6f0c3f0c100be00bb00b810b510b210acb0a9c0a6d0a3e0a0f09e009b109820953092408f508c608970868081207e307b407850756072706f806c90672061b05c5056e051704c0049104610432040203d303a40375034602f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x2020ff07c8386020ff07c83c6020ff07e83c6020ff07e83e6000ff07d03d81dc0de05f4001fe0fa07b03b81bc07e8003fc1f40ee06f02f80fd0007f83d81dc0de05f01fbfc1de0df05fff83dc1de0dfff07d82fc0fffe0fb07781fffc1f60ef05fff83ec1de0dfff07d83dc17ffe0fb07b837ffc1f60f7077c001fa0fa07a03b017807cfd07d03d01d80dc05e01f2000fd07a03b01b80bc03e7f03ec1e40ea06d02e80f5fe0fb07581eff41f60f305dff83f41f60bbff07e83ec1d7fe0fd07d83ce000f907b03d01d00d803c4001f20f607a03a0170078f907b03d01d00d805c01e2000f907b03a01b00b803c4001f20f407403601700788083e41ea0b98083e41ee0b9f907b83d41b3fe0f706b81dffc1ee0e706bfc83dc1ae077f907b839c1affe0f907b835ffc1f20f7073fc83dc1e6077f907b83cc1affe0f907b83cfd41ca0d505afe83d41aa0b5fd07a839416bfa0f50728357e41ea0b503afc83d41aa075f907a835416bf20f507282d7e41ea0e506afe83e41ea075fd07c83d416bfa0f907a8357d41e60d505afe83d41e60b5fd07a83cc1abf20f50798356000f107703b01d00d00584001e20ee07603a0160070f107703b01d00d005801c2000f107703b01a00b00384001e20ec0740340160070,0xe920e620e320e020dd20d7b0d240ccd0c760c470c180be90bba0b8b0b5c0b2d0afe0acf0a780a2209cb09750946091708e808b9088a083307dc0786072f06d806a806780649061a05eb05bc058d055e052f050004d104a204730444041503e603b703880359032a02fb02cc029d026e023f021001e101b2015b010400ae00570000)) else (if page < 13 then (0xff06082d40fe04101afe83c415207d03880a7dc1e20a903b81c4053aa0c90548154092029f105f82a40e203f014e682d415204d01a80a6fc16a0a901f80d4053660af05480cc05e029e1064829c0c2049013ea83241420550248087841920990308124033aa0c904c8154092019e106082640c204100cd982a41320330148066cc15209701980a402fc20c904a8184092015fb07082440f6061008f883841220710308047bc1c20910378184023c20cf048818409e011df06682440be04d008c041920910408124023f20c904881e4092011f106482440e2049008f7832412206f0248047841920910308124023be0c9048817c092011dd06482440ba049008ea83241220550248047341920910268124023960c9048812c092011fd06082440fa041008e483041220490208047f417209103e80e4023920b90488124072011c905a8244092035008f882a412207101480473415209102680a4023920a90488124052011b30548244066029008f8826412207100c8047241320910248064023820990488104032011a904c8244052019008e4825c12204900b80478412a091030805402392095048812402a0118083c41820818083c41c20818083c41c20c18083e41c20818083e41c20c18083e41e20818083e41e20c18083e41e20e18083f41c20c18083f41e20c18083f41e20e18083f41f20c18083f41f20e18083f41f20f18083fc1c20c18083fc1e20c18083fc1f20c1,0x1098104f10060fbd0f740f2b0ee20e990e500e070dbe0d750d2c0ce30c9a0c510c080bbf0b760b2d0ae40a9b0a510a0809bf0976092d08e4089b0852080907c00777072e06e5069c0653060a05c10578052f04e6049d0454040b03c203790330030002d002a002700240021001e001b001800150012000f000c00090006000300000) else (if page < 14 then (0x23401b3403a00d9a00d002cd0088036200d002c7013801e3805c00f3805c00f1c01e0079c01e007b803c00f1404a0058a015002c500680161c00f0a005e005e046efddc6dbd886b1fe05b01f806df80b603e00dbe016c07801b7802d80e0036e005b018006dac0b602b00db5016c05401b6702d809c036cc05b013006d900b602400db0c16c036b602180db0016c04001b5b02d006c034b605700d805d6c0a801b00a2d8146036b601b008ed813003600c5b024c06d6c09001b0042d8116036b601b002ff41f20e103e81e40c30106a8324102055024fe835419207d02a8127e41aa0c903c8154093e20d506481c40aa049ef06a83240de055024f0835419206102a81277c1aa0c902f8154093aa0cf064815409e049d506683240aa04d024ea832c1920550258127fc19a0c103f8134083ea0c906081d4092041f106483040e2049020f083241820610248107541920c102a8124083aa0c905f815409203ff106482e40e204901cf0832417206102480e7541920b902a8124073aa0c905a8154092035,0xc1a0c050be40bc30ba20b830b620b410b210b000ae00ac10aa00a7f0a5e0a490a340a240a0c09f409dc09ad097e094f092008f108c2089308640835080607e407c2079307640735070606e406c2069306710642062005fe05b5056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (0x62822410b4a089042ca822410b1a089042e1028812408a04302121c10bcc0a6033f6073019fd0368137e81b40cbc40da04dfa071036eb02580af781ac057ec0de06bee067023ef033811fcc0e7d606be7033f28197e80f403bf407a035fa04101ec101e80d7e80f40770407a03bf603b019f6033015fe03b015f1018804788104063c4062029c405201182031014f101880bf101780a7b40db7a03db1018ed006ed01efa00dda0259401be80971006fa031c404bb405758037d015d6025ab015f602f015d28097501280169012801750148097e017007df010807e100e80576c0b77603b,0x71f06fd06db06b90697064e0639061805f705d605b50594057305520531051004ef04ce04b904a4048f047a04590438041703f603d503b40393037303530332031102f002d002af028e026e02590244022f021b020701f401e001cd01ba01a701940181016d015a01470134011f00ff00ea00ca00aa008a006b004a002a00150000)))) else (if page < 17 then (if page < 16 then (0xfb05f82eefc1760b3f10588247c41820b1c10588247c41620a9b10548247041620a9f105882bec415e091c105882bec415e0a9ec05e02c01540a4046768237b417b7a08ded052d28236f414bda0b1b1046de82c6c414bda0abab046de82aeac14b620abeb05782aeec15e0abe505282179416a0a5b50528217941520a5a90528216d41520a5df05f827f7c13e08fbf04f823efc13e0979f04b823f7c14209fbf050827f7413a08ddd04e82576817409e04e0248115b60bbdb04fcf82773413a08dcd04682167411a085cd04882367412208d9104682171c12e087a704b821f1c11e087a7047821e5c11e087a7044821e5c112087c504a82171411a085,0x7e407c207a0077e075c073a071806f606d406b20690066e064c060305ee05d905c405af059a05850570055b05460531051c050704f204dd04c804a6048404620440041e03fc03da03b80396037403520330030e02ec02ca02a80286023d0228021301fe01dc01ba0198017601540132011000ee00cc00aa00880066004400220000) else (0x7a02e016a0b204a00d3081440990490244114089c906102881320920450227fc1f20f6078837817c07e037c001e20ec06802fc1600af04781c2c00e003f81e40c2058028013c041fe0fd07d82781380920455c01e008003f81c40d60500185801c008003081780aa05001044012006102800c00320110060022fc0fe070837c19e08003f81e80dc03efd070837417409e049022a000e106d83601a00a00304cc0e406a03301900840228003f41f20ec06e02d40f94006001fc0fa04101f00c00410007883a01c20cd05801c2500a803400e00520260044001820be05a82a4081b80d0066832818804cfb07982cfdc1e60b3f7079834fec1ee0f3fb07a83cfdc1ea0f3fd0768337b41ca0cdfd0768397c41da0cdfd07883b7c41da0e5ed0758337f41da0ebf107683afec1d60cbef075832fec1de0ebed075832f9c18e0a7f7073829fbc1ce0a7f7077839fa41ce0c7f50728317c81d40e60720308145d60e7eb072f38397ec1b60cbdb069832f7c1b60cbdf06d834f741b60cbfd05e8277f417a0b5fd06082f70417a09dc105e82d7f417a0bbbd05d82d70417a0bbfb05d82ceec1660ab,0xd1f0cd60c800c2a0bc70b560ae50a8f0a2b09c7095608d80882082b07d4077d071906c2066b062105d805b6059405720550052e050c04ea04c804a6048404620440041e03fc03da03b80396037403520330030e02ec02ca02a80286023d0228021301fe01dc01ba0198017601540132011000ee00cc00aa00880066004400220000)) else (if page < 18 then (0x4001f20f4074036018209903c5f01f20f506a82000fa06c02e00f3d01780b805a82a4128034f106e035419a0c90460133841aa0bc050027410bf20f1074038419a0b00384a40d803c01800a804800ca681b007803001500900194c06601700a004d02501123009803081540700350100064011f20f106082f01700a00207e83e81e80ec07082f00f9d00b80548298110028a603300d805c02681240880118003f41c20d80668324140060ff070837c17409c049022be41e20ee074038419e070e806102e015e0a905102481140880147402e01600a9052021c051a00cf05782441180880086483081520a20490228113c20c105f02f01700b00206f02f814009f04b023a500a803400d406002900c80236016a0a004c8258110018b404c01d00b003c01c00d404802000c8050011820b50548298110028f907402d41600a90520220051c00c004001840b805802801040780380180082800c0040010407c038010460130061024810407001900b00231814c096047022010f0006082d41600a004c8103f41f20c105c02c0140040f406082e016a0b20520253e015008003c81d00d005801a80c00520089402a00f206801a80c0052008e106e835417409e049022be41ec0f40788360170078be03f010007d03d01d00b91002800c004a02000880380117c07e02000fa07a0360154079840a9051026412408a044ea833414809404402140096007002000c205c02b81540a004fec06e033c19a0c40460132c00e003081700ae055028013c041e80bc05c02d413208501a5801c008003e81840aa0500248083241840a20490244114089ea07303901ae0d506983081450007883b81d00d00386102a414409204882281134c06581b00b80500268110019fa0f907a83a81cc0c20517c83d41d40e606102d41450007f83e41ce0de06782f80fd7c07e02000fa074036017004b0007f83ac1bc0cf05f027813809204501fbc81e20e6072030817c0b605782a014402e0137903c41de0e406102bc145a00a004882381100109702b80dc030017809804a00e8883800c205e02e01600a0020,0x17e3177f170e16b81662161915c3156c151514be144d13f713a1135812f41290123a11e41167111110bb1065100f0fc60f620f0c0e750e2c0dc90d320cdb0c6a0c210bca0b740b1e0a940a3009da0984092d08c90865080f07b9074806f20681062b05ba0564050104b7046103fd03a7035102ed028901fe0167011100c800640000) else (if page < 19 then (0x36d1acf591a2f3018e72f18df07174f06174675130e61126e4d117f8e1b3f18365d9067b880b567584001016a023011000c0045801c008003f81840b8058028013f00120080036814008203801000440110007c83a01c20d505c01e00ebca0dc06a834019a08c02646013005801c00d404001900880174019e0af0500244118010e106e03601ae0cf06682800c1820bc05c02c014008103e81c6500a803401240700350148046680b404a81d007803801a8090033780b805a829012807d03c81d70013008002c012408203c01c0064028011c004c02000b004101e00e00320140088022a80d403e81d00b005502681240294c06601f40b60500278134089d00b80548234110028a603300d805c02a8134092011f907883041780a004c8102500a803400e00600290068023a01ae0d506483101100870245e01f008003e81e40d005801a8066000ff06082f015e0a00207c83841b80d00648304140060f907083041780a90500103b81da0af053023805dfe0f907083701b00d00678183e41920b505802a41100288883380dc050027812808c00eff07c83781b00d706302580add00af05482901100870145c01e008003e81c40d00500185801c008003081700a00490208067c41920a00488230110010ff07c83c41d00d006781c3fc1e20e106e035c1400990305c01e008003881b00d00490180047d01780b50548264128034a0030010004101e00e0032011d60689fc07c03c01c20dc06c03401800a00400183fc1c20dc06c03401400608003c41d00d005e81c30013008002c010407803801800800320140047f83e41c20dc06b82800c1f20f107083701b00a00488182800c0040010407c03c0180066000f907883341920b00386802c0140091046021c021aa0cd05e028013a094,0x1452143a1422140a13f213da13c213aa1392137a1363134c1335131e12f912bb124a11cd1169111310a2104c0fe90f860f220eb10e4e0dc40d3a0cc90c650c1c0bb80b620afe0a9b0a2a09d30970091a08d1086e081807b4075106fb0697062605d0057a051704a6045003ec03d4034a02f402aa021301bd015a00f6009f00490000) else (0x10007e83d01d80e006a033017809c03e0173fc1fa0f106a82f013c09c04902280f9fe0fd07a03c417809e04e024811407c8003e41d00e106a82e016a0789a02d00fa05501c00d4048019c105c81e40735407203501980c804201d00b80560220055d40e406a0330190084022a981c80d406603201080454503901a80cc064021008a2a07203501980c804201149c15406a01d00b80560220055f417407a01f00f00760320154201b008803c01800a8048014006002000b1103600f006002a01200328206c01e00c00540240065840d803c01800a804800ca6821808c02600b003801000788821808c02600b0038010007a4821808c02600b0038010007a0821808c02600b003801000797821808c02600b003801000794821808c02600b00380100078c821808c02600b0038010007b8821808c02600b0038010007be821008802400a0030010005a6821008802400a003001000588821008802400a0030010005a4821008802400a0030010005a0821008802400a00300100058c821008802400a0030010005b0821008802400a0030010005b8821008802400a003001000586c40d06801421a102c1a00508183e3063011a050f8418c046f8076e0c40227c43b905f00fbe01db82f807ddc0e341780b801e00e3b81c782f0079db0e3417803ce306c60b001845e21a83600b10dc1b0058d9867a0aa0156c833b05500ab6219c82a80559e0c4c148024ce86220a401267030f05200924d83b00d987025802d890b54128014c4811c08c0440038018008ba45a7051027804401eaa808a0420028009550114086005001b1c183c16c036c6c60d05b00db451984184042d1065f061010b771b141b405a,0x134512ba123d11c0115c10f810c9103f0fe80f910f3a0ee30e7f0e1b0d910d3a0ce30c8c0c280bc40b600afc0a980a3409d0096c090808a4084007dc0778071406b0064c061a05e805b605840553052204f104a604750444041303e103bc038b035a032902f802c702960271024d021c01c40178013900fa00c80096006400320000)))))) else (if page < 30 then (if page < 25 then (if page < 22 then (if page < 21 then (0x3541920b5048822010baa0bc05c02d41640a401a53019806c02e013c09a0440065f41f008003c81d00d005801c4001fa0ec06a83341780b503e4001fe0da06082f016009c04c8248114040ff06d030417e09c049022b681820bf057827012408ad8050026412808f044021c031b00d005a8280132091044021c030010e806a834019a0c904c8220091fe0fd07d03e41d80b503e7c030010007903a01a00b004101e00e0060020b0038010006102e016009e020d005e82801220880085e01f008003f81e40e805702a80e35c19e0a604b0244110087e006002000c205e02e014008203c01c00c0041f20d806a82d41320960440062c00e004001fc0f206102b8134041fa0f907883a01a00b00387602f016a0b0055024410bd00d005c02c0152091044021c050010a0030010004101c00d4060020d5064829013208c04402175c1920b804c825011008700c7f83f41ea0f1077830816a0a203e53819c06e02f013c09a04600753019805c0280134088031ff07883b01d00d005801c2c00e004001840bc0580268083e01c008003c81d00d006102a814009a0380105801c006102b815409e04d01078833c1600af055029812202eff07e83c41a00c205a82c014409e04e024811407c0387f02d815c04101ffd03b81d80eb06502abfc1fa0f106802c015e070b0038010007903081540a004d0107e83d01d00e50620293601aa0c2051028013e099049024411e08a00c7f83f41f60f907b83901840a2d406602d00e805c02c01540a004d02200f007003500a7f83f41f60e60720308145d00b805482901220880144001e20ec0740324122070ff07c83dc1d40e4061028a000f107403401600a004882200e0010f807a83a41cc0c805401e4053ae0b8050026412808800c7b03b81d00e7063029b10148094046022010bfe0f207883bc1c80c20517a03b01d00e50620292680b403a00f00700350148053fc1600af055029811c02efd07a83a81cc0d5061028bfc1fa0f4076037017807cd70648280132094044021c031da0d00500244110010fd07d83c41d20c9061028813c09c049022bc81e20ea07483241840a2fd07d83981c80c205102781380920454001fa0fa076035417807c,0x191218c91873180f17ab174716bc1666161015ad153014cd147713e0137c133312c2126c11d51172110110ab10550fd80f740f1e0ebb0e4b0de70d900d3a0cd60c3f0bdb0b780ac70a8b0a4209ec097b0932089b08380787073106db0684062e05b0054d04f704ae0465040f03c60362030c02b6026001fd01b4012a00d400570000) else (0x8003e41e20ec06482440e17c07e02000fa074036016c079b00c205c029c1440a004c825812408a00c55407a03701b00d506482280a803500c80540150007083781aa0d00500182aa044012008a028013c0600200088028011c20c9058028012208e0460222c20a804c01600700300148090040019004001e500a801c00c005202400b802000f20080028010407c03c01c00c00400110070022000f1076039c1a00b003855404500a402200a004c6014209803c818407001900a0022aa02280520190050026aa02a414e08a017809c015e40f107503a41840a90516a832414808c044021402bdc0de067833418c08e0275f01f808003e81b00c205501adc01e007d03881a00c20500187f83f41820bc05c02bc0817007802000e206e03401438181c80d40660327f83e41e20e806c035c170078e006603000f206102a814009a04902080e00410007e83d01d80db05e01f2000c105e02e016009903080840231004801400400110070022c00e003e81840bc0580280083781b00d7069025809e049023ca015007902480d40600290047403081700b005482981480a204c82481150007083781b00d00108064023dc0ed05f02c015e0a60175f01f20f505a82000fa06c02e00f3e01800b605400e7f016808003e81d00d805c01e00e006a02400a7883341400910440043f01c00dd06b83541a60cc04e0173e41e20e807082801220880380042f810007e03e41ec0e806c035410007d0360170078035f207883b41cc0c20514b815c07f03380f806002f014803bfc1f20f1074034015e070f907a02f016a09904280d35c18c0a604c8238110087f906c035416a0a004c82200312805401a007a0380148023c41c20c205102641240910460228021fa0f107403841a00b003876835419209904402171c83080b404201d7883a01ae0cf0648264110048d806a830416a0a004c8220031d00b805a82c01520a6044554045021008a0150057f83c41d00d006783040e1fa0f1074038419209103870033010007d030817809e04d02200800190007f83041780b005000fc043fe0f107603401820b005781c354148099046022010a045a603300fa061027813408800cbc03e010007903a01a00ae038,0x193018d9187517eb175116fa166d160a15721501146a141313c71356130a12b1125b120511af114b10e71091103a0ffb0f980f010eaa0e390de20d7e0d1b0cb70c2d0bc90b730b020ac60a2f09e6097609060854080b079a074406ee0698063505de0561050b04c20483042003bd0367031b02c5026f01e50181011e00c800640000)) else (if page < 23 then (0x53019806c030815409a049008ea83241820b50500264110018e806102a414c0a4051024812208a01444012004d02480c00400110045e01f008003e81e40ec05801c00d6800c0040018408203e01e0047f01f008003e81e80f207603a01a00b8058f507503981aa0c205a828be41e60dc06b8354188054f606f035c1aa0c604b015bfc1e20ec07082bc122070e106e035417809d04c8232000e106e036019e0a00307f03c010007f03b01c40d806102780f80615502200cf057823c114050024808002200a8003fc1820bc0578264081d00d806b83541a00c906102881320920450123f41e20c105f02800810007883b81d80c905801c2c00e004001f40f206102f01540a1fa0f106082e01600990308084023ae0d505c02d414009904b0063fc1820b50580280132040e806b834019a0c906102881320920450123f41ba0cd05d027812408afd07c83041600a004c81033c19a0b00500244110087e1068030412208c04400423009802c00e004001900a001e000fd07603841aa0b503e7083341820a004e8253e41e80e106e035418809402a70303e81e40ea06a03368030815e0a2050024812208a0440043401600a0048822010a0108883300d805c0268124088011cc06401b00d005c02c014009a04900880169a09502200d4018008002c001820be05c0280081820be05a82c01400990205f01f808003e81e40d805c01aff83f41f20f607403601aa078d706483081700b505102801320920450063f41f20f4076037018207cd0057828012208c044021ec008003f81840b805702a814004110030814009e04101800bc02200c0045540a4032011406802c014009e04d02480280115501140490148028013100480140092030010004400b4c06601f40d805b028013c09a00c8003fc1f40f9070835c17c07eb003800fa07903081600a004d0105002500c005402000d004101c00c00520200047703441600af055029810c04f01700471016209404402162208402200d4048019006002000bc20cd058028012208800855409402a011406801c00bc05200a00478833c15e0a00488230021f20c906102f41700a90510248114028f906482e01600a90520220051c0c0e4071037819009f900a804c0240112008,0x1977191318b0183317cf175e16fa1670161a15c4156e151814c2146b13e1135412fd1266121d11c6115510e51082102c0fa20f4c0ef60ea00e4a0de60d8f0d460ce30c970c1a0bc40b600ad60a7f0a3509df097b0918088e083807e2077106f30659060d05a9053804d4046303cb034e031202a1024b01cb017500f8009500490000) else (if page < 24 then (0x3f41f20ec06e035418207cb803c0100071036014009e02fe806c03541700b505802a41320880438062800c003c81c408203501800822208402200d403200c0040016000fd07d03e41c20d503e7e83e41d80e106e02d40f90007e83e41aa0cd06081f2000fd07a035419a0bc03e5801e00e006a83341900c4052824010006102c0140098020f007603801b80cd064031012008c0280133e41d00b505802a410e028a0821009a04901a8090032005fd07c83a01b00d506082e00f1100480134092030017804400f7007801c40dc0680280134061aa0d0064831811007903480a7e019008003c81d00d005802801240880380045402100d004401c00c0052014006002000bc20d5066832416204cb803c00f20710268124082030c0054024010006802801040700300148080022008a003000fa06102080e00600208003bc1d80e106c03541a00cf06682300c004cfd07c83841aa0d00500183f41f20e106c033c19a0a00307e83e41820be05c02c014150084034011006a0300148064018008002ff83f41f20e806c035c1aa078e805782a4140091044021c050010eb068033c19a0c40460132c00e004001e40c20570278080023a00cd058028012208700852019006802c0134092011002fa030416a0a904a00d3f41f20ec07083701780b503e7083341600a00488238111c00c003e81840b0055028010407003001070030010006102e015c0a004101e00e0060020d505c028013209604400636018209904b0250110018fd07d03d01aa0cd05e01f23009802a812407002000c8017341920c205a82881320920450216000fd07a03c81cc0dc06102f014407c8802400c204d01800800220088c02600aa038010006402c008aa80cc04802280d805c02a81340920300100044015f20c906102bc1520a204c8248114028ff07d83d41cc0e4061028813c09c049022b5419a0a904c822010baa0cd0548250110085fd07903b41cc0c20514001f20ea07403981b00c205a8288132078aa808a04300bc05202700550018007d03c81040700300107c83d41d40e606a8308145dc0be05e82bc11c02ebc03e010007d03c81d80ae05501c554088024011404f02480c0040011005554045012402200a004c40120050010005c022008003d0018008002080d40600290107b03781ae0d506483141840a204c8248114056,0x1a9e1a4819e4195a18f61892183b17e5178e1737167815ee1598153414d1146d140913a6130f1285123c11d8113410d010380fe20f7f0f290e9f0e3c0dcc0d760d050caf0c4b0c020b9f0b490abf0a2809d2097c092608c2085207d40770070c066505e8055e051504cc048303f8039f033b02e5029c022b01ab015f00fb00970000) else (0xa003f41f20bc05c02c014008002080f00700300105e01f007d03c81a00c205801c00d6f80fc03e81e40c204d01afc03c015008003c81d00e206802c01400700300148022e00f003c81c40d8061024810406100077030417c0b805802bc14008e0175c01e007903881b00c205001800a7f41c20c105c02c0140040c705b02b814e0a20136602400d805c028013408803001000440111102c00e004001900b0050011fe0ee070834019e0ca063013a000ff07e83bc1d80d505f82f00f94006001f40c204101f00c00419c0bf053823c114086007520190068030815409a0490044001e20e806483081440a004902441140700084001f20c105a82c0140040d506482d413208c0440217b01c20d5066824410a04cb803c00f207103601a00c20500184001fa0f406e02c40f90007c83d81d00d805c82d40f1fa0f407403941aa0c905ae802bc12208c044021c0219a0c905802801220880087e83841a00cd062023009950084034015409a03801800a403200c004001620061024810406001100700300112805401a009204101a80a40231006802c014008c0440140060020008803001110048018409a041018004401155011404900c8028013d80e106a83341880910266002a010006802080e006a03001480800115502500a804501a0082030014809003200afd07c838419a0c90500182f80fc03e81c40c205501afe83e41d00d806082d40f1f20d505e02e016a08501a5c01d20c905482000e206c02800c3341920c2054828812809204502162009003881340400110044401a00b0050022010a0500128080022008da06082fc15e09c043ec02e014009904a021c0317c07c83d41aa08003e81b00c204d01e7f03c01cc0de068033c19a0c605702380e204e017ca410804d0248090028008002c001f20f407883541920b803c7e83e41e20e806c0354170078c005401f40e204902080e00520240100023c81e20ef072033c10fe40f1077839019e0c20515801c007d03081540a00490208082000f907a03c41d00d806b83401840b005101e00e1e80ec07403941880b58c02600ae0380100064028008b003800fa07103081540a002000cfe83e41c20cd05a81f2000f907403841aa0b504c81e2000f107603a019e0b00384001fa0fa07c83b016a07ca603300fa0610278134092005,0x1a5419af193e18e7183617c5174716d61680163715ad154914e61475141113bb135712bf1268121211bc114b1101109d10470ff10f9b0f450eae0e3d0dd90d410cdd0c910c3b0bb10b240ace0a770a2109cb095a08ea0893080807bf076906eb064705e3057f051c0492044903f3038202dd0294023001bf0176011200bb00640000)))) else (if page < 27 then (if page < 26 then (0x14c06601b00a004d022008403b0007c83d81d00d505c01e2000fd07c835419a0bc03e70303f81f40ea07103780d6000fd07a03b017e0bc04f027012408a03e4001f20f407402e013206102c81278181c80e206f03200bfe41ae0c205a82881400990490244114018f106a834019a0c90548264110048fd078830417c0b004c8103fc1e20cf0668304160070d706a82e0132094044021c0310007f83f41e20ec07483401920c205a82c014407c0386b835416a0a004f8264110018ff07883041780b8058010007fd00b005482981100850147f83041780b805802800810007e83e41ec0e806082d40f1de0b6053828811e026a603300fa0550268124023b40c105e827812408ac804801a00b0055026812406002000880233012007d02a813409203001000440111106601f40aa04d0248046f80fc06a82000fa06c02a8114079d00c205c02a41440a004902441140280087c83841920c206082a41440a00490228080028d505e02e016a08503a80d3081700b005482901440920478228108028f807802000fa07903881a00aa04901c00c0023fa0e106c03541a00c10500183fc1c20c105e02bc140040ff07883a01c20d005802bc0e17807c02000fe07d03c815c0aa038b802000e206e0340134060011ff07e83841b00d706a82800c1d00c105a82c01520880147f83f41c20de06c0354140060fd07883841b00cd05001838419e0c205802881400920488228110010a683e41ea0d504001f40d805c01e4a015007102480e00600290120066000fd07c83841aa0b103e46418008002080f0070019008fe83e41d00e106c02e016a0788003fc1ec0ee070833c17c07eff07c83841b00cf06682800c1fa0e1066831012208c0264001fe0e106c033c1920a003070303f81f40f60660327f83f41f20d806482d4152078c00540240100068030814008203801800a4022008b802000fe07103601a00a004f0187c83541780b50520264069f20d505a82c8132034fd07a81e40eb0007c83a01aa0b504c81e35819c07f03b01b80b0057028013c08c01600754029c144087014809ffc1fa0f107402bc0e1fa0dd0308177541920b805a82801320960447f83e41e80e806c02e00f1fa0d505a82a4132034,0x194518e1188a183317da174f16de169216081598154214ec148913d71374131112bb1265120111b811611118108e10110fba0f490ebf0e280dd20d480cb10c4e0bf80b950b240ac00a5d0a0709a4094e08c4085307e2078b072706c4066005fd05a7054304f7049403f0037f032902e002b1025a01c3017a01310102009f00490000) else (0x1fe0fd07c83d81d00b805a81e3e41ea0e005b02d410007d036014009203c01b0082c00e003f81f40c20570280124041800ae04801fc0fa06e028010405e02601000440114c06601c40b805502681240234c07e83841ba0d406602d80d804d02480d8023e00c004001fc0e206c02801040780300178083f41aa0b805a821406955019009004501600a0049023011006002f0100044015c00d404802000e806102e01600aa0500180080022005f207883a81c80d806803241840a2044021c09141042013409203500c8016000fd07883901b80d006102f01600a203e01c2000f107083601aa0cd05001829c0ce03f81b80ae050027812401d5501cc0b605702a414e08a04300dbfc1dc0e1068031816c08e02700da000fd07603ac1b80bc04f027012408a03e7802b8120080038814009e02f0130080023e00c004802000f20710248104032011f004802000e2068028013c06002f00880300117007802000e206802480c004a0118003e01e00ec07083541800b5040dc01e007d03881a00a00410185c01e007d03c81c40d0050018440120050018008002200c003f803b01c00dc06683201200890428140099f80f004001f40e807103401700a003c0184b815c07f01800bc0540260077f837c0c205fe004802000c205502681240820110045841e009004001c40d00500180080022008f807802000fa07903b01c40d005802a8140061f00d405b01840b2036b6043021006dac0c8063830814e08602b8127b01b80d006202d811804c01b78030015c08003f81c40a00410178098041c08d8a0da02d780240100071036013c06002f01000440190107c03c01c20c0040fe03300fa07902a814009a0490208033dc1e60b805a8250069bc0d0065031816c08e02700db841be0d705d027012408abc03e010007f03c81d00d0057024f28334148094046022010b4c06601f40e20550280134018005f006002000fe07d03881a00820300178082200e1050826409a0490180044011e40ea07483241840a905145012807d03c81d403801500257e2aa824a4e05a01d007803800a8a816807401e00e002b901a80cc06402d010807402200f00700155406a02d00e805c02b011007803800afe07d03d81980c8042011007803800a8a02500a803400e006002baa0cd05a8264110085ec06e034019a0890428132820f00660240100071036014009e04d02200c0022008ff06802bc140097048822010e02e9402a00d004901c00c0052005,0x1c091ba61b021a9119ed198918f1185a1811175d16ac161515be152614c2145113de136e12e3125911dc114510d410630fff0f9b0f370ead0e230dbf0d900d130c880bf10ba80b790b160ab30a2909f7096d092308a6085d07fa07a4073306dd066c05e20571051b04b70492044803fe037502f8027c022501dc018600d400640000)) else (if page < 28 then (0x2f00f804001e40d005501a8066980cc02e01540a004d02480c78019808003e81840bc055028013409200cf406c03541a40cd04a0153601aa0c105a826412208801a8047fc1820b50580264072021fd06e03541920b504c82140a9fe0c105a82c01320610108047c817e0b305382480655502200900450140092047018008002200aaa80e0066024011408003601840b80580280134060020008802bfc1fa0fb06082fc13809204578038012008003881a00c205c02c0140040011004780240100071036014009e02f008803001155029a08a042011004801400600280115501e00cc048022810007f038817009a04901780440150006d03041780b805782801380920455c415c090038814009e03e0178044011d60cd05e02c015e0a40467f83e41d00d806b8304170078fd07c83d01d80c103e01840bb0007e83d01d80bc030817409b55012208f045013c01e00af106783081440a004902441140880085302800cc06001840b8050026811008203e01c0033c41c20a00488238110010a703380dc06102b814009e0490076b030816c0a204f027012e092045021806dcc0c205b02b81520a70510278138092045021806de20cd058024411c08800870030010007d03081540a004902080f8060020cd06482c012208e0440042e00f0067033015c08003881a00a0030e106682a414009104400429814806603200b8058028013c09a049022003c0110007883841b00d706782800c14c06601f40c205002681100194c06601f40aa0500268124019fe0fd07a03c41cc0e406102f014407cd006782bc1400910460222aa02d4132091045022009a049022802bc01c008003f81c40d006102e01600a004fd506482e016a0a004c8220031ae0cf053026411c088043dc025c0f005702000e204f01f00c005e0118802400fe07d03d81a80cc064028010806002201000440140080038012980cc03901b00cc064028013c09a04402100e804401e00e0030015e008003e81c40d0058028012408c0440180022000ff07c83c41d00d806803081700b505101e00e148064015c0aa0500278124088008fe07802000fe07a03b01c40dc06c02800f80619c09e048023c10c04f008ff83e41d00e106c02e015c0a704301e004dfe0f907083701b00cf06681833c18c0a604f8264110087fd07883b81d00e105801c300120080026812408203e01c0080022008f006002b810007103701b00a004101f00e006002f0135301c20dd06a83300d804d02481100234c06601b00b804d024804400bc00cc04001f40c20550268124040011f907883841920990488238110070f007002000fe07103401840aa05002780838419a0a9050024411c088,0x1e6e1e0a1da61d1c1cc61c561c001b9d1b3a1af11a6419961933188f1805178516d1165315d5157f151c14b9145513fc137f12da12841213118910e5108f0ff80fa20f240ece0e290dc50d610cfd0c800c2a0baa0b200abd0a6709dc08f6081d078606e1067005d9058304f90496044003ea036002af023101cd015000e000560000) else (if page < 29 then (0x1c20d506783341880a50264001fa0ec06e02f00f207501af2835413208c0440216e8028813c09c0115a604e0072000ff07083601aa0c105f82801380920450182aa044012008a02800c005e02000c8047e01900b404001e40e806802c014009203c01c00d4048008002e602100d805c026812408802400a0044018008002e302bc152096048822010fae0d505c026411008701a805400bf00e004001fc0f2068030815c0a00350106b02d80fe07903bea833418209d04cd7e088024010e05002480c0041fe0fd07a03b01cc0e4061030414407cff07303081820bf054829c14409c049022810c007f807802d010007903881a00aa05001a8066000ff06d03041700a004e0248114040b604c825c10e05601b6702d814409e04e022810c085024811c06d4d042015408803501200300100059a02d00fa05502080d4048019e406a033019009e04d025810807402200f0070015a80cc05a01d00b805802a814009a04901e00e006a014fc07801f40e206803081540a00350185301ba0cc03601540a004d002d3019806c03081540a004d002d3019806c02e01540a004d002ff02fc1740b6057027afc16c0ae03f80ff9c1520a70510248114084ff07e83b01cc0e406e03081820bc05101f3e01e00b404001e40e206802c01540a003500cfe83b01a00cd06202f01600af052027810a04ce004802000c2055028013409203001000440112008402a81400920350180090040011002c802100aa05002480c004802000a004400bfe0fd066830417409e04e024811407cfd07c83b01cc0dc061030414409e04e024811407cb003800fe07103081780b005001053819c07f03881840a004f023003a000ff07c83981c80de06102f815e0a204f027012408a03f7c038010007f03e81e40d006102b81540a1f80e004001f40e206102c015406a020008da8264051e20e105002441100850084001e20e106a83341400990306402400b00500278124088020008802000fe60d806b83541880b504a01538012008003f81840b005002780bc0400110044001820bc05c02c00fe03f017d7027812008f045021805e007be03f010007d03a0170063c00cc03e81840aa04d0248104040011e006602000fa06102f016009e04d0220032000f1074034016007d036ff83c41d80e806082bc0e1e20e806783341600af0384001fa0f106e03541780b503e7c03800fe07d03c81a00c205702a8082e008003f81f40e206802800c005f7c07083741aa08003e81d00d803c9702b80dc03e01800bc04c00d,0x1cad1c571bf31baa1b6b1b461aae1a2e196318bf186917f9176f173316f716911614157014e61468141f1395132412c0121d116c10ef108b10270fc30f7a0f3e0ee80e5e0dc70d300c990c0f0b850b080a6409f3098208c3083907af078d073706d3064905e6054f04eb0488043103b4032a02d3027d022701c3014600d500640000) else (0x155016808a04201d00aa04901e00e006a024008802ad010807402a812407803801a8090022005f107683981aa0c205c02d41480a204a00d222086027812404c016008802000f6808403e81e40880350148050018008002de01f007f03c81d80d006102480e2800c003f810406a0290104001e20e806a83401840b805a82a412808803800d3fc1e20e8070833c0e11007883841a2090043812406002000880226810007c83a01c20d505c02d00f003c01c00d4048014f107083601aa0d005b02800f806001b7e83c41c20d806a83401400608003c41c20dc06c02800a2049008ff03dc1e40e606b02dbe01e008003c81d00e2068026812407003000cf903c41dc0e906102f81600af054829814402e8003f41f20e106a83081520a204f027013209204501f00f17c07e02000fe07d03a01bc0d803f01e6c03541840b805482881400990450218031fc0fc06002040e310057823c10e0500180044018008900420140088030012005002200e006002000bfa0f907403841b00d505c01e2d816804101c80a6e00f004001fc0e204f02680c00233405a01f40f20350148053e41c20c1054828011a040b8821009a0490120050010005b803c01000710340134092030e806a82e01600a905202801320920438063f41f20ec070835418207c8802400a004f0178044018008e106f835c1820bf057827012408af806402000f206802a814009a04901c00d4011b00d505c028013208802c80562009003081240820110060022000f1074038419a0b00308136bf03c41c20c2051026412408c0450043e019008003f81e40e8068030815c092011003fe03e00fa07903401840b004d01c00d78019008003f81a00c205c02c014009e049004001eb812008003881b00d005002780f805e0110044001fe0da06082c01420990490228081f80e004802000fa07403081700b005001e0080022008aa80ff07303081820bf054829c14409c049022810c00ab082100aa0490120050022008002cd41080490220090028011002c001e20ec07402c00c2051008c001e20ec07402c015c07f03780beaa044012008a02800bc0400110050023e016808003c81a00b005502080d4048005f106482c01400910470230111d00d806a832418c08802c8117c41d00d806a83341920c60447803041520990146602400fa06c030814009a0440180080022008e806c035419e0cd064831811155012008a042014008803501800800320110057f83f41d80e607203541840c105e02880f99809003881840a37c07e03e41b00d5062025010007d03d01b00c205401e7003200fa06102b814009e0490220080011fa0f906a833418207c,0x1e211d7a1cf01c661bf51b6b1afa1aa319fe19b5192a187817fb1798172716de164715b014f1147313e913ad133c12a5124212061195113e10e8108410200f960f400edc0e6c0dd50d720d0e0caa0c2a0b930b160a7209db095d08ac07f80787072306bf064e05ce054404e1047e041b03df034802e5024b01c1018500d300490000))))) else (if page < 35 then (if page < 32 then (if page < 31 then (0x2e415007901cf782fc15608af905c8104073f20f503e81d7ec16c0b30197883bc0dfde0b605702a014fe80d506102f81780b805a82c015e09704a02481140340175002000c105e02e01600a004000d4032011d706a83081700a2050026412408a0440063e41780ba05c02d816a0a404a0248068032f007002000fe07103601840b004f0180083b81bc0d0067832815c09e048013805e011f004802000e206c02480a4040011006600260100055024810406a019008f803800fa071030815409202901046013006102480e0032016008d801c0080030816c0b004f026dc01e007903881b00a0049020de01f008003c81d009202900cd801c0080030815409a04901070835c1aa0cf06682800c1c80cc064031410804d024e7032018e0a7043013c093f20e1060826412808700c7f83c41d80e807082bc0e1e20ec074033c15e09103878838414009104702301117c0af055025c12208701749814c06601b00b804e006a203100c8054026011400940060010407c0350148083f41e20e806803040e1ae0c9053026411c087ea06d03381960c20257302d815c0a7043009a6407201d00d8068033d4066032018a0840226702b813c08f043003b3815c090047821801d9c0ae04f024011e00ed605b027812e08600b6b02d813c09804b805b5016809c04c02540296c09e04c025c10c016f806002e416c0a804c67027812008f043003b541920ab04c8217241700b6050026411008702b00d80317807c02000fe07d03c81d00ae055014fc02d010007d03c81a00b00350148052bf03841920c10490230110010a603f01980b602a812406c011f006002000e2068026812408203c01c00c0041fe0f107603841a00cf05801c3e018007d03c81a00b005502080e00600208003841b00d005001740aa04d8003dc1e40f107403401840b005101c2200f10708344060020008803001111043015c09e02600b0044010007e106682d814007e03e018009c036be03f01980b603c8154082036a0821008802900a0044010005aa814104502100aa04901a8044014008,0x17861757172816f916ca169b1679163d157f14f4146a13e0135612cc124f11df116f110b10a710430fdf0f7b0f250ecf0e790e230dcd0d770d210ccb0c740c1d0bc60b7d0b340aeb0aa20a580a0f09c6097d093408eb08a20859081007c7077e074206c5064705ca0564050004690406037c0318029a022901b8014800e400800000) else (0x2f80fc04001f40f406102680f2aa044012005002780c002200c005002000955015008a0340140082029012006402200e006002801132034014554088024011406102480bc04001100557e088024009e0490178044010005ff07e83ec1d00e606e83241840a40510217fc1fa0f907603981c80d506102f014407cff07e83e41cc0dc06102f014407ca403a418e06802c014009e049002d2419c07f037015c0a004f024803a2005002680c00400110070022f00f803e81e40d006102a80e2000ff07d03e41dc0e106b81fa500af053821c0700300148090011a009104702200c202100cd5408c822810804d02200d40480190050022aa053411408402200d403200c0050022c014c07003300c205c02c014009e04d022008001f1804c0160072035010006402c008be04001fe0fc07c83a01b00d706a82000fa06c02e00f006b6809803e81600aa03801a80900400190047e038019808003e81d00c20580280134088020d506482a41320910440217f01c008003e81b00c2055028012406a020f1074033c1920af04882200e0010e106d834019e0cd0620132aa05e415009803401600aa04901c00a40400190050022aa009c02e00a0027c02a010007d03c81a00aa04901c00c00520240047c02a010007903b01a00b004901c00c0052005a804c01a00b005501a80c005202000c8023e41d40e606102f01700b50590290144034f805402000fa079034016006a0300148023541920b805a826411006101080478419e0af0500244118088fd06a834019a0c40460132220d805c026412c088042011006a024006002000b3008402c01100700350100064022008002fc83241600a90520264110028aa8118062029013008c04402140b005702a808003200a0044001f20f107403601a00c205c02c01440780387f83b415e0a604700bbf41f20e807082d4132078fc06601f40f2061026811006a011aa814104802280a002f01000440140088802400d205002480a402200e00650018007d03c8104032011d005802441180880308084033e20e90348126000fd07883a41b80d006102f01600a203e01c23005802a80d405202000c80580110007e83e419a0c105c02c014e0a404f027010a07c0207e83e41ec0e806c02e00f10007f83f41ec0ee05f027011e08503f6002b810007f038810407803801800bc04c00eea06a03301900b404201f80cc04401e00e002b84152099014f903681ac0d30297902e816c0b30197502fc1560a7a10488184043f20e903801a6aa002800c004,0x1c9a1c361ba91af51ad31a5319e0195618cc185c17eb177a171616b2164e15dd158714fa147a13d5136412a5121b1184112e10a410340fde0f2a0eeb0e470db00d260c9c0c120ba20b4c0af60a5109c7096408a3080b07c2076c06fc067c060b05b405510522048a041903670311029301fc0166013700fb00bf0090006100320000)) else (if page < 33 then (0xf106c035c1aa0d006483081520a204c8248114048aa814806402280f2061028013c09a0490148028011b00d7050027c1320940440063e41aa0c104c824411008500c5801fe0df06882000c20580280082000f907b03a01c20d505c01e3801980c003881840aa04d0220104070019afc554070032012008a04001f40d006102a8140092030010002aaa02a011408003881a00a004f02680e005e0290050022000fd07a03b01b80c103e554054022810007103601a00a004f01c00bc05200a0047703781a00cf044821c09d5f81e20cd061028814009904902280216106001f40c204101c00c00415501c00c804502000d006102f01540a004f0268124014008ff07e83d01e20ec05e028413c09204501f2bf15501c00c8048022810006803081700b005002480c004000aaa811004801400600270100044014008bc03f41ea0d504001e40d005801c4440aa0490120064018008002fe83c41c20dd05802bc14809e0490230115f20e90348126000e106e83541820b8057828013c09c049022aaa04a01aa0d0064831815008a04401e405e02900c802a9810007083601aa0d006602800fa04f02681100190007e03841a00cc050027c11e07d0300136000fd07883a01a00b0037d540b8832015006802c014009203801800a4014008aa8148094032015006802c014009203801800a40140088003fc1f20ee070835c17c07e9482180ae049013006401c008003d3419c06e02f014009e0460075341a00b00500230110050018008002200c0045540a482a0114068028012408202900c8044014008a003e41c20c105e02c01520a004000f0070019008f0833415209104401040420198003e41be0da06082c01520a004902280817007802000fa071034013c061f20f107603a01c20c905801c3801ba0d4066027c0b96007001fc0fa06102e014009e020f907883a01a00c9061030414409903c01c3f41f20e806c035418209903c4001fe0fd07c83a81cc0dc061028813c09c04902280f9410540240070029013008002200e0044441800a802080f80700300148098040008afc0f907883a01c20a004401c0021c20cf066830417a09e04e024811404c98043016008c03801780a404001900b00380100078003841b00d006082e01600a004902280c0040b803c00f207103701340233008602c0118070026010006402c00e004001e200f106683241840a20500248114050018008002200c0045801c008003c81c40c20550268082000fd07c83c41d00e106a83400f8070aa811105402600d005801c00c005202000c80280115502500a803400e006002900b80280110007e83d01d80bf05e028413809204501f2000df06d03041700b00500248114040aa812805401a009203801800a402e00a0045801c007d03c818409a049010464108055022009003200c0040016aa052019008a02b814009204602200640157e07f02000fe07a03c81840ae03e,0x211820741fcd1f6a1f071e961e321da81cda1c261bcf1b1b1ac51a4519e11920189617c8174816d7167315e915ba1522146e13c9133e12e71240118c112810b710530fbb0f140e6f0e0c0d810d1d0cba0c710c000b760b130a6109e3095808e5086807c4072c06d5063e057f050e049003e9036902de026001d3016f00fe00710000) else (if page < 34 then (0x10007083041780b8058027808003f8003e41d20d906082f8140040fd07c83a01c20d505c01e38018009004001840b805802801040700300100044011c009004001840b805802800f40600200088023a017a0b805802a410e028ef075037c1960c2025554054022810806802a81340700300148064014008ff07e83b01b80c104f027012408a03e4001f20f607503a01cc0d806a8308144078aa80cc04502100d805c02a814009a02400c8028010005aa811806a8324152098048822811005801c00800320160055540b082a013006802c0124070030014808003200a004554097044015c090037014006002f014804401c00a00455401780a404e00a0027803300fa07103401840a004d02200c0019ec0ee074039c1ae0cf0537402e015208f04380a2bf04401f20f007403981c80de067833418c0c206082f015c0aa0548288124091047022810e078038814006002f010002000bd80e106e033c19a0890428132aa0240114086028013c092030013008002c0110050023f01f20f5073835016807df0057024010007f03881b00a004901800bc04c011003d7e07403081700b0054828812409004502100aa05002480c005002000c802801155023009802c015c0aa04901c00800320110055540a403200d005802a814009e0490050023ec0fe07b033019008402200f0070015fe0fd07c83c41de0c206082fc14407cb003800fe06102c014009e0410104001fe0f607883781820af03f4001e20e806682440e15f8180090040018409a04101e00e001155029011006402400d005802801340920300088028011b00b8050026412c08500c7403601a00c906102c01440a0049024411404800855408c02600ae05501c008003200a0047f83e41e80ea07403901c20d806102880f17007801f40e206802781040610007f83e41cc0e406f033c1840be051027813809204501fbfc1fa0f407602f014209e04e026012408a03e0083f41aa0cd06482440995501c00c804502000f206102f01700a004f02681240520110050023e41e20e806c03401840c105802881320780387f83c41920c105802bc1320700207f83c41820af050023808002eaa80c9063822809e0470056803041320910470230111e20ee0740334122070f1066828012208e04455409402a00d004901c00c005200f0050023681740a104c824812208abe05301f80cf04001fc0fa06c03301900c2050027013409204201e008802200c002ca01500a7051021c0d00300148090011fa0d506803341920910265c41b00c90510280132091044021c0e204d02480a40480110040017fc1f20f107603401600af038554027804401e00a0025c01e007103601a009e0300178047fc1f20e106c033c1920a00307c83841b00d006082c014009904902280c0040b803c00fe071034018409f1006802c014009104602200a003001000300115502500a804501e40d002f0148064015f00d806002d01500a004c8250110018,0x2175210420a0204a1f991f021eac1e631dbc1d3f1cb41c001b3f1a8b19d7198b190118ab186216d1166e15ba156414b313b11317128a120d1190111f10bb10710ff10f3d0ee70e430dc30d390cd50c160b720b290a4e09b7094708e4088b083507ec07a3071606c005b3053504df040603a3035702e6028301ec019500fd007d0000) else (0x2aa053019806f036014009e04d024804401e00ad8050026412c08801a805400bf20c205482981480a204902441140880146a831016a0910440217fc1f20f1074033c122070a404a01900a803401600a004901c00a4010007e106c03541840b805482881320910450220030010be03f010007d03a017005755019808a03881840aa04d0120064014008002ca015006d03400e0052007e006402000d006102b814009e0490100022000f906082f816a0b00507f83841aa0cd06482800c1d20e505e02c015408cb88254088035006002000b4c06601c40b804d02200465c0ae03700f805e0260074b815c07f037010405e0260075540600240114080030813408203501480440155f81f20f1074038418209104401c00210007c83d81e80f106a83240f10007f83f41f20f106082d413c09204501f0081d00e705c02c01520a204902281100288003fc1820bc04f82440810007c83cc1d00bc05c02d414807801a7903c41740b605982a40e2029aa80c00480228100050027810407c03c0100044014008e806b83541a00c9061028812408a0440123c41d80e80708340182070c906202d4128091042cc809400b55011e08a008803c015fa0d006783341880ba04f027012408a02670037c19e06102fd5408882e415009803401600600290100064014008e806802e01600a905002441100870147f83c41d80cf06082440e14904c016007002000c80580115501f00c804502000f207403401600a004f026812407000a0047083601aa0d206202500fa05d026d8010007f03081700b00500278082000f907883601a00c205c02c01440700348124053e20ed06882bc14c08e0175000fe07d02080f80700300107c83c41c20dc06a8280122060f907883a01c20cf05781c3bc19c0c8063821808dc20cd06102a41440a0049024411c08ac105f81fc07fc20dc06c033c1920ba050027012408a0304001b40c105e02bc14009c04902280815c0a804801b80a003e01c00c005e029013004401c0088c02600ae04901c0080032011003d5408c03341920c2054828813009204501540920380100064014008a003000fa07102080e00410007883a01be0d005f823c10c0700077f83c41de0ce04f023c10c00eb882100aa04d014806401000598042015c0aa04401c0090040019006002000b0007c83d81d40e807303841aa0c205101e2000ff070837c1b00d506082c014009c04902280c00408c02600f205501c0080032008002c001f20e106f03541a00c105d02481140608003041780b80580084032011,0x1cde1c441be11b571b0e1ab81a20197c1925188b183417aa175316fd16b4165d160615af154b14b1143113cd133512b8126111e3118010cc10420fec0fa30f810f350eab0e6f0dc80d4b0cf50c910bc30b530ae20a3d09e70983092008ca0881080407d5074b06cd061c05ab04d0047903fb03980334029d0212016000ef00640000)))) else (if page < 37 then (if page < 36 then (0x6702b813c090047822aaa05e415006802c014009204401c00c005200a004554052025011808a044015409a04500564829012808c044021408b6006e835419a08003e81840b0050010520190079028012408802900ce783341840c10510264124091045021e000f906082d41320910204a015003501800a404c0190047c02a010007903a01a00b003801800a40480088802b815009001f00e005e029013008002200e00455407c02a011408003c81d00d005801c00bc0520190057083241840af05102641240910450042520b403e81540700350120066bf044012006102680c0040008d5064830416a09904882200315f822009002800c00520200060016bf15502200d506482d411408802800c004000c0050012500a801c00c005e029012002000f7807883a419208003c81d80b00389a02d00fa07901e00e006a032014f002400fa079030816009a03001000440111107403501820b504c82200fa07003301900c204100c804740182099048822010a0109403c41d20c901c00c005202400444418009903c01840920410148066c00fd07883a01c00b605782440e006102c01400820360104c81040720198003fc1f20f4074035c1320788003fc1e20eb07402c00e14006001c40c204101e00e004155013209004501540a004901a80c0040011005001bfc1f20f1076039c1820708003fc1f20f107403601aa0c205c02c01440780384001fe0f907883a01b00b805801e00e005602a57e2aa0504150090045014009203801800a404000a0045801c007f03e81840aa0500248083841920c205c028814009904b0248114018afc090043821009a0490180090040014008802000bf20d505c028013208701080565c0ae03f81b809e030017809803f7106601b00c2055028013400b800b905402640736007001fc0fa061028013c09a020b003800fe071030815c0a004901057e0678334152091044021c0215501a80a905282280e805c02c0154092035008802be41d00e706c03501700b405381e00aa035f507603541a00cd04a82300999809003e81840a004d02200c004001100455406a829013208c045022008a00a0025702400e205002780f805e02600880300114c07883b40b8050026811001929026812406a0190040016f80fc04001f40f405c02680d6a0130068030816006a02900c8050022008f407603a01ca0d5042ca015007102480e005202400cd8409a0490120050010005d4050826012a08402a8067d01d00e506a83241630007c83cc1d00e106e03601aa0c205102500f0054f907303181720ae0540288142099047021c0537807e83e01b80d806a831014009904a021c100079034016006a018,0x1e571e0e1d671ce71c911c131baf1b321adb1a7719e0193b1887180a17a6174016dd166a15b6154514d4146313d9131a12c4125311e2112310f4109010390fd50f2e0ed80e330d9b0ce70c760bec0b450ae20a710a0d09d1096008ef088907e2075806f5066b05eb056104fd04a6044203b8036f030b02b4025e0215017000d90000) else (0x3f01f00f1070035019a0c805b02640f206802c014009803801b00c0052008f807003401920c105b01fc0f2070034815c0aa0360148083e01e20e006082d81520a004c81fc0f205702a810006c020e006082d813203601478838416c0b50500264080036aa814105402600d005802480e00600290100064014008b603c8104072036f807002000fe07903881840ae04901c0082aa058419009803401600a004901c008003200a0047a030416c0a904a00d80699009803401600a004902300e004001900b0023c41d00cf06682bc0e155029011806402600b005502801340920380100064014008b803c016c07902681240820360185540a0822810804401a8090032011006002af80fc05b01e40c204d01b00d6200f1074033416c0b004801c00c204901b00c00400088003e41d00d505b0104072036014fc83c41c00cc05b02000fa06102c01240700360148082d382d813c07f030817c074036aa816105402600b003801a80c005202000c80280114007f030016c0ae03c80e006c0208804001e20ec07402d816009003080d80600200088022500fd07c82d815009904281a008203600478834419e0c805b01f40d005802a80d80116c0a101b00840230007e83301820b605882400c204901b5801c008003081700b00490208046500b605a02a00d004101b00a4011fe0fd07402d80c205902480da9c10007883bc1b00d006702d815e0a0028011806c00eb0038016c07d02c014009a04101b00472418a0b601b004401b820b6044020006c011004f083601aa0d005b027812208103e01c4082036c905b024408203901b00672416c0b0044010407203600ce482d815e08802080e406c019afe0b601b5201900b603c81c40a004d01b0064010005e105e02d8140071037813c080036f006e83300fa07903881a00a004d02200c0019f00f107403801b00c906082d814009904401c40880360148084022005f807883801920c105b02a014009904402000d005701b00a40480210088023e01e20e807003601920c406082d811007101b00a4042011002ec030416c09604402100fa079030811006c0290108044010005c906282d808a036002c001f20e807082a413809804a82100f0019002fc83c41d00e106e03541a00c205a82c014408503c01c00a96007082d816009104001fc0d206102c014009e04901b00a4041c20a1048820008203c01c00c004001900b0050011aa0c205c02d81440a004c824811408802b00d80317007802000fe071036013c060011fe07e02000fe07d03d01b80d805e02a80f80793407402e01680b005482200e803c01c00d40290007f83e41dc0d706782f80fd0007c83c41d00d006783341840b805a82c414408503c01c00691102a8124052019006002000b48064016009e0490220044010007aa812805402280f204901780a403200a88014009e02f0100044018008f807802d010007903881a00b005502800e006a030002d7025c12008f04500bc023c20dd06b832418a0c204b02480c2049,0x2212212020621fa41f5b1ef81e441e081d7e1cd71c811bea1ba11ae01a6f19e2197e18cc185b17aa1744169d162c157a14ef1465142913ab133a12c9126611b4113610ed109710000faa0f470ee40ebf0e340dc40d2d0c480b560a8b09c0097708df0821075506b1060d059c0505046d0409033d02d9026801e8018400d3007d0000)) else (if page < 38 then (0x6a02d014209804a815406b55019808a03e81540a004d0120064014008002c001e20ec07402d8130091038018407003601a808000b0007c83a01c20b805b02d010e07d02681240780360148064018008f905c82d815203601080470016c0360108064023e20ed05b02400aa04901b00c00400118003e41d40e807303841700b603c016409203600cfc83d41d40e606102d814405401b7403981c20cf05c02d81600ae05482400a004901b00c005002000c8047a01cc0b805b02c015c0a905200d8051f20f707a03b01d40e8073035c1aa0c20510217541840a90520288132092046022810a045e807302d81600ae054822006c0280027c82e416c0a904802000a004f01b00d4060011f907b835c16c07e01b7d82ec1600af055029811c02eec06e03401880b6042813006d4007082d814209103e81c40700368882600b00380100064028008a603f41f20ec07082f016c0b503e01c40aa04901b0047f41f20e105b02a412204001b4001fe0fd07a038419a0a9049024411408803e0043f41e20b605481c006d1102a813406a024006002000b1807e83e416c0a904c0160070036010004400b6c09804801840aa04f02480e006c020002fe83e41e20e806b8354170078b605a026006c015002db02600b004d02480e006c0350100016aa026011405802681100700350100064014008002da01d008803c01c00d4048014006002000bfa0f105b02a413209102000daf00f805b01e40e80680308160082036b604c825406c015002d8419c09803701780b0050027811807002000c802000ffa0f8078838019c0b60580290140099044021410007f02480e006c029008001ffc1fa0b605782800800368003041780b805802bc1560a7020464190058028012408c0440044402000f107402d80e005001b00c00400110070023f41e20b6054818406c021008d201fa0d006402d812206802c014009e036004554088832013006802c01400920380100064014008fd07c838416c0a9050010006dfa0f907603a01ca0c4054d5404c824011408702a8140092035018008002200a8003c41c20de06e03601800b6050020009203c01c00dbfc1e20ef06702d812005e028013408c0360046401a00b0050026812406a0190040017f816c06102f813c06de20cf05b02200c204101b0086d815209903e015006c034c105b02840c2036010db02600c20360108047c41c00c105b02640fe0790308154092036c105c826410007903a01a00b003501800a401160078838016c0a004c82000fe06102a812406c010f807803801a00cd062030416c0a004c81fc0f207603401600ae055024810006db20cd064030416c0b505002640fe0790340124080036008ec83341820b605002640fa0790340130080036008f6037019a0c405b023009c04c01b5e01f00d906082d814009904001f40f206802000e006dfa0f106082e0140040,0x20a3204d1fb31f011e281dd21d891d0c1c671bf71b121a9519fe197418f71860181717b4175116e0167c15ca156714c214791415137d12f31290124711ca1123109910360fb80f6f0ebd0dbe0d680cf70c930bee0b8b0af30a4c09e9099308ec083a07a3072606dd067a062405db05920508047103cc02cd020f016b00fb00490000) else (if page < 39 then (0x4401820b6048022010007102680d8041e20b6054810406df00e006402d81520a004402000fa05002781340700360148062200ec06e03401920b604801840a00360180080022008b6048823410c036fe06b02d80f207701b70030416c04901b0026000f10668324152070aa80d506482d812208a04400d806800a00278838416c0a901b5a705d82d80b403600f6603200d806802e016009a04902200440110007083401700b605802200800360087883981c80d506082d813c09c03e00dbc41b80d506802d810a04c01b7082d81420360108066bf03e01e20c806102d01440a004c824811408804001f40f20680308124070035002ee831416c0b404a821006dd00d806102e01520a2050026412408a04380a0031c20dc06c035c1aa0d0062028012e0940300152d385f01f80b604001fc0fa07402e00d803d5206d83540e405a02a014ed382d80fe07d03d80d803d0007f83841b00d506082f01600a004e02481140600207403981c80d406803301920b605702a414e04801b00a72016c09804801e409a0360148083c41820bf05b02d415209403880d0053d80e106082fc1780b805b02c01520a7052023010c04001b4402000f107402d8160090038814006c029010554094044012006802800e0060029012008002200a00455408802400a002000b804401400800268030815e0a90528288140092048822a2208003881b80d806802800c38415209901a7e83841ba0b602a00db601700b604c825811003601a805400bf20f105b02a406dd00e106802e01600a904c8244110087d506682d816a0a9044021806da00ce05b02c015c0a704c824411e08801b00430016c090040014009e03c01b00d4040019e006002d80fa050026812407003601800800330007c83cc1d00bc05b02a414804101c80d80334808c044021409a04902280d40320158003c41d00b605802600e0058028012407003601a80c0040019002ff83e41e20e8063030016c0b004b01f40e005602801240700360180080033fe0f9070835c18c09602b6002b80fe07d027810405e026010003b20120055028013c09a0490100064022008003cb82200b605701c40a004f01b00c004c02000880222010007883a019a0b605801c00a003601800800111008003c41d80e805b02c012005001b00c00400088c02600aa04901c00d40400190047883a01ae0d505b024411004801b7c83c41d80e807082440e15502300980450184092038010006402800a8003e41d00e106a82d4152078ff07c83c41de0ea07403901c20d806a83081440788003fc1e20e805b02c014c07001f80d805d0007883b01d00b005702400a004f01f00bc04c0110060023c419a0c105b026406c010f907883a01700b604c81e00c205f02780dbe41aa0c105c02d810a03601a4601ac0b604c01240700360100064022007,0x20131f951f591e8e1ddc1da01d571d0e1cc41c371bfb1baf1b251aa71a2a19c7197e186f1819177516de165115fa15a114ef143e13ce1351129311fb114710c7104a0fe60fb70f6e0ef10eb50e380dd50d3e0cb40c1d0b850b080a2f093d08e7086a07d3072e068905e40573050304ad042003bc0318028d01ce017800ee008b0000) else (0xaa80fc07c03c41c00d006603081820b805b02c01520a2050026412408a04402000fa07903a018409a03c01c00d806a02901200880420180055e01f00b805b028013209404402000fe07d03c818407003500c7882d815203601a8084033e20b6054826006dd00d006102c01520a2050024812208a04400a00215501d00c206082c01520a204c024811408403a016007803801a80a00400190050022d013007402c00f00700350100064010005f105b02a4102036fc07003301820b805b029012008003c81600a004901b0083c41d00b60548144092036,0x6b004eb041f03c9038d02e901da0150011400560000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  let w := (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
  w
def rawSeed (i : Nat) : Nat := mkLits 128 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2506 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) (i)
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) (9744+i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val) < 9744 ∧ rawSeed (0+i.val) = rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val) < 9744 ∧ rawSeed (64+i.val) = rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val) < 9744 ∧ rawSeed (128+i.val) = rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val) < 9744 ∧ rawSeed (192+i.val) = rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val) < 9744 ∧ rawSeed (256+i.val) = rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val) < 9744 ∧ rawSeed (320+i.val) = rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val) < 9744 ∧ rawSeed (384+i.val) = rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val) < 9744 ∧ rawSeed (448+i.val) = rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val) < 9744 ∧ rawSeed (512+i.val) = rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val) < 9744 ∧ rawSeed (576+i.val) = rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val) < 9744 ∧ rawSeed (640+i.val) = rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val) < 9744 ∧ rawSeed (704+i.val) = rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val) < 9744 ∧ rawSeed (768+i.val) = rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val) < 9744 ∧ rawSeed (832+i.val) = rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val) < 9744 ∧ rawSeed (896+i.val) = rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val) < 9744 ∧ rawSeed (960+i.val) = rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val) < 9744 ∧ rawSeed (1024+i.val) = rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val) < 9744 ∧ rawSeed (1088+i.val) = rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val) < 9744 ∧ rawSeed (1152+i.val) = rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val) < 9744 ∧ rawSeed (1216+i.val) = rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val) < 9744 ∧ rawSeed (1280+i.val) = rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val) < 9744 ∧ rawSeed (1344+i.val) = rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val) < 9744 ∧ rawSeed (1408+i.val) = rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val) < 9744 ∧ rawSeed (1472+i.val) = rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val) < 9744 ∧ rawSeed (1536+i.val) = rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val) < 9744 ∧ rawSeed (1600+i.val) = rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val) < 9744 ∧ rawSeed (1664+i.val) = rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val) < 9744 ∧ rawSeed (1728+i.val) = rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val) < 9744 ∧ rawSeed (1792+i.val) = rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val) < 9744 ∧ rawSeed (1856+i.val) = rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val) < 9744 ∧ rawSeed (1920+i.val) = rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val) < 9744 ∧ rawSeed (1984+i.val) = rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val) < 9744 ∧ rawSeed (2048+i.val) = rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val) < 9744 ∧ rawSeed (2112+i.val) = rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 64, refAt (2176+i.val) < 9744 ∧ rawSeed (2176+i.val) = rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg35 : ∀ i : Fin 64, refAt (2240+i.val) < 9744 ∧ rawSeed (2240+i.val) = rootMask (refAt (2240+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg36 : ∀ i : Fin 64, refAt (2304+i.val) < 9744 ∧ rawSeed (2304+i.val) = rootMask (refAt (2304+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg37 : ∀ i : Fin 64, refAt (2368+i.val) < 9744 ∧ rawSeed (2368+i.val) = rootMask (refAt (2368+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg38 : ∀ i : Fin 64, refAt (2432+i.val) < 9744 ∧ rawSeed (2432+i.val) = rootMask (refAt (2432+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg39 : ∀ i : Fin 10, refAt (2496+i.val) < 9744 ∧ rawSeed (2496+i.val) = rootMask (refAt (2496+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i < 2506) : refAt (i) < 9744 ∧ rawSeed (i) = rootMask (refAt (i)) := by
  by_cases hp0_20 : i < 1280
  · by_cases hp0_10 : i < 640
    · by_cases hp0_5 : i < 320
      · by_cases hp0_2 : i < 128
        · by_cases hp0_1 : i < 64
          · have h := seedPg0 ⟨i-0,by omega⟩
            rw [show 0+(i-0)=i by omega] at h
            exact h
          · have h := seedPg1 ⟨i-64,by omega⟩
            rw [show 64+(i-64)=i by omega] at h
            exact h
        · by_cases hp2_3 : i < 192
          · have h := seedPg2 ⟨i-128,by omega⟩
            rw [show 128+(i-128)=i by omega] at h
            exact h
          · by_cases hp3_4 : i < 256
            · have h := seedPg3 ⟨i-192,by omega⟩
              rw [show 192+(i-192)=i by omega] at h
              exact h
            · have h := seedPg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
      · by_cases hp5_7 : i < 448
        · by_cases hp5_6 : i < 384
          · have h := seedPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
          · have h := seedPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
        · by_cases hp7_8 : i < 512
          · have h := seedPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
          · by_cases hp8_9 : i < 576
            · have h := seedPg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
            · have h := seedPg9 ⟨i-576,by omega⟩
              rw [show 576+(i-576)=i by omega] at h
              exact h
    · by_cases hp10_15 : i < 960
      · by_cases hp10_12 : i < 768
        · by_cases hp10_11 : i < 704
          · have h := seedPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
          · have h := seedPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
        · by_cases hp12_13 : i < 832
          · have h := seedPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · by_cases hp13_14 : i < 896
            · have h := seedPg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
            · have h := seedPg14 ⟨i-896,by omega⟩
              rw [show 896+(i-896)=i by omega] at h
              exact h
      · by_cases hp15_17 : i < 1088
        · by_cases hp15_16 : i < 1024
          · have h := seedPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · have h := seedPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
        · by_cases hp17_18 : i < 1152
          · have h := seedPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
          · by_cases hp18_19 : i < 1216
            · have h := seedPg18 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
            · have h := seedPg19 ⟨i-1216,by omega⟩
              rw [show 1216+(i-1216)=i by omega] at h
              exact h
  · by_cases hp20_30 : i < 1920
    · by_cases hp20_25 : i < 1600
      · by_cases hp20_22 : i < 1408
        · by_cases hp20_21 : i < 1344
          · have h := seedPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
        · by_cases hp22_23 : i < 1472
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · by_cases hp23_24 : i < 1536
            · have h := seedPg23 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
            · have h := seedPg24 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
      · by_cases hp25_27 : i < 1728
        · by_cases hp25_26 : i < 1664
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
        · by_cases hp27_28 : i < 1792
          · have h := seedPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · by_cases hp28_29 : i < 1856
            · have h := seedPg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
            · have h := seedPg29 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
    · by_cases hp30_35 : i < 2240
      · by_cases hp30_32 : i < 2048
        · by_cases hp30_31 : i < 1984
          · have h := seedPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · have h := seedPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
        · by_cases hp32_33 : i < 2112
          · have h := seedPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
          · by_cases hp33_34 : i < 2176
            · have h := seedPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
            · have h := seedPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
      · by_cases hp35_37 : i < 2368
        · by_cases hp35_36 : i < 2304
          · have h := seedPg35 ⟨i-2240,by omega⟩
            rw [show 2240+(i-2240)=i by omega] at h
            exact h
          · have h := seedPg36 ⟨i-2304,by omega⟩
            rw [show 2304+(i-2304)=i by omega] at h
            exact h
        · by_cases hp37_38 : i < 2432
          · have h := seedPg37 ⟨i-2368,by omega⟩
            rw [show 2368+(i-2368)=i by omega] at h
            exact h
          · by_cases hp38_39 : i < 2496
            · have h := seedPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
            · have h := seedPg39 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<9744, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2506) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9744, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2506
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)




set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6bf09c681fd4266e136d036784e1424f20087035e8022c101607b901f0829f40da6020d036a80d64129a091902c881ac40d6e06c30356822ac054604c901c1816a4080207fd09a5839141de2088702a0c1504155a05828264c1cf40d7e06b1035b81b0c0d5a08ab091e80d6407c206d309198345c0d560b53059881b5c0ffa0f890332818c41eda0dab01bc81b340d8a01d90121806641a4a1289014f80a94217e06c68151c1afc0d6e06b1035681b0c0d5e11d101cb81ddc16a60b31059e82214033f07fd0191839120117020d036a8021c0d7a137d035f84e3407c2136d093c84e140d9e1337036981fd40d96019f094a82d4c0dae12910362800640d5e133709b684e14271a137d035f849e407c20087035e808340daa06cb00cf81b3c252a07f505a981b5c0da612910362800640d6e06ad03dc81ac40d8605470560822ac1ba20b3d099882212003306cf036981adc0d6206ad0361801b400320b2b03668399c1c5201ff004582d6405520b8a80cfc1b2c010e06bd09be81afc271a03e109b6849e40d9e1337036981fd40d6e06b1035681b0c033e039705a981b5c2522127b036281b340a8e04c90595818a42175019f810681b5426da06cf03658079c266e06d3013c834f426fa06bf09c6849e40d6206b7036181ab41156138503fa81abc247a073d08ea81b1c06e6019f00c5806640d9206c506758151c0dae0b51033a80a8a06e710f707534083626fa06bf004381af41016138d01f084db424f206b1035b81b0c0d5a08ab09c281b3c266e06d303fa848cc1a2e06ab042184b4419da12bf030784a041902073f033e81eac269606af094a80e340d960d3d067b80dcc06a6035b00cf832440b4a058f03bb8263422860d6d071a8321c0d8a0d5d06b54021e26fa06bf09c680f8426da127909c281b3c266e06d303fa81ac40d5a020d0043816240d8e0a81036a8210c25a20ced040784afc0c1e1281031a83a1c0e7e07ab035780e3404c6021d0519832ec19ee06cb08258168c0a8213648540c08340b1206c705bb8021c266e06d309b684df40d7e138d093c80334270a06cf035b81ac40d5a06c3013d831f4150201d1069e807640d9a107f036242dde26da06cf099b81b4c053e02d10930818d60d6206b7036181ab4271a08ab09c284df40d7e12d1095f84dfa0b130087010684cdc0da6136d09be81afc271a1279006681c2c07c206b1035b81b0c0d5a08ab09c281b3c0fea1233068b81aac108a1307091e81cf40b1212d106768203c257e060f09408067c0cfa07ab01c6833dc19220635014c82a5e05420637814f84d120c6b06b1035b81b0c0d5a138d045584db40d9e13370369807441a7a0cef03624162626da137d035f84e3424f21307039e84e140d6206b7036181ab41156123d010681b3c266e06d3091981b540b120635063d80af423c50589836a84db426fa06bf09c6849e4260e073d04228021c041a1385036781fd4152e06d7030182ddc0a8e1371074f8383c0b12063707ba84cfc268d0b77899b81b4c0daa027b09b684df40d7e138d093c84c1c0e7a1385035881adc0d8606ad0455848f4108a00870106803340e1606cf09198345c0d5606c500e88066418fa127f05ee80aa40542029f08fb8107401220d3703cb84172152f06d503a984cdc0da6027b09b684df40d7e138d093c84c1c0e7a1385035881adc0d8606ad0455848f4010e020d006681c2c0d9e1233068b81aac152e054703628074403320c7d093f839a40542029f05cd81b340122098d0261841741bee0e70854bc4db426fa06bf09c6849e4260e073d09c281ac40d6e06c30356822ac247a0087010684cdc0da600cd038581b3c24660d17035580a8c03a213810948831f40d9602a9015080a7c17360875004881ddc0d9211f3082e40a8e0d9e06d3035b81ac40d5a06c30362829ac16a206cb070381b32010f020d09b684df40d7e138d093c81ac40d6e06c30356822ac266e06d302a58090c047e06c509688021c0dae02a30363829ac16a206cb033ac49f40d9902a3836a81b140d6206b7036181ab4271a08ab09c284db40d9e13370369807ac18f602cd052c81b34152e06c900c1c060c205d008789b684df40d7e138d093c84cdc0da6024303628021c047e054b01f081ac40d6e06c30356822ac0fea06030597842a426e2089903ef821040aaa0ac109a7831bc17bd020d899b81b4c26da137d035f84e3424f200cd01f081ac40d6e06c30356822ac270a06cf09198345c0d561295094081b54271e13930422819cc041a02d1016083b2c06ae037909c884a0c165e06d68106c4e4c0ce6136d036781ab40d6e138d09be81afc252a1233035881b0c20ce0069002f82114271e1337036980f84250206d5013d849e4019a08ab09c28345c0d560c7b033a80d5c1d9602a3010681b5c165e0f1b0540848641a790b2f83fa8152c0edb023f0522408360da606d5013d803340d5606c1035a80834165e08b103b68343404660a1d814480a72041b06d3035b81ac40d5a06c301068079c16ee06cb07b68399a06af002d01ab826320ceb136d036781ab40d6e138d09be81afc252a1233035881b0c2726106700348017c108a138f01f084a040daa13370369849e4019a08ab09c281fd40d5606c1035a80de4143a128703668152c047e02390119829140b0a06d707ba84e441cce01ff068680bc605e202e48339c4db40d9e06ad035b84e3426fa06bf094a848cc0d6206c30833801a400be138f099b81b4c07c21281036a809ec24f208ab09c281fd40d5606c1035a82cc40cea0df1033981b5c1e3e02f1016884d5c06f20a1d094381b340472023306868400226af06d501ac80d440d960e7700f384d5a1e3f138f09be81afc271a03e109b681b3c252a1281036a84cdc0da61279006681ac40d6e06c30356822ac270a139101ac80d4c0d9607770948832f41e3e06c489c9c4e3c26fa06bf09c680f8426da06cf094a84a040daa0753099b81b4c04f61279006681c2c0d6206b7036181ab41156138503fa848cc1a2e06ab035a84e4c0d8d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xbfb00c5807641c35019389be81afc271a07f5099b84db40d9e1385093c8021c0d7a008b040581ee407c20a7d0369808340daa035904a6824640b2206b1035b81b0c0d5a08ab015181324072e1295039e848f40fca0845077d81b1c1c8201930973846720c63035903dc81fd40ce2088702c482b040b0a03a9077d416260fea03b3076f4100626fa) (ReplayFast.packedGroup 1 0x62e0b2206b1035b81b0c0d5a08ab015181324072e1295091e816a424660d1705608064c0b0a082d060a835840d92))))
def a0 : List (Nat × Nat) := [(12,0xf807003241700b605a82a414009904001fc0fa05501b00a4042011), (67,0x1e20d005b02a406c035), (69,0x1e20d406802d8152036), (193,0x16007001fc0fa06102e013c09a020), (197,0x7c03d41e20e807003541a00c105c02d816a0b305802b81520a404c82000fe07903a01c00c204001b00bc052018), (201,0x3c41da0d005b02a414e036), (207,0x7f02fc16c0b3057024411e087), (262,0x1fa0f106802d8152036), (337,0x1a00b605a82cc160099044010006c010), (376,0xbc83f810007f03d01d80dc05e), (427,0x155013209504500d402a00a), (441,0x1f80e004802000fa07403081700b00500180080022008), (512,0x3f81e20d005f82d8152036), (612,0xf8079035416c0b505982c01520a004c82000e806102000d8052011), (672,0x4001e40f107703a41a00c205802a4144070), (708,0x3c81e20ee074830817c0af054828805c029), (792,0x7903c41c80d5068030817c0b805a82cc15e0a9051026412408a03800d0066029), (795,0xaa817909402400d005001c00c00520240100044014008), (825,0x78833416c0b505480d806a021), (826,0x3e01c00d606803241820b603f81e40e006902a80d8052020), (950,0xff07883b01d00d005801e40d2029), (1294,0x17807c02000fe07903a01a00ce038), (1355,0x5540bc82400d005001c00c00520240100044014008), (1431,0x7f83c41d80d005481e40d2029), (2475,0x17c07e02d816a09904a82000fe07403080d803c01c)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x875010e82e220033008b036b806840546008709be81afc271a03e109b6849e40d6206b7036181ab411561385036784cdc0da61233068b81aac250206d5000c81b1403a20243094881b2c092a070b006681d4c04f60401063e81b1c053e02a509838122417360139039e826341bda067307384125626da06cf09c68022c0dae137d035f84cdc0da60019036284a440d96008701f0849e40d6206b7036181ab4115607f5035e81ee4101608bf01ac82cc414fa057d048c82a4c0b220def033283db417620ec303d88198c1e590401806683aba076b02d1063e4006626fa06bf09c680f84250206d5004581b5c034202a3004384db424f206b1035b81b0c0d5a08ab09c281b3c266e06d3023b81204091e06c9036381abc0402073d00c981b2c1a7a0b5908ea80b3400320c7b035e4064e0d5e073d036a81b3c09a6019307dd836ac03ae11d480c9c1b540ede06cf00f581af40e1600cd063d81d4c04f60ab7016683ae40431008b80d080a8c010e137d035f84e3407c2136d093c84cdc0da607f5035b81ac40d5a06c303018022c03260401024a8151c09920477024081b240d8e06f901da815dc19be0b3303f181f6c07ea03f9056081aec00fe130882bbc1b1c09a606bf093c81cf407c206b1035b81b0c0d5a08ab0367848cc1a2e06ab094a80e3415ea11d508ce80af403a201c1074a8105418f606cd021181af41276085b075282a4a09930547024a84db426fa06bf09c6849e40802073d01518068403260603004380f840d6206b7036181ab411561385036784cdc0da607f509198345c0d5606c500e88090c09920471073282e6c0d92077702a5815dc252a0af508b580874028606cd083b804e4098704c301b4818a609320ac482bbc1aac0d5a06b109198345c054601a100c984e340d6e06c3045581fd4266e06d309b684df40d7e06030200812540a8e04c905cd8263424f206c5012184e140d9e0b53035e8033426bd054b87548396a0993127903628090c0e7a06cf0358848cc1a2e06ab035b81ab40d8604c903634151e054601a100c984df40d7e138d01f081fd40d6206ad036a833b4101e128102a0c1eac071a09fc8264c074407c201eb03b784754166e13690565826340fb607e1097341256080201a1004384db426fa06bf09c6849e40d6206b7036181ab411561385099b81b4c0fea12bf01cb8123c08fa0489031481b5416a606c903638062c26f5040180d080a8c010e136d09be81afc271a127909c281b3c266e06d303fa81ac424660d17035581ab40d5e1307095f80e5c091e047d036381b5416a606c5036481af403a202430066809ec226501a1804384db40d9e049500d081aba0547008709b684df40d7e138d093c81ac40d6e06c30356822ac270a1233068b81aac163e123d03628123c0d5d019389b681b3c266e0d3d09be81afc0c06008709c6849e40da607f500c9811dc0902048f036481b1c0d5e073d01da81b5423aa0df1015140ed60d5e137d035f84e3407c2136d093c84e14266e06d303fa84b4419da080f056b808fc0cee03b383b583aac0d7502a3836584cdc0da606bd013f84db426fa06bf09c6849e4019a070b035781cf40d9e06c700f2834f407c206b1035b81b0c0d5a08ab09c281fd424660d17035581d4c23aa076f095682b2c156e0fa703ed81f8406ae11fa80c9c4db40d9e1337069e81b2c26fa06bf030184e3424f21385036981fd40d621233068b81aac0d5a06c501218064c0d7a080b05a98216c16c2129501cb80e0c071a03f1035d81abc0e6e0cd50838808360d8e019b871981b520327136d09be81afc271a1279099b81b4c0d8a02430367834f40d96008709c281ac424660d1703558033404fe0ebb014c81b1c054a0471086681b220117008709b684df40d7e138d093c84e140d9e1337036981fd40d621233068b81aac0a96054702bf81b1425a201d109b98066c0daa008b03658079c249e06c90866808a4054a020f07f3837d4031700cd035e4022e010e057f096881b5426da06cf02a381b140336137d035f84dcc266e06d300e884e3424f203b502a581ac40d6e06c30356822ac270a1233068b81aac0116073303f08202c0d7a070b0066809ec1ce2119b05ee4022e010e136d03678151c0d8a019b09be81afc26e613370369807440afe12d109c6849e4076603b502a58180c07c206b1035b81b0c0d5a08ab09c281fd424660d17035582d8419be06bb094a80e5c070613830357811c417360ff70364847fc0eee098d00a1845ac1fda0aa503664021e26fa06bf09c680f8426da1279035881adc0d8606ad045581fd4010e06bd04058022c06b2091902c8816a403160603050b8216c2696054107784062e271a137d035f81fd4266e136d036784e1424f20087035e8022c101607b901f0829f40da6020d036a80d64129a091902c881ac40d6e06c30356822ac054604c901c680e0c072e1295039e848f40dae018b03808200408020ac100c981f9c0dfe063508ea81b1c0aee0199053581b120aef0013010e815da0c6b06b7035881ab40d8601d100e0807640d8a063185af81b320aef06d5036780dcc042201f102b8c49641ced0401804381af426fa06bf040581ee4271a03e10045829f40316080103808100410b606d703fa84cdc26da06cf09c2849e40da6020d036a80d64129a091902c881ac40d6e06c30356822ac054604c901c680e0c072e1295039e848f424660d1703558152c0a8e0577036281f9c03a20199082f81bfc03e20013073b80874088f125901084062e010e06bd09be81afc0802085b036b84e340fea133709b681b3c270a127900458202c0f7203e1053e81b4c041a06d501ac8253412320591035881adc0d8606ad045580a8c0992038d01c180e5c252a123d02d4848cc1a2e06ab08a683e240f4a0665031881aec031605470570815c40d8a01d100cc83fdc1c361383010e81b24088e0211089e83d9a031706bb09be81afc271a07f5099b84db40d9e1385093c8021c0d7a008b040581ee407c20a7d0369808340daa035904a68062c1231) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2490501819ec00fe10df03644125626da06cf015184df40d7e138d000c80e5c0d5e1279039e84a5407c206c705d280874011606d700d08021c266e06d300f58475403a206c50817811dc0d9103e189b684df40d7e138d093c80064072e06af039e81b3c252a008b036b80684010e1337036981ac424660d17035581ab409020471036281b2403a2) (ReplayFast.packedGroup 1 0x1fe0d96129703668210c25a20ced04078183c201a070b0066808fc0ed6057f02ba8098414020c9102d180a740122))))
def a1 : List (Nat × Nat) := [(12,0xf105b02a4140036), (63,0xbc05c02500fd07c03c41a20c206082d81600a9051028413c09c04c824811408003f81f00f205602a014009a04001b00c0052008), (67,0xf106802d8152036), (69,0xff07882d8152036), (197,0x16c0b403c80e406c029), (201,0x1f80e006a83241700b6050026412008804001e40bc05002680d8052008), (205,0x3fc19a0c105d02d813c09c04902280f8036), (208,0xf105b02a40a2036), (262,0x3fc1820ba05b027813809204501f0098036), (337,0xf105b02a406c009), (473,0xb60570240100071034014009e04d01f00d8022008), (474,0x17d07c01f40f20680308160070035), (496,0xf106682d8152036), (512,0x1f80f803e81e40d006102c013406a029), (547,0x5a70b0038016c09e04001fc0c205802800e806c020), (586,0xf105b02a40fa036), (609,0xde06d835c1aa099043813c092047), (672,0x7f83f41e20d506082fc1780a104c824811407c), (677,0x4001fe0da06082e016009c04c8248114040), (696,0xb604f02700fe06102f80e806c01c), (788,0xde06d83601ae0d504b013c092047), (792,0x1d00d806a83401920c205b02881320920450158090036), (794,0xe806a834016c09903c81840b2036)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x87b01ac810e412760e1d0211834ec155a0c5b079081e640aea0577013e816a416e208b1050b81754146d0577825582acc0951057583df83c84155a05a706f983fcc18a20825024ac285c146d03bb836281adc0d6206ad036181b54108605fb04088125417820a3301dd81b340d9601d700ec8169c03420a01062881acc04260a29043d83514084605b905c0810e2092b06d50408817ec108606b7035881ab40d860315018881afc0ff20b5b052581554141a05dd06ea839840bce0c5105ae840c420c102e7800c81ae405c206af039e81ac424660d17035581ab415d20087036b80744092a0ba508ea80874012a06d505618210c0bf606bd01f880c541a8602e7092440fc6003206af00e881ae4048606b109198345c0d5606ad057481cf4174a0573036a80254158606bd0408805640d7e027b03fc833b40706038d01f8827f41c6606cb0264833520ae706b9039e81ac424660d17035581ab415d206b302a3c0354202104c983fc81b54102205fb042181adc0d6206ad036180e0c071a106104fe843bc149606cb00f7835dc16b50495817081abc0df20019035c81cf40d621233068b81aac0d5a0ae9004381b5c032a00750926801b40d7e06b303fc82d4c0d7a029d0561811dc012a06c901f0c00541d7e1141085381aea05c30087036b80654003206b90358848cc1a2e06ab035b81ab40d8607fb0247811f4091206c503648074404860b1f0590808a4028a014701528058c058a03e100f581dbc18020b1704c683e1405c20793063d81af40f7e0429093981cec00de0f05004681acc0d960727043e82a1414f50429800c81ae40d621233068b81aac0d5a06bf05a98202c0c0609370359848240d7503e1835681aac0d621233068b800640d720b1f0121807440daa084302fd80b8407c206bf013d8203c22a2039701c881acc13fa10ef006a8012c0d9601ef06fe8402207c306b9092380c5407770a65051980b9e034206ca8170c17ec108606ad035581ac424660d17000c81ae4163e024300e881adc0d860f85013d8491c24e6073b0037820441a02008d0359826340e520727043e849441b5e12bd053d80a8e19220dd4813dc00640d7206b109198345c0d5606ad035f84ad4250206bb07bf82c2a010f0195000c81ae40d621233068b81aac0d5a02fb004381abc091e047d036281b2403a20243058f808041642106301148051c054a06cb05218086403d601ef036a8210c022201a1035e8491c019a06bf082d841b20343081102d383752022306af07c281ab40d5606b109198345c003206b9058f81fec0d6e06c303038183c0d7e0ab9039d801bc1a02008d035983e04131a0711043e84ada010f02fb00ca800640d7206b109198345c0d5606ad057481cf4010e07fb0247811f40d8a06c900e88090c04020b2101148051c148602190561801d400da01eb035e81afc0d6606d501eb82d5a010f0195000c81ae40d621233068b81aac0d5a0087003a8493400da06bf03598068403d6076f008881b14053a01d1012184a440d7a06cb01ac80f5c04f60f8104c582cdc051712890612409ee010e006d0359801d40d7e07f9092680064032a0111014e81af4117e057302bc815f40c2a03d709408202c16620df1036284a440d9606b90121807440342076f00f5801a400be06b109198345c0d5606ad057480bec0d8206b5035b81b0c0dbe0ead04c681b240f7e0cc90450811c414fa0eb109b481ff40d9a010507b682d540ef207b103f383914077607c705b881d6408520a1b068680a2c16e5011180d081dbc03d60087003681acc00ea06bf00348017c249a06f9000c81ae40e7a06b109198345c0d5606ad057480bec032a06b5035b81b0c088204770240821ec0d920201008881b2c16fa06bd0385803340ea6027b015181b7c000a098d000a83c84012a00c100ac8278c011e00bd00aa82c6c0ece0747003c8343a0547006d035981ac40d5a06c3035b821ec249a0075035f82df40d7a04d3037c848cc1a2e06ab057483e04131606e10112807040d9a0369021283a542449022580f583844043206e7011283b2a022306f900e482d641c22021d008883ff203430087003a81afc0ff2006d0359849340df20019035c81cf40d621233068b81aac0d5a0ae9017d806540daa084305ab82d3416ba060f07bf80f5c0d7a029d023b806840d9206cb069e8080403ca027f010c84a3c043a02a9011f800541d7e0a6105ad84504000a06bb036680efc053f0f3d04c540a760d72073d0358848cc1a2e06ab035682ba40d8a01d1012182b0c03bf009500a3842fa03430075035f849340daa0b5d03078210c101e0a0102f5801b40d6607f905ab80f5c0d7a111f05a6801a400be0019035c81cf40d621233068b81aac0d5a0ae9017d81b040d6a06b703618110408ee06c90100806841d7e0015035d8001407e60f8100ef82d6c106a0559050780a560bb201ed8280833da03bf04d3035881ab40d8606b7043d84934003206b9091581054244d01a1804a80b9c116e023f011c808cc16b610cb0048c3dd405c50087800c81ae40e7a06b109198345c0d5606ad057480bec032a06c1035a81adc0d860ba5010e8025405ce01430519829640d9606cd003f811dc097e06c90100821d4042601d700f5807bc03be01ed036a8210c010e08b7011f808e404660295004581fe4101e060f05ad828041baa0f750427817a40b4602e501708221c219600e3035d4022e0d621233068b81aac0d5a115b035f4021e0daa0843035981b2c0d621233068b800640d7206ab035682ba40e7a0ba5007c81be40d7a081101ac8169c1be605d90254826340c0e060f020a8450c0d7e0ab9086082724118a074b06858037c1a25007f835c81cf40d621233068b81aac0d5a0ae90362807440486100705de82b0c208e06d504c681af41efe0d70800cc1adc0d6206ad036181fd4266e06d309b681b3c26fa06bf09c284e3424f20087015180684011606d7000c84a54072e038301c681abc0e7a03e1036382e9404c6021d004a80a7c092a0a33052c801fc0da9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6bb003c83e04259e06cb04c5817ec1086021d036282f04011606cd03fc8203c1276042505ad828040f0a05e5021cc177c16d9042386db810560dce0eca81ddc1ac424660d17000c81ae40d5606ad035782ba40e7a0ba5015e80564043a06c5037c81adc0d8603bb0183807ac0ede11d506db82f041466015500eb807640d9a06cb00a781acc082a) (ReplayFast.packedGroup 1 0xaf305e705ae833b40aeb0ae70359410960d5e06f90358848cc1a2e0019035c81aac0d5a0ae9039e82e940e16009500668023c116e023f015e849841912))))
def a2 : List (Nat × Nat) := [(12,0x7882d8152036), (63,0x58029012807003541900b605401e40c205002680d8040011), (67,0xf1070034416c07f03c818409a036), (69,0x1800b604802000c204d01b00d4052011), (72,0x17e07f03c41de08003f81e80bc03e), (136,0x4a02020fd078838019c0b604001fc0d006102480d8042010), (208,0x8003f41d80d505a81840ba04d), (239,0x554094832012006802c014009a0490180044014008), (246,0x8003f41e80ec06e835417e0bc04f024811407c), (274,0x70033016808003e81e40c205e02c014009e04d01a80a4018005), (317,0x4a01fe0fd07882d8140079034010006c008), (325,0x19a0c806082e016c0b5050026412808703f81e40d004902000d8030011), (330,0x4001fa0f4076035417e0bc04f024811407c), (334,0x32016c0a804801e40c205002680d806a011), (335,0x55406b832414c0990470228014006), (337,0x10007e83b017807903a81840ba04d), (368,0xf1070034416c09103c818409a036), (371,0xf1070034416c0790308134092036), (477,0x7f83c41d00e006602d816a09003c81840a004f026812006c020), (496,0xaa811007f83c41820b60500240114050027810006c0300088030014008), (504,0x7f83c416c09003e01e40c204d024810006c020), (522,0x9a02d00fa07902280d4052005), (529,0x14c09a033016807d03c81840a004d01a80a4018005), (530,0xff07883a01c00c405b024010007c03c818409e04d02400d806a020), (532,0x4a01fe0f105b02d41600a003c8124080036), (540,0xff07d83bc1bc0d706a831812c056), (586,0x3fc1f40f207883b01d60e406503081540a2), (612,0xa603fc1e20cc064830416c0b505082640f8061026812406c011), (675,0x55408882a013007903401600600290100064014008), (697,0x2220b605402600f206802c00d8040011), (698,0x2300b605082600f206101c00d8028008), (699,0x7e03d01c00d806b83541980c404e02500b8054), (700,0x8c03fc1fa0fb07883bc1820b605801e40c204001c00d8028008)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2390149818740c1e0621030181b540dae0201017780d840e7a006d06218405c00a6004903c9800f407ae0c8504c681b2c0767070d097e40d860d6e06ad035881b0c113a0019035c848cc1a2e06ab062682cec167a0885070881ddc131a06bb091181e340e1a0107039b8473c087502ef844e80d84189a0b3b017740d8615ca089d039e801b41886101703c980bbe15220e108149c00640d7206ab035681ac424660d170572803540442021d035b81b0c113a0293035d82cf40e7a006d062181f940f2605810172c26340e1a11ce8149c2b940442021d0841809141442006d0903408e6003206b9035581ab40d621233068b82b9401aa06bf0188808fc0ed6106b00e481aec0dae01c18301824da006b06bf03fc8017c003206b90358848cc1a2e06ab036081ad40d6e06ad036184a54072e038701c880e7c0d660e7900eb8035415ca097504c3825e413060915036c8024c043e02210114808ac15ce004b01dd82274038201eb001a81b5c0c0601b90119808fc0e7e100e8119c00640d7206b109198345c0d5606ad052282d6c048a055d0117c420c0d7501b983ef81f94232e06e704c680d8423f1003583b7807ac060e06b7035681ac40d860019035c81aac24660d17035982b94045203bb044e8075c01aa021f002580bbc059a022f011580884043a027103fc8017c040201c901d98091404860239011983cfc03720035013c80a4c0d960a4508ee81b9c232d0035800c81ae40d6600d5035581ab40d621233068b82b94043e004b016681b040d6a02b3045881c940eaa0d0d0578800d41f0206cd088284c540d950293800c81ae40466023901218091404020307035b81ab40d6206c3044e8017c24660d17035581b040d6a0293013c81b2c229211dd036681b9c00360035054583434214202b187ba80b9203730233011c8090c048a020100f580c1c0d621233068b81aac0d8206b5035b81ab40d860721070a83ffc05260273013c80abc05620c9d04f781b2c0dba0bdf08a482604214a06cd09aa806e207670307000c81ae40d5606ad0358848cc1a2e0ae5006a8420c10ba06bb037883e041316070d037380c94011a0a8b039e8371203830019035c81aac0d5a06b109198345c0d7e0397035982b94252a038701c880e7c03ae0093011480eec05520271006a8202c00be06b7036181b541086060f00e081b5c05f601c9079f82bfc048a0a07014c80766192205dc80e4c08fc0e7e076b064b407060d7e06d503078202c0ff2005f000c81ae40d6e06b1035681b0c13fa0a3b04fd845540d960311011f8053e19220a408049c202c0ff2005f035b81ac40d5a06c3043a82c5c0dae06d5051d827f4062210150365401a60d7a06bf040581fe400be0019035c81ac424660d17035581adc0d5a06c3035782ba40e7a0069010e8050c02b203bb004984a54084a02e701eb80e0c071a029700a7821d423aa06d7036a828ec0c060b61067180c440765014f835881ab40d8606b7043d81af407ae080b002f8070403ae01c900ec81b340d96063501ac814fc0a860a4d09b2834ec03d6076f081782ea415360f210209822840dae0155070e82dc4173a014f024a40a5e00be0019035c80914047e0f3f036a82c5c0c6a0297069e41096252a015900578025400aa021d000c81ae40d5e073d0358848cc1a2e06ab035682ba40ff2005f030e80e6c0d6601d7006a82b9c009605730122808fc1d6a1147054e822640e6a06d507ba80c1c03d6119d010d805540dce020100b483e040dae06f1065f80fe6011e0883035d4024e00d20159002a80874003206b9035781cf40d621233068b81aac0d5a0ae9035f8202c0ff2005f0049849dc0c3a06b302058102403ae00d500368012c227600490122808fc1d6a1147054e822640e6a06d507ba80c1c03d6119d010d805540dce020100b483e040dae06f1066080fe4223206ba8049c00640d7206b109198345c0d5606ad035782ba4028603bb010e81afc012602e681ddc1ac424660d17035581ab420fa06c48173c00640d7206af039e81ac424660d17035581ab415d2005f03598075c00da057308ea80656048a023f00c9c3cfc0da900938358848cc1a2e0019035c81aac0d5a06af057481afc0ff206b70361822fc07ae0b53043d8183c0c4206d7036a8080416b201930365401a6003206b9035781cf40d621233068b81aac0d5a0ae9035f8202c0ff206b703618478c002a124d00368001407c206b307c081b5c24ee08bf01eb824fc228602fb01008183c0daa01eb0034821ec1f760b2b036581b3416b2122901548024c197900698358848cc1a2e06ab035682ba4215a06c4802fc00640d7206b109198345c0d5606ad00ca8017c08f2048b0248814c40d9206c503578074404860b1f039e81be4053a0b21035e8050c1e160c410036849dc0d65005f80ca800640d7206b109198345c0d5606b503568021c0dae02e1035782ba40e7a06f9017381b1408820477024081b24077600750926801b400be0069035f81acc0ff20603045f81af40e1600cd0212807ac0ede075301f0802540182015904f1815f4011e11d700aa82c6c0e2a076703a38438c1a1d03e1835f800640d7206af039e81ac424660d17035581ab415d203e082bec030402b204228212c00640d7206bf030181fe4117e06bd038581abc0df2073d0358848cc1a2e06ab035682ba40daa0843095a82d740d7603f9075f84c24012a0079045b83e04047e12cf02bc81b2a077706c5035781be4003206b9039e81ac424660d17035581ab415d206b7036182e94043a0095006080564057a03bb035e81c2c019a08b70047808fc24c20c89035d801e41f02098b037084b3c0d960423021283a2c139206b301ae821ec09a60579018a8456c17820e5905d7415e60bf60843035f81fe4101e0ced063382d6a084b06af037c81ac424660d17000c81ae40d5606ad057481cf4174a070b004a80334011e08b7011f80af424c20c89035d801e41f0212cf0365817ec10860055036281b9c24460425018a81afc0ff2080f05ad815e41401) (ReplayFast.packedGroup 2 0x6b308f0849dc117e03d7036581884165601e50029c229c0d99003d835b81ab40d6206c3044e800d40d7e080b03fc800640d7202a9001e81acc23c208bf01eb82d4c127e06cb030781884165606d7036a81b3404f20f1c801ec0884043e021d013881adc0d5a06b1036182274006a06bf040581fe400be0019035c848cc1a2e06ab00eb8035415ca))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x737038681aac0d5a06b109198345c15ca076f097e81d340d9608f3082840bbe0c3a060f03108180c0daa06d70154c07ac12c10293835b81ab40d6206c3044e81afc0ff2) (ReplayFast.packedGroup 0 0x6c3))))
def a3 : List (Nat × Nat) := [(26,0xf105b02d414209103c81840a004f026810006c00c), (30,0x2c20f106482d816a09103c81840a004f026810006c00c), (41,0x5801c00d605b02000c205c02a814009e036), (47,0x3c41a20b603c818409a036), (52,0x7882d8120079030814009e04d02000d806800c), (73,0xb003c41c00c105b02d413c09c03c81840b0050027813406c020), (167,0xfd07c03d41c008003c81a00c20550280134070020), (201,0x7883a01a00c105b01f00e0036), (202,0xf1068030416c07c03c81a406c029), (220,0xaa814c07883b41920b504502200b8050026805401800a), (224,0x3fc1e20c105e02bc140040), (228,0x17004001fc0f2071028013c09a029), (236,0x8003f41f40ec05e01f00f2075), (279,0x2aa04a016c0ae05402280f206801b00a403200a), (281,0x12808003fc1e20ec068032416c0b003c81c006c019), (284,0x2e00f105e02d814007903881840a004f026810006c019), (329,0x2c00f106482d816a0a004881840a004f026810006c018), (331,0x16007883801820b604c81e40d2061028013406c020), (340,0x2c00e004001fc0fa06102c014009e04d), (344,0x17e07f03c41de08003f81e80ec05e), (370,0x2aa04a01e20e9064822810803801800a4014008), (371,0x4441e20e006082d813009003c818409a036), (375,0x5802020f106082d80c2058028013c09a036), (432,0x3401980c906302d815008803e81e40a004d01d80d805e02a0148064018005), (473,0x2aa033011407d02a814009a02900c8028010005), (477,0x5201900b603c81840a004f02680d8052008), (496,0x4401fe0f105b0280120050027810006c00c), (508,0x12e09402d815c0a803700e006c030014809801c008), (700,0x3fc1fa0f106a832416c09903e01c0080036)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6ad036281ac424660d17000c81ae40d5601db05728061404860b2100a3848240d7607ef00eb81b54108600d5042e805f40452005f035b81b0c0d7e02a101778203c0e46073f001a8160c1e7e0a35094e8157c1f3606d707c0807bc04020ead008c81bb40436136102938490a03af06ad036281ac424660d17000c81ae40d5601db05728061404860b2100a3848240d7602a501148017c01aa01eb00eb802b405420723039f800d4146a129d063e81b5c1f0206a9075640a86030a0019035c8090c0d5606ad0358848cc1a2e0ae5006a82b0c011a0727001a4075e0292014700a2808a4048600d5039d801bc12460b9108048199c118500ad800c81ae40d8a0243035581ab40d621233068b82b9401aa01d7005680eec028e02c50930800d40e46093c80ebc1afc003206b9035581ab40d621233068b82b9403ae06af039e80a7400da11d5035e84d3404e7039b093b402b60d7e01eb00eb802b4252a039f0107402b60d9206bf03fc800640d7206c5012181aac0d5a06b109198345c15ca00d500eb8017c0d6e06c300e881cfc04e600ad0823848242012028900a281aec0f9e0db104ab821f41ebd00ad835581ac424660d17000c81ae40d5a0ae503628090c03ae00d5039f841240ff206b703618025c01660147015f804e423ea0c61091884984021206cb07c0826340d7a1179037781bcc0dea07930405821f414aa0f5f002581c54161206bb0702802b40dae06030544409ce003206b903628090c0e7e076f035581ac424660d17035682b9403ae00d50824809840d7e07f9036081ad40fa207e502bd80a24012e0147015080afc027211f50630848c424c2075f008281b2c1f02098d035e80d7c0de608bf062e83d7c0096004d07ac82c2400ca0d19013981aec048f024704f540a26003206b9012181aac0d5a06b109198345c15ca00d50904821741a0206bb051e801f41f0101d1800c81ae40d8a0243035581ab40d621233068b82b9401aa01d701448210c03a206d5094e831ec1f02029b815f80b1422e90289836481afc226e06d701498183c051206d48149c00640d7206c5012181afc0ff206ab035681ac424660d1705728075c00be058307ba8157c0d76108300598051c057e013908fa8041c1f02007903778457c223e0b5d0205849840523080b035e40a2603d606c900eb8017c003206b7035881ab40d86061d030a8183c0432020f089e801b41ba2028902af8255c051f106909bb40a260ede06b903628090c0d5606ad0358848cc1a2e0ae5006a81aec0e6e108300598051c054202bf009c847d405360107016a83e04056e00790377809f60e320d4680e8c00640d7206c501218035403ae06c9035f81fe400be06b109198345c0d5606ad03f28210c0daa01eb00e8818740c2a060302b680864041e06d7089e801b41f3e106901a382c241316032f035d801e40e6e1083005980a84057e0d47014d81c64047f02d507ff40746108606d500f5821040fca07df000c81ae40d8a0243035581ab40d621233068b82b9401aa01d7036481af40d7e080b03fc8017c117e0c5d0205807440d76073708f48420c04e6027d013c8025c01660147015080afc0d96013908fa80a6c0ec20107008483e04131a06f3037a81bbc22f2077b07af8012c009a03cf01a3801940ffa07b3068c808fc02360e450148809160d9a05bb0147408fe223e0d4708af81c6405a60ffe80e8c157c12ae032d044c801b40a9a082901078086c04120462801ac1af40d7e080b03fc8017c003206b90358848cc1a2e06ab036081ad40d5a0069001a800f40d8a01d1012182c7c1642026b01148051c05d602a500b180b1405de0429045f831740816040901eb81b5c0d660f7f017d80804223e01c9090483bd41542021b035d80a2400b6006501f9805a410861197036a83ffc047301050686405a60dae0019035c81b14048606ab036081ad40d6206ad0575816040b060a1f02a683dd41efa07570171845941a1a0795067b81b52007b0035035f8202c0ff2005f000c81ae40d621233068b81aac0d6e06ad036182274007a029300eb8035405de08bf01eb8091402d20307017d80c440daa06d7067383cfa02d306ad035581ac424660d17000c81ae400be06bf03fc800d40d6e06c3044e800f4052601d7006a80bbc117e080b01eb8091408160ae501b0808e40ede0169011f841ac0cba0277859e81aea048b0ae503f2828241d2e0f9f039e845041fd2005500ac806e400910169801a800f40d7e07f901498202c03ae02ef020580f5c06c2023903b783174117e0019035c81aac0d5a06b109198345c15ca00d5035b81b0c113a005f036081ad416b60aeb02c083dd41efa0245052a81ddc131a070d0212805a40782032706e981ecc0d76073708f48420c18920273013b802cc02ee06cb0266814f40bde0209036b815a41c8a021b00b68447c1556075b03808016c00ca0e5080b4c00640d7206ab035681ac424660d1705728035403ae005f084f837341fc2073d02b983fa40436008d00b4810f602b601548212c00640d7206ab035681ac424660d1704c681c340d7e07f9020582b9403ae06b703618227400be0425084f837341e920fe1097e815cc0f2a1207036581aec09ca111a8212c149c0d5606ad0358848cc1a2e098d035b81b0c0eee06b90572803540782078d035d81cdc21060c4900ad81b2c09d60db706008488c08790239835f8202c052601d7017780f5c0ff2040b062e800640d7200d5035b81ab40d6206c3044e8017c24660d17035581b54108604250648816940b1e043b014c847a4055606bb011c81106110e0b5a821dc0914047e0f3e8212c1b540d6206ad0474817640ffe04f90434837a40f6606d707f0844ba07af01eb00f7807940daa0e09036540d8603ae0f5d000c81ae40d5606ad0358848cc1a2e0ae5006a81adc0d86089d002f81b040d6a0219010781c1c0402006d07cf83f8400ca06d7062682cec167a079503d9839dc0eee098d035d8263c0f1a097704c482a6406c206d5051d808fc20dd0361838980d840d71) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x73d082e4075e0d8a0185000c81ae4048601db035581ab40d621233068b82b941642005f00a3848240d7607ef00eb80c1c05f60311036a828d40dad01d7800c81ae401aa06c5012181aac0d5a06b109198345c15ca01db00c282c84028e0aa100a180524028a005f035b81b0c03ae073b0037840f420120d0100778478c1186098d043e8474203af) (ReplayFast.packedGroup 1 0x1ef818b800640d7206c501218076c0d5606ad0358848cc1a2e0ae5006a8482410ba027b035d84a5416c20a350954812240d5e))))
def a4 : List (Nat × Nat) := [(26,0x3c416c079030814009e04d02000d806800c), (30,0xf106482d816a09103c81840a004f026810006c00c), (86,0x2c00fc078832016c08003e81e40c2050026810006c019), (180,0x5f82000fe07c03c41d80d006402fc1780b6058027812208003c81c00cc05e01f00d803c01c), (232,0xb003c41900b6050024410007903801840a004e026810006c019), (235,0xf106402d80f2061027813406c019), (247,0x2500ff07e83c419a0c806082f016c0b004081e40e0061028010006c019), (284,0x3f81f40f6066026812408a042011007803800a), (287,0x2f80fc04001fc0fa077030817c09a03c), (290,0x17607f82d80fc07703901980ac036), (291,0x11503901c40de066032010805e022), (313,0x7883841820b605a8264080036), (315,0x68030816c0a2050024812208a04400d805c010), (318,0x9702b80fe03d01800bc04c00e), (324,0x9403c419e0b605802a812207902480d8060019), (327,0x1dc0de068033c16c091046822409c036), (328,0xc105e82d806c034), (329,0x8003c41d80cf06402d814007f03c81c00c2050026810006c019), (333,0x5f41900a803401600a004901c00a4010007), (491,0x10007882f016c0b5030817409a036), (541,0x3f41e20d006081e40d2029), (542,0x9483300d805c028013409400c), (544,0x4001e40f107603901920c205802bc144070)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e5009981524025a0131035681aac0d621233068b82c7c0916048f0218810b40d5e073d003682bd40df20e3908ce8087400aa120d036a828fc042e0f81061981b34040e0203035e81b5c1252003907cc40cb60ff20019035c80904048606d3030a824140d8e01e502a4804b4026206ad035581ac424660d17058f8016c0b020735019681abc0e7a0c6c8196c1aac0d5a06b109198345c003206b9058f804c40ff20241012181b4c0c2a090503638152414ae06d501d9826341f02058103f281f7c0d6e06c308168016c03ca0133044e805d401ae02d507d680e7c098e042f036680b8e1146021f07d7406160c2a059d01ec8307202eb06b7035681ac40d86089d09198345c0d5606df04c68061423a2017480c2c061400b601d3000c81ae40d5606ad0358848cc1a2e0ae5039e818b4000a02e3004684044115d02e38328800640d72073d03fd8090c025a054903698295c0c2a0905057f81b54255e06c7039a807ac16710175835581ab40d621233068b81b7c131a0793037181adc0d86089d03fd8061400b60019035c80d140692038706e9805d40486024102a480b8c0da60f33030a80cae08c2089880bac1aac0d5a06b109198345c0ff606b70361822740dbe098d03c980d241ba6034501c880e1c1692011900c28016c03a60019035c82b941616085d035d801f40de208d900258087c028a0175009e8044c0656068f039f832b41c5a08d1038881b5c0d7a0a19030180fd40aba080b053f81034078e06cb01e581f44181610b1036a40cae0d7607fb00c28016c065606d3030a8241415fe054503638210c155206d508d481b5a065706bb00c28016c03a60875036b8180c046603f50192c157415790139835b81ab40d6206c3009c8227424660d17000c81ae40d561209035d8090c0ff60185002d8074c1f02098b068080c940e46073d06e0807bc0d8e03970962800d2027306ad0358848cc1a2e0019035c81aac241206bb012181fec030a005b00e982b9403ae06c70422804e41f02070d0680846340e7a01ef098380e7c24de0875054381b5a027307fb00c28016c03a60019035c81aac0d5a06b109198345c15ca06b7036181b7c0232015d04c6804e410fa039709838050c0e7a0c29004640bae0d6206c3035681adc02ba087d0355848cc1a2e06df04c681e4c023207fb00c28016c03a60019035c82b9405d606bb019581854072e11d1085180f940c56062f047582ccc0fc608768195c0614003206b9035f81cec0656013909288052417a606d48195c00640d7206bf039d81fec030a024107ce8295c155206d5036b80c3c17a60227090e8431a05d706ab035681ac424660d17036f826340f2607fb00c28016c03a60019035c82b940d6e06c3039b82c2c241200790120808d404760f9d0047847bc14ae0727035e81b5407ba1305017581afc17a611cd011382c8c1d660ac68175c1af407ba07fb052b81b540d6206c3035681adc10fa0793000c81ae40d561233068b82b940c2a039708e8847c4260611d30842405760d5606ad0358848cc1a2e06df04c6804640dc607fb00c28016c03a60019035c82b9400e60243012083e740da60a57036a80b8c0d760737003c80034011e11ef080c81c5c0e4e06bd001b800e405d60615040580f6421860899061881b1c1eea06cb0054805741b6902eb835d80034003206b9003c81cdc14ae06d5008c81b8c0d7e1321036b8247c0bfa132508918226205c707fb000c81ae404820243036983e7414ae06d500c28074c155206d7010080b8c0c2a0613035f82b1c0e7610648171c1fec003206b901208090c0da60f9d052b81b54155206d7017b808040232018500e981aac0d5a06b109198345c15ca10c3044c8496c1eea055f095c8487205ab0019035c8032c01a206bd035f80b4e0c2a0c5c8039c01cc10b902c58378844d203df07fb00c28016c03a60019035c81aac0d5a06b109198345c15ca06b703618035404861209042e81aec167a089d043e8075c0d8e0bbf04c58046400e706f109354016e003206b90358848cc1a2e06ab035b81ab40d86006d003981abc03de06c7002d81b4c241201d7035d8058e113a0b3c802dc01b40d5e07fb003781afc00e60019035c81ac424660d17035581ab40c2a0c5d035e81c2c0196118d003283e0c0a8a005a8032c1fec0b020899048781f940816090301a380f040f660dd3023083cca00b70019035c801bc0d7e0615003681abc0ff60073062e81af40196070b08c6807bc0d8e0065002d8074c0d5606ad0358848cc1a2e0ae5036081ad411a20b0b042e82c84253a0723035d8058c02fa02c507c0826340232007b037681e4c068e0957016981f8c10860937036a81b5c03d602f706db808e4232502d3835f818540b06058101e0843f4248501ef803681abc0ff6006f035f801cc03a60019035c81aac0d5a06b109198345c15ca06b7036182114156a0bbf03cb8227413160347008c8374c03de06d3030a831740d7a070b0065846340b0610c307ba811841f0601390585805f40d76016b084884a6a03df0073003681abc156a07fb05df834ec0efe077d03bd81ac424660d17035581ab41316011903cb80d1c0d6e06c3044e8211400de06bf00e9800640d720ae5006a8090c241201d700f782a8422da0139035d8341c08a202c501958205419ae0e3b03f381b540f8a01f303d280acc120202a5813c81b2a054301ef00eb81b1c108a06c500c2800640d72024300ed81aac0d5a06b109198345c15ca0221004a8051c219a013908fa81b2c0232041d07c08262c0dca021b03fd812240f2e12ab069b81b5423ee0f85003682efa043706ab035681ac424660d17057281abc0e7a086c80f7c075c0d8e0845036280614003206b901218076c0d5606ad0358848cc1a2e0ae5006a81adc0d860317018380c54062206d5035f81fe4101e01ef004a80314028e10cd009c847d40d960119053b813f417de0f81035e839f40b4606e5000f8359c14260489039081abc00da11de80f7c0c1c0daa0315035f8203c0ff202fb036b80c4403dd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3e701ec81af40ea600250141828aa064307f9000c81ae404820243036981854120a06c7009981524025a0131035681aac0d621233068b82c7c03ca0361052b816041132032d036a81f940442015b01d9833641f02098d035781b8c06420f9f059d845640692102f01c383f6c08c2110f036b40d860ff20019035c80904048606d3030a824140d8e) (ReplayFast.packedGroup 1 0x361836581fe4003206b901208090c0da60615048281b1c026605490096804c40d6e06c3024582a7409b206d50896807d4065b))))
def a5 : List (Nat × Nat) := [(45,0x4a01e20d005b01840a004f02480d8042019), (50,0xaa810007883a01a00c10500244114070027810002000a), (57,0x4a01900a804c01a00b005002481180700290100064010007), (156,0x4a01e20d006082d8122079030813c09204001c00d8032006), (174,0x2500f1068032016c098048818409e04901c00d8032007), (177,0x1a00c906102bc1440a00490244114010), (186,0x2500f106803241820b6048818409e04901c00d8032007), (194,0x3e41e20d5064830416a078), (247,0x128078834016c0a004881e40c204f02480d8032010), (269,0x11005b02400c205001b00a403200c), (336,0x129078832016c079030813c06c019), (338,0x1a80b603e81e40ea036), (354,0x14904c01600700270100064010007), (361,0x3e41e20c105a82c0140040), (362,0x7c83c416c0b005000e406c019), (369,0x15501c00c4052026011808804281840b805802b81540a004f0100064014008), (373,0x2500f907883401900b6048818409e04901c00d8032007), (400,0x3c41920c105b01a40c2055027812406c019), (402,0x7f83c41da0be05802bc14c02e), (405,0x8003c41d00d0067823c0e004f), (406,0x3e41a80cc06082e416c07d02e01600aa050026811006c019), (432,0x1e20e106a03241820b6034812406c019)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcd0088817f400ee03cb0268815140d3a06a1035b81ac40d5a06c304228120408220697011081fec113a064703cb8370421420e93047c8114408b604e9041b81a541e750221835f80c3c003206b9039d8079c038e06ad035581ac424660d17058f81abc03321249003a8370c043a0a3903f78497a022300cd01e5801dc0d7e030f000c81ae40e7601e702a28071c0d3a06ad035581ac424660d17058f81a8424ba0111086181abc0332015f803a843e202230019035c803340a8a0077035f849740796075101878071c0d3a06ad035581ac424660d17058f81a840d6e06c303638496c2182066d003a8317a00ef00cd01e581a940d4604d102a281a740d420019035b81b0c0ff2061500c28057c120a06bd03638063402060111011083eb4237a0477024781b5c0d920201003b408860d7206bd038581ab40d5606b109198345c163e068301f28023423ca06b28088c1b1c0ede01e702a2800640d72073d039b8291c0d5e06bb01638123c15520adb017b81b5a019b0019035c81adc0d6206ad036181b4c085a00cd018b804440e7a073b039b81abc0d7e06bb044e8183c167a06d501cb809e403ce0e15035980b441eb10111806681b4c0d3a06ad035581ac424660d17000c81ae4163e0111035f8183c0c0606d5036b8149c252200d50359404460da600cd018b810b4003206b9012181a740d5a06ab0358848cc1a2e0b1f035b81b0c24e60527036a817ec0dae02a70359821ec071a066d094c801d402220221094640e360d7206ad035581ac424660d17058f81b4c24e60527036a81a2c048601c7018380bec03560383853380c560e4a11ec8183c0884044e0b14817dc071c0d3a0f57092481b1c212a06ae816ec1e5c1f6d02a7834581b4c24e606b901218071c0d3a06ad035581ac424660d17058f819a400de0fc90873849d41dea12bd0462806ac042b02dd010a40336003206b903698090c038e069d035681aac0d621233068b82c7c054e00cd035f82ae40e760315029381b541086027f035e8204414ee06c700c682b3c00de02fa813fc09fc117102fb835981b54108606bf018a800640d72073b021b8150c0a7e024300e381a740d5a06ab0358848cc1a2e0b1f035b81b0c10220a7702d3828040d8e05d906d98040c159e0501036b847f40cda0a0708ec833941ccd00cd8153810dc0a86053f0369810b4038e069d035681aac0d621233068b800640d720b1f020480bec01aa00cd04fa81acc0d7a0dab08f084a540706038d035784d9403320307013c8079c0d4a0372817dc1b4c085a02a7029f8150c086e040903fc800640d72024300e381a740d5a06ab0358848cc1a2e0b1f035081adc0d860527036a8210c101e0a0107cd83a2416b60835025a8129409fa06d7050281b1c05f61291042b80634020606b308fe843c41bfe06bd03df80f3a0a4f02430183809e403ce06a507f383f1405a2042f83948223208130019035c81b4c048601c7035681aac0d621233068b82c7c0d6e06c3039e81cdc0d5e06bb059e84a54072e038701c881acc26ca00d507e483f9a054f06d30216800640d72024300e381a740d5a06ab0358848cc1a2e0b1f03508243c085e07d904228210c0d8e06d500c68040c03ea0307013c83f4c0cda0527035f810241efe0fe701538291c23f90527835c81b4c048606ad035581ac424660d17058f849cc0e7611fd095e410be0da6042d000c81ae4048606ad035581ac424660d17058f828940b0206af039881fe4033206bf055c80c541931042d802f81096090206c681e5c071c0d3a06ad035581ac424660d17000c81ae4163e06d5042181a840a8a04d103518181c0b260a2508ab81abc0e7a03cb0482830140d8e06c9021281afc030a015f081581af40d66002508c84109603ca06af00cc8310400ea0d43010e80c0c114606d701fac16cc0d9903cb82a281b54108606a10303828940d5e06a302c98455c0d3a06ad035581ac424660d17000c81ae4163e06b7036181f540ff211870500833ec0d7e06c706a180c0c145a06d681afc00640d7202430369815240482048b030980d7c078f1013036a40d7e003206b902a48057c0d7e024303698184c24ba02410358848cc1a2e06ab035b81ab40d86075101af81acc10f60c8f035e81c2c050603c7081981f9415360eff075940f1e10f60d1703eb81f4c1d660a4f077f40d7e003206b901208090c0da603c102a48057c0d7e0613092e8122c09a20133009881ab40d5606b109198345c163e06b70361819a406be06bd01f781c2c1faa0fad003581fec0d5d03c1830981b1c06c30bd9048240d7e0e7606ad035581ac424660d17058f81a5c0766098d020980d7c228a06af0111c01ac19a5015f800c81ae4048606d30268804cc0a92012d0098809040d5a06ab0358848cc1a2e0b1f035b81b0c0ff2061500c2824140d7a06c703858088c0d9e048b054e840b4225a06d5035980f9c03ea03b30012827dc1f0200c300628057c009a0a4705774088e003206b9012181b4c030a06bd038581fe404820615048281b1c09a20549035b81b0c03ca0223052b840b40b02112d036a81acc0e6a03e703a980a0c004a0321055b81b2405ee0a8f036b4088e0d3a07f9000c81ae404820243036981854120a04d102a4804b402620477024781b24064206b301f2840ac260a0077036a407fe0ff20019035c80904048606d3030a824140d8e013302a4804b4026206ad035581ac424660d17058f81adc0d8606cb00ff81acc205a03e50245811dc091e06cf036481abc03ca1305039e801dc0daa084305ab8220424a50077836381abc0df20019035c81cf40d9e06ad035581ac424660d17058f8467419b20dfb003b84a5402b202f701f081b5a03ff06cb03fc800640d720241012181b4c0c2a09050363804cc0a92012d009881ab40d5606b109198345c163e06b7036180d840d9e01e5019081b2408ee0a8f052b8243c113206d7036a83dd40abe02f701d981aec1f020737003c80cb41f5a0e19026381b3403fe021906fd8088c1c01032d836580cb40d8d) (ReplayFast.packedGroup 2 0x6bf0187808840d8e011106a181aba02230221036380634019a011102fe81b5c07960077035f80c3c003206b9039d815140d3a06a1035b81ac40d5a06c3044e8191c04320201036484a641f9a0a3906e1408660d6e06ad035881b0c113a06c703b7806340d4a01e700e381a7424660d170355808641bf602cd037d82b6c26dd02a7853f81af20443))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x77036780d7c0d5a06ab0358848cc1a2e0019035c82c7c1a5a006b092381b4c0d66054503098323a00ef06ad035581ac424660d17000c81ae4163e069d006680f2c00ee) (ReplayFast.packedGroup 0 0x4460d06109c8066c1b1c19b2015b0352806440df2))))
def a6 : List (Nat × Nat) := [(59,0x7883541920b60308154092036), (102,0x7883541980c905b01f40aa04902080d8042011), (136,0xaa812806a83241720a80340154092030014803c014008), (175,0xe0060024010006102e01600a004101c00c0022008), (255,0x7883501920c105b01a4092036), (266,0x2c00e004001fc0ee06102e016007e020), (273,0x33012007d02a81340920410180064022008), (319,0x3e015008003c81a00b005501a80c0052008), (339,0x6a832416c091044021406c034), (366,0x3f41aa0d0066831012204c), (381,0x2c00fd06a83401920b604001840b8055024810406c020), (387,0x5841800a804001a008203801800a4040008), (394,0x7c02a010007903a01a00b003d01c00c0052008), (406,0xf906a03301820b905b01f40b8058028011006c019), (431,0xf107083541920b60348154092036), (432,0x10007c83c41c20d506683240e004c), (449,0x1f00c005402000f2074034016008203801800a4040008), (480,0xf907883841aa0c905b01c0098036), (483,0x4001f20f107403841aa0d005b01f00e0036), (506,0x1fe0f907b82d80ac036), (530,0x1e20d106482d8098036), (534,0x3c41a20c905b01e40c2036), (535,0x5f01f808003e81d00b8025)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x411096e81ddc0daa0fb703ce8216400ee06d1035781d0c17fe06d3011e8203c031a1373036780674032e01c70066808640f4a10ef089f82074066306d7036482eb41b06108702d38129c0cda006d015581af4230206b2810cc1aac0d5a06b109198345c0d2e0411096e826340d6e06c303bb821640d2a0077036881abc0e86018d09b981b3c033a019703d083cec0d320333056e81a7c15aa0263013384de400da06b3093c821ec22860d93033c8425a039706b7036181ac40d5a0697020884b740eee0859034a81b541f6e079d03eb81f3c0dfe0077036881abc0e860bff0369808f4101e018d09b981b3c033a0197034d8206403960445022a803340f4a051d010c81b5a019b06d5020881adc0d6206ad0361803340662058d02e98176a019b06ab035681ac424660d17034b8104425ba098d036a83edc0fba06ff003b81b440da6023d00c681b3c033a019700e381ae404fe00cd035e81a0c0b4e0a7d01afc200c0bb50331846b80c5e1a36043e810cc01dc0da206d3011e81a2c031a06cf00ce8071c082207ad03db8146c081e06cd073381a0c2516129309384072e103206d1035781d0c0daa080f035b81ac40d5a06c3036483cec1aae08230410820dc0d760e3f053881484035f033101e1406760632030b018881afc0daa0e810369406360d2e0411003b81b440d6e06b1035681b0c08fe069d0266813ac10b2069500c6808641096083f036a806bc033a06a7018280bd40a7606d3036b820641b2a0f3a80d7c22740c8e039f0504406760432084b036a820fc0fc607df03e881cd4031a047f020881a5c09d60859034a82f64099a069d003b81b440d621233068b81aac0d6e06ad036181abc0e86019d00e5814cc0a760965033680e6c0716081904b981acc1e76097100e68142c08aa096f036680c5c072a09a7039381c6c0e5606f704dd83e040dc6011b001b83724136e099504cc8267c135209ab04da804b4035e01a906a440c5e0d5606b109198345c0d5a06af05c381b44033a0743035b81b0c00260f65013181ae411ae0c2f07464072e0da2019d03a181b0c0c3203a5030281b4c0a7206d700e5808f41a7e08190733825541e75021980c6811fc0822069702758216400ee06d1061e834dc25ba07e1037f81f740f3a0317030c81a9c0da6023d010c40c5e0d5606ad0358848cc1a2e098d008581abc170e00770368806740e86068b026681a740a66053b033680e6c07160819000981acc0f4a0055074584834175606bd035c81a0c05a3085b013cc1ff414f90219835581ac424660d17035681a5c08220c3d035782e1c00ee06d100ce81d0c08fe04eb096e826341a6e079d037f81f84031a068b05ec813340d3a021908b38330c126a06d7036a81b4c198a092500e5834fc13ea0e67046a825540d1206c9011083af40a7102218357837740d750219835581ac424660d17035681abc170e00770368806740e86066d01cd8004c0d66026306aa84162031b04eb026681a7408fe06970208801dc0da206b109198345c0d5606b7035681b0c0d7e074100c6814cc0a76066d03d680864187a0d37096e81abc0fc207dd03ce81ddc033a0b8701d181b8c238206bd099e83fe4192a0d53055c8090417a90219823f810440d2e04eb042c81a74099a018d029d820640d7e069505ec801dc0da206c303ef8212c107e06d5079d80c3404320511011081b5a031b0077036881afc0e82069705ec813ac099a069d023f80c74031a07df042581b5404320221036b824440bfe066d03698072c24e60f108110c1afc0daa075103f281f8c0e6a0077036881d040d621233068b81aac0d5a022100ce8191c170e091b013180b3c199e08ad00d2836841bda006b002e8019c0d66135305b4839da034b01a500d183522044307e5036881afc0e8206b7035881ab40d8606af044e8282407420399068f81acc0d761235046c84b6c0d920269081a408660d7e06b109198345c0d5606b7035681b0c0482023d00a0804dc0d7206d3046b824b41f6203b7035e81acc07d60f63035782c34207212db007d84452031b069705ec813ac08fe0411003b81b440d621233068b81aac0d6e06ad0361830f41a6e12dd035781bfc0fba079d03bb82634170e010b00c680904047a0141009981ae40da608db05f480fa407d612f7035e83ecc0d65018d803b81b440d5e019d035581ab40d621233068b826340d7e031d03a0806340c1205ff036a81b5c124a076903a88098c059e08ad058e8073e00ba006700d8c4d4c1ced018d835581ac424660d17035681abc170e0077036880674131a06bf03a081b4c0396127306ac81acc228600cd07fc838941d3100cd80e58042c0cf20bdb00d8831e200ef06b109198345c0d5606ad0361800640d4206b9058f801dc0d9e048b01af81334019a0845020881a5c09d60bd9061e80f0410b212dd035781b4c0d2a098d039e81c340222061f0306818740daa0ab907e24044609160b5b029d820dc21e500cd803b81b3c099a035f024581ab40d5606b109198345c003206b9058f81a840d6e06c3006681fec113a06470088806340d7e061d01cf83c640a66053509b38282416760b3d03d48441c0d060aff04c681aec0dae06d3038681cdc05e60fc480c6c1a840d5a06ab0358848cc1a2e0019035c82c7c00ee06cf01af80334022206a5032381b1c0d16018d03518072c1e0a0279093980c2414f1018d800c81ae40e7606b7035681ac40d86089d03fd8133409161233068b81aac0da6054503098408c1f5a125d01cc80fbc0d660a7f0878404460d9e04cd0245800640d7206d5042183b9c151a060d01d080e7c0732054505a281afc0d6606d3035e81cec039e0fc08066c1b1c00ee06cf026680d7c091606ad035581ac424660d17000c81ae4163e06af039e803340daa0843077381834249a0b4505bc81af4012a0c45056181afc1d8206d28066c1b1c0d5e0191037c800640d72073d003b81b3c099a035f024581ab40d5606b109198345c163e0cd906698056c02b2066d000a803340d7e07f9030e804442039) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6cd0506801b40dae0d4108d3403360d6e06c3035881ab40d2e0411096e81ddc10b206af003b81b440daa0bff0369808f4101e018d036780674032e01c700668208c104208390222838fc066100cd835b81b0c0d6206ad034b8104425ba0777042c81a540daa080f00668109c08420a0f079d8072e103a05da8066c072c0d6e06c3035881ab40d2e) (ReplayFast.packedGroup 1 0x317019700e38360c210e0dad0336801b4055601ab035980a6424f20a9500c54086600ee06d1035781d0c0daa018d036780674032e04d3025f8127c0d66))))
def a7 : List (Nat × Nat) := [(59,0x3c41aa0c905b0154092036), (102,0x1d80dc06c03541a00cd064830416c09003e0154092036), (136,0x10007883b01c20dc06c032c1920c205801c00c004a), (197,0x7c03c01c00d806a83241820b604402000fe07903881a00c2055027812406c011), (198,0x70835419a0c905b0154092036), (206,0x35419a0b604081c40c2036), (210,0x7e03c01aa08003e81c40d005902a8140078030), (215,0x7702f81600af055027c10e02e), (216,0x5b02700fe07d03d80d803c01c), (229,0x7e83d01d80dc06d832c17807c), (231,0xb604e01fc0fa07b02080d8042011), (268,0x3b01b80d906a83341920bc05b02400f806802a812406c008), (272,0x2e20b605702400e205002780f806c008), (316,0x6a82fc1780bb05c02d4148034), (360,0x4001aa0c105e02ec1700b50548290080034), (395,0x3c81d40d8068032418c0c406102a4144088), (431,0x7e83d01d80dc05e02ec16607c)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6d100668062c035a06c7036780794038e076b00818063c0d621233068b81aac0d5a0681010c8065c0cf2031103858047a0623073f036980c4404fd011f803b81b44019a06c700c78040c031601ad034081ab40d5606b109198345c0ed606cf00f280864032e073f033c81b841f02077500e3813440796068300468099c028e015b056c8096c17c2013d047781b5406360319017f8047c02ca011b037981afc0dae06c9036680f94101e1151028c83c9c125103cb8268801dc0da200cd03638063c0206018b00d681a040d5a06ab0358848cc1a2e076b03678079404320197039f819e40d6e06c3044e80f2c0cd20355083c80de40d7e066d018c81026018e0c3a81e5c01dc0da200cd03638063c0206018b00d681a040d5a06ab0358848cc1a2e076b03678079404320197039f819e4038e06b307e0823440cda006f013381afc15b207f7045e81b52032f06cf035b81ab40d6206c3044e81b440d7207f307e881eec0d6603a300cb82c12074706d1036980bee06220e5c810cc26340e1e01a280d6c1b1c0d9e01e5035b81ab40d6206c3044e81dac0206018f0120808f402820137035c81b4c0fe6092d035e8065c11ba03b708a981c440f7612e500d1c1bec1caa015280cbc1b3c0d8e03e301f580fa40d7e107303594062e019a06c70081801dc0da2018f0358848cc1a2e06ab035681abc0e860b87037c8062c0daa0cd9066980b1c032e06cf0870801b4186a024107fc81aca032f06ab035681ac424660d170357801dc0da200cd03638063c170e0743037c8062c0daa0cd900ac8005422820cd30336809b403ea076b034e81334032e091b06a882f840d4e02f5035f81a7c0dae0c9f0364848bc1d7e07cd03ea820340d760e7501e14065e0d5e06c7036881ac424660d17035581adc0d5a06c30120808f4028206b903698235c25ee08dd035d8002c0d92108b036b80bd41bc1018b806681b1c0d5e06f9035581ac424660d17035682e1c00ee06d103a181dac0206018f00c581b3c032e0b7906368098c00aa014300ac8068c035a0157017d80904047a0141010c81ae40da610fb035980e3607d60048817dc1a540d5606b109198345c0d5a0b87003b81b440e8600cd036381dac0206018f048d82f84027a069f012a8047c02ca06d7036480a0608ea0c6880cbc062c0d9e04ed026681a940d5606b109198345c0d5a06af05c3801dc0da20743006681b1c0ed6018f03368065c00d606b3010c80a0412360f5b018e80c040da60533029b81b5c17ea0433014cc178416590281837c8040c04c6026b013680054128201a300d6804f40dde0f8103708450c137d02198120808f4028206b90369806a607d210fa80cbc19b4031606cf027681334019a06c7035781be40d5606b109198345c0d5a0b87003b81b440e86076b00818063c0d7e080f03088330c16ce04330364848bc032e02630135809b4002a0ebf04a08055c000a06bb00d1806b402ce0f8104c581fac027a06e104df81c4404310197836881d0c031e0be1080d809040da610fb00c6c4bdc0d71018b803b81b440d5e0743006681b1c0ed6018f0358848cc1a2e06ab035681a7403ca0b7f05d0809b40cda0075003681afc0d6612790120831cc123606d3018d8492c169900cd803b81b440d621233068b81aac0d5a069700c681b3c038e019700ce803340d7e074100c581b54215e06af05c3801d40502046d0218810cc0d920b890131808740286124904378431c035201ad00fe81b5c0d9a0299037083e040232013d011e82f1c0da502998357801d40da2074100cb81ac424660d17035581ab4131a0e35039481c3c0e1a0c77035e81ae4193606d28140c03340d7e018d036781a5c031606d5085781abc00ea06ab0358848cc1a2e06ad05c3813f410960077036881d04033a0197020881adc0d860fb7096e84de40fae077704c68098c043a02fb00d6838d40e52070f0386831dc123606bd035c81b4c02820be880c5c03340d7e00770368806340d9e019d034b810440d6e06b1035681b0c0d4a018b0241822740c8e07970140819b400de0a090626822140d660d3703e98134c149e04a5053781dda050306d103b481afc0e8206cf00cb8071c1ec20fcf05da83fe4247206b280c5c01dc0da207690352806340d9e01e7006681afc0e82019d00cb8071c246606b7035881ab40d8606af003a849241ec20fcf010e81ae40d7a0e63046b84cca019b00770368806340d9e019d0140803340e6a07d9042581b54053206af01c6801b40d6612790269809040315038d835781b3c0daa01e709b981b44032e01c7035b81ac40d5a06c307b08379c1f9e06b900a081af4066308d7065b40a66050200cd042581b540fbe07d9039a801dc0da2018d036780674032e06b7035881ab40d860483044e8191c14120dc1033683d841f9e06b9035e80f5414fe0cc68140c01dc0da2018d036780674032e06b7035881ab40d8604a50251813f40daa07690140822740c8e07f70626819b41ec20fcf093681ae2050304fd036a81274094a018d09b9801dc0da206cf00cb848cc0d5606b7035881ab40d8606af00c581d0c0482023d00a081ae424f206d301f181fc4185a06b3003684342019b018d09b9801dc0da206cf00cb848cc0d5606b7035881ab40d8600cd01408120c08620433021a81abc031607430120808f40d721279036980f8c0fe206b301db801b40f7610d08140c06340d9e00cd00f384dcc00ee06d100ce8065c038e0697020881adc0d6206ad0361834dc25ba07d703ee81e5c0eee06af010c8379c0316006d026981aca04330241011e805040d7208db01f181b4a03170077036881abc0e8606a500c681b3c03ce137300ce8065c038e06b7035881ab40d860de70726819b400da06bd0359821ec152900cd834b810440daa00cd024180b72019b0077036881b5417fe06d3011e8203c031a1373036780674032e01c7035781d0c043200cd0236810d40d92018b036b82834050205a7035e838f40d661279033c822e203170077036881b4c047a018d0367806740315) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x31904c6846b41d89011f803b81b44019a018b00d681b3c0d6e06ad035881b0c113a06c703b58063c24660d1703558047c0d7a0a7f04c68392404da0197035c83fe40fe606b30496845bc0da6071f062b4065e0da206c703b581aac0d5a06b109198345c0d6e06c3044e829fc131a0e49013681cfc0e1a025b08b780c640d6611e1035f4047e00ee) (ReplayFast.packedGroup 1 0xcbc1b4c06261204808fc1adc0d5a06b103618062c113a00770368803340d8e076b00c7848cc1a2e06ab0367806b4023e0b1f061f84dcc0d7206b3035f83f440e82))))
def a8 : List (Nat × Nat) := [(102,0x35419a0c905b0154092036), (143,0x3801aa0c905b0154092036), (197,0x3541920b60480154092036), (198,0x3e41720b601b00a0042011), (203,0x3e01e00b605a01c40d005802a814008203801b00d4060005), (209,0x6602100d805c02a814009a04401a8090010005), (212,0x7e83e41d00e106a82a4132078), (268,0x554066022810806c02e01540a004d02200d4014008), (320,0x7f83b81c20cf065032418c04e), (332,0xff07e83ec1f20e806f83601aa078), (381,0x3e01e00b403c81c40d006102a814006a019), (392,0x7c02d815007103401840b005501b00d4052008), (408,0x3a01920c206082d41600a90510248114028), (454,0x2300f905c82a41300580100064028008), (465,0x3e01e00b605a01a00c205502800d806a019), (516,0x1800a804001a008203501800a4040008)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b3009283134068a00e303ee8044c0d6606b9035581ab40d621233068b826340e1a0107037d81af4163e015b060f82a0c004606d502d3813b4168a0bb901e6818441e490125835c81ac424660d17035581ab40fee07fb035f81b441872012181278099c17c100e3806681adc0d8606b103568227400f606bd053f81ddc091a0885019381b2403020b3d035d80c8c0f1a0329035c81aac24660d1704c681c34020e06fb036081ad4189a034503ca839e412ea098704bc8260c122a06d90071813b409e206d503b78054c02b601138828830e4022606d3008bc31740d7d00e38364806040d7606b9035581ab40d621233068b826340e1a04cd058f814cc12220539036b8081404a601130133802cc183e001b073b805dc1ac6016b00b681b34024a011700a5805341a4e050704c084dac0dba00e3005381c74024206d3006a80bf404c211e9036882cfc1dd1012183098186c1b7e06d08089c1ae40d621233068b81aac0d5a1051061c81b4c020b0619035f401ee019a04cd024681ab40d5606b109198345c0d720b1f035b81b0c113a007b031c829fc110a077704c681e240df6010705e48047c0d6500cd8266812340d6e06ad035881b0c113a06c70208813ac17b20c3d042c83134176e083f0321819340a720819022b83cea00f704cd024681ab40d5606b109198345c0d720b1f0066806440c9a007b03b581944020a06b304688099c12360be1032a809540a660af7036b813b409de0c9f036a81b24216a06bf03fb8441a020b065103b5806440df206b9038581334091a06ad035581ac424660d17058f81adc0d86089d0316804140eee098d00838047c2126078903c88246c17c2064f012a81b5c1abe108d068181aea020b062d032881934099a048d035c81adc0d5a06b103618227400ee0775020981e4c149e035503ed81f4c06f2037f047b82bcc019e07af06e48254426b202670272813b4123606d5032a80c3405ea06bf053a81b5a00f700cd032681914032206f9035c81c2c099a048d035681aac0d621233068b82c7c0d6e06c3044e801dc0d8206b5036881fec1dce06d503b781d4c031e010700908044c020a0f8104c681b8c0f260af308a08065c0c5a0a85054d80d541e420a2f03ed80de406fe08f700678189c1b92095104e984d6402b602bf0479801ec00f204f1045a81aec02aa070105b581d9c13e606d7013a80ab405690197835581ab40d621233068b845040daa06d1037c81ae40e1606b304688032c1ff60095035f8310c0c3a101d055f8219c209a03ed066b815142222040a80c7c1334019a064d024681b441dce06d503b781fec0c8a0191037c81ab40d5606b109198345c0d720b1f035b81b0c113a018f035982344012a015b08ca82394131a04f103c9814cc1886061d097a4063e099a00cd0326812340da20ee7036a81dbc0ff60645035c81adc0d5a06b103618227400ee062d00c781dd408260793052780d5415e607db01bc80dfc145e08f700678372412a2135900ad8362a031f00cd0316813340c9a048d036883b9c0daa07fb037c81ab40d5606b109198345c0d720b1f035b81b0c113a077704c68047c0f12036901a6836140d9a07e103ca81b4c03860ef707de84aec0caa0309017984204026b1351036b4047e023e11b48066c1334091a06ad035581ac424660d17035c82c7c0d6e06c3044e82214019a06d104908388c0dfe077704c681e24020e0bc9035980dec023f117d006782f6a019b06b7035681ac40d86089d024682214099a06ab09198345c0d720b1f0066824841c4606ff03bb826340f12010705e481acc06f6117d034382f6a019b076b00c781ab40d5606b109198345c0d720b1f00668491c04ce025b06a883d6c063206d505e781b4a019b076b00c78221414c606ad035581ac424660d17035c82c7c0d6e06c3035f81fdc16920cb1059d81bfc0d92077704c6848bc0f12010705e48097c22c60baf0359401de0d621233068b81aac0d6e06ad0361801dc0da200cd03638063c0206076b00c5822740c8e011f02468133403560135035c82c7c04820197021381af4086206bf03fb80f2c0d4e01ac8218c01dc019a06c703688063c03160647008f81234099a06b7035681ac40d86089d00d5804d40d7206ab09198345c163e024100cb8109c0d7a076b00818491c04ce025b06a883d6c0d4e06d50369832ac03590427835881adc0d5a06c3044e82cf40d760885036881dac24660d170355829fc0eee098d019381b24049e025f0886829b40d650197803b81b44026a06b9012081ab40d5606b109198345c163e018b035b81b0c113a0647008f81234035600cd0363819b4073e0399035f81acc039a00d107e080a9c21e10135803b81b44031606b7035681ac40d86089d03238047c091a01ab033c81fcc026a023d00a0804cc026e06d300cb824b40d7a026d034581d3c081e066d01cc81acc004a123904864103e0fe6138a8136c1afc1692039f0764406ae0d6e06b1035681b0c0e820739035f81aec073e0b3c809ac04d4032e018b03f9819e4023e048d032381adc0d5a06b103618227400ee06d1006681b1c0ed6018f09198345c0d560ec5013680f2c0d7a0ff9053f824b40d66098d036981bec1c8e0d2100d581b541dc21239034181afc0c22136681e5c01dc0da200cd036383b140316011f02468191c0d6e06ad035881b0c113a010309198345c0d5603cb01a282cec0dfe098d0387800ac137d03cb808f8062c019a06c7003b81b440cda039f01cc81afc0d66074f091c83c52035b0b3b078780862032f018b03f9819e4023e04cd02468191c0d6e06ad035881b0c113a00770368803340d8e076b00818063c24660d17035581a9c032e01ad035e808640f260b3b078c80e240d7e03138186848ea035b092d036980c4c0d7e03d509b34065e03ea0f0f01cf80e24247606be809ac19e4023e04cd00c58191c0d6e06ad035881b0c113a00770368803340d8e018f09198345c0d560c3f009a81acc23ce0e9107fc838941fa21173035d81afc131a068301f481ce4032d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6d5036480c241e26137507e14038e0d7206ab035681ac424660d17035b81b0c113a007b035e829fc131a070d03bb80334099a048d044282cf4064e0789035d81b24030201130467804940cd600e28089c03340d6e06c3035881ab4113a007b035e829fc0eee048d044280c9c0d920181059e81aec0f1a0a09053181ae40d561233068b826340e1a) (ReplayFast.packedGroup 1 0x22711e105518233c0c760a0b035f81b4c0f120d0103668070c069a026700a381f9424ca013d032883b9c022a))))
def a9 : List (Nat × Nat) := [(59,0x1aa0c905b0154092036), (61,0x7083541920b6054028012206802480d806a030), (102,0xe106a832416c0a00488130092036), (113,0x7083541920b6054028012206802480d8060010), (130,0x2020f907082d8080036), (137,0xe106c03541a00c905c82d816a0b00540280132094048822010e068030014009a04902200d806002900c0044010005), (139,0x8003e416c0b50580280080036), (143,0x1c20d806483081500a2050026412c092045022010806802200d406002900c0030010005), (144,0x12907801c40d0050027813406002f), (154,0x8003841b00d506082f016c0b0050027012408a03f0180080036), (213,0xe106802d812208803880d8062010), (310,0x1f20e106802d8152091044010006c010), (393,0x3841b00d506802d813c09104081c4082036), (519,0x7403401840a905102801240910450220050010)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x125035781364024e012d009881ac424660d17035581ab42282018b036580f040df20fa300b9805640386124308ff81ed40a7a0243029a4070e08b60e8d022e814f40a6a04ed06db81b52031706ab035681ac424660d17009281abc228206d1009e81b4c20aa0613044c83dd4011a04d9009b8049c026206c300c5807fc0d7e01c3029e814d403d20075097982b242066021d00b981fbc0d76120301218116c123e043f036b8480406060b2503664090e0d7606af03568480c0d5606b109198345c228206c3036483cc41b96078d036684804087d01c3835581ab40d621233068b81abc228206d1044c81ed408ba0f2f03f78490c153a085f00bf83c5a035b06af03598009400d612d9056440496027a06d3082a81adc0d6206ad036182274091a012500a080904156206d080a0c1adc0d6206ad03618103c0d710125824681adc0d5a06b1036182274027a06d3026c804dc025a1233068b81aac0c9a01410365804940d6601ad012081ae40fe6092d035e808f40a6601c3032483604069a06c7037f81e4c0ed60fdd04a0408f60d660655030c8076e1ec606be80e1c0ce4024a06b300a081b2c035a0241035c81adc0d5a06b1036182274027a06d303f9824b40d7a002503268123409b2013309198345c0d56053303248070c0d8e08e3027a81b541e52028306168468c0eee078b08bd4070e048206b9035b81ab40d6206c3044e804f40da607f3049681af4011a01370096804c420aa1233068b81aac0df2064503b5825040432015903dd8310c25ee03b680d6c04940d6601410365804f40da6008d024681adc0d5a06b1036182274026e0131082a848cc1a2e06ab036881fec0c260a9d0989807fc120a06d503f281afc0d8e0cd90579801ac02b2114107f440496028206cb0326812340d6e06ad035881b0c113a013d036981364024e0131082a848cc1a2e06ab00cb809040da207fb030982a741b0a0905029a822640daa1141022e81b1c0c96064f009283362032f048d035b81ab40d6206c3044e848cc1a2e06b905cf81fcc07d208e7099a8059622a60d6080a0c1934091a06b7035681ac40d86089d009e81b4c09b21055003d81acc02820241035c81fcc07d21335076c40506019a048d0326804f40da60bcf036a81dbc00f606b3032281adc0d5a06b103618227409b201270096804c420aa1233068b81aac0da2090903098361409e20af7044c8450408ba08e503258193c024b104103644044e0c9a048d026c81fdc0c7e1088803dc03340c8a06f9035581ac424660d17035682e1c099a048d035b81b0c113a0113003d804b402820127009e81b4c179e008d036a81dbc024a07f7031f824d40c3204e5027882bdc18ba100b04728192c0d7a03e300bf83f740d7206e1020981e4c048211ef07c0810fc15e606d1044c81bb408b6064f052481b22024b00cd0246801ec027a06d305e781b540ede008d00a0804b40c8a0191037c81aac0d621233068b81ab4170e04cd035b81b0c113a06bf0035804940da207fb048484c4c09e207e5081f82392024b06bf091c801ac027a06d30046804cc025a062d00c881be40d5606b109198345c0d5a0b87035b81b0c113a0241088981ae401f600f903f9843a41fd21085049681bac0f2606bd004bc3ecc1f01007b82468051c0da20743009281b4c179e007b036a809a4012e0147036881d0c091a06b1035681fdc0c7e0935030c8010409ca1037057b40496028e06d103a1803340c8a0191037c81334091a06b7035681ac40d86089d09198345c0d56065300ed8049405560165036a80c14127206bd053f81ddc131a01070916824440a72091303fb818fc10160041031981ee4119603d501d3829f411aa018f83db805b60ffa0e4480b2c1234099a00cd00c88051c0da20743009280aac04d2026501318076c0ca6062d035581ac424660d17035682e1c0d6e06c3044e801dc09da0cc30299824440d7e0d2f0035848e41fd20bf90024849540096105b035e80d940fda06270375812a40082098b0215839b2024b06d105eb8353c02aa06be8089c0334032204cd02468099c01fa01130369804f4028e06d103a18353c024a0155866181b52028f001903fd81ae40e7a0040809ec08f4048606d1000c81ae20227015b007e8099c019a064500c881be4099a048d05e781b540ede008d003d804b402a604f10484824d40da20097835f801ac247211128046c1cf40e8606b9099b81b4200f700cd024682f3c0daa076f00c8813340d6206ad003d80104266e06d1048d835440caa06bf057b8219c206d007b83fb81fec0d7e0d5103684010601c6064d0066819140d7206ab035681ac424660d17035b81b0c113a007b035e829fc131a070d008381bec099a048d058f8044c0d66008d0133803f4028e015b000d801040da60bcf036a8413c0caa0613081a81b420083064d006681914032204cd02468076c024a013d066181b540ede104f00ab819540c3a0165013081b42003706b3035581ab40d621233068b81adc0d86089d035e829fc131a06b9038680334163e0c1f000d8008c02b600fd004a8099c0c9a064500c88041c0df607770266812340d92032701a681f840fba0795004b800fc00820e7707f481c2401aa06d300b6804960d7e0fa107748499201ab06bd035681aac0d621233068b81ae4163e0bcf02ce81b54079a076f01ec8054c0d7e0c190278824240da1008d8326812340d5a06ab0358848cc1a2e06b9058f802341872063b006a81afc203a061903694025e0d6e06c3035881ab40eee06c9021081acc032206ab09198345c131a070d008381bec099a0b1f004b8056c183e0023000d839dc024a015503698035400960057003581afc02db0cc3036a81dbc02a604f100f184dac2239015583ee81f840d6606bd02ce80f3401ae03d9097a8012a024b06c900ed807140da606cd05e78142c0daa0539023381dbc09e208948089c038c0c9a00cd00c881aac0d5a06b109198345c0d6e06c3044e801ec0d7a0a7f04c68041c0eee04cd024681ae4163e062d06d580d640225) (ReplayFast.packedGroup 2 0x3e503594082e0d9206d1009e81b4c20aa0613044c83dd4003206b9009281abc011a04d90093804b4026200f900b980564038606cb00ff81afc00ea12f3081981fbc0d76000b00b58372c04160201036682e0c0dae05b305688314c0d7901c383688184c09b203c10275813b40df2104f036a4062e0da2013d0369841540c26089907ba800640d72))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1270096804c40d621233068b81aac0d5a006d05c4805cc02b2020b029e8082402d6000b000281aec1f0207ef037b82a7410be06d5054181b1a00db0075003681afc11d6) (ReplayFast.packedGroup 0 0x20983578023409b2))))
def a10 : List (Nat × Nat) := [(13,0x9483841aa0c905b02c01500a004c024409c04901b00d0060011), (32,0x7083541920b605802a0140091034012406c030), (54,0xf907882f016c0a003080d8042011), (61,0x3841aa0c905b028012206002480d8032011), (70,0xf905b00d8062011), (75,0x55404c02100b004401c00d40400190088028010006), (106,0x14c07c83841b00d506803301780b6054029014009404881800a004d024811007003601a009004000c), (137,0x3e41c20c906082801320920488228092011), (146,0x70832416c0a004881a4092036), (158,0xb603c81a4092036), (160,0xe806802d814009104400d8050010), (163,0x3c41c20d506482d8140091034012406c011), (170,0x1c20d806a83401820b605001f00c0036), (178,0x15501d00b805b02c015c0a9053828812408a044021806c028), (182,0x1fc0bf05b02cc15c09e), (197,0x3841a00c905b028011e08803801a4092036), (199,0x1fc0df05f82d81660ae), (203,0xf907403841920b604c824406c028), (214,0x5b026012005802a814008203801b00d401c008), (225,0x2980f907083741aa0d006482d8140070027811006c011), (237,0x1800b604c02000aa04901b00d4032011), (260,0x4001f20f107403841a00ce06482f016c0a004801c00dc069030813c092036), (286,0x8083e41c20c905b026012205502480d806a011)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x76b03578023409b20127009981ac424660d17035580f6c07d603e9097b81af40d660c2b063684b1425c6005500b9813ec1f0202570025814dc0dd60171810582922005306b9036881b1c0ed606af037c802340d6e06b1035681b0c002206bf018681d441a0a0de5035d82e7c11ba06b301f58245a002306b9036881abc011a06b7035881ab40d860619074880f8c0fe206b305838237422020953069881aea000f01250357804f40da604d9009b804cc025a0131082a81ac424660d17035581adc0d5a06c30003809040d721337046b8004404c60055007c805640052018b036a805c40c320e9101f181fc40b8606b3049684074076e06910035848dc0d7a075103dd84e2202e30769035681ac40d6e06c3035c8235c266e008d026c81afc02e208dd035d80c3404ba0bfd012581b24211606d680c5c1364179e0c37030481b2c0d8e017987878458202e306bf01ed80fac07d212f7035e8444c0d6606d5002482f3c007f00250365400a6002200f90003809040d72013d0369804940d5e008d035b81ac40d5a06c3001f81afc00ea0319001480f6c07d60081852881af2005306bf018c81abc00ea06ad035881adc0d860241035c8235c027a06d3099b81364026210550473823740cde0c6f035d8356c1a6a043f036481b5c0bfe051106cb8320c0b8a078b04138288c1abe0837069440046000e0241035c80494027a06d3035b81ac40d5a06c30008800a4007f068d0665400a60d5a06b1035b81b0c048206b9046b804f40da606af0046804dc02660131082a848cc1a2e06ab035f801d41d6e031907fb82c740dfe072b091f81aec131a0b9f046e81eec143206b301f58198412910011835681ac40d6e06c30003809040d7208d7009281abc027a06d3026c8415424660d17000881afc005212f700358239c11ba06b309ad835841ff20e25076c846840d950029835f81ab40d6206b70361809040d7208d7009e81b4c024a06af004681364026e013300988415424660d170355830ac17120e9b05648004c163a06c7036481aec0e560f8105e68328c173e08dd037583b5c0d6603eb06548012a002306ad035881adc0d860007012081ae411ae013d036984cdc024a06af00468136402621055030c83a4407c607f1029a8219c0d66100b08a98237425ca006b058e4001e024a06af009e81b4c09b201370098841540d621233068b81aac0d8206b5035b81ab40d8606d1000c8184c121e06b9044c808d404760f7500088247c224a055702a881b5c0d7600290299814d41b720007028a81b3410f606b3001f83a6c00d60057003081afc03fe0cc303fc8102c221206d5004080394051a0d0d017680b7a007f06b1035681b0c0d6e00290003821ec0d660011009e81b4c09b206d10309836e40d9a0533082a8247c0dae1125000c81ae4024a06af0046804cc24660d1703558015401f20159004081fe40d7e0a3900358034410c210cf036a83b9c0d9500298368804f40da610550008844940d76091f000c81ae40c26090f009281abc011a01370096804c40d621233068b81aac0d5a006d07fb803e4005201ff079f8451c078206d5042284672005306d7009e81b4c09b21055035f828e406060ef30632823140d7a06d503428329a002b09c904c64001e031606d1000c804f40da610550309822640022112507b981aec123e06d702a88155c1eea06b9011d808d4026204d9009982694137a01250357804dc024e012d0358848cc1a2e06ab036081ad40d5a0533029a836e40a260459028a826e4087e123f000a8000c000e0f8104c581b840e1a08c100bc83a6c0386003f0040805c40ff206c7035f8238c09ee0a39003381b5400520d0d03a880be4139a02b6801fc1b840d9a06d30358848cc1a2e06ab035b81ab40d8601bb06f1800fc1e5601b705ca80a340d7a1109072a81b2a007f003f01b581aca038706d1000c81ae40e1a06e1091f81b4c0c26090f026c81adc0d860735038e81cb42066114703eb81f240fa606bf04b1828e400d603fd0359826cc172a09ad035e84d7412da09a304ce8264c005606cb01e0813b40ede06d480bcc1b44003206b9035581ac424660d17009e81b4c20aa0011089281aec024a06af048f8062c0c2604d90299814d40a260899022c8005400060f81038681b84000e043f091f8049c0262013304d2826f413720515036b83dd404760235048780234026e012d0057803e402b209c9004081f5c0f9207d303fc8258c0d7e0967051c8266c07fa09b3001481c740e5a00ab04d08021412d600f50079826bc00d602f9035981b5407ba0cb3077381af40d8e12cf0365400a60dae06d10309813640d5606c1035a805c40d8e03c1047181b2c0daa002903a880be41a1a121480b8c11341c9608e50053c13c40d950081809e81b4c0da20613009684154014d00158357804f40da604d9082a810fc247e06d10309822641eea090f0046804dc024e01330096804c4002a00af00ac80204014f0a9d08198217c0daa07350363807ec11c90081835d81b5c003206b903ec81f5c0fa607f904c881afc1472115d005380ff40102071d038c82674132e096904b7825ac134e09ab04dd826dc136100118368804f40da610550309822641eea0019035c808ec046a012503578023409b201370093804b4026206b109198345c0d5606ad0364808240a66053501058070c1712001100b58005402f206f90363824140fde10e5035d400460d9206d103698184c11320f75000c81ae4011a04d90358848cc1a2e06ab036081ad40d6e06ad03618002400160005000881aec1f0207ef065f815640dc2070d054e840cc10be06d7036a81cd4155a06c703ae807ec232e02ed00bf80b1c1bc6017103828053402960d0d068881d3411e202b503a283de405be05af02e54070e0d92013d036981b440c2604d90104814d404160533082a822641eea012503578049c025a013100b980564038606cb00b58002c0d7607ef054e8217c1e2d020b828b808140dad0209836481b44027a06d3082a8184c11320f750487804940411) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1370092811fc086a04750364800a40daa12a7036381dac0d5e06f9004681364026606b109198345c0d5606b7035681b0c11ce08dd065383e540d7606bd041782b8c1bca0d6108cc81b8c0eea078f0076803ac1f020e8b057d84b12036f013d0369841540262012d009b80494000e048b023f810d408ea06c9036880904005206d5030481ae40d8e) (ReplayFast.packedGroup 0 0x76c1af4063212e28075c001c091606d1012081ae4027a06d3082a804c4025a))))
def a11 : List (Nat × Nat) := [(3,0x7083401920b605001a4092036), (8,0x7c83c01d00e1064830416c0a004802200fa06c02780d805000c), (10,0xaa8111045021008802400a0030014008), (20,0xf907803a01c20cc06482d814009004401f40a004f02200d8050008), (31,0x1a80b601b00d4032015), (64,0x2800c005b02d010004101c00d8060020), (83,0x1c20dd05b01740a8036), (117,0x7083241700b605001a4092036), (118,0x1f20b905b02d015209003881840a004f02080d8060011), (184,0x5381c20df06702d80dc04f026811806c00e), (188,0xa604001c20d8068033014007102a8134088011), (197,0x14c07e83e41c20d006482d8140071030011006c011), (219,0xe106482e416c0a00348180092036), (261,0x1c20df05b017c09e036)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf10126816840b2a059d055d80ae40d9601e700fb80b64039a06d7048581b340236003708018069c009d024d803580c340ea2013d0369802341a7602b5007c803c4027e0241035c84cdc0ed20263012e841540d621233068b81adc0d5a06c301268239c11ba02c7035d83584147206c906b98094401ba082f02ff83292049b006b018681d44027a06d30046834ec056a00f90078804fc048206b9099b81da404c6025d015e81af40f760231011b841540d6206ad03bf81dec079a087f03e681f541022080701dc80b1c0d9202df02ff81b5c14720d7301268038405b203c3045680cdc0d9602ed845a82d0205bf06bd036984cdc0d8206b50987817240d960855013283e22058f013f009e81b4c048206b9099b8023404ba06c3035681ac40d6e1055069d81eec037a1233068b81aac13160b87012482ff40dae06bb064180eac098a10d7001b81b32056b06bd036181ab40d6206b7009e81b4c20aa0241035c81eec037a008d0355848cc1a2e0b87009f82e2400260e7305bc81b240dfe06bb0363811bc11ba07e903bf81dec077203a905e182244079a07e3050a8209405570d2b02e48138c0b8d0267809e81b4c20aa0241009280954019206bd003580434061a0751036181ab40d6206b7035c81eec037a008d0355848cc1a2e0b87099b804fc04620237036081ad40c3207f109818202c22d20cb7099580ee40d96077f03bd82eec07a2059506f78099417120e7305bc81b240d7606c7023783f2c16860dde8132c1da404c602bd012e822b40ec6074903b8821941e6d00e9809e81b4c20aa024100928095400d6010d018681d44027e06b9099b81aac0d621233068b81ab4170e06c3035b834ec0f7601bd01308262c0ed2008d01328444c01ee061903f8803a4076e03b9081d82f2c0efe077903f18099c04c60055015e80974222e06cd0262837640b8606d707bc83b6a04cf013d036981864048206b903f8845a40d7a1055009f84cdc0d5606b109198345c0d5a0b8700928043404aa0261004682e2400260e73056482de40d920727035d845040d8e08a501d4831d409d60561036584bc41fa90265835581ac424660d17035682e1c01f600f9088b82e2415920b79036681b240dd606c705d183d7c1eaa06ca8130c1ae40d621233068b81aac0d6e06ad036183a44115606bf046e801ac239206bb07d28444a04ab06b9036981adc0d5a06c303598095c09b60ed9012f40436024a0241035c804f40da61055036a84a9c21f6010d036681314194e0f95035e816cc0dae0301012a81acc04ae025e812ac1ae4027a06d3095381d3c20aa10fb0365802340d5606b109198345c0d5a0b87099b8032404aa0e91012f8245c0eea0f00812ac0094019201cd003581d3c1ec6004903f88203c01f60c7e8086c04f40da61055009281b5421f60241035c84a9c000e06b109198345c0d5606b7035681b0c04aa0f8104c681b8c0f7601bd012f81acc00d6010c812fc1b2c0d7206d30358848cc1a2e06b7035681b0c09b60ff90712822ac11ce08dd08d083582037b0897051340436006e013d0369841540daa10fb0365806f4011a06ab0358848cc1a2e06ad05c3804fc0482025b00868040c0d8e04f30425830240f3608a5035e81b2401920025063582e2204b7011b035581ac424660d17035682e1c0d7206b703618387c20060d6f03648050c0d760b79046e81b1c09e6084b086c40956027a06d3082a804940daa10fb0365809040d7212a7004681aac0d621233068b81ab4170e013f035b81b0c0dbe06e100858262c04aa02570035843441d160b1d03ec81f540d7a0159096b4096609f60d76812bc1ae40d6e06b1035681b0c0d6604db09ad409560d621233068b81aac0d5a06df04c58042c0dee06e1009282e1c048206b9009f8001c027a06d3082a81adc0d86089703f9844e4076e0be9023d81c440d7a06c900ddc00ac138e0d9c8092c04f40da6008d035581ac424660d17035682e1c048206b9009f8001c20aa03db01f580f8c07d212f7035e81afc0d66012500dd81b34038a01c3018c80c74061a0301036a81b5c01da0145010481b2c04a6013b06ce8046c1e0e0f81096281b1a04a706b109198345c0d5606ad0085804340206098d03638090e0f260ca08104c133c17ea0299065a4070e038a074f00778252401f6001f088b83e0203770125009e81b4c048206b901f181afc07b606bd03a780fa40d6612f701f580234266e013f082a81314037606d503b48444c061a0269016183d8c04ba06cb00db81b5c0bfe050d02d98172c155e0f79027880ae41216065f032d817d2036f06b9035681ac40d8606b7044b81afc036e0d73090b81aec0d921341049384ddc1f7101bb809e81b4c098a0125012081ae407c606bf01ed81af40e9e03e9035984bdc07d6008d099b841540d621233068b81aac0d5a0609009b83d8c01de06cb0134813b40b2605cb02d981b5c036e00fb05e7814f4262204b70312812b2036f0487023d81b1c1d9a06c8809bc04f40da606090262809040d7203e3035f80f6c0d7a074f01f481acc07d6013f082a80c64060206d70485816cc197204fb02798172c0d9606c702cb80734026300250727403b607d206b3097b80fac0d621233068b81aac01d90125809e81b4c048206b901f481acc07c606bf097b80fac011a013f0358848cc1a2e06ab0356800a40632030d0180809640daa06d70092813cc1e0e090b05c481b3400aa00ec8092c0fa40d6612f701f581aac0d621233068b81ab4170e06c706158015402b200eb0366803b6038a1117096683e0201d706c702628242c19720d748014c0f8c0d7e03db035e81d3c07d206b3097b80fac011a06ab0358848cc1a2e06ad05c384cdc12be12e307b1803bc0d9206cb0134803ec01f2025d05bc8004c1ce60ac9058e81b1c0dfe06bb08a083e04131a041b02758159c0dd608a50498801440762002705cc4001e027a06d3082a804c4025a0137009281abc011a00070245811fc08ea0435036881b24048206b9001481b54254e00eb01ed803b4036d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb87099b8133c0b16105302e283b8c1a4e05b7024c814f40a6e0b65025781b2408de0267866981b1a034f082f083a8435201d3013d0369841540482013f035c84cdc0d5606b109198345c0d5a0b8700928043404aa06c3035b834ec0f7601bd01308262c0ed2008d000381d44061a006b0074803240d7a0267015a8098c00aa00f900a180af404ba) (ReplayFast.packedGroup 1 0x163c1adc1266080d09198345c0d56098b030c82ccc021a12a704058069c1cbe06d706b080fcc07ee0a7101db81dec0efe080500de81da4011a))))
def a12 : List (Nat × Nat) := [(3,0x3841920b605001a4092036), (20,0x7c83841720b60548240100071028012406c011), (116,0x1c20b605002180e2069024810406c011), (117,0x2980ff07e83e41c20d706602d814006c030012406c011), (118,0x2300fd07c82e416c0a902b812406c011), (134,0xe105b02800f8071034812406c011), (146,0xe105c82d8140071034812406c011), (152,0x1a80cc05a01d00b805802a814009a04901e00e006a019), (155,0x3f41c20d705c82d814008103881a4092036), (211,0x8003f01f20f5074039c1c20b805a029c0fa078), (219,0x5c01e00e8070830016c0a004882000fe071036014007803601800a0040011), (221,0xc8042015c0aa05002781240880350120030010005), (222,0x1d00c205c02a41480a20490244114028), (225,0x1550180098040015c09204101c00d406002000c8044014008), (260,0x4001fe0fd07c83a01c20d505001f00f0060), (289,0x3f41c20cd062024410a04c), (294,0x3d01c20c005c02d810c07d03881a409204101b00d0032011), (297,0x7e838416c09102a812408a036), (298,0xe807082e016c0a003c00d8050018), (299,0x1f20e807082e016c0a004380d8050018), (300,0x2980fd070837419807102a8134092011), (301,0x7e83a01c20c805c02d812008502c015c0a004902200d80600280100064022007), (303,0x1d00e106a02e016c09904301e006c028), (304,0x1e00e805c02d813209003e81c40a00360140064022008), (306,0x11107e03c010007d03881980c8055028010807803601a00cc060022), (307,0x33016c09003e81540920360180080022008), (341,0x1f20f407983a01c20b805a82500f0034), (346,0x11007082e016c08503881a409203601a0080032011), (355,0x7c83d41d00e106a83081820b805b02c01520a7052028012408a043021410007803881a409204001b00a0040011), (374,0x3e41e80e106a831017409e04a0248114054)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b095780154012a00f908128445c011e06cd039281314122e05cb007384b8200df06b109198345c0d5606ad04c5801140da20019035c82c7c027a06d3030984154113201890248812140d5e06c7004681be41f460095007c8050c02b20ef9002681af400c203d901ef80f7407a606bf004781acc00d610250392800dc01de06cd0073813140dae05cb006c8178c1fc90061836381be40d5a06ab0358848cc1a2e00450368800640d720b1f009e81b4c0c260007082a827e40d96010306da8482c0daa04dd0653401361a7606b109198345c0d5606ad04c581ae40e1611ef004781acc019e04db085e80db40077003b036640116000e013d0369841540d621233068b81aac0d6e06ad036180904046e0231009f81ae4266e0061035783334112e07f301ed80fac07c603e906de832c40d7a06bf035981b1c0d920741061f81dac016a006f018680b040dbe06e3008c826340f76079308bd80d2c1ea20dd306318016419b60045012e809240dae010d04ec8274401b206cd00e28400c2652004c806cc17fc20890045802c81b240dc60f51008c81afc061a06ab035681ac424660d17061f81d3c0e82026904e7803cc021a0045036b401660d621233068b81aac0d5a03ab057181aea008b02cf0137809ac0d920119037180c3400c6005903b581aac0d5a06b109198345c187e074f036081ad401b60d0d0124803640d76016f01d580534029609cf06888011404ea013b00a880aea00df013d0369809040d7206c3003081abc0d5a1055035881adc199a03e3035f80fa40d6600b500378225c1b7a06c703b581aac24660d17061f80f6c0d7a074f03a081fcc196206c901f584cdc027e0007036a81824026e02c1036f81b8c0232098d03dd81e4c22f6034b06e980b1c075602cb036b8092404ba026b01378273c14920d630022808140d9a013b02628040c26760536816fc02fc1f1e00b88165c09040d7206b7035681ac40d86006103578225c027a06d30355848cc1a2e1055009f84cdc199a03db035e80fa40d660dbd036381fcc196206c9009b80b040dbe098d03dd845ec07d603e3035f81d3c0ed606d5030481b8c0f26034b06e980b1c0756000707a880464016a006f061f808240d9601cd0129804ec021a09d88163c1ab418c606ab0358848cc1a2e098d035f81d040d9206b9035d84b941e66024f0571820bc105a079f06c683e441f260a388160c1dac0d5606ad0358848cc1a2e0c3f035c81b0c0d6e06af044b83e04131606e1000f81c3c1d8e0bc50146c2ff40d750137809e81b4c0daa0609012081ae40d860061035781ab420aa06b1035b8333407c606bf01f481acc016a006f0355848cc1a2e0c3f044b81fcc196206c906de81b1c07b606bd01f5804fc000e0301009b81b5c0d9a020900e2804540d9600250129804ec028a004d00d9c00dc1f0206e10387803a60df609c6805ac09040d720061035781ab40d6206c3035b8225c1b7a06c703b581aac24660d17009e81b4c20aa0ccd01f481acc187e03db035e80f8c0d7e074f03f9832c40d9203eb009f8001c016a098b069d804640f76079308bd80d2c1ea20dd3009280c3401d101258358848cc1a2e06ab03568262c0d7e0741099b803bc04d2025d05fe809240d7606d701d58275c021b0039001b84c8c0d9900e9809e81b4c0daa0609012081ae40d5a06b1036181adc00c206af044b81fcc196206c909198345c0d5600b504c58046420aa0ccd01f481acc187e03e3035f80fac027e0007018c80c04026e06d7036680824038a003703658012c04a612b0805ac04f40da60241035c81b0c00c206af0356841540d6206b7066680f6c0d7a03e3035f81d3c0e82089706de81b1c07d206b301f5848cc1a2e06ab037181dd41f020d6909628444c01de01c5036a804dc0d990061809e81b4c048206b9099b804fc000e10550358848cc1a2e06ab035b81ab40d860b87004680494021a0769012a801840dc60775086e83e040dee00b503a880c3400d600e900d98236c037a07e9058e81aec04c600f900a1837941ae6025d0889803c40d9206d701288026c019200dd0288817fc13c606bd090881ba4261e06cd03658400c04ce011d056e406ce00d606f7035581ac424660d17035682e1c0d6e06c3038881ee40d7a00c90889803e417ce0013089081b1a01d3013d03698415404aa00b5003581aac0d621233068b81b8c1f0206f703ba81ab4170e06b9099b818641d2207f105f48236c0d7a07db03888007c01920f6f04e2803ec0177012b04ac402d60d7206bf049981fc421e90061809e81b4c20aa0241009280954021a0769004681ae4266e013f0118808dc0d621233068b81aac0d8206b5035b81ab40d86098b069d81eec037a00e9035f84a9c1266061903f881ccc1016080d059980edc077206bd03bf802d40b8605c9026e8133c098a082f036581b341ac20e5f01418009414e203f701f981b5c05ea01b301468015c00c20d0d015c8366c0596024904a381b24204206c6805ac03a40d7e0241035c804f40da60933040581af4024a1055069d81eec0fe203b9030c82ccc100a080d039984a9c0d621233068b81aac0d5a098b012a804340ed2008d099b804fc04620237036081ad40d6e06c307bc8069c1ac20e5f053880fdc07e606d7038180bd4058e00570030839dc1a1a098f015c825dc059e02c104c4821c412f60a9904c2825f412fe06db036e82b4c016a09e7038b8011e01760047005e40b1e021a06c3012080494027a06d3082a81ae41a7607bb007481afc0fe203b9035681ac40d6e09330406848cc1a2e06ab04c581864166612a704058069c1cbe06d7017a8358407e60a7107bc80edc0efe01bd012a80234027e02c700d9c202c0d7a080d03f081f8c1a7606b109198345c0d5606ad04c582e1c0d6e06cb00e68009404ce04e700d984084089e06c9072b81124000a0b890124824aa03670c2b00d98251a04cf06ab0358848cc1a2e06ad05c38099a058f06c3012080494027a06d3082a81ae41a7607bb007481afc0fe203b9035681ac4058d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x613082a802d401ca04db026281acc0d9a003707848410c13ba09d90047801840e4e10c307d1403960da6008d036883dd4003206b9030981adc0d8605c502e1821341056059b05568285c110e1313036b81aec223200e5006d82ccc0d7d00b5809e81b4c011a06ad035581ac424660d170368800640d720b1f03098415407b203dd01e981afc0d66) (ReplayFast.packedGroup 0 0x186008a06d1000c81ae4163e))))
def a13 : List (Nat × Nat) := [(29,0x1ac0b604b80d802e007), (34,0x38416c0a003881a4092036), (35,0x13405a01d00780350190090042019), (38,0x12807c838416c0a8050021806c035018009802e008), (44,0xb6054829c06c027), (48,0x15501f20ef07082d816a0a004502180f0069028013c09204601c00d80600260088038014007), (55,0x3b81c20b605002180d204f02480d804c00e), (90,0x1c20b905b02d40e00690280124070036013004401c007), (93,0x46013006902481140700350100064022005), (108,0x3fc1f20ee070835c17c07e), (116,0xa4821009a0440120050010005), (134,0xff07c838418c0b601b006402e007), (146,0xf907083181800b6054829c10c08003881b00a004f02300f0070036010006401c008), (217,0x1550292057026811006a01900b8050014008), (307,0x1980b604801f40aa04901b00c0040011), (326,0x2e00f005b02b8100071036014009e036), (367,0x13405a01a80cc06402d010807e03c01c00d404802200f007002800a)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4b100fd82394166a09cb01b281af2004706ab0358848cc1a2e004d037183e04027a06d3082a801140da2047900be81bdc11be055102ab800640d72070d03ba81ab4163e0613000381adc0d8607fb09898430c064e0a9d039a81f9410820aad036380d340daa0f5300c88041c10fa06b3097e81b2c099e0b8f08848214c095604b10011807ec1cdd017d836881abc0ff6131300bdc1f941205004d802281b44027a06d3082a81ac424660d17035581ab413160d3b0026805bc0d5e049103fd81e4c068e032f06e981b2202df06d100028000c010706c9089281aea009b0d3b0358848cc1a2e06ab03568262c008a06d1000c81ae4163e013d03698184c000e1055035b81b0c009a007d037a801e40d7607ef08928217c0d9206c700c08020c092206af037c83e8c0286017300ac8037c0b0e0f4d07ba815640aa606d700b58358c041606cd007f80804098a06cb029b8040c19b2120b036a80734112606b302e5816b4110e07c3051881dfc0f020783083d8415a01ff0b8f09748442201bf07ef03e8815bc16250083802281b44027a06d3082a81ac424660d17035581ab413160019035c8013400f206bb089281b240c2607ef042f81b1c030206f1037a8001c0d6e06c3044c832fc0b020a9d07ba815640aa606d703f282ab40daa00b300be805fc010600df03658133c221210ab02d6816bc0d6606cd00e28323201bf06c7035681aac0d621233068b800640d720b1f035b81b0c02060cd9009d81abc153e01cd03594020e027a06d3002281b440d621233068b81aac0d5a098b002681bd4003206b9003c81aec20aa112503648184c0fde085f03638060411320cbf036b802cc0592017b054e81b540b0207e503e881cd400fa00850041834ec04760235036081ad40d7e0751017c803cc01de00e1006f803fc07920063068683ffc115a1193082681b2c03f6112707914018e0d6e06b1035681b0c00c60067035982a7c0d5d00ff802281b44027a06d3082a82a740daa02f903a88184c0b02084103ef81cd41132085f036381b24003206b9011d808d40d5606c1035a81adc0d8606bd00b780f740d6600630686822b4056e06cb02788487a01670f7503648184c24860d63026281b32009b0d3b035681aac0d621233068b801140da20019035c82c7c027a06d30309841540d6e06c3002681b2408f2091f046f84494121e06d707ba8155c0aa206bb039b80924016600ff015f81af40f7e0891055381acc026e008f039280b04147202c70079803d405f2006b036a81abc059707fb052b40b1e0c26090f01ec8451c229e0aac8160c1afc07b208ea815fc00640d72070b08f78023c0d6600c7049f81afa04930019035c81aec0e6e00a508ae8390c0d7e017783fc8102a00c306d1000c81ae40da61125035d81cdc11be055102ab83dd408f2091f036b8184c10be07f9035f84574016600af00308052e0e16006f80638023a00c306d103698247c0ff206bf051c8430c0d5e06bb0487800640d7206b7036181af41122120f055380f7c0d66006b08f5401360d621233068b81aac0d5a098b002281b44003206b9058f804f40da60613082a8046400de0f75002681b1c218602bf003081aba009b0177002281b4400de055f035d8117c08c204690358848cc1a2e06ab03568262c02320d3b000c81ae4163e013d03698184c000e10550102814d4049206af0026801860d7a014b0030409260ff60793032c80d1a009b06b9039b81ac424660d17035581ab413160b1f03578013417c50177802281b4400de0f75035681aac0d621233068b800640d720b1f009e81b4c0c260007082a80924057e06c700bb8081609b60205035940afe0da20019035c81c2c0d5a06ab0358848cc1a2e0b1f042f8430c0e6207f903f781abc0d7e06bb00c38031c011e026b804a802cc21c90177802281b44003206b9012481c2c00de0f750358848cc1a2e06ab03568262c02320d3b058f804f40da60181013581acc02ee06af004681be41f46004d804a801341df1017780c081ab40d5606b109198345c008a06d1000c81ae4163e013d03698184c20aa06b70361812440ff60793085583eb41d6606bf08d5802340df2008f004a805dc188e016b0137c082c0a69026b80c080924008a06d1000c804f40da61055015d812440ff61313013782a740e6a026b035f40aee0d5a06ab0358848cc1a2e06b9058f804f40da606af004681be423de009507d1409be049200450368801bc1eea06b109198345c0d5606ad04c580464003206b9058f804f40da60613082a8124426260f3f039a809ac00ca008d08f78025402ee10430957805ac0d9a050f055f409ae049206d503a9809ac008a06d1000c81ae40e16006f07ba81ac424660d17035581ab413160119058f804f40da60613082a81cec23de00b30062805dc057e10430729805ac248606cd03658143c0d76053d057b8029409e2030f07eb828e204d7013d0369801140da201370124801bc1eea06b109198345c0d5606ad04c580464003206b9058f8184c20aa06b70361801840d5e049103fd84c4c1f5a083b042080f6407a610b7035f8172c0e76082b08f7815a402ee12428124c01bc0d621233068b81aac0d5a098b008c834ec008a06d1000c81ae4163e013d03698184c000e1055035b81b0c0d7a07bf00a5801840d5e0ab1024881fec262610c3043e81dec121e0841036381acc02de03d301e7808140b960855078640816030206b109198345c0d5606ad04c580464099e04c5036581b340206003700c4c27641b39016f80c0804f40da61055002281b440c26090f035e83dd40d5a06ab0358848cc1a2e0019035c82c7c000e06b70361827e4225a114f036581314142e0103036681b5c02a30feb06ce4052e1eea0d3b0358848cc1a2e06ab03568262c0da60613035b81b0c07be013703598136c24ee05c502e1842f4109a082b02cd8285c110e06d7077181aec22ba036d04ea404de003206b9006880b5401cb07f9035f40186030e013d03698023400de06b109198345c0d5606ad04c58046400c1) (ReplayFast.packedGroup 2 0x2c9036580ecc19b206b3072a8136c058d02c9802281b44027a06d303098415410be004d03ba8001c0d8e0c05042083d4c0d5606b109198345c0dc60f810083811e402fa0191054e81b540d8608df02ab81adc155a073502a8800640d72070d035682c7c099e0b8f08848214c02fe03b3078781acc043202c785ca81af202ff06c7008381bdc0956))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x6b109198345c009a06e307c0804f40da61055002281b4408f2017d037b8237c0aa20557000c81ae40e1a0775035682c7c0c2606b703618217c153a06c7036a80644020e) (ReplayFast.packedGroup 0 0x59304db05ca40b1e0d56))))
def a14 : List (Nat × Nat) := [(17,0x70833c16c0a004881a4092036), (38,0x38416c0a004301a4092036), (48,0x74038419e0cd05b02140f007001b009801c008), (49,0x78838416c08c02080d804201d), (55,0x128054010406a0300148098048008), (65,0xf907883a01c20b6038013806c02e), (89,0xa703e41e20ef070834019c0b605782800fe050024811806c00e), (111,0xf1076834415e0a6043013c05c011), (114,0xf105b02c4080036), (127,0x10007c83b01d40e807303841ae0d5061028810a078), (155,0x3e41e20b605000e406c019), (165,0x9402a008203501800a404c008), (168,0x6703200fe06e02b81540a004f024811001c008), (183,0xf9074038416c07001b004401e007), (187,0x4001e20c105f02f0140040), (189,0x3b41a00b0050024410e010), (190,0x1f20e8070834016c0a004381c006c010), (191,0xf406c03541a40cc06202d810807d03601500920360120044010005), (196,0x19008602b81540a004f024811808802600b0038010007), (258,0xf907083641900b6043013c09a04901b009801c008), (292,0x9704001e20bc05b02b814007f03700d804c00e), (309,0x55409482b812006e02800c005e0290088038014008), (311,0x2000e106c034016c0a0030017c09e036), (349,0x5b02a0120069028013409203601a809803200e), (351,0x4a01f20f105e02d814003601a80c004c008), (352,0x7c83c41780b605a8280080036), (355,0x70833c16c0b005001a4092036), (356,0x4001f20ea07403981c20c205a8288132078), (357,0x3f41f20f10740340122070)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d036581aac0d621233068b801340dc60f81002b81bdc004606c9000c81ae40e1a0775035682c7c00ba06bf062e831c4101e06bd01f384b3c00ce0ff5059482b340d760075827c8446a00bb06d5002281b44003206b9009e81b4c20aa005d009b83b3c00d70fa9035940176005a004d03ba81aac0d621233068b81b8c1f0206cb00858001c008a06d1009e81b4c0c261055042f83cd40d8e06d506c88210c26260057037b8008c003206b9038681ab4163e0067002e8136c098a03048033c16540b2e0efd035e401760da206d5042181aac0d621233068b81b8c1f02010b037b81b24030e0019035c81c340eea06ad058f804f40da6105502e58017410a205ad060181b34037606bc802ec20ac0da20f75036a8210c0d5606b109198345c0dc60f81037b81b24030e013d036980234003206b9038681dd404760235035682c7c20aa06b70361801ac0bba08350412828c40f9607c1035e838dc259e002b0033801741fea0c1f05668177c106a06ab0358848cc1a2e06e307c081bdc0e1a06c1035a81b5c0ad20ed5086583f8c25be05d68035c1b44108606ab0358848cc1a2e06e307c081bdc030e0019035c81c340d5a0b1f009e81b4c20aa07db0408828540d7a12cf019a400b6027a06d3082a80114009a00570368800640d720613035881ab4099e002d036a82fd40612084306c88164c09da0ec107688172c0bb206bf00698177c10a2082b039982024102606d707718349c0a6e030309504015e0da206af0248805f2005b00450368804f40da60613082a80b1c10be06c703b781aac0d621233068b801340dc60f81008381bec004606c900c0800640d72070d03ba808ec046a06ad058f81b040d6a008d001681afc18ba02e9035e812440ea6006b0359804dc1d16001f07ee833fc00ae031c8035c04f40da6002d035f801140da206130163831740d7a0753082a81ab40d5606b109198345c003206b9058f801340eea06e307c08008c0d92085f03638041c05d20491037d80604099e070d01f28170c25f2058b02cc83d3c066a035d000a400b6027a06d30046801140da20613082a80b1c10be06c703b781aac0d621233068b801340dc60f81008381bec004606c900c08133c003206b9038681dd404760235035682c7c000e06c1035a81adc0d86125d03a8800b400ea006b0033801740d660c8f035e80c7406ba015b07bc8162c0b26059907a980cdc066a00c100ac80af413c600bd053d81d1c03f6113106d1814dc102e077103b980ae41f1602f9048e81b5a066b06ab0358848cc1a2e06e307c081ab40da20019035c82c7c027a06d3082a81adc0d860ff507d181aec066a0887044c8161c225603ad055640cde09221313043e81f94069a032383c4845f202b7002d003581acc0d6a06c1035581ab40d621233068b801140da20019035c82c7c046a023b002681dd40dc60f8103868008c0d92013d03698184c20aa02c7042f81b1c011a125d03a88019c00ba0c8f035e80c7406ba06fb00838039c07ca02cf003a81dbc030204cf035b81b0c0b96032300ad8058402b208f1004781c5419160337024884c4c10fa0899057b81f9410760b2707ba820ac0bda0568819bc1d44027a06d3004681aac0d621233068b81b8c1f0206ad058f83fd41f4606bb019a82844079206d70193c0be401e700e1007940c8e027a06d3082a8133c008a06d103098172c058e085f036381dbc0d5606b109198345c009a06e307c08041c0df600230364806040eea06ad000c81ae4163e0007035b81b0c209e0a7b0248807ec0a6e11850254812b404160f53025b8207c108206cd07718161c022a129e818ec1dbc020e06fb00c083a84139609e5005f84b040e8e027506d14039e191e095d08d884b02005b013d0369802340d5606b109198345c009a06e307c0801140da20613082a80b1c10be06c700838008c0d920019035c81c340eea06ad058f8039c05d2049108d980bcc0d7a001f001683d3c0d6502f381ec827e205d306d103698184c10be06c7037d8133c003206b9038681adc0d86104f07d6842ac139603d909634039e0ea200450368800640d72013d0369841540c26125d004680b1c10be06c703b781aac0d621233068b801340dc60f81008381bec004606c900c08133c046a06ad058f81ad40d6e014d024884c4c209e07e500b080564210a00f500778481c06760787007381aec1f5606d680a6c1b8c1f020107037d806040e1a0b1f05c4846e4012a015904f1803d4011e0157038a81d1401320c8b07a28053413d102c7809e81b4c099e00230364801140da20019035c81aac0d621233068b801340dc60f81038681ab4163e0613082a81cc40faa07d703fd81fe40fde06af035f81aec0dee125d03a883fd4012a00f9004780b1c01ea0bd3004c8278c0ede0d65036340b1e003206b9038681ab40d5606b109198345c163e009500478056401f206bf03a881bdc030e04cf0309801b400d60067002e81acc1c4206c7008381dbc14f6094504f1807ec0132053705b4803cc1cee02f909b5823840dad00238026801140da20019035c808ec046a013d03698184c20aa06ab036081ad408f2091f046f84494121e06d707ba81aec0e6e017d001180b1c0ff206bf051c80bcc099e125d018481d4405f2031d0079801b400ce005d017482bdc1a1a086a818ec1afc05f206ad035581ac424660d17000c81ae4163e112906c7846e40d8e04eb077240c26195606d48179c01140da202c703fc81afc0fa607d9035581ac424660d17002681b8c1f02013d03698415408f2017d037b8237c0aa2061304878155c003206b9038681dd40d5a0b1f000381adc0d8606cb008580bcc0daa089302ee8176409e60f35050a8305c10a205cb02e48136c098a00d30182c1acc0d9a02fd80358442a05e70045036880b1c0ff206bf009e81b4c20aa004d023c805f411be0551048f81b5c0aae06ab0358848cc1a2e06e307c081dd4003206b9030981adc0d860751017c80b3c059206b3009b80084039a094a8167c1d440e1a06bd076780a0c1df9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1233068b81b8c1f02070d03ba81ab4163e061300038217c0d8e005d0396802f40e9e06bd07d482fcc0d66015b827d843aa017b06c7008581bdc030e070d035681aac0d621233068b82c7c027a06d3035f83174169a06bd035984b3c1caa002b00e683e8c02ae09c70033c059c0275005d802281b44027a06d303098415410be06c7036a8210c2626) (ReplayFast.packedGroup 0 0xf1313001681b2c004606c900268015c030e0019035c81aac0d62))))
def a15 : List (Nat × Nat) := [(3,0x3f41f20f107603a01c20b605802800f807803801a4092036), (17,0x38419e0b605001a4092036), (22,0x3841aa0b605001a4092036), (43,0xf9074038416c0a004381c006c010), (51,0x2900c802c014009e04b024811001e008), (53,0xfd07c83a01c20b605a81e006c018), (58,0x8003f41c20dd06d03041780af0500248114040), (115,0x4001f20e807083541700a004c821c0f004401e00e006a0240108030010005), (121,0x14006002fc10007f02080f0070030), (166,0x2bf15501980c0054028812008a04381b00cc04f026812408203c01c00d8060029011008002200a), (173,0x2aa03f41c20dd066022810806c02a814009a02400c8028010005), (359,0x2d816808403e815409204101b00a4022005), (377,0x8003e41d00e106a830416a078), (382,0x98042015c0aa04402080e00480190088030010005), (388,0x8003e41c20d505b02c40f8036), (401,0xd8050026411e08804380d402a005), (403,0x14006002fc0fe07d02080f0070030), (411,0x1f20f107403841b00c20580288140099049024411408703800d402a005)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6ad05c381adc0d860b8905bc83a6c0d9206c7035d82f0c09d603a90061c2e3c095100518369843ec099e030d03b48098c01f202bd012e8444c030200f68010c1ac424660d17035581ab40d7a013f0357804f40da6008d00038493420aa0241035c84cdc170e02610064805f41316030d03b481d4c004201cd00ee807140d9606cd087d8030c00a206eb056482bb404c600f9015e809742226018182038376412ba0edb036b4030e0ea600550061803ec1a9a111303938101c1dd50021835e803240d5e124d0369802340ea60b4704a480154080e0d4d039383f54004208cc80bec2e1c0dc60775073183e041d160055000f80296025600488026c04f40da60241035c84cdc0ed2013f000681af40ea60007082a81adc0d6206ad036180d3c073e03a101c980e6407120897035f81acc11ba11530473803240e82030d035d84b941b8e12db06b98007c14a60101036b8484c1ec605ff0010c25740d95000d809e81b4c20aa06b7035881ab40d8600210357801340f7e000d012081ae407b601bc8006c1aac0d621233068b801340dc20f8103ba81ab4000e0021035780e640d660c3f01cf81afc0ea203a101a7804f40da61055035b81b0c0da20019035c81cec01a200a50366800dc023601c50025803ec01de02f9036b83bbc155206c9035d80034203d00a5830984154098a112d01e983042009b0007001081abc073206b301cf81afc0742034f009e81b4c20aa06b109198345c0d5606b7035681b0c0eee098d00168090401a206d103098430c0d8e06fb00838013407a600a5036681314182100a5809e81b4c000e0021035780d3c07420399035980e7c0d7e1055035b81b0c0d6206ad03bb800b401a206ab09198345c131a024103688184c218606c7037d8041c009a03d3098982104107607df048781cec0e1a0c3f03a880714221612c303658133c0b9610b7078681b5c10aa02f901e7803bc06ca09c48026c04f40da61055035b81b0c0d6206ad03bb800b4048206d1030981aac24660d1704c681c340d660c3f0896827e4098a00458365800be221606cc8010c04f40da610550358848cc1a2e06ab035b81ab40d86002f03bb826340042070d0016400be000e124d009e81b4c011a06ab0358848cc1a2e06ad05c3841540d6e06c3037081dd40f7e0f81001781ae41c4a133701ed80ee40d6606d101db806f400b2013f046b81dfc0ef600450026802940b8605c90296813140a46082f0366834e425d60037008d8435c0d92017d02318158c0dae0ee3017a821541a5608bb00ed405f6170e114104ed82d8a014b06ab0358848cc1a2e06e107c0800bc1c4a013d036981ae4266e03db082a8001c0f7e03b703bf81dec008a004d092681b0c0d5a06b700de8023404ce07790368804fc0772005903ba82e1c02fa06bf042d80e2c101610ff09a4820fc1122083101d4820bc105a06bb070b817141d3600030296802bc014a024b01278357c0dad017d835581ac424660d17037083e04005e0e25009e81b4c0d72133701ed84154000e07bf01db81dfc0ef600450026849340d8606ad035b806f4011a026703bc8235c0da20769009f80ee400b206b30186805f4080a0181036b806ec075201f586ed82242037706d1086981aea03030007020180e5407160405036880c340ea2013d03698166c0b2a124d00468099c027e0231011b81aac0d621233068b81b841f0207bf03ba81b040d6a06b7035681b0c02ce046f0288805fc0cfe0693015a80f441786026507bb822441446082d02fb405fe111e10b280bec1b44061a0751009e81b4c1ef2059500268001c249a008d013381da4027e0231011b81acc0d5606b109198345c0dc20f8103df81dd40d8206b507b180ad404c600f9015e8099404ba0907015c82aec05b201e700fb807d40dae016706ca822940a22056502de81f8c0be205f503ff83daa02cf008d035581ac424660d17035682e1c0d920f5100868435a009b06d103b4804fc0d660775000384934027a06d30046817fc0c12061b030c81b5c0d7e075107b180ad4049a0263007c80af41ef2025d076d8241a008b06d303658133c261e059d0295812a2005f00070926804f40da6008d035581ac424660d17035682e1c20aa02410368805bc0c26085f0363806441fd200f900ac833640d960c0704fc80bcc0d6603df035f802d40ea2007d003c803d4122e130b0011c0be40dad0021800384934027a06d3004681aac0d621233068b81ab4170e1055035b81b0c0eee098d0016809040da20613042f800840d8e06cb03b78133c180e09f902ce80bcc0d6603df02e581afc0ea2002301a784c4c121e0f0d03ef821040b5605ad042a8214c0dae06cd00bf80be4038a0f5300e18252c0c4603ce8011c04f40da61055035b81b0c0d6206ad03bb800b4048206d10309800840d9602f3035f81d44099e059d02e5827e407be085f036381dbc0d561233068b82634020e0191000c808d4000e124d004682e1c0d6a0c6d08d98053403f6036503648461408f20f0c8010c04f40da61055035b81b0c0d6206ad03bb800b4048206d103098217c0d561233068b826340dee0007092680234170e010b001181acc004201cd04e18012401a206bf01cf8099a005b0be9035c4008e000e124d009e81b4c011a105501cc8389404ce0241047a81b42000f013d0369841540d621233068b81aac0d5a00450368800640c2606b9058f801340dc6077507c081c34004606c9002b8061c0dee002d03658042c000e00bd042f81b1c19b212fd04e5839540d66002f002e81af2017b06ab0358848cc1a2e06e307c08042c0dee01870046800640d72070d03ba81ab4163e07fb03fc81fbc0d7e06bb01678002c1fea0ed30906800bc0d66005d826d800ae07ba0c248003c1aac0d621233068b801340dc60f81001681b2c0216013d036984154008a0057037b8008c0d920187004681b44003206b9038681dd40d5a0b1f036a8210c2626000703f781aec00160ff5076984834005606b307d481af2000f013d0369801140da21055036a8210c000d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa7103bf83f2a01ef06d3026281b2c21f60e03015c82bf4095e0c9d024c834ca00a3013d036984154048206b9099b801340d5e06ab0358848cc1a2e06ad05c3804fc04c20007092680234001a06bd03a98032402fa098b069d81eec076e03b903bf81dec0ef20021001281b2c01ee0055002884c0201ef06cb026781abc011a06ab0358848cc1a2e) (ReplayFast.packedGroup 1 0x6060d5606b109198345c0d5a06af05c381ae40d6e06c305c482de4163a0e9b036481b1c2042098d035d8235411ba))))
def a16 : List (Nat × Nat) := [(3,0x1c20b605001a4092036), (6,0x7082d816a0b003e81a4092036), (16,0xe105c02d816809003e81c40d204902080d8032014), (17,0x1fc0b604081f4082036), (21,0x7c836016a0a004c825010e018), (22,0x7c83a016c0b5058021c06c028), (23,0x1ac0b604c02100aa04401c00d804802000c8030010005), (34,0x1ac0d405b026010804401c00d804802000c8030010005), (38,0x1c20b805b02c012207d03881a4092036), (40,0x7083401700b605801f40e2069024810406c019), (46,0x7c838416a0a004c825010e018), (82,0x230098034812408a0380100064028008), (94,0xf9078838416c0b1050021c0fa055027812406c011), (97,0x3e41d40e606e03601aa0c40610288128054), (123,0x36285f01d00e106b83101700b604a02000fe07d03c01d00d80660320150078036), (179,0xff07c838419c0c805b029c120086028012406c0260100064022007), (190,0x2bf1550130090045021c0d205002480e006a030010006402200a), (191,0x2000ff07c83901bc0cf06102f814409e04e024811407e), (192,0x2200e807083401820b805b02c013c09c048014009204001b00c0050020), (221,0x1e00b6057024010007f03601400920360180098022007), (250,0x7c83d41cc0cd06102f016a0b0057829014408c)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x98b001081acc0732039b01ce81abc0d7e008d068e83b3c029a00f90364803d4224a04790019c247c14710021835581ac424660d1707c081bec020e06e103568262c0d7a06b9038582c7c0ea60007009e81b4c20aa1361006584be4003e0fdf058780ddc009203ef009780e7c0d5e008d08ef40006001a06bd0003804f40da606b109198345c0d5606b7035681b0c0482013f03b481ae4266e002101f580f8c07d206bf0359801c4061a11130134800040d5e034f044b800cc1f02098b0370835a40d8e11a503cb81b24189e028c8019c09040d7206ad035881b0c0d6e000d0010800040d5e0897000380e240726034f009e81b4c07d206b301f181afc00e203eb088980584029200fb0355848cc1a2e0c3f018681d04266e0769009f81af40ea606df0371826340f2607bb01a4845ec00b2000f016c81bcc006e0033001c81b34013e04c5039380984168e1311009980734025606cb00f1813ac024a08d906ca8055a024b06ab035681ac424660d17061f81b241ea2012480f1c1b34098a06b1035681b1c02a601fb00f1807e41cee136b03d28349c0932053b02df812f204c306ab035681ac424660d17036f82634187e00250013809840d95009f812081ae40d5606ad0358848cc1a2e06df04c681eec0d5e0793036181adc112e0007035981afc00e2111300a480404187e013f035e8394c0d96009f01b18098615be0a19005fc107c0085009f812081ae40d6e06af035681ac40d860897009e81b4c0d561233068b81b7c131a07bb08bd80164027e1337035f80c340ed20741000381acc00e2111301348097402020231011b81af40ea606c1035a802fc01720261013a827840e2a074703b2827cc013e0d730637804340dad02d98371803ec0096012304eb4003e065e000f03644010e0de60043009d409860d6606bd035f8001c00e2111300808394c0d6e06af0356809040d7206b103618225c027a06d30355848cc1a2e06df04c681eec22f6079301c480e4c069e013f099b80c340ed2074101348097401f60c3f011b81d4c20aa06c1035a8486c181a1311005c800cc0d9a0275013081b1c0dfa0e7704c7825dc1312097b04c2825f412fe06db036e833cc160606bb015ac23640d910261836983de404ea06cb026781afc061a076903a981b040d6a06b70361813ac08360b6f013081bf41cee098f04bb8262412f6098504be825fc0db606dd067c82c0c0dae092f036440986083604eb03698133c0f2606bf03a084cdc0d6e06c3062c8216412b6083301308209200030007009e81b4c048206b901f481acc07c606bf003880fac22260101007c81aac0d5a06b109198345c187e030d03a084cdc0ed2013f035e81d4c20aa06b70361800a41ec601c301a78225c067e06cb03668133c000204eb002883e04131a07bb05cc8106c22f6036305b78486c0dd60fe9000b8316410b2095b0393820cc129e082507bc80986075210b700abc1aec01ef0d73036b4014601f606e103878007c0dee09590095827120003013f009e81b4c048206b9099b80c340ed2074101348097402c200f9007d81aac0d5a06b109198345c0d660c3f0003801c40d8e0fe908bf81b240a16000107c0800760dc20d688000c1aac0ed206c7009f81ac424660d1708bf81b240df20007019e80e240726034f035681acc187e030d03a0801c40ea606eb0001800042436004b035d8007402560567073b8458402ae046500f18112c009b136b03d240086027a06d3012081ae4266e013f000681af40ea60007082a81ac424660d17035581adc0d5a06c3002681abc170e008d092680ad40d660051001083e04131a07bb01db80ee411ae077f03bd803dc0d7e00c901868444c265e00f9036482de408de06c6807bc04f40da610550003814b40a5e05c50417809040d72005903718170c109a0f79029281abc249a008d009f81ac424660d17035581b040d6a06b7035681b0c07160395073c825d4130e097904c1824540db202d9007b811bc0d920b8901318098201ef02f5000381abc249a013d0369802340d5606b109198345c0d5a0b87012081ae4266e0769009f808c4046e105503638099c185606cb013180af421f6025d007b80ae405b60ee2816cc01640dc606af004681adc0d6206ad036181b5c02ce0e5f02378222c04ce12ee8010c001c027a06d3082a800340d7a07530120804fc0d721337002681aac0d621233068b81ab40d5e0b87004680ad40d6600510296814a40a5e124d036f81b840e1e001f058e81bdc20b20b0f04c58008423660263005781b2c021e08db035f81b1c0fbe07db03ee80e2c072a0e7f02278235421fe12210364812bc10360c27053981aec1b4e02c7817a81b5a056b06af092681ae40ed206b109198345c0d5606b7035681b0c073608ab035f82374076e1153018681aec0e2212e5074d81bdc04c600f904f18077604ba009b007840146000e004d035784934027a06d3004681aac0d621233068b81ab4170e0241035c804fc001a06bd082a81adc0d86005103bb826341d1610d1046d8043c020e06cb03ef81f740d8e04eb069b40146000e0051035f80e540716013d0369801340d5e008d012081ae4266e0769009f841540d621233068b81aac0d5a06e103dd83e040772005900ee8335c11aa0a71053981b5c05ea01ba80eec013400a206bf009e81b4c20aa0241009f81abc011a0007092680e2c072a0181013181dd40d5606b109198345c0dc20f81035c81eec07720059013081b240d6e06ad00ee84bb40a1206bb070b831bc105a04628130c001c0d5e124d009e81b4c011a06ab0358848cc1a2e06ad05c3809040d72133703b4804fc20aa10d7001b81b34098a024d86ec8092e0dae01f7817a8485a03bb07a3009e81b4c20aa0241035c81eec076e077903bf80ee4027e004d035780234000e124d035f80e2c072a0181015e80e940ed2000d035e81d4c0d6206ad03648142403b601dd013381b2c099e110302e180c2c184501dd82848139c0886045303f182354077a03bf02324076e1f9606c680c0c06040d7d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x11bb036b400e6001a00010368804f40da6105503098217c004206c7035e800640d72070b035681aac0d621233068b82c7c0ea6000701cc80e6c073a06af035f802341a3a0ecf004a803e4011e00f50779801f400f2130b036b400860d8e076f0368800640d720235035681aac0d621233068b82c7c027a06d3030981af40ea60007082a81ad40d6e) (ReplayFast.packedGroup 1 0x92c1b24013e038b06cc80f24078a03ff02a98156425e1009f8368800640d7206bd03598032c0da606bf01f783bcc00e3))))
def a17 : List (Nat × Nat) := [(0,0x7082d816007d03881a4092036), (7,0x16c09104780d801e007), (14,0x28204d02480d4032005), (16,0x1c20cc05b02d00fa070034812406c006), (25,0x1f20f1074034019e0b605701c008203f), (28,0x7082d816009903e81a4092036), (33,0x2900c8028012408801900b8054010007), (38,0xb4e0da05b0278138092045016806c01e), (40,0x50413006902480e006a02000c8044010005), (56,0x2000f907883a01b00b805b02c00fc07803801580a8036), (79,0x5002000e806c030016c0b405802600f007002b015006c020), (95,0xa403541900c5042814009201900b8054010007), (123,0x1fc0f006002d8100071036014008203c01b00c005e020), (146,0x14008003e41e20e8070836019c0b605a02c015e0aa053028413009004301e00e005902b01500920360170080032011), (192,0x11007403841a00b805b02c013c09c048014009204001b00c0050020), (237,0x70836c1a00cf06202d8098036), (238,0x2e01400780300100071036014008203c01800bc056020), (251,0x17007801fc0fa071036013c060011), (293,0x5c01fc0f005b01f40e206c02780d8060011), (294,0x17007c83c01d00d806b83041700b603e81e00e206c02780d8060011), (304,0x14805b0290118088028012406c03500c805c02a007), (346,0xd005b02bc12208c044013806c010), (355,0x1fc0b604081f40e2036)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6d1035781afc0d7602370118804fc170e124d074d8098c01f20031006481d3c0d66038101c280e3c01820ed1036a81da4061a0bfd06b9803c40d9206d7006e814440bfe0c8302cc805fa01830001001081ae40fe206bf009e81b4c20aa0007039881f540fae07d301f581fa4266e06d1011b808c4027e06ab0358848cc1a2e06ad03f981abc170e124d035d83a6c006200c9035981b2c012f12a3012f400c600aa06b9036981ac424660d17035581af41ff206b3001881654194e10fb047d81374098a06cb08c481e0c0d9a077b07d7400c60d7a02bd007c8098c0d7606bf036984cdc0da206c1035a81adc0d8606d503a881da4061a00f105fe835cc04ba0a39006e81b2404a205ff028884c3c0be6088f036580994115a0f7702ea83efa0043000103e981f540e620007009e81b4c20aa06b109198345c0d5606b7035681b0c163e0241004281b440c2607fb03fc81fbc0d5e06bf035d849341d9e00c700698034424ba114f035981b2c07020fa902e181b540b3602670242822641b3e0f75060a81b5c0d92018706bc40006000e013d036984154000206d5001081acc1f52039b035e81afc012e06b90063800c2012f013d03698001c004206b301cc81abc011a0001036a841541f5206bd01c780e14073a06090358848cc1a2e06ab035b81ab40d86133707c683b7407d206d1012f81b2c027e12a28018c04f40da60007001081acc073206af004681aac0d621233068b81ab4170e039b035f800040daa105507d481af4071e038501ce818240d6e06c3035c809040da2000d06c88124c0a5211b9077981b5c238a0555081440086027a06d3000081b540c120007082a81ac424660d17035581ab4187e1361001080e0407320fa901cd80ddc0b8606af035e81afc21f605970046803240e9e06cb0012800c40d720241050981b44001a00c500608124c20ba11ee8018c04f40da60001036a8415400420fa9035e8001c06ee10fb036580094073606bf03a780324073206af004681824070205c302cb80dd426c21233099b83e34242606d1012f80304027e0e628010c001c26c206ab035681ac424660d17061f804f40da60001036a8182420aa06b7036180084009210fb03658073401ae06b9099b81b44027e0097035e800c4019206bf096a80e2c072a06af0046843440dc207bb07c080edc077208d707cb81b1c18560103002a8050c025f013b008dc1bcc009d0097809e81b4c01ae06b9099b81b4400921055035b81ac40d5a06c303dc806f4012d00d7800081b54000e013d036984154048200cb0368800340d7a009f8421814a417e5004981f58035c0d710021800384d840d5606ad0358848cc1a2e0c3f009e81b4c000206d5030484154004206af0046801240da212d100068210c10be06b90245811e409260529029684c640d8e06c908dc82fcc00aa06bd00be8262c263e1117036583b04013d0049809e81b4c004206af00468001c26c20001036a841540d621233068b81aac0d6e06ad036180904027e06b9004b81af402fa098b069d8046c07c60029035f80c040dae01250365807340091012583048133c17ea05930596817340b9e05b1085b82e5c231d0049836b81afc0e9e06af004681aac0d5a06b109198345c187e06d5030481adc0d86002500d6801242282000300028015401f606bb036482de401ea03fb02b1814440d8e0b8d0447813cc1fdd011b812081ae40d5a06ab091981ac41a2e013f001081abc027a06d300468001c26c20097035e805f41a7607bb061f800040daa1055087d80edc0d96077f03bc80734004a0049002a82de4171206c70364802c608de0c4a804bc09040d72013f009e81b4c0d5e008d000384d84000206d50304841540d621233068b81aac0d5a0595060484c3c005a03db02e181b1c0d96098b069d8136409ba04c500818096c0d990021800081b54000e013d0369841540d6e06b1035681b0c069e000d012081ae4112e0021003ec1ee411910021800380e7c0d7e013d036984154000206d501a7800340e82013f01c480e4c26c206090358848cc1a2e06ab035b81ab40d8606bd03a780084099e0bf502c9813b4247605cb00778214401f60149001b8074c038a053b03668349c0b6a080905d3400de099e0c3f00248012c003e0025001383e04131a0af9005f82d020043000701cf81afc0d7a074f035681ac40d8606b7009e81b4c20aa0001036a80d3c001a0241035c8225c0e8213610355848cc1a2e0c3f030481b2c25fe01cd00128094c009200fb007780c040dae0021001b81b8c1f0212c509c381b1c0b2e12d2801bc00040daa000701c480e4c0d6206ad036b821cc0d8606b7009e81b4c20aa034f0006809040d7208970355848cc1a2e0c3f03048262c1a7607bb03c982dec0692005900078336c1fca06cd001b8046c13a10021800081b54000e038901c981ac40d5a039f035f804f40da6105501a78003426c2074f03a0803ec01de0301036b821cc01ea0021036181adc048206b9044b804fc0d561233068b830fc0c12033f019e800e41a760ce1069d81ac424660d17035581ab4131606d700a2802c400aa0c3f035b81b0c00b203af050c801f4075203fb058c81b34006e011b04e88400c000a042b020b81b241abe046b0715401f60d6e131d079c831bc105a0d5e801cc1b8c0eea00968010c1ab40d6206c3035b804f40da61055000081b54000e034f0006809040d72089701c480e4c26c206ab09198345c187e10fb046e80edc22a608e7036581eec25ca0dc70085807341f660a528006c295c0da100018003804f40da606b109198345c0d5606b7035681b0c001a06bd000081b4400320613035c82c7c0e160039035984d840196002101a780e7c07de112d026e8133c1faa06ca8010c00040da20019035c800340d7a003903598032c000e1361009e81b4c20aa0613042f800840dc606c703b781c2c0d5a06ab0358848cc1a2e0b1f03a981abc011a016f00c881be419a6001308dc80aec0d96005504f1801f400f206f102678445c0e2a06bb0025844940249) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6b300be82e8c039a098b0375806b2012f013d03698001c000206b903f981abc249a13370368800840fe206bf0358848cc1a2e07e9035d81aac0d5a0b87009f83a6c01f21113036a81824061206cb039884154012d0021800081f4c0fae07d503988001c027a06d3082a81ac424660d17035581adc0d5a06c3001081ae4266e03eb03f981fc40fd2) (ReplayFast.packedGroup 0 0x3061d3600f9088981b540c1203090365801540e62))))
def a18 : List (Nat × Nat) := [(0,0x1c20b605801a4092036), (6,0x7e83e41d00d005b02c00e0036), (16,0x1c20b60348124072036), (24,0x11107403841800bc05c02d815c0a405082300f0066032014006c03401800a0040008), (27,0xaa814808c03e41e80e106e035413008a02c014009203801a808003200a), (28,0x2aa026010e05802200e006a02000c8044014008), (36,0x1f20b905b00e406c019), (62,0x3e41d00b505802a4110028), (75,0xe105c02d813206902480d806a028), (79,0x7e83e41e20e106882d414207c), (88,0x3f41c20cf066831011804c), (96,0x15f8aa80f9070830016c0b104c0240114071034814009204101c00d806a02f0100044014008), (141,0x11804c016008e02000c8050010007), (146,0x3fc1fa0f907403841aa0c205102140f8078), (151,0x14808c0320130058028012408802000c8050010007)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x103678001c24f206b300e9804f40da606b901f184cdc0da20199013180564057a00a3036b8469c0d9a0e2f000381f7c0d72013d0369841540fb203e3046d834ec076e077b03bf80ee400b206b109198345c0d5606ad04c5800040d9e127903598074c0e6a1337036880664011a06b703618081c0376025d01d480b5c020606d5071381d4c0d960115826083a120207083d05cb8224c0b5a05c88051c00040d9e01d3039a80664027a06d3082a81adc0d8600a1036a8212c107a0847036382dfc144606cb02c981722014306cf036981adc0d860c0b018581b2c041e01eb0363820fc10920a23067e4001e000206cf00cc804f40da6008d035581ac424660d17035682e1c0d6e06c3012081b44000e061500508028c0e6a0845041d82104108606c7036a82de403d60c6d010e804ac158e0deb017b81b5c144600cf86a284312014700a3036581b440ff2013d036981854000206cf00cc802340d5606b109198345c0d5a0b87082a81adc0d860e0d092981604180a0587036b808740d92055302ac80804171e00cf05638074c09ae08ff03594033e000206cf009e81b4c0daa0b29027e8140c092e0133010b4028e0da207f9009e81b4c0c2a0001036780664011a06ab0358848cc1a2e06ad05c3841540d6e06c300e384bcc1c1a125306028161c0dae021d03648154c0ab211b7010081b54042e089306eb40286048206d1000381fe4027a06d3030a800640e16023b011a800040d9e0199004681aac0d621233068b81ab4170e1055035d83fdc043a00950057805cc057a00a107c0801e40006008f08f78033c0d6600a3036584bcc180a0587036483dd40232130500b54028e0d7606d103fc804f40da60615000081b3c0332008d082a81aac0d8206b5035b81b0c09aa05c502e182f94237a084d02cf81b540dae075306bd80bdc1a8e06cd08b881c740b6a01f1015c82ab41a1a0c05074e846bc0d9100a18356800040d9e06ab0358848cc1a2e0ff700b980874048206d1000381fe4027a06d3030a81c2c0332008d082a81adc0d8606e1071b81b2c0062058106028161c0d920f7500058372c0d9a0061036b8080402d60123009382b1c092e009985f881b5200c304c103fc81854238a11bf02d9843b200670c010363400c6033206ab0358848cc1a2e06ad05c381cd4108a0843036381b54020e0e8e8003c09040da200190385800040d9e0199009e81b4c011a06ab0358848cc1a2e06ad05c3841540d7e00c708dc83d041de60b8305e981b5c063e06d5064481aec1fee00dd004a8050c02e6008f003c8028c01420f8104c581b841c6e06cb000381b241b9606cd0010c1304178d0007809e81b4c0daa0593012081b4410861055000081b3c0dae1245064480064033206ab0358848cc1a2e06ad05c381adc123e0c0502ad8484408ee047103ea831540d9a06c7050081404258a010704398135402760333028e80d9c11a60c1b008e8223c23050001809e81b4c20aa06b109198345c0d5606ad0003800040e6207d903eb8008400620b1f012081b440c2607fb03fc81fbc0d5e06bf035d8493400c20033008181b2c022a098b004c83d0401f20b7905c483fdc1dda06c70364802d4113100998000800c4048206d103fd81abc0d5606b109198345c022a0f81037b804f40da60613082a81cc4004207f903f78001c249a006100198040c0d960309026781c2c0d7e074f035d800640d5a0b1f03eb81adc0d860a39077781b241712009500478026413c6076f03638121409d6089904ad804a60a9e130c808ac00c400c2070b000380004048206d103fd81abc249a07ef035d81fe40d7e0019035681aac0d621233068b82c7c00420731009e81b4c20aa016f003c8023c204e009507a082e2414720eef03644040e0e1606bb035f81abc0da20019035681aac0d621233068b82c7c012e00d707a0828e41dde06c900c382e24238200f5804a8476a01af070b058f803f41e02008f0069c1b8421c50097898b81aca0067006100038000400620241036881fec0d5e124d03f781aec0ff206bf035681aac0d621233068b82c7c0e62013d03698415400aa00fb074d82e241e820493001981b2200c300070000800c4048206d103fd81abc249a07ef035d81fe40d7e013d03698184c003206ad035581ac424660d17058f800840e621055035e8018413f206cb004b83a6c00aa00d3035982eac21720f810366801e4098a0ad1051c8409201a706ad0355848cc0d620d17001882c7c048206d1000c8001c000207fb0357849340e620021004b846e4027a06d3082a8184c0d7a006104fc81b2c0ff206bf03f781adc0d86038107d481b540ea20267007a81214018b0d9f051c4025e027a06d3082a800c4048206d1030981af400c209f903658001c000207fb0357849340d5a06ab0358848cc1a2e0b1f001081adc0d86049300948061c03220899036481b1c0aa20557090780b24131a00c1035940186000e00010018809040da207fb0357849340fde06bb009e81b4c0c2606ad035581ac424660d17058f800840fae07d9082a80f740d6600970249804a40332018700c8822640d9206c7005a81b2c01820f8104c6805bc00f200608060c1b840e1a06f7080282eaa016b04cf05e84025e027a06d301ee81acc07a600070000800c4048206d103fd81abc249a07ef035d81fe40d7e0613000c81ab40d5606b109198345c163e002103988415423720e9b002a80254012e0f81038682eac0dee008f03658133c061205cb03a8803d4147200990777816cc13c606c9036681dbc038a0c0d008a80f040dce0d6e804bc000400620241036881fbc0d7607fb035780084027a06d3082a805bc00f200b48018c00040fa607d703ea81cc4000e013d0369841540d621233068b81aac0d5a06b9099b81fcc0fe207e9036881abc0d7602370118804fc170e124d074d8025c0d7a03db00184025e0d72013d03698030407d200968060c04f40da60007000081fcc0d5e124d099b81b44004207f1035f81ac424660d1703f481aec0d5606ad05c3804fc0181) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6b3046d8074c131600a1010e8087c159206eb07ec83d7a0143000703ef81ae4027a06d3082a81f6407c608db069d80edc0efe00010367849e40d6601d301dc84cdc0da20199004681aac0d621233068b81ab4170e06b703618028c1d360b79035d81b1c0752084b041f821240daa0825060580c2c014206cb08fb81b5c16de011988d381b320147) (ReplayFast.packedGroup 1 0x1430007035c800040d9e0199035581ac424660d17035682e1c027a06d3082a849e407c6))))
def a19 : List (Nat × Nat) := [(0,0xe105b01a4092036), (3,0xb604801a409203601a80a4040011), (16,0x3fc1fa0f9074035c1aa078), (24,0x3c41da0b604801840920360180080022005), (25,0x14c06602d80fa061027812406c005), (48,0x7f83e41e20ec074035c1aa0c206082880f0070), (75,0x2300b604c015409203801b00d4040008), (76,0x8003e41aa0cd06082d80f8036), (80,0x100076830416c0b005202400d204901b00d4040011), (90,0x8003e41de0ec07083541a00cf06682300c004c), (96,0x2600aa04902200e005202000c8044010005), (98,0x8003e41e20e806c03401840b805b02d415c0a203c01c008203f), (103,0x10007f83d81e20c105781f80c205f), (105,0xaa808501780a404e00a), (107,0x5540a082a011405502480e006a03001780a402200a), (122,0x11105400e006002f0148090010007), (129,0x4001fa0f907683a01cc0d706102e0144078), (138,0x2f80fc07c835c1aa0c404a02000fa07a03601840a803c), (140,0x5801c00d605b01fc0e2061028012406c020), (148,0x7f83e41e20ef07403901c20d806a8308144078)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd7b04438048e093606cc8080c03ec0d5606b109198345c0d5a0b87000081b3c0d660f5f002883f1a014306bf000081b3c0332013d036980234061e0025035c82e0c044e0c13036581c2c0d5606b109198345c0d5a0b870063803f4011e02c3007c81d3c000e0101046382ecc124600a1009581b340d66072f062381bb41f02098b073581b841e0501018113809040da2070b0003800040d9e0199035581ac424660d17035682e1c027a06d3082a81adc0d8601f300f581b1c214210c3024481e5c108a056b069b84d8c0dae041d03bb826341af606f7078181b3424c60e6b0359402860d7e0001036780664182606cb035c809040da207fb0187804f40da6008d082a81ac424660d17035581adc0d5a06c304638297417660923047e8135c0d9a06b3045983db4260a05ad02da80d0c067a06c90556816141e960f73035d836a417250025800081b3c0d7e030f000380664027a06d30046841540d621233068b81aac0d6e06ad036184cdc0fe608970368809040ed2002503658071c1f9e028305da8079c2346063d01db40096027a06d3099b81b440ed20241000381ab40d6206c3035b8225c0fe60001036781afc061e074f00cc802340d561233068b82e1c20aa0025037c807ac014201bd08a98237411ce071103dd81aec25ca0d6103c7835cc020e06d7005c81acc0192132c805cc1b4c09aa0c83099c8273411f900a1800081b3c0332013d03698023407d603e9099681aca004b013d036984cdc0da20241000381ab40d6206c3035b8225c0fe60001036781afc061e074f082a81b1c004a06e103dd82e6c115203b7035980d8c07d6009b80e98252a004b013d036984cdc0da2076901208001c0d5a06b1036181adc112e0001036781afc061e074f00cc802340d561233068b82e1c20aa098d001281b5c1ae606bb046e80fac07d211c3002881aca004b06ab035681ac424660d1704c681c3c027a06d3082a8001c0fe613370368809040d6e06c303bb800b4000206cf035f80c3c0e9e002500e980324003e11c304a58040407d204d5005c8012e1ef20c828012c1b1c0f2e06ad035881b0c0d6e0897036981acc07d204d500de8239c1906135b03ef81e3c0686001388cf80df2000f0001036780664027a06d30046841540d621233068b81aac0d6e06ad03618001c0d72133703688009406360013035f8012c0246074f0131803e4057a00f108e1803240d6608ab046e81aec147205f9036a81da41f9e025d03658026c09aa0c83047e807ac0d8e0b9b04c681c3c0dee09e28009c04f40da60007035c84cdc0da2000103678009406360231011b80664011a06ab0358848cc1a2e06ad05c3841540d8206b5035b81b0c24f203e303f88182c0c0206b3036a81b5c03a6076903a983f3c002607df046d80ee4076e098b069d8016411ae077f03bd81b7c037603a90050809c4043a02290166821c41bda0b79009d8369401870f43015c802de04ea09ec8050c1b2c000206cf009e81b4c0d6e06c301078469c03e601eb036681b1c0982083f00614004e000206cf0003849e40d6601d3009e81b4c0d7213370368800940636008d030581b540ed20601036b83da40d92019907e781b2c0ea607f101f1808c4046e1055035b81ac40d5a06c30009804b4041e07bb00f9807ac076e06c7046b8352a002706d1036a81da4033206ab0358848cc1a2e06ad05c381b040d6a0271010e80b3410e20b79058e8004c0d8e0f8104c681bfc08360da504528013e03e602b68012c04f40da60007035c84cdc0da20001036780664011a06ab0358848cc1a2e06ad05c3841540d6e06c300508049c24f203e303f881acc03a6013f074d82de415920b1d000981aec0d8e0f8104c681bfc0e5608dd037581eec11ae077f01dc82fac0752002503658051402d604fd027f8087c0daa0ea707af802dc009d0025835981b3c004a01e900278087c1816020f036a80c6405fe080f00c8c2b5c0dad013f800081b3c000e0127093c81acc03a606b903f8804f40da603e3005084cdc0da20199035581ac424660d17035682e1c20aa021d002a804b40f76013f01dc80edc0752077900b581b2c181608ed036a80324030f080f095981f9a02d7077f035681ac40d6e06c3046b84cdc0d9e014501078055c03d601f306a581b1a02af06d500a6c321c17fd0145899b81b440d6e06c3018580bfc0daa06d7040784a941d11012d800081b3c000e127903598074c0d7207f1009e81b4c07c61337036880664011a06ab0358848cc1a2e06ad05c3841540d6e06c303bb8263421a20e8b046d81b2c025a010f008381b1c033a0bec809fc0154043a1279035981ae40fe206d301f184cdc0da206cf03dd80ee4076e12eb03bc8208c105e05c502e4812cc0d960c0b047681b540192080f0206804ce1f0e07e68093c04f40da60007035c84cdc0da20001036780664011a10550358848cc1a2e06b7035681b0c0d7e074f018c8012c0246021d007c8470c01e200c90359822ac11ba08e7035d828e400b20d5b006d803740d92012706b0820bc111e05c506a281384042101278003804f40da61055035c8012c0d6206b7036181ab40d7e0001036781d3c266e06d10091803e4238600c90359822ac128608e7005080664011a06ab09198345c170e06e303ba81e3c1f0211c1038781bdc0d9604d502e183ed406fa012d00878041c09420beb03634048e00960007035c800040d9e0199009e81b4c011a06ab0358848cc1a2e06ad05c383a6c163a06bb04c681fa40f7601228025c1afc0e9e013d03698001c0d7213370368800040d9e0199035581ac424660d17035682e1c009500a1809e81b4c000e06b9099b81b44000206cf00cc81aac0d621233068b81ab4170e07d903ef802840d7e074f00918012e07d603e908e181acc01f600f900288074c2686004a8091c1afc0e9e013d03698001c0d7213370368800040d9e0199035581ac424660d17035682e1c20aa06b703618236c076e098b045581acc03a600c908e18047601f600f90051c2e14009500a183ef81f640141) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6cf00cc82e1c20aa10a108618427c0ad605c101b880dbc0dae0df906bd81b3414be049903648426c240e102f000481c041e8a01f100f083452024f013d036981b2c09aa06b1036181ab40d6e087d012081b44000206cf00cc802340d561233068b82e1c20aa0f8104c6801e40dda079301aa839ec0d7612af07f4817f40b8206c7036b837e42142) (ReplayFast.packedGroup 1 0x12d80f583622001306b109198345c0d5606ad04c580ca4027a06d30365813540d8606b7043e81b440002))))
def a20 : List (Nat × Nat) := [(3,0x5b02400d204901b00d4040011), (4,0x16008803341720b6053026412207d03801a40cc05402480d804e020008803c018006), (9,0xf507603601aa0d006682e01320960460220098018), (18,0x1800b605481f40d204901b00d4040011), (37,0x7f83e41d00d805c01f40f0075), (39,0x17c07e037410007d03d01b00c203c), (77,0x300130080030812408203c01c0064028011), (80,0x3001700b604401f40d204901b00d4040011), (81,0x8c044013009002c014007002000c8044010007), (91,0x14503e81d40d4066032010806a022), (92,0x1fe0e806a82e016c09904b022010808003e81e00d805c02200f006c0350120030010005), (97,0x2f80fc06202000fa07a03601a80cc06402a013008a04201e00d4044004), (128,0x50416c098034812407003601a809c040011), (142,0x50413009002c014007002000c8044010007), (145,0x1e60d506982d80ac036), (147,0xb004401720b604c82440fa06902a012406c0290138080022004), (150,0x14c06601f40d80610268124022005), (153,0x7603a817e0bc058029c14808c), (162,0x7c83b01d00e606a83101820b605482040c2036), (166,0x7e83e41d80d506081f00c205d), (171,0xf907603541820b603e01840ba036), (195,0x4001fa0ec06082e01600af0538290118040), (200,0xfd06082f01700b605781f8080036)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6f9035581ac424660d17035682e1c20aa1241036a816541afe0c8908e38172c1ef606bb035981304098e120703658015402861266806dc202c102206bf092081b52019706cf01008431c042e06bf040580f5a000b06c7004481b4400120007035e800040d9e0199009e81b4c011a06ab0358848cc1a2e06ad05c384154043a022901158005c171212af036a81fec000a0a57040883e04091e03d70083836ea011306d10004800040d9e0199009e81b4c011a06ab0358848cc1a2e06ad05c3818540c0e05fd035f81b540dae10c700448005c0d8d0089835881b0c0d5a013d03698023424660d170355800040d9e06d1030a81afc0012019902fe81b5c218e021d05c481adc003206b9030b8181c0daa07510113803bc01a206b3043e82dd401c20a39006d8001c0d7a03df004481fec045a0b87082a81e5c21420e0b07ba8154c0ab20891000f81b2c00e20027026f8132c0d9a0e8306b18042c211d0027836181adc0d7a06d302a981564112200270459401c6170e035b01a983a8c1319002782ac81acc0d7a06b7036180df41a560ee3044380da40f820d23069d4007e10fa04d501ac8296c1a120f7103bb81f341e8d0009800c81ae4000e06bd000081b3c0332013d0369802340d5606b109198345c0d5a0b87082a81adc0d8601d300958071c03aa01bf035981b2c0d9a03dd01ac84c14191e059d096482b440c2a0617045981b540dae06bf02d6816d40ea2000906fc812e414b6087d05c48452c043a00f9006d828e401c202130077813fc010a04a9020c82222001306cf036381be415150007800081b3c0332013d0369802340d5606b109198345c0d5a0b87082a8001c001207f700138007c24f2039701f280904169a06d1036a81854127e10c303f181b1c180a01eb036484c14002e0ac708178071c03aa01bf00384005e0df20199010e808ac002e0c0108474007e000e000903fb800040d9e0199009e81b4c011a06ab0358848cc1a2e06ad05c3841540d6601d3000f81b4400320615035c81c2c0196132707c0803240d92000509578040600aa0095057783d7a0193013d0369841540da206150861800640d7200010367811f422ee0f3f036b81b54013b02f7092d4007e000206cf00e98001c001207f700cc804f40da6008d035581ac424660d17035682e1c20aa06b70361809040d721337044b80f8c037a1153046e8239c0fbe07db03e581c440f7607bd035d84b9400b20d61037b8007c18de10dd006481b24013a010708c582c3c1fba01010365807941aee0217032b8436a0203076b0367803f4041e019d00a9403f603d601568064c09040d7206b70003800240fee06ad035881b0c112e013d03698415407c61153046e84b940dee08e7002c81aec037a07bb038881f7c266e0001036780664011a06ab09198345c170e024f09038002c04c600af05fb841640152010f036581c74028a025c804ec1b1c027a06d3082a809040d72000901f181ab40d6e0007035881b0c112e08dd03fb8454c24660d1704738358421ba0059063784b940dee06bb00de81eec0e2207db03ef8250c266e0027000081b3c0332008d035582e1c0d920b4b023980e1c072200c7089e8028404e2021d04e08005c0216010f0365805141f6e06d503a981da404ba009d04ef4031e0d9206bb035881ab418420d2903008110c017f0a730206402860d9e06b7035881ab40d860ac7010b81b540a0a0e308013c001c001207f7000081b3c033206ab0358848cc1a2e06ad05c3804f40da61055035b81b0c004e06b300e98032401420241018c81ae4112e03e300de8454c11ba094303ef81eec0d7612e507d981bdc12b212c500858043c043e0055036381b2c12461207027f84a1201430027035980324000206cf00e98001c001207f700cc804f40da6008d035581ac424660d17035682e1c20aa06d1000c818540d721257086184c9c0d8e0f81037c849040daa0f3f08e5811f40d7606c9003c803f4240d002783a780024000e0001036780664027a06d3082a849e407ca0241006381b440c2a10c3036381be4004e06d501878496c0ede01eb0709804ac19ea0153065781b2a004f013d03698415400020009093c809040da20007030a8430c0d8e00c701f280e5c0e9e07f7036780664011a06b7036183cfc101e064105e58210c08fa0587036484324260a06d70181831fc044e0f5701098055c0d9500098003800040d9e0199009e81b4c20aa06b109198345c0d5606b7035681b0c0d7e0009036a80284266e07f3044b81b4404820319001380fa4037a1153046e8239c0fbe07db03de81aec00b20d35036b817e4248a0ff107f7828a40d9601e902ee80a1423450027835f800040d9e013d036980284266e06d1018c800240daa074f00cc802340d5606b109198345c0d5a0b8703598074c01920f6304a58070c118e11c303658007c004e06cd0281803ec0292059307c082634098204a907af82be4017d00a1800481b540d7e0007000081b3c0332013d0369802340d5606b109198345c0d5a0b87082a81ae4048200c7036881fec0c0e08430861830140d8e06c9037c802840d6612fb00e983e0424ae11cb000281aec188e0079007ec025423dd00a1809e81b4c20aa06b9012081b44000e0009036a8181c218606c7037c81fec1086058707ba830140d9206bf000081b3c033206ab0358848cc1a2e06ad05c381adc0d8600a1077981b5c238a0c8902aa8224c0d7611c709038002c0d9a017306e540286027a06d3082a81ae4048206d10003800240daa0607086181b1c0df2084303fd830140d920a5701a180d040d7e00c70385800040d9e0199004681aac0d621233068b81ab4170e0227007e803e4011e12af090381bb40d760f8104c58472c0dc2010700ea806fc1e0606cd0012c0da422f90009835f8001c000206cf00cc804f40da6008d035581ac424660d17035682e1c0d6e06c30187800940d720241011a81c2c018e0b830113803f401f2016106098023c0202087d00508049c0dbe06f704c58311c19160009036381dbc0259) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8908002c02240da20009000381af4000206cf00cc81aac0d621233068b81ab4170e013d0369841540d8e06f900028032c0dae00db01eb8085c03fa02030366816cc01c206bf01ec8376419ba10c5026081b540d7606cb06688481a01c30001036780664000e06bd036880024011206c700028032c0dae013d03698036c07ae021700fe81b340b66) (ReplayFast.packedGroup 0 0x11f008f081281c5c01ba087900544032e07b207f908df81724238a))))
def a21 : List (Nat × Nat) := [(2,0xcc05b01c00d204f02480d8040011), (3,0x2d80d204901b00d4040011), (4,0xf105b01a40b204f02480d8040011), (11,0x5540b083300fa06102781340920300100044014008), (15,0x1f20f406a83341840be05c02d41600af051026412409104500d005c018), (18,0xd806b828013208804380d402a005), (19,0x3f81e20ef06c03341700b6057825011808803c00d8068018), (56,0x15502c20b504c8254114055024809002200a), (68,0x10105b01c00d204f02480d8040011), (71,0x12e09404441fe0f907b03c41bc0c005702a00fc04101c00c005e029013008001c008), (78,0x1f20f1070033016c07f03e81840b004901c00d8052020), (80,0x5801f20ec073038019a0c105b027813805e02c014006c020), (95,0x4001fe0da06082f01700b004e0248114040), (99,0x3e41e00e606f034019a0c606082f01700b605802b813808e0388138080036), (100,0x33c1820b604881c00d205802480e006c020), (101,0x10007f83e41ec0f107603a01840c105a82880f0070), (109,0x2c00e005e82d816a058028013406c011), (126,0xf907603541820b6030817409a036), (128,0x11105402600c204901c00c005202400c8044010007)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x8b302d68305408320c0e8065c1b1c000206cf044f81b2c027a06d30260816740d621233068b81aac0d6e06ad036180f741ef606b300e984c4423ee036502568256c113500ab8358848cc1a2e06ab035681fbc0ff600aa8054c002c000a06c903688001c000206cf00cc804f40da6008d035581ac424660d17035682e1c20aa0089005481b1c263610c303f7802ae1d3606ba8054c1b440d7a0001036780664027a06d3004681aac0d621233068b81ab4170e1055035b81b0c188207fb08bb811f4180a06d70487822640fbe0841018180f5c182a092308a780f740d650089836881af40da6008d091981adc0d8606bf01ec8202c0ff208eb098d830140d8e07df04208478c229e0343002ac30541131000b800281b240da20007035e800040d9e0199009e81b4c011a10550358848cc1a2e06ab035680564001606c7037c8022400aa06bf01ec8202c0ff203d7060281cd4232e0b7f008381b2c012b130304c6401560da20159009e81b4c20aa0001036780234000a06c90005802240d8e06f9000381af403320055040581fe407ae0c0504218465c0daa012b0920401560da20159009e81b4c20aa0001036780234000a06c90005802240d8e0143007c80154003206b9000381af4033206ab0358848cc1a2e06ad05c3802540daa084304088301407ae07d303f781fec0d7600a900558323c0d6601d3049184c441ebe0217018180d940dae091f02ad811dc160200cb0373804241622098c8065c1b5c0d8e06f9000081b3c033206ab0358848cc1a2e06ad05c3804f40da60dcf009d80374036a00af890881b320157013d036984154000200070368800640d7206d5042181af40d9e06c7040880f5c000a06c9060281f4c015207fb02ca817640332008d035581ac424660d17035682e1c0d9609ff00e3838e40f4e030301e681b5c07ba091f0359811dc24cd00a9835e81b540b2a0811092e80f7c01a209ff01e680d440d6500958363804f40da6008d000081b3c20aa030f06c382f4c24ba06ca8044c1b1c0df20001036780664027a06d3030a8181c0d7e06d50920804ac1b6d000b807c81b44108a0471048f81b5c00160615030381afc0daa08610042c49a41471000b836b803e4015e06d1000c81ae4180a089903fc81fbc1eea06bf035d828e4060600f1046281c64001300850055400160da20007035e800040d9e0199009e81b4c011a10550358848cc1a2e06ab035b81ab40d8600090044800142186084505c480874011e01fd010081b340dae05b3006581afc001600788047c1b3c158e0217036a8141410c50079800081b3c027a06d3082a816cc15a20d7f026081b54182606ca8005c00040d9e013d0369802340d5a06b109198345c0d561055036880224000a10c305c48087400120199086381b5c01f200af004a80154108a0019035c8001c0d7a0b8701ec80f741ef603d3035982f4c0daa0a6904088322414ee05d902e881aec0d960c8705a78002c219e12cb010b8147c0d9a0f8102d9801e4011d) (ReplayFast.packedGroup 3 0x6f907f481dbc03d60fff06be84264056602af015683e0413e20003014381aec1c160d868005c00140d9206d1000381af4000206cf00cc804f40da6008d035581ac424660d17035682e1c0d6e06c30005802a40c2a060702fe8185c0d7e06d5036b8227c1af606cb036681674098200cb062083fa4248201eb023e8450403a602130359833c4227a03dd043e8324c06b2033f04598296c19d20855025d834ec08c60e7b060a4032e0d5606b109198345c0d5a0b87000081b3c033206d10005802ac027a06d300548181c0daa0617044f81b2c0bfa06d706bd81b3409820007035e816740c2a06bf000281b24011a1055035b81b0c0d8e084502388382c24be0585051c81e5c0aae05510632803ec0196))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x503648415422ee06d7000081b3c0d5606b109198345c0d5a0b8700cc8002c043a00ab023e800340daa02f70166808ac003206b9011d808d4000e06bd004681b040d6a) (ReplayFast.packedGroup 0 0x2a626360e0b030a828e418c90003809e81b4c0da2))))
def a22 : List (Nat × Nat) := [(1,0x16c09103801a409a04901e00d8040011), (2,0x5b01c00d204f02480d8040011), (4,0x25c0ae03701a407c03901800bc054029), (5,0xb002d80e006902480d8040011), (42,0x2000f207883a01c80d00678308144070), (60,0x16007f83c41ae0b805b02d40d2050024810406c020), (66,0xfe07883a019e0cd05b01c008203f), (68,0x4402000e806782d80f0070030814008003601a0080022008), (71,0x16008003e41d80e006682d816a05e02c014006c020), (74,0x15501f20d506082e016c08a01b00d0014004), (84,0x5002200fe07c83c41d00cf06682d816007d03801840a004101b00c0040008), (85,0x11007882d816205001b0080022008), (87,0x2000ff07c83b819e0be05b01f80ac036)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

theorem allReplay {f : Nat → Bool} (h : Good4 f s0) : Good4 f s23 := by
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
  exact h23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val) < 2506 ∧ newAt (outRef (0+i.val)) = (0+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val) < 2506 ∧ newAt (outRef (64+i.val)) = (64+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val) < 2506 ∧ newAt (outRef (128+i.val)) = (128+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val) < 2506 ∧ newAt (outRef (192+i.val)) = (192+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val) < 2506 ∧ newAt (outRef (256+i.val)) = (256+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 37, outRef (320+i.val) < 2506 ∧ newAt (outRef (320+i.val)) = (320+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeEq (i : Nat) (hi : i < 357) : outRef (i) < 2506 ∧ newAt (outRef (i)) = (i) := by
  by_cases hp0_3 : i < 192
  · by_cases hp0_1 : i < 64
    · have h := routePg0 ⟨i-0,by omega⟩
      rw [show 0+(i-0)=i by omega] at h
      exact h
    · by_cases hp1_2 : i < 128
      · have h := routePg1 ⟨i-64,by omega⟩
        rw [show 64+(i-64)=i by omega] at h
        exact h
      · have h := routePg2 ⟨i-128,by omega⟩
        rw [show 128+(i-128)=i by omega] at h
        exact h
  · by_cases hp3_4 : i < 256
    · have h := routePg3 ⟨i-192,by omega⟩
      rw [show 192+(i-192)=i by omega] at h
      exact h
    · by_cases hp4_5 : i < 320
      · have h := routePg4 ⟨i-256,by omega⟩
        rw [show 256+(i-256)=i by omega] at h
        exact h
      · have h := routePg5 ⟨i-320,by omega⟩
        rw [show 320+(i-320)=i by omega] at h
        exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val) < 357 → wantedMask (newAt (0+i.val)) = get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val) < 357 → wantedMask (newAt (64+i.val)) = get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val) < 357 → wantedMask (newAt (128+i.val)) = get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val) < 357 → wantedMask (newAt (192+i.val)) = get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val) < 357 → wantedMask (newAt (256+i.val)) = get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val) < 357 → wantedMask (newAt (320+i.val)) = get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val) < 357 → wantedMask (newAt (384+i.val)) = get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val) < 357 → wantedMask (newAt (448+i.val)) = get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val) < 357 → wantedMask (newAt (512+i.val)) = get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val) < 357 → wantedMask (newAt (576+i.val)) = get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val) < 357 → wantedMask (newAt (640+i.val)) = get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val) < 357 → wantedMask (newAt (704+i.val)) = get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val) < 357 → wantedMask (newAt (768+i.val)) = get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val) < 357 → wantedMask (newAt (832+i.val)) = get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val) < 357 → wantedMask (newAt (896+i.val)) = get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val) < 357 → wantedMask (newAt (960+i.val)) = get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val) < 357 → wantedMask (newAt (1024+i.val)) = get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val) < 357 → wantedMask (newAt (1088+i.val)) = get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val) < 357 → wantedMask (newAt (1152+i.val)) = get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val) < 357 → wantedMask (newAt (1216+i.val)) = get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val) < 357 → wantedMask (newAt (1280+i.val)) = get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val) < 357 → wantedMask (newAt (1344+i.val)) = get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val) < 357 → wantedMask (newAt (1408+i.val)) = get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val) < 357 → wantedMask (newAt (1472+i.val)) = get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val) < 357 → wantedMask (newAt (1536+i.val)) = get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val) < 357 → wantedMask (newAt (1600+i.val)) = get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val) < 357 → wantedMask (newAt (1664+i.val)) = get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val) < 357 → wantedMask (newAt (1728+i.val)) = get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val) < 357 → wantedMask (newAt (1792+i.val)) = get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val) < 357 → wantedMask (newAt (1856+i.val)) = get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val) < 357 → wantedMask (newAt (1920+i.val)) = get4 s23 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val) < 357 → wantedMask (newAt (1984+i.val)) = get4 s23 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val) < 357 → wantedMask (newAt (2048+i.val)) = get4 s23 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val) < 357 → wantedMask (newAt (2112+i.val)) = get4 s23 (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 64, newAt (2176+i.val) < 357 → wantedMask (newAt (2176+i.val)) = get4 s23 (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg35 : ∀ i : Fin 64, newAt (2240+i.val) < 357 → wantedMask (newAt (2240+i.val)) = get4 s23 (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg36 : ∀ i : Fin 64, newAt (2304+i.val) < 357 → wantedMask (newAt (2304+i.val)) = get4 s23 (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg37 : ∀ i : Fin 64, newAt (2368+i.val) < 357 → wantedMask (newAt (2368+i.val)) = get4 s23 (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg38 : ∀ i : Fin 64, newAt (2432+i.val) < 357 → wantedMask (newAt (2432+i.val)) = get4 s23 (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg39 : ∀ i : Fin 10, newAt (2496+i.val) < 357 → wantedMask (newAt (2496+i.val)) = get4 s23 (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i < 2506) : newAt (i) < 357 → wantedMask (newAt (i)) = get4 s23 (i) := by
  by_cases hp0_20 : i < 1280
  · by_cases hp0_10 : i < 640
    · by_cases hp0_5 : i < 320
      · by_cases hp0_2 : i < 128
        · by_cases hp0_1 : i < 64
          · have h := newPg0 ⟨i-0,by omega⟩
            rw [show 0+(i-0)=i by omega] at h
            exact h
          · have h := newPg1 ⟨i-64,by omega⟩
            rw [show 64+(i-64)=i by omega] at h
            exact h
        · by_cases hp2_3 : i < 192
          · have h := newPg2 ⟨i-128,by omega⟩
            rw [show 128+(i-128)=i by omega] at h
            exact h
          · by_cases hp3_4 : i < 256
            · have h := newPg3 ⟨i-192,by omega⟩
              rw [show 192+(i-192)=i by omega] at h
              exact h
            · have h := newPg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
      · by_cases hp5_7 : i < 448
        · by_cases hp5_6 : i < 384
          · have h := newPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
          · have h := newPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
        · by_cases hp7_8 : i < 512
          · have h := newPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
          · by_cases hp8_9 : i < 576
            · have h := newPg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
            · have h := newPg9 ⟨i-576,by omega⟩
              rw [show 576+(i-576)=i by omega] at h
              exact h
    · by_cases hp10_15 : i < 960
      · by_cases hp10_12 : i < 768
        · by_cases hp10_11 : i < 704
          · have h := newPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
          · have h := newPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
        · by_cases hp12_13 : i < 832
          · have h := newPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · by_cases hp13_14 : i < 896
            · have h := newPg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
            · have h := newPg14 ⟨i-896,by omega⟩
              rw [show 896+(i-896)=i by omega] at h
              exact h
      · by_cases hp15_17 : i < 1088
        · by_cases hp15_16 : i < 1024
          · have h := newPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · have h := newPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
        · by_cases hp17_18 : i < 1152
          · have h := newPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
          · by_cases hp18_19 : i < 1216
            · have h := newPg18 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
            · have h := newPg19 ⟨i-1216,by omega⟩
              rw [show 1216+(i-1216)=i by omega] at h
              exact h
  · by_cases hp20_30 : i < 1920
    · by_cases hp20_25 : i < 1600
      · by_cases hp20_22 : i < 1408
        · by_cases hp20_21 : i < 1344
          · have h := newPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
        · by_cases hp22_23 : i < 1472
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · by_cases hp23_24 : i < 1536
            · have h := newPg23 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
            · have h := newPg24 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
      · by_cases hp25_27 : i < 1728
        · by_cases hp25_26 : i < 1664
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
        · by_cases hp27_28 : i < 1792
          · have h := newPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · by_cases hp28_29 : i < 1856
            · have h := newPg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
            · have h := newPg29 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
    · by_cases hp30_35 : i < 2240
      · by_cases hp30_32 : i < 2048
        · by_cases hp30_31 : i < 1984
          · have h := newPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · have h := newPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
        · by_cases hp32_33 : i < 2112
          · have h := newPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
          · by_cases hp33_34 : i < 2176
            · have h := newPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
            · have h := newPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
      · by_cases hp35_37 : i < 2368
        · by_cases hp35_36 : i < 2304
          · have h := newPg35 ⟨i-2240,by omega⟩
            rw [show 2240+(i-2240)=i by omega] at h
            exact h
          · have h := newPg36 ⟨i-2304,by omega⟩
            rw [show 2304+(i-2304)=i by omega] at h
            exact h
        · by_cases hp37_38 : i < 2432
          · have h := newPg37 ⟨i-2368,by omega⟩
            rw [show 2368+(i-2368)=i by omega] at h
            exact h
          · by_cases hp38_39 : i < 2496
            · have h := newPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
            · have h := newPg39 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h
end C6SharedPacket
open Replay ReplayFast C6SharedPacket
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi
  by_cases he : i < 9744
  · exact h i he
  · have good := allReplay (seedInit f h)
    have q : i-9744 < 357 := by omega
    have rr := routeEq (i-9744) q
    have ne := newEq _ rr.1 (by rw [rr.2]; exact q)
    rw [rr.2] at ne
    change Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) (i))
    rw [show i = 9744+(i-9744) by omega]
    change Replay.Sat f (wantedMask (i-9744))
    rw [ne]
    exact good _
