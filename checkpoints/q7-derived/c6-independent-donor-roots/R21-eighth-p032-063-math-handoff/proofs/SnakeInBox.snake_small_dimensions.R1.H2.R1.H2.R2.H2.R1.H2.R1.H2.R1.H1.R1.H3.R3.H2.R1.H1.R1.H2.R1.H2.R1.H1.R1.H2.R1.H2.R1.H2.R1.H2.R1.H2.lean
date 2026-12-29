import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 22 then (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x920249092824b096824f1d287440b2864219046401a5c69318d06321a6c6a8054014f1a58695052c14a05246921a44690194808d023064902286450224088021c63e02141b306e01be07403fd0fd83f50dc4413101013204c03fc0fe43f80fcc3f204ac12a04a005c016c11d0470119 else 0x1a8069f1a94b58259d7c15e74617245861a2d58b555f017b25e70ace0e849340e903c40ec83a7104096625897b15e6c27109cc91209d827e27a4923257495b257c9580580964057815d256815a2554954055c95314b052113a04e713985091420734138450c142c736138979a1e24750) else (if page < 3 then 0x5d817305c817139bc17039ac16f39a0e6702ec0b702d80b538f40b302c8e365f0d7b45e7c82a21408dd23388d02b487ec1fb8ac52b087ea2b20c8d2afcacc1e309eb1d8075f1e1c9e7279075e1de89d51d6cc51275077e276475c1df49d831309d3312d7cd5f0979e251066919ac6a1 else (if page < 4 then 0x1774ff816fcef63bd45d23ea0eea5fe57f15f457c65e883d10f903db106c41a39e041f107841939d4e745fc17d85f417c55ed97a10d4c3670d78e483910e433908f493d14f433d097e35f5d7cf5f117b55e80f143bec2a10a882a50a9c2b10ab4f153bf4efc3900e3f38f8e3938c8177 else 0x3ed4fb31f58fba424508c3ec8fb91ebcf161e787ad1eacf131e74f101e9479b3c1d0851e910843c187a81e70f0e43287a74324f0d3c1507c5f657c75e906761a1067719f46ad1ab0e2b189c657393105440cc5ea40e45e617145c33c045c23bf85d61750faf3bb85b83bb4eec1778ff9))) else (if page < 8 then (if page < 6 then 0x2b752022bbd0142ba8a0b3c98a0a28a8f232824f222818a223c78a213c74a072890f20288cf1f60158015ff17f45f7d7da5f497c85ee97a522b502422b88c122dc8b123b503a23988e540c48e823b08eb40c87e540290d11fd9001433112e1fe100900007f5433900043f87ca3ef87d7 else (if page < 7 then 0x5f857db5f517ca5ef17a74374ce5338ccd93380cdc33d8cf833d51dc33e529a3198ca732ed0d932a90d84a70cb7435d1c4435927e316909b3158c5942651bd316127c604980a60097fd5fd57d35f257bb5e98b412cc0b3c2cd4b4c47611f1474120347491ee2b78aeb2bb90122bc1015 else 0x37d91a337e519546611a0469d19a383d1a1497ce1146952654bad81a603580460017f85f897cc5ef97a94498d5a3560d53353cd6f35b113235b4d7444ccd6e606581760517ff5fdd7dc5f557cb5ea0d2e34ecd3634bcd344478d41446d11a60453014409816604d80b601d7fe5fd97e9)) else (if page < 9 then 0x542550823d156f542954f23d55805431552541d55951b87131cac71f1c647c11f007be1ef47bc1efc6bc1ae06b7512c6b651246ba55046b5512144754f53fd19893fb4fe866554b46614fe466454a93f8518c4a1128c4c9185060918454d953d944210a54ef53b842650f53eb50d519e else (if page < 10 then 0x3414cff5574d085585603557160055696575579602556d660557d601597cc7c31c8c7531cd54657d8cbf3300c383108c3930e964e53aca8b2a94a8c2a5caf453f54fb57c5477267c9b526809a2290d48d576ca4157b145725c545625d8974514c97357a545257a08c423d88f0543d558 else 0x5b956e45b716d551f0ee33b24eca3b2ced43b394935ab14915b0148e3a18e855178e8851716bf3a1d45b5aed6ba396ce5a5040e5f503ce59503540c5aad6aa564cdc03754dc63708e14566d5a1385d59d3854e18567964738695a059c4d835621631560d664561562c5a0962e5988ce9)))) else (if page < 16 then (if page < 13 then (if page < 12 then 0x5c9d6d65c9973542d10c242ed72841e506a41cd06b41b107042890a354dd535417905d5c6d05c5c6971941395205b5151d5bd1517547d51e5c095185b4551b5bcd6cd3fb0fda3f6cfe63f88fdc406501e540d50053fd6c654095015ba54fe5b096c33dfcf8c3e04f855ba0f575b98f55 else 0x56951b2569d1ac56b15a644a113a44fd58c563913c5c1913d5c2173944f958b5c25140563573a5c157075ce110c444110d55dd5795be112455ed12055d96fb44855785cb56f75cb16f65d2d6f95cad0df43c956643d956c55956db55a55635b615685ca56d743d556b5b6956a5cd96d9) else (if page < 14 then 0x4a292864a21294596972f4a6165c5ccd76a4a5d65b5cc578a494d24b494124d5c557145dd97165dd11f9482963b5c3163858f963a5c2d63c5c351cd471d1c8478960947851e3582160f5b851e5583160b5b7576358396e058356df5db1599464517f4625184460d18146a95a446ad5ab else (if page < 15 then 0x5a8975c5e197875a997885e513a94e913a24e853a04e793ac4eb53b05a4d3b25a593b35a5d6984d913614d813724dd568d5d552fc4c1d3085a257805e3966f4b9d2e24b852db4b7d2dd59d567659e567759e967c5d2177859a166659b12a3599d73c4aa166d5d0177259ad73e5e3128b else 0x5d591295d491125d090e45cd10c75c9507b5c610525c410305c00fee5bc4fa65b8cf415b316b95aa0e303765690357d67033ad65e31f56565930b535894aaa57f09b8579894f56688ca553473254f068f549c63054104d353b43f051fc2c0607581e608182260913b64ed13bb5a7569e))) else (if page < 19 then (if page < 17 then 0x2868a102814a0427e09f527c09ed278c9e0277c9d627289be26f47b31e507721dc47701dbc76e1db476c1dac76a1da47681d9c7651d9075919445fa17bc5d916cc596154054e153454b152453314104ee10017984edd7975e5936e5e557934ba17924a6578f4a3525c5dcd1ce5d69192 else (if page < 18 then 0x3094c173030bfc2fb0be12f44bc42ec0c452e6cb8f2da0a7029b0a6729849892608dcd243cc4124386f61bd06f31bc86ef1bb06eb1ba86e81cbc6e31b886de1b606c61b1072e1b0938836a8c3726cc72a118045710dd3860c9cda40c98c360c947290c9125e37fcde73784dda28cca30 else 0xdf8a522494a4d2960a50292892e02900a324807f11a744031921103347c7fa1f70d171fdc7da1f447cd0e1006a0dd406705901510534133047811a0238068017405905ec0c1005d83a60e5837486d1454194d9b3668d973658d933640d8d3630d8b361cdd63614c6a3188c61317cc2b)) else (if page < 20 then 0x513144a510d44150f943650d143350c93fe4ff13f34fb93ed4fb13e94f0d4454f4105b416927b3f14fc346f0fc447c11bb479d1ea3a051be4400f4c1f4cc5334f4c523444a4e3454a4f343c57c15e89c914d4ab61568ab526e51f43510383350838124b037b24a8b4b0e00b4424a0a57 else (if page < 21 then 0x545964954555ff54495fe58a162757f54d153a568e53995e453895e059294e559215de58914e358815dd586d61e586961950295df50215dc501d5da56254f853dd54555114f4560557f53d554253855315379570537d52f52a5685563d58755e957155b94e04fd93f453754db4fc9458 else 0x42ac1662678ae533114ae5840dce531117e0aed2452a842843e8965559517235e356535e2d7895bfd7685bf97825d9977b58896ef5df95fa57e56ca5dc15f85db576b57855e357896b65d895c65dfd7715db97695d856ed5bb17205bad71f5d296595a2d572596168159fd683594164f))))) else (if page < 33 then (if page < 27 then (if page < 24 then (if page < 23 then 0x26504a8521537b52b4dd43e2d36d53a89aa526947b26951823b8487836e46aa505c4a63714288337cdd00aa94c3275d2e0441c1e734ad18719d548345cca7f0054f833e1c898289c88b5208d28223436f496c35f520436b57340214e6139a310d5b652acaa82a444af32583644df9484 else 0x60cd83260c583060bd82e60b528f455c4d104dc4cb32c02520f081ff422c4f62964a8a38a8fad04e099c332c5ba36c8ea51dec4983ab0dbd4584db82a490c648c90be2640b3813d58351c09254462115526d92421250cdb1cdcd385714f89500cdca4d8c9a63b304fc4e8c5af496440f) else (if page < 25 then 0x34005e4d711093b4d3270f151f72f207533724cc633f8905240c90123fc8fb23e80102914a46246033f0e2001d03ac0e4039c0e803980ee00a402200a002500b402600b8024008c02c1f807df243090b24286bd1cc000c03211b83760d0e3434c48311ce2538910f943e983860d9834 else (if page < 26 then 0x528c46c4d38d4d228ccd04ea04c156ecc2d47d52285748c9441d0d7a4ca089549393d63aa43d34930896223910e4ee10a74f69614491d06d5070ea0371049d4c8138e57212b057255bf2464a3957953d157289912994ad04a24fb64204c4f575499d571135f43684c31c592ec33554a0 else 0x315cfde2ca8dcf40a074b2a391b74b6935d14a41ed39a949d41dc3be31d04e95a9cf6237444352aa52c85b8890723e0c5b1308d0b3ac15ce45c4290131922a49253e634292903aa0fd236f94794f5125526fd1f649048d30d5ccd634d52362fa4b840db835641894a552fd4b74f947e1))) else (if page < 30 then (if page < 28 then 0xec106631408c333055b941e90b902b89af45e0ee037312431cb06dc530893c1b4c9b7509ce2341c51bf1c9d0f81bb807b372d2e64da811731181af0b183681d5935b06588901f50c31097c4c006a123c0afd44e1c9917b064099331391a449282c20b10314323d5b204c4948198139f else (if page < 29 then 0x2f536802bc6181c70f5d3a9d2cf31fc17f28ac29f52e40d91eb027c4ced2e34b0cf6f07cd44f01f83a91a20eaa0b0423722b071e1c540624dad629053809802493ef088890908808240b9498f203d3e44f789ac5741474570c0822a6907f33382e60b0c2d92a7091116f0ed922fc21f else 0x445432f091849e0a79451075ccdd45e45753be51b94700c6f30f8c3f2a9895e4465471315484b2a1cd95370c94d086421712043e60ae4dbf0cad34d2c852923e180200678720072cf950bdc7053aaca661f74b3f4fc01aa08b4626125c709025cf7e4e2405151815c74b1824e1d01248)) else (if page < 31 then 0x3e443a60e94e1e44c42e14dbd4020448c6536752ed074c22c356d4d2410c3025494c3b52ecf0f4ea95af0ad000f548430f0c243080c100cc2774a643db51650bb00a80c588b84d583633ac53241178da8490139008343f13704dd24ca92c416f54c5086d148358c21d29ace9e333d326 else (if page < 32 then 0x58549373a3541b0d9406501045230aa4b131788e2e4c447040360cd81e09251418cc9e3cbc247388922956d52c24cb888c16ec0cf39f4c2e0410f271a042e047181cd4870f243a883da010121849100e306e4c5e0f8d1760b8d391038915f1cb401436192ac175d32f2950b172cd8122 else 0x11d0aec26d04875329159040c2102b44b4939a515850a91f248d0cae2434828315007034f14cc532485a0c8d1d91e0c0df070807d06082ef01d089e3de049f028430611e43e1592c34c1168eff3c004b631a40081884c600e8c4b524fc4ba06b51770c843663a2833d51c0ff43610cad)))) else (if page < 39 then (if page < 36 then (if page < 34 then 0x42a8f9d4a44e943f2421803392843134ecd38808813f949a70a54f9a24207cc1cc4c491af84e4453c1fa013cbb84a6c85552cd3214cd93854d1444304807de05e93e32f08c10170403e427cc010455330030006d02fc4ad55f13cd114d5923d7cac34c2d6114c5561301bd31f19a82de else (if page < 35 then 0x375cf9c3330619193923152f521e03e01d82f2d17a00445c42df145a3b18f9e4098f631e3c0da255c1dc0064b8d4b609e618709cd38d02962c6d21f354092448b41bf4da41da06ec241452845408fc1074e3c987131cd5441a163f2f405e714c0af1014061b069418d4c7026f02f0c64 else 0x1dc0d3004d15c13405e44958c443cfd4ce252494c3988e63252ce2f38b50530fb43e818bc62b18b068918b43ea5a6c106056c3870138fa30a8121a1f414000c68e95491909a075440e4c6471a0ba82da30c853902c432a485d33a51e00d60654ff651cc0dd0bf014003fc75800c845d)) else (if page < 37 then 0x36241e136381df04212155164a931b9c99604e42eb069817c0c5d035486403a09601024e288d44d1861f28d90374b792ca2be844c4238e58534ca3c4f3c77c4f38b502d3d61757bd1de23b8a2e475000133f54cb4a7d6184a4cc9d48484cf0a18f3c45a8ef13be070b1c2923e3dd4fb7 else (if page < 38 then 0x3100b6706a45801b941b411549812de87c615a458a2ec82e2012d0a85828bd85018b9e4d0897812e007805f83e20b5d15a2eccb800fa412c303c2d5268c16805a83b8317478b05e062009fc5203ae418329b92e43620fa4026445c116c27d029cc3d363c45902e02d4006d46627bcf84 else 0x62998b16729a1461f1a3368fda2b4fdd2be11b40c7302848009c863934e46d51b24f7b30181e0047c51636445740384b480618eae2fcc7a618186cf202cc230b2419c2eb4b883ad0dc80648ae6368cab82dd419808d42d21b0d3a51de0491505153b30d40ad09545901b38d260024b73))) else (if page < 42 then (if page < 40 then 0x64c59bf66e5989619da3862c99f5666d8b0682195b61498bc65418f3652d84668c5916610185d67499d4685d8c7612d8d861319bc6385a1e6755948693d9eb6341a25689994663998e061858e26845a0762b18ad63a9913664584361f58f761e9a5464c986266e19fd67f9949664d9f0 else (if page < 41 then 0x7061c167151d0c70b9c2171f1bf86fd5ced7011bed7025c6572e1cff7411c0f7101c5e71b1c6b7005ac46e81b1e6b09acc6eb5bd16d8db126a95bbf6f61aab6e25b2a6b35a906e51b9a6cbdab66c65b696b89a786f05b1b6971b0a6f59b8e6c71bb66e9db8b6e19a9d6c85a806bf5ad8 else 0x7d79e5f798de7d79a5e847a09ebe7d8de4a7c35e3c7da1f067af5f5a79bdf2d7c59eef7bf5e627ad5f5079d1ed37a6dece7bb1e467c41d7f7655d2277cde2978a1d377491db275ddd7076f1de2785dde47641dd0775de11768de09776dda576b1d4e7109cd37369bec7435d1c7155c5a)) else (if page < 43 then 0x80b1f75805df967f7603a7e21fe87eb5fee802200d814df9f8059fed7e29f867f4dffd7ee60397fd206e80ba06b7df1ef27b31ec07d89e527c1de667ba5ee27a61e9c7c21e3e7c45ea17c8dede7db1eaa7aadf3f7909e887975e917a31e687ab1ed079c9e3d7b49f217bd9e6c7c61e48 else (if page < 44 then 0x85b60fb84da118830e09883060ba82e60a583220c783e20f7855a11c828a14382c20ec83da124848e11b83ea0f9847e11e83760d77f82052801202881edfd77eddfef80fa0777f6a0797e6dfe47ea60367fde01b7e51ffe80de0247fe9fa581bdff27fd601c81960707f7dfd87ed5f78 else 0x86260db839a0e7838e121826a0e0834a12283920b4839616284d6108838a0d884820cf84ae104843e11a83fa0f4824a0f385fe18884d20da83c211d83860de))))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 3 then (if page < 1 then 0x1b6068f90991d8304548ab2ad05c0b02d2c45a82a0d50501800f00508045cac80d20e1c42603e7104c09392f08405c950d71863a01b13228c1f81780c1fe00c5101b2a88600c8021b85cc2682507e1e43a81c0dc18467057 else (if page < 2 then 0xe6440498140fe138b58f50a06383a0d110a09c1d0450ca1a87c8120860c40c1cc0d04047193f162128698e522419c7b0cd24217c2905301201c7734b2aa4883b0d21d22a0684420682b518c150b8594170d819031c110d4 else 0x29c54cbc8151142547102b0a23f0330381e62fc4e16c2801b01507723a520348a71022d40e88c10c6cce58ef0640dc6b13814a03c3d5602981c04d9420164145b0c0000480438631f45984b0dd2681882d0301b26a83e0f8)) else (if page < 4 then 0x2fc08c630350ba2cc730210b22080f8b8096260579690ac48c458ae2820cc48020052280ba00e12e330560b918a478590c2076720032ea29e1602405b1065441208d12227c4787d1da1ac133f42923adb503911c3104f10f else (if page < 5 then 0x2dc0b0b400a1e802032135230978840aa250e543c0101bc5e8700b721cbd4d00b01e4178af9d52ec89cd91581c23c4ce0b420c2689f0805446ac222c13ea3f8520ca07a4dc9e90014c3a88d07b1be118238132b6cf52d9a9 else 0x428f01be14a0aa1c86d1252da4447b8e42584a4abd592f80f05d95217a21008914092324b889408213c898041cf064440f017c4d80092e)))
  (v >>> (11*(i%64))) &&& 2047
def newAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 22 then (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x38921f566d9c588b44f065f84b7527cd4840a914693e5c2b5ce2f3932410d17f105f0e87a8b54a04080f81a690f0d5787c821b2a3304d390501449cf0af3a2b364594809032828f else 0x3d8599881842640d31561440a753fd884c96b400ed0ae651b952672f2d4df3946218042e2d499f6476a215eed6003bec6312c1656e77a51e812257998a9ed582c18e1153587e962b) else (if page < 3 then 0x5950ea768aada1c0f4962454d1c7d374c72878bb094e11c4d0724e5442d3711b4046d0e667306d0b14ac6878f271a25754c3eda19ee966b0da0a476aeed14546a8ce75269bd94f18 else (if page < 4 then 0x9c4ad0b6b422cda80ae974f13b59c9e3d4450155963b634289e1aa3be4c15c32ae63f2d83cbd100b1fd8506440e274604030940e84db4004b8e2b44429c43213f5bec20db707490 else 0x324661b68b45a2d09c8750a7087b4062d02210502d15bb4076b53310da2c16877148b68eb43795768b4426d137155a2d150a497ebc7e604aed168b45a2d13513c6d2568b45a0cd0c))) else (if page < 8 then (if page < 6 then 0xb43fed157b44b97b68b448ed0e5055a29b68b44febeb03c8c9e13db42288d68b40ced16892da2d16881da05320ac8dca60f5f551a5686bafed097b45918eaab405ed168b4251d6af else (if page < 7 then 0xb45a2d168b45a2d168b45a2d16851486d168b45a2d1688b20a0168b45a2d168b45a2d129b45a2d11db45a2d168b45a2d168b45a2d168b41dad168b45a2d168b45a2d168b45a2d168 else 0xb45a2d168b45a2d168b45a22768b40f6d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a24968b45a2d168b45a2d06850da2d0dab45a2d168b45a2d168)) else (if page < 9 then 0xb45a2d168b45a2d168b45a2d168b45a09368b45a2d168b45a2d168915a2d168b45a2d168b45a2d168b45a2d00eb45a2d167b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168 else (if page < 10 then 0xb45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b44dad16880da2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168 else 0xb45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b445ed168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168)))) else (if page < 16 then (if page < 13 then (if page < 12 then 0xb45a2d168b45a2d168b45a25568b45a2d168b45a2d168b4362d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a22968 else 0xb45a20568b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168) else (if page < 14 then 0xb45a2d165b45a2d168b45a2d168b45a2d168b45a2d168b4316d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d1682a5a2d168b45a2d168b45a2d168 else (if page < 15 then 0xb45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a26568b45a2d168b45a2d168b45a2d023b45a2d168b45a2d168 else 0xb45a2d168b45a2d168b45a2d0c8b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d166))) else (if page < 19 then (if page < 17 then 0xb45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a28d681b5a09168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168 else (if page < 18 then 0xb45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b4132d168 else 0xb45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168)) else (if page < 20 then 0xb45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168 else (if page < 21 then 0xb45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168 else 0xb45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d098b45a2d168b45a2b168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168))))) else (if page < 33 then (if page < 27 then (if page < 24 then (if page < 23 then 0xb45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168 else 0xb45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168) else (if page < 25 then 0xb45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168 else (if page < 26 then 0xb45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168 else 0xb45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168))) else (if page < 30 then (if page < 28 then 0xb45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168 else (if page < 29 then 0xb45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168 else 0xb45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168)) else (if page < 31 then 0xb45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168 else (if page < 32 then 0xb45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168 else 0xb45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168)))) else (if page < 39 then (if page < 36 then (if page < 34 then 0xb45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168 else (if page < 35 then 0xb45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168 else 0xb45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168)) else (if page < 37 then 0xb45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168 else (if page < 38 then 0xb45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168 else 0xb45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168))) else (if page < 42 then (if page < 40 then 0xb45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168 else (if page < 41 then 0xb45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168 else 0xb45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168)) else (if page < 43 then 0xb45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168 else (if page < 44 then 0xb45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168 else 0xb45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168b45a2d168))))))
  (v >>> (9*(i%64))) &&& 511
def seedCode (i : Nat) : Nat := let page := i/64
  let pair : Nat × Nat := (if page < 22 then (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then (0x4600b0038010006402c014004460130038010006402c014004460130058010006402c01400446013005801c006402c01400446013005801c008003201600446013005801c00800320140044c8164042019b20390108067901080640136407201900acc8084032015b202100c8056c80e4032017e404201900bd900c805c02b0806402e0159904b806402f2e05701b805e5c06e017003d701b805c00f2e03700c805eb80dc0320179700c805c00f5c032017003ee01900b801e5c03e01900bd700f806402fb807c0320179502a80d402b2a03500a8016a80d402a005aa03500e8057500e805400b2a05500c805654032015002d500c805400ba806402a005aa01d00c8057a01900a801620050018008002200e006002220090018008002200e00600222009002800c002200e00600222009002800c00400110060022440a2011007c8808402200fa2021008803e1008803c01b1e04f017803e780bc03e00f8f017803c00f3c05e00f003c7813c02200f8f017804401f3c05e011007cf00f804401f7807c02200f8f008803c00f3c02200f003de011007801e24052009002d2019004801624052009003c9014802400f48044012007,0xda30d3f0cdb0c770c130baf0b4b0b1c0aee0ac10a930a640a360a0809db09ad09800951092208f308c5089608680839080b07de07af07810754072506f606c8069a066d063e060f05e105b40586055a04f60492042e03ca039b036c033e031102e202b402850257022801f901cb019d01700141011300e600b7008a005b002d0000) else (0x3b80dc04e017fc06e02700bf701b80cc02fdc07e037019f2037019809e6a1299a8446680b401e00e006a0320120052680b403a00f00700350190092680b403a00f00700350120052cc0e6035019f301b80d40672f094cbc2332f088ff03780fc05f2e05700f806002f015009801d2e05701b807c03001780a804d2e05701b806002f015009801d2e05701b807c03001780a801d2e05701b807c030017809801d2e05701b807c02f015009801dbc07e02f007d780fc05e027af01780ac04f2908cca42232803400e006002901300900112805400e006002901300900112805401a007003001480980492805401a006002901300900112805401a007003001480900115206901c80a6a40d2029012d481a4052027d2039014809ea414e029013f2037014809e9c05e027003d380dc05e027dc05e027003d380a404e007a701b80a404fb80a404e007a701780a404f9c05e029013de029013801f701780a404f42061010804708104042011a1010806402384042019008c101080640238404201d008c101080740238404201d00cc201d00c80470808403e0118202100f80470808403e0198403e019008c64223e40b203900cd08264042019,0xdba0d8c0d5f0d310d030cd60cc00caa0c460be20b7e0b4f0b210b0b0af50adf0ab10a4d09e90985092108bd0859082b07fc07cd07b707a1073d06d90675061105ad057e054f052004f204c3049604670438040b03dc03ad03800351032302f602c9029a026c023d020f01e101b301850157012a00fc00ce00a00073005d002f0000)) else (if page < 3 then (0x31c09e047003d7027811c00f8e049023801f3812408e007c702b812408f5c092047003e3813c0920479e049023801f3813c092047ae04f024811f140aa045002e5026811400b5409a045002e2812408a005c502a812408b54092045002cd024811400b5409a049022d042534108cd0422340040010407c03c01c00c004140060020008203e01e00c004182081020808704082039010e0810407a021bf03f80fc05ffc07e02f00fff01f80dc03f7e03f01b80bff80fc06e02ffc06e02f00fff01f80ec05ffc07e03b01bfe03b01b80bff810407e02fb903c80e40337207901c80a6e407202900cf901c80a4033e408203900cdc8104072029f204101c80a6080e4052019f203901a8067c80e406a029e406a02900cf902080e406b04072035014f901c80dc033e4072037014f20370148066080e406e0198203901b80a7c80e406e035e406e035014c101c80dc06b37097cdc25337088cd816c07601f00e006e0320134d816c07601c00dc06402600b4d816c07601f00e006e02600b5b80dc04e017,0xc0a0bdb0bad0b7e0b500b210af30ac40a960a680a3a0a0b09dd09af09800951092308f508c708b1089b0885082107bd078e075f0730070106d306a506760648061b05ed05bf059205640535050604d704a9047b044c041e03f003c2039403670339030b02dd02af02820254022601f801cb019d01870171015b00f70093002f0000) else (if page < 4 then (0xc20510278047881840a204fa204f02480478814409e049c205102781268813c09a011c205102781368813c09a049a785369e149a784be9e129a784469c0ce037014009e04a023003a9c0ce03701780a004f025003a9c0ce03701780a004f023003b7813c08e00fbe04f023803f7817c09e047de04f025803ef813c09600f9e04b023803f7813c096047be04f025811e9a149a684d69a12fa684a69a119a68446980cc036014009a04a0220032980cc03601700a004d0250032980cc03601700a004d0220033340a204d022ed026812c08b7409a04b022d1026812c08b9606b027812f2c0b604d025eb02781340976c09e04d025d242834909ad2425f49094d2423349088f90348164093840b2051024d200d0058028012408c044004520190058028012408c044004520190068028012408c04400452019006802c012408c04400452019006802c014009204600452019006802c01400920440046481a40b2049c902c8144093a40b2051024e481a4092045c902c812408ba40b2049022e9028812408ba4092047022e3815c08e007,0xc780c4a0c1c0bee0bc00b920b640b360b080af20adc0ac60ab00a9a0a3609d2096e0940091208e408b60888085a082c07fe07e807d207bc07a60790077a071606b2064e061f05f105c3059505660537050904db04c504af04990483046d0457042903fb0397033302cf026b020701a301740145011700e800b9008b005d002f0000) else (0xdd02e815409bf40ba055026e102e813403bf40c205d026ee81840ba055fa06102e8157081740aa04dfa05d02d8137640f205900cec81e40b2049f20590248067640c205900cf90308164033b206102c812708164092019f206102c8127c81640aa019b20550248067c81640aa049d903081640ab840b205500cf903081640ab840b2055024f902c815c033640ae04900cf902c815c093b206102c815f081640ae019f206102c815f081640ae049b205702a8127081640ae055ab84d6ae129ab8446ac0d602f01600ae052023005aac0d603b01780b0057029005aac0d603b01600ae052023005aac0d603b01780b0057023005bb815c08e017be057023805ea80d403a01700b00550290112a80d403a01700b00550220053a815408a015ba0550298116d815c0aa0538103881840a3a20610288047440e2061028f10308144023a2051024804788144092011d10308144093840a2049008f10308144093a205102680470814409a011e20610288137440a204d024d10268124023c40a204d024e10288134093c40a204f008e881840a204f,0xc8c0c5d0c2f0c010bd30ba40b760b480b1a0aeb0abc0a8e0a5f0a310a0209d409a60978094a091c08ed08bf089108630835080707d907aa077c074e072006f206c406ae06980682061e05ba055604f204c40496043203ce03a003720344031502e602b70289025a022c01fd01cf01a101720144011600e700b9008b005d002f0000)))) else (if page < 8 then (if page < 6 then (0x71037813c05fde07f03881bff81c40de02ffe071037813f881bc0ce02fe90348124053d20790348127c81a4092029e903881a4053d20710348127881a4092029f2071034812748194092029f206903280a7c81a40ca049e206903280a7881a40ca049d206702480a7c81a40ce029f20690338127881a40ce029e20690338126c2155b0853ec214db08526c2137b084d6c212fb084a6c2119b08446c008003081780b80580280082c00e004001840bc05c02c0142c00e003081780b80580280082c00e004001840bc05c02c0082c00e004001840bc0580280082c00e004001840b8058028008384102061010f082040c2051e103081640430206102c8087840c2059028c081840ba021e1030817c0430206102f8087840c205f028d781bc07e02f81680ac04e00f6f81fc0be04fdf03f817c0affc0be05700fff02f815c09ffc0be05b02bef81fc0c205ffe06102f807f7c0c205f027ff030817c09f840be05700fff030817c0af840be057027ff030817c0b75c06e01f00ba05a02a0130039ba07d02e8137e817409a01d,0xc530c250bf60bc80b9a0b6c0b3d0b0e0ae00ab10a820a540a2609f809ca099c096e0940091208e408b60888085a0844082e0818080207ec07d607c007aa0794077e071a06b6065205ee058a052604f704c80499046a043b040c03dd03ae037f031b02ec02bd028f02610233020401d601a70179014b011d00ef00c1005d002e0000) else (if page < 7 then (0x17909bde426b79097de42537908cde42237807c02000f207603a01a00b17807c02000f207603a01a00717807c02000f207603a01600717807c01e40ec07403401600717807c02000f207603401600717807c02000f20740340160071f207902c80e7e40f206901cf903a81640730207903a81a7c81dc0ea0398103f81e40ef7607b01f80f0077039019806ddc0ce05701bfb81fc0ee037f703f81dc0affc0ee05701bfb81e40ee057f703f81e40effc0f207701bff03c81dc0affc0f2077033f903b81cc0affc0f2077039fa81e40ea035f503c81d40abe40ea05501afd03c81d406bf40f207502afd03c81d40cbe40ea07301afd03c81d40e7710b0dc42af710a7dc429b710a4dc425f71094dc423371088dc01e008003881b80d80680185c01e007103701b00d00500185c01e008003881b80d80500185c01e008003881b00d00500187882040e2031f104081c40d3e208103881b6040e206d034f882040e206f8103881bc0d30207103781b7f81bc09e02ffe06f03380bff81bc0d602ffe06f035813fbc0e206f017f781c40de04f,0xc7d0c670c510c3b0c250c0f0bf90b950b310acd0a690a0509a109720943091508e608b80889082507f707c80799076b073c070d06df06b106830655062705f805c9059b056d053f051104e304b5049f04890473045d04470431041b040503ef038b032702c3025f0230020101d201a301740145011600e800ba008c005e002f0000) else (0x4081c40c20418082040f20618103c8184083020790388186040fa071030c081f40f20618082040fe0618103f81c40c30207f03c8106040fe079030c081fc0f20718103f81f40830207f03e8186040fe07d038c081fc0fa079bf85e6fe157bf853efe14dbf8526fe137bf84a6fe119bf8446fc0fe04001fc0f4076037017afc0fe04001fc0f407603700fafc0fe04001fc0f407602f00fafc0fe04001fc0ec06e02f00fafc0fe03f81e80ec06e02f00fbfc0fe05f01fff03b817c07ffc0ee06f02fff03d817c07ffc0f606f01fff03d81bc0bf0207f02f80fefa179be85c6fa161be8536fa149be84d6fa12fbe84a6fa111be02000fa07a03a01b00b803cbe03f010007d03d01d00d803cbe03f010007d03d01b00b803cbe03f00fa07a03a01b00b803cbe03f010007d03a01b00b803cfd04081f40bb0207d02e80f6040fa07502efd03d81d40bb7b0afc081fc0fa07bfe07d03d816ef2171bc8586f2157bc8556f214dbc8526f2141,0xb430b140ae40ab50a860a570a2809f809c9099a096b093c090d08de08af0880086a0854083e0828081207fc07e607d007ba075606f2068e062a05c605970569053b050d04df04b10482046c04560440042a041403fe03e803d203bc035802f40290022c01c80199016a013b010d00f700c8009a0084006e00580042002c00160000))) else (if page < 9 then (0xe10508264123820a104c82470414209d010f0830414209dc10508274123c20a104e82670414209f010f0830414209fc1050827c123c20a104f82668413e099048f08364142099d805c028013209604a02236014009904b0250110018d805c028013209604a0063601700a004c8258110018d805c028013209404400636414209900cdc8284132019d904c82540337209904a80668413209500cd0826412e019d705b825c02fae097043805edc12e08700beb82dc12e0879f04b821c02fae09f04b821edc13209700beb82dc1320979904b821c02fae09904b821edc132097043db827c132097d505a825410b3a09504280575413a095042da827412a085d504c825402baa0b504c82566412a08500aea826412a0859d04c825402b6a09d04c825674132095042e802c01400910470230111600a004882381180880086802c012208e0460220021a00b0050024411c08c008688284122011a10488224023a209104780468412208f046e782bc13e08fcf057823c10f9e091047803f3c13e091047d7827c12208f91047821c01f9e091047821f24122089042e482a41120878082040e2061,0xd200cf10cc20c930c640c350c060bd70ba80b790b4a0b1b0aec0a960a4009ea0994093e090f08e008b108820853082407f507c6079707680739070a06db06ac067d064e061f05f005c1059205630534050504d604a704780449041a03eb0395033f02e9029302640235020601d701a80179014a011b00ec00bd008e005f00300000) else (if page < 10 then (0x1f20b905480e6e415209901cfc82e4152099f906082e4073f20c105c8267e41820b9054e082e4152099f905c82d4153720b50548267e41820b905ae082e416a099f905c82dc153720b70548267e41820b905be082e416e099c105c82dc153820bf05c82dfd817c0b805b82c814c036f605c02dc1640a604b00dbd817c0b805b829812c036f605f02dc1640a604b00dbdc16e0a704bfb82fc16e0a7f705b82cc06f7e0b905b80def01700b50590290128034f405e02e016a0b205200d3d01780b50590290128034f405e02e016a0a404a00d3cc1760b7059f702f81600af055029811d7c0b005782a814c08e0177702f81600af055029805ddc0b005782a814c08e0177702f81600af055023805dde0bf05780bfbc17e0af047f782bc14e08fef05f82bc14fd00b805802a414c0a40445c02c01520a60520220051d00b805802a414c0a40147402c01520a60520220051d00b805802a41480880147482e4152029e905c82a4113d20b90548297a41520a7014f482e41520a7e705b829c10f5e0a7043809f9c15e0a7043db82bc14e027b7054829c04f6e0a9053821ebc1520a7013f382bc1520a7af054829c10f6e0af054829f8014209e04e0260120020e10608284043820a10488087841820a1048f08304142099,0xea50e760e470e180de90dba0d8b0d5c0d2d0cfe0ccf0ca00c710c420c130be40bb50b860b300ada0a840a2e09ff09d009a10972091c08c60870081a07eb0795073f06e90693063d060e05df05b00581052b04d5047f042903d303a403750346031702e802b9028a025b022c01fd01ce019f01700141011200bc008d005e002f0000) else (0xeb0678334197b60cf066832fe41d20d9064f883a41a20c9e806c03401920c60620223a01b00d00648318188048d8068032418c0c40440123a01a00c90630310110048e806c032418c0c40440123a01b00d00648318110048e806c03401920c40440123641a20c9044ec83441920c5d9064831c113d20d9064831f2418e0c5044eb831c10e047cf063821c08fae0cf063821f5c1920c7023eb832418e087e706b832418f9e0c9063811f3c1920c7043f3833c1920c7d7067832418faa0c504281173418a085022f2833418a085d5066831408baa0cd06282172418a085022ea832418a085cd064831410bca0cd06483175419a0c9062c001820be05e02e01600a0c105f02f01700b00500102000c105f02f01700b00204001820be05e02c01400408003041780b80580280081820b90508107041720b1050c041820bd050e082f4172041c105e82e4143820bf05081070417e0b9020e082fc1720a1c105f82e4163820bf05e81070417e0bd050e082fc17a0b9ff06082fc07ffe0c105f827ffc1820bf057e082fc15e09fff06082fc16f820bf05b827f0417e0b7057ff830417e0bbc105f82ec15f820bf05d82dfe01720b605a02a0130038,0xdc00d910d620d330d040cae0c580c020bac0b560b000aaa0a7b0a4c0a1d09ee09bf099009610932090308d408a508760847081807e907ba078b075c072d06fe06cf06a006710642061305bc0566050f04b804610432040303d303a403750346031702e802b9028a025b022c01fd01ce019f01700141011200e300b4008500560000))))) else (if page < 16 then (if page < 13 then (if page < 12 then (0x1f20d906b8357641ae0d5064f083641ae0d5e106f83641afbc0d806b834818c09602b7b03781b00d706902580adec0de06c035c18c09602b7083741b20d5f406e03601aa0d20620153701b00d50690310128054f406e03601aa0d204a0153d01b00d50690310128054f406e03541a40c404a0153d01b80d806a8310128054dd06a82540abb20d50628157741b20d504aee83541a6095f306a834c0a7b60d5069814fcc1b60d5069eb83541a6053f306b83541a7b60d706a834fc41c20d1028f883841a2091f10708344193e20d10668247c41c20d1066e88334192091f1068833c123c20d10678247c41c20d1067e8833c192091f1068833c193a20cf0668247c41a20cf066e8833c19a0c9ee06f034019e0ca063013b781a00cf065031811c04eee068033c1940c6047013bb81bc0d0067832811c04eee06f034019e0c6047013bb81bc0cf065031811c04eef067823c09fde0df067813fbc1be0cf047f7833c18e08fdf067831c11fde0df067831fbc19e0cb047ef833c19608fef06f833c1979e0cb063823fbc19e0cb063ef834419e0c7ec06803341940c40460133b01b80d0066832811804cec06e03341940c40460133b01b80d0066831011804ceb06d833c197d60cd065812fac1b60cd065e7833419604b,0xea50e760e470e180de90d930d3d0ce70cb80c620c0c0bb60b600b0a0ab40a850a560a2709f809c9099a096b093c090d08de08af08800851082207f307c4079507660737070806d906aa067b064c05f605a0054a04f4049e0448041903ea03bb038c035d032e02ff02d002a102720243021401be0168011200bc008d005e002f0000) else (0xe106e8344143c20dd06c8187841ba0d9050f0837c1420618083841be0a1e106f8344143c00df06d035819c09e02f6f833c13e05fff06f833c0bffe0df067827ffc1be0d704fef835c19e05fff06f835c19fbe0db067817ffc1be0db067ff837c1b60d7e106f833c0bfc20df067827ffc1c20df067f0837c1ae05fe106f835c13ffe0e106f835f841be0d7067f0837c1b60cfe106f836c1afc00dd06d035019809c02e7e03801ba0da06a02700b9f80dd06d035019809c02e7e837419a09dfd06e835413bfa0dd06a8337f41c20dd02efe83841ba09de106e83340bbc20dd0668277f41c20dd066f083741aa05de106e835413bfa0e106e8357841ba0d5066fe83741b60d5dd06d835419bfa0e106e836f841ba0db066f083741b60d5f806c83581a80c804c0163e41b20c902cfc8364192099f907083640b3f20e106c8267841b20c904cfc83841b20c9f906c8354133b20d50648267e41b20d5064f083641aa099f907083641abc20d906a8327e41b20d702cfc83641ae099f906c835c193c20d906b8267e41c20d906bf083641ae0c9,0xc840c550c260bf70bc80b980b690b130ae40ab50a860a570a2809f909ca099b096c093d090e08df08b008810852082307f407c5076f071906c3069406650636060705d805a9057a054b051c04ed04be048f04600431040203d303a4034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 14 then (0x3f01f00f50790350168074f807a83c81c80d405a01d3f01f00f50720350168074f907a83540ebf20f506a82d7e41ea0e506afe83e41ea075fd07c83d416bfa0f907a8357f41f20f5072fe83d41e6075f907a83cc16bf20f50798357f41f20f5079c001e20ee07603a0160070f107703b01d00d005801c2000f107703b01a00b00384001e20ec07403401600708083c41d20d1f107783a41a30107883bc1d3e20ef0768347c41de0ed074ff03bc1d40e606702b80ddde0cf05781bffc1de0e7057ff83bc1ce0cff1077833c15ffe0f107782bfc41de0e7057f883bc1ce0cff107783ac15fe20ef075833fe01e00e90730390190068f007483981c80c805401a3e01d20e60720320150068f907482a40d3f20e906482a7c41d20a9034f883a4192069f10748324153f20f107482a7e41e20e9064fc83a41ca069f90748394153e20e907282a7c41d20e5064fc83c41d20e5f9074839c153f20e90738327c41d20e7054f883a41ce0c9f907883a41cf0007083781b80d80680282000e106f03701b00d00307083781b80d806802800c10007083781b80d80500182000e106f03701a00a00304001c20de06c03401400608003841b80d806802800c1c20d90508187841b20d1050f083741420618083841ba0a1,0xe8a0e340dde0d880d590d2a0cfb0ccc0c9d0c6e0c3f0c100be10bb20b830b2c0ad60a7f0a2809f809c90999096a093b08e508b608870858082907fa07cb079c076d073e06e80692063c060d05de05af05800551052204f304c4049504660437040803d903aa037b034c031d02c6026f021901c2016b011400bd008e005f00300000) else (if page < 15 then (0x2020fd0788306020fd0788386020fd07c83c6020ff07c83c6020ff07e8306020ff07e83c6020ff07e83e6000ff07d03d81dc0de03f4001fe0fa07b03b817c07e8003fc1f40f606f02f80fd0007f83e81dc0de05f01fa000ff07b03b81bc0be03f7f83e81ec0ee06f02f80fdfe0df05f81fffc1de0bf03fff83bc1be07fff07b837c17ffe0f707781fffc1ee0ef05fff83ec1de07fff07d83bc17ffe0fb07b82fe000fd07d03d01d80bc03e4001fa0fa076037017807c8003f41e80ec06e02f00f90107e82f40fb0107e83740fb0107e837417bfa0fb07a8377f81f60f2075036817407aff07d83ac0f7fe0fb07981effc1fa0fb05dff83f41f60ebff07e83ec1e70007c83d81e80e806c02e2000f907b03d01d00d803c4001f20f607a03a01700788003e41ec0f406c02e00f1f20f607a03a01b00b803c4001f20f607403601700788003e41e80e806c02e00f1f20e906c82e7e41ea0d905cfc83d41d20b9f907b8364173f20f707482e7e41ee0f505cfc83dc1ea0d9f907b83d41d3fe0f706b82dfdc1e60d705bff83dc1e60b7f907b835c0eff20f706b82dfe41ee0e706bff83e41ee077ff07c83dc16ffe0f907b835ffc1f20f7073fc83dc1e60b7f907b83cc1affe0f907b83cff01f00f507903901a8074,0xe960e660e360e060dd60da60d760d460cef0c980c410bea0b930b3d0b0e0adf0ab00a810a520a2309f409c50996093f08e8089108610831080107d2077c074d071e06ef06c00691063a05e3058c053504df04880431040203d303a403750346031702e802b9028a025b022c01fd01ce019f01700141011200e300b4008500560000) else (0x3be0deef817bba0dcee8173b20d8ec8163ae0d6eb815baa0d4ea8153a60d2e9814ba20d0e881439e0cee7813b9a0cce68133960cae5812b920c8e3831b8a0c4e2811382040df82fb7e03edc82e372038db82db6e036da82d3660b2d980cb5e0aed780bb520a8d480a34e0a6d3809b420a0d0808332098cc80632e096cb805b2a094ca805322090c880431e08ec7803b12088c48022000ff07f03f41f80fb07d03e01ee0f407803bc1dc0ec07583a81d00e707303941c80e307103801be0dc06d83681b20d706a034c1a00cc06583281900c70622000ff07f03f41f80fb07d03e01ee0f407803bc1dc0ec07583a81d20e807383941c80e307103801be0dc06d83681b20d706a034c1a00cc06583281900c70622000ff07f03f41f80fb07d03e01ee0f407803bc1dc0ec07583a81d20e807383981ca0e407183881c00dc06d83681b20d706a034c1a00cc06583281900c70622000ff07f03f41f80fb07d03e01ee0f407803bc1dc0ec07583a81d20e807383981ca0e407183881c00df06e036c1b40d906a034c1a00cc06583281900c70622000ff07f03f41f80fb07d03e01ee0f407803bc1dc0ec07583a81d20e807383981ca0e407183881c00df06e036c1b40d906b83501a60d0066032c1940c70622020fe07e03e01e00e00404041fc0fc07803801800808083c41c20818083c41c20c18083e41c20c1,0xfba0fa40f8e0f780f620f4c0f360f200f0a0ef40ede0ec80eb20e9c0e860e700e5a0e440e2e0e180e020dec0dd60dc00daa0d940d7e0d680d520d3c0d260d100cfa0ce40cce0cb80ca20c8c0c760c600c4a0c340c1e0c080bf20bdc0bc60bb00b9a0b840b6e0b580b420b2c0b16091e0726052e0336013e00e70090006000300000)))) else (if page < 19 then (if page < 17 then (0x1f20d505481e40aa029ff06482a40fe049014f0832415206102480a77c1920a902f8124053f20c105481e4082029f106082a40e2041014e4830415204902080a7c417e0a903880fc0530105b82a4102037014f782dc15206f01b80a77416e0a902e80dc053e20b505481c406a029f105982a40e2033014f882bc15207101780a70415e0a902080bc053f20e104c81e40c2019e106082640c204100cc0415209904080a4033fa0a904c81f4052019fb05482640f602900cfc82a41320790148067dc15209903b80a4033ea0a904c81d4052019f105482640e202900cf782a413206f01480674c15209902980a4033a20a904c8144052019cd054826409a02900ce482a413204901480671c15209902380a40338a0a904c8114052019b3054826406602900cf882a412a0710148057f41c209103e8184023e20d904881c40b2011e106682440c204d008f083141220610228047c417209103880e4023fe0a904881fc052011f905482440f2029008fb82a41220770148047c415209103880a4023c20a90488184052011f105382440e2027008f8826412207100c8046a413209101480640235209904780a403200f804201008203fe0fefe83f3fa07cfd83ebf20f8fc81e3ee0f6fb81dbea0f4fa81d3e2070f483a3d2068f08383c2060,0xee10e980e4f0e060dbd0d740d2b0ce20c990c4f0c060bbd0b740b2b0ae20a990a500a0709bd0974092b08e208990850080707be0775072c06e3069a0651060805bf0576052d04e4049b0452040903c00377032e02e5029c0253020a01c101780161014a0134011e010800f200dc00c600b0009a0084006e00580042002c00160000) else (if page < 18 then (0x7e02d00f8034f805a01e0069e00b403800d38016806001a6b02d00ac034d405a01500699c0b402700d33016804c01a6402d0090034c305a00d2d0086034c005a01000696c0b401b00d3f815c07e0177c02b80f002ec0057010005d680ae01a00bbf815007e0145a02a0068028c0051810300080023b405180d2d0068023fe04c01f8031f809803e0063e013007800c7802600e0018d604c0158031a809802a00633813004e00c660260098018c804c01200318609800c4c010c031800980200062d813003600c5a0260068018ae04c00b80315009801400628c130018980118063f812607ec00498102d0126034a804980a260126018c004801000216809001a0042601200180087f022c0fdfc07e005e0022c08180040005da022c06968034005cc022c03130018005fe83e41e207d03c81c7fc1c20c103f8184083fa0cd06081f409a041e106483040c2049020f083141820610228107f41e20a903e81c4053ea0f105481d40e2029,0xb4b0b1c0aed0abe0a8f0a600a310a0209d309a4098209600931090208d308a408750846081707e807c607a4078207600731070206d306a406750646061705e805b9059705750546051704e804b9048a046804460424040203e003be039c036d033e030f02ed02cb02a9028702650243022101ff01b6016d012400db009200490000) else (0x2b006fa02bac04b880aeac057ac07602bec05e02ba5012ea025002d2025002ea029012df01f807ef807c02f0807c01f0807402bb605bbb01dcf807e7403b6c0776c03f6c03bd8077e01d8d006cd00680166804401b100680163809c00f1c02e0079c02e0078e00f003c7004801ee009003c500a8016a00d002c50048017401200587003c280178017811bbf771b6f621ac7f81e007e0387e03800f8060f806a01e00a9fc0c003f0103f018007c0207c03000f0040f006001c0081c00c00300103581800560206a03000a8040ce0600138081980c0026010320180048020618300081800430207e02d80f8036d405b015006d980b602600db0016c04001b7f02d00fc034,0x81a080707f407e107ce07b907980778076307430723070306e206c106a10681066c06570642062d0619060505f105de05cc05b70596057505560535051404f404d304b20493047204530432041403ff03ea03da03c203aa039203630334030502d602a702780249021a01eb01bc018d015e012f010d00eb00bc008d005e002f0000))) else (if page < 20 then (0x18e097043d3825c10f8e08f043d3823c10f2e08f043e3822410f4e089043cb822410f1e089043e2825410b4a095042ca823410b8a089042d2822410b2a089042c6822410b840a2049022810c08493043c38217d81cc0a7dc0e6053ee075039fd03681376819409bf40da065e206d026fd03881b7881b40cbc40da06bf606f035ef033811f940cbec0be05bba05b025fd01e8077e80f406bf408203d8203d01afd01e80efb01980afd80fc077f80ec057f80f4077c406201182031008f101880a710148047880c405f880bc0230406202fc405e029ed036de80f768037680f7d006ed012ca00df404bb406388037d018e2025da02b,0x7a1077f075d073b071906f706d506b30691066f064d062b060905e705c505a3058105380523050e04ed04cc04ab048a046904480427040603e503c403a30382036d034c032b030a02e902c802a70286026602450225020501e401c301a20182016101410120010000eb00d600c200ae009b008700740061004d003a002700140000) else (if page < 21 then (0x1e20b1048f88304163820b1048f882c4153620a9048e082c4153e20b1057e082c415f620af054f602f01600aa0520233b411bda0bdbd046f682969411b7a0a5ed058d88236f4163620a5ed055d58236f4157560a5b1055f582ec157d60af055dd82bc157ca0a5042f282d414b6a0a5042f282a414b520a5042da82a414bbe0bf04fef827c11f7e09f047ef827c12f7e09f04bcf825c11fbe0a104fdf828413f4209f047d0827c12fba09d046ee827412b3a095046ee828413b4209d046d0827412bb40ba04f027012408adb05ded827eec13fb609dbb04ecf82773413a08dcd04682167411a085cd04882367412208d9104682171c14e087,0x7bd079b077907570735071306f106cf06ad068b0642062d0618060305ee05d905c405af059a05850570055b05460531051c050704e504c304a1047f045d043b041903f703d503b30391036f034d032b030902e702c502a30281025f023d021b01f901d701b5016c01570142012d0118010300ee00cc00aa00880066004400220000) else (0xf606f03601ae0cf04b021c0ad3605b01d808e03e01c00dc052007e8058028c110028b802000e206e03601a00a002ffe07c02000fe07903b01b80d005e02c00f8071fe0fd07d82781380920457d02f81780bb05902aa000c105e02e016e0b00578103f41c20dd05d027812408a8003841b60d806802800c14806401e40d0057028013c0920088003c41d00e106682c00e1dc0da05f02c015e0a604f027012402e9402a00d00380148098011b80d0066832818804cfb07982cfdc1e60b3f7079834fec1ee0f3f507982cfec1ea0f3f707a83cff41da0cdfd0768397c41da0cdfd07883b7c41da0e5f107683afbc1d60abef075832fec1de0ebf7073829fbc1ce0a7ef073831fdc1de0e7e9073829fdc1d20e7ef074839f9418a0a5f50728297a41ca0a5e90728317b41d20e5f207503981c80c20517983afcc1cfd60e7f3072f38397ec1b60cbdf06d832f7c1b60d3dd06d832f741b60d3df06e836ff417a0b5fd06082f70417a09dc105e82d7f417a0bbc105e82efec17e0bbbf05d82cef41760b3,0xc080ba50b340af80a9409fd09a7095e08fa08a4084d07dc0785070806b1066806460624060205e005be059c057a05580536051404f204d004ae048c046a04480426040403e203c0039e037c035a0338031602f402d202b002670252023d0228021301fe01dc01ba0198017601540132011000ee00cc00aa00880066004400220000)))))) else (if page < 33 then (if page < 27 then (if page < 24 then (if page < 23 then (0x1d00b805802a414808701468033c15e0910460220021920c2054828812408a044c001fe0f607303901bc0c205f02bc14409e04e024811407eff07d83cc13c09c049022b841820be05e02e0160040ec070836c1a00cd06502300990007e83e81e80dc03e6f02f814009f04b023bb41ce0b80548220051fe0fd07d8384142092048822be41e20b50548298111820b50548298110028fd07083781b00d00500183601a00c90630310152048a0030010004101f00e0041f20f106082f81520a00204b822810803700be3029812c08e044021fc41c20a00488230110010fd07c83041700b00500102500a803c81a006a0300148022920f804001e40ec06802c00e2000ff06082f01700af02052019006802b81400920440047083741aa0ba04f0248115f80e406e029f907b03d01e20d805c01e2f80fc04001f40f407402e4400a0030012808002200e0045f01f808003e81e80d805501e4001fe0e106e03601ae0a003070035810007603081780b805802b814008c016c205482881320920450226000e106f036019a0a003077031c17c0af04380bb5419a0a404a022010a004ec06e033c19a0c40460133b01b80cd065032411804cb003800c205c02b81540a004f0106c03401920c604401c40d2029b0038010007d03081540a004901064830814409204882281137c07e02000fa07403601840aa03cb0038010007f030815c0a00490104b815c06e01800bc04c00e006c001e20ee07403400e15506601b00b80500268110019840a9051024812208a044d301920c504281b00b80550280134019fa0f907a83a81cc0c20516a02100e805c02c015408802400a00300100058003fc1f20e706f033c17c07e8003fc1f40f606782f80fdee0f407982f01700b505200d3c81e20ef072030815e0a2fd07d83ac13c09c049022bb81d60be05802bc14c02eee05f02bc14c08e01768028012208e0440042000c105e02e014004001f80de980e806c032418c08803601700aa05002681200190007f83ac1bc0be057827813809204501fb241840a204c8248114089,0x1785172f16d9168315c4156e151814b5146b142213d91376132d12e4128e123811e1118b114f110610b0105a0ff60f920f3b0ed70e810e540dfe0da70d430cdf0c7b0be40b8e0b370aee0a980a4209ec097b091808a7085107e0076f070b06c1065d060705890533049c043803e1037e032802d2027c023301ea018600e100560000) else (0xcbc637c70611c6c60fc6860dc205d5c1c5d3c185d18003e41d00e106a82e00f0075e106e035c19e0cd05002640c1a00c2054828814009d04880423009802c00e006e02000c804400fa00cf057828012208c0085f81fc08003f81e80dc05e01bc6013005702480e006e01900a00225c0ae03700dc06002f015003a3009801c00dc03e01900a00440117c07e02000fe07d03a016c0ab4008003041780b8058028010003c01c0064023820bf05a00d806802ebe05802bc14c0a504700ba980cc03e816c0a004f02681139604f026c6013005802b80e0040019008801fa01700a904682200517807c02000fa0790340154092038a603300d805c02a8134092011f907883041780a004c8103a01ae0d506483101100870245e01f008003e81e40d005801a80673c1840b005102801240910460228110010e806c03401920c40438122000ff06082f015e0a00207c83841b80d00648304140060f907083041780a90500103b81da0af053023805dec0f306f03601ae0d5063015be41e20e106682a40e1fe0f907083601ae0c604b015ba015e0a9052022010e028b803c010007d03881a00a0030a0030010004101e00e0032011d60689f906c02dc140099044021c0310007883a01a00bd0387f83e41c20dc06b82800c1f20f107083701b00a00488183a01700b705782a41480288003e41e20cd06482c00e1a00b005002441180870085241f008003c81d00d005801c50010004101f00f00600290100066f80f907a835410007d0360170079fe0f707503901ae0c20517883701aa0cd0648230099c20d505e028013a085f907883041780b80500103f41f40f4076038417807ce805c02a414c0880147883a01b00cd0648310110048a403200f206802b813c092019008c001fe0fa074839c17c07ea603300d805c0268124088011f907883b81d00e106781c3fc19e0be057829805c00f,0x1570155815401528151014f814e014c814641401139e132d12d712731202119e112d10c910310fe80f920f2e0f0b0e9a0e510de00d7c0d260cc30c520bc80b720b1b0ab80a620a1909b6096d090a08b4085007ec07d40771072706d1066e061805c1056b05070496042503cf0379033002da0284023b01d80167011000ac00560000)) else (if page < 25 then (0x6301c80d40660320158090047021008800d5406a01d00b805802a802400b0007e83e81d80d505e01f2000fd07a03b01c00d406602f013807c02e7403541a00c90630220091fe0fd078835417809e04e024811407ca082b80dc03e01800bc05400efe077839419c0ae03770837c16805602700d2680b403e81540700350120066000ff07c83041780b70500102000f806082f01680b0054028013004001c6082e40f2039bb81c80d406603201080455d03901a80cc064021008aa607203501980c804201151c0e406a03301900840228b81c80d406603201080451503901a80cc064021008a2a0a403200d005002501100129a0ea03d01b80d806b02500aafe0ea03d01b80d806b02500aaf20e403a01b00d006502200922206c01e00c005402400644413c05e01f008003e0160074e02100b804401e009004001d00a0030010005a6821808c02600b003801000788821808c02600b003801000797821808c02600b00380100079b821808c02600b003801000794821808c02600b0038010007b8821808c02600b0038010007a6821008802400a003001000588821008802400a0030010005a4821008802400a00300100059a821008802400a0030010005bc821008802400a00300100059b821008802400a0030010005bf821008802400a003001000594821008802400a00300100058c821008802400a0030010005b8821008802400a0030010005ba85a9051027804401eba45a7051027804401eba85ab051008ae916a4144022ba05a7051008ad515fc13809800e0062d415fc130018aa808a0420028009550114086005001b8183a81cc0e403501980c9978c6a0c002066231c82e8075980c6e0ba01d63830782d00698d8c1a0b401a68a3308308085a20cbe0c20216ee36283680b5b6c1b405adb46b3d6468bcc0639,0x14c7143d13d9138212f712a1122411c01177112e10ca10660fdb0fac0f550efe0ea70e500df90da20d3e0cda0c760c120bbb0b570ac00a5c09f80994093008cc0868080407a0073c06d80674061005ac054804e40480043403e803b603840352030602d40295025601fd01cb019901670135010300d1009f006d0048003000180000) else (if page < 26 then (0xff07603ac19e0cd055027813809204574036019a0c906102c014409204882281100480087f83f41f40f907602d40f9fc0f804001fc0f207603a01b80d005e02c00fac00e004001840b80580278082f00f804001e40ec06802c81540710007f83e81d20e706f01fb4017a0a00488220021fa0fb07783981c80c205d828bf41f20b504c8214069fc0f807a83bc1cc0e406a03381680ae03a01bbfc1fa0f106782440e1f20f207883a81d20c20515f81fc08003f81e80f206e01f00dfd01b80db06c035c1aa09402a4001fe0fa07b03ac15e07e01fff83f41f20f407602f013c09c04902280f96007002000fe079030815c09a020fd07c83c41d00d005801c3541920a404c8230110085e806b83541a00c9044021c0914e06701b80bc04f026811801dfe0f107603a01a00b00385801c008003081780b004d0105801c006102b815409e04d01070037c1ba0d406602700b9fc0f80700300103fc0f807303781b00d706302d812c07602b6202d41280910440217e81dc0ec0758328155fe0fd078834019e0b00386e036c1b00d706a8310128054c605b82a413208e044021fa01b00cf06482441100870247e83c41820b805802800819e0c906102c01440a004902441140880084001fe0fd07a035417409e04e024811407c8003fc1fa0fa07c83d81ea0c205f02bc14407eff07e83ec1cc0e4061028a000ff07c83a01b00b704c81e3fc1f20f707503901840a2f907903a81d20c9061028bd41680a80528288108024f807a83a41cc0c805401e4053ec0ee074039c18c0a6c40520250118088042ff83c81e20ef0720308145700b705802a414808804380a3f81dc0c005b02c015e0a604f023807c02ec105e02e01600a003f80fc05ff00f50738350168074f506a033018a0c2042015409bd302b81576603701afa03b01d00e50620292dc1600af05482901320880147e83d41d40e606a8308145fe0fd07a03b01b80bc03e7dc0f2057ed06802801220880086c02dc14009904a0220031fc0f807b83c81cc0b603f81e6f00f804001fc0f2068030815c071fa0fb07303901840a204f027012408a,0x1800178316df168915f2158e151d14c6147d141a13d1133a12f1129b122a11c7116310d9106810120fbc0f590ef50e9f0e3b0dd70d810d450cbb0c720c290bd30b700b1a0ab70a6109d7094c08b4085e07fa07a4074e06f80695064c060305ad054a04c0045d041403b1038e036b032202bf0269021301f001a7015100ee007d0000) else (0xbc03e010007903b01a00b0035ee06f033c19a0c6047013ae00f003e81c40d006102800c3fc1fa0c105e02e015e040b803c010007103701a00a16009104702301100610108066ec16e0b0057829811c02ee0607203501980c9fe0f907883a01b00d705c01e2000fd07a03b01b60bc03e4001820bc05c02c0132061010804620090028008002200e0046f03601ae0d204b013c092047e806102e01600a90530290144099049022be41b80d506202d41320549702fc15c06e01b80c005e0290077982f81700b7053025806d0007083781b00d0010806402398c185f80ec07003501a00cd062027011805c0267f83c41820bc05c02dc160040890240060021dc0ed05f02c015e0a60177f83e41e20e806c02e016e078fa06f03701b60d20655ab061028813c0420115ab061028808403a0114001f20e806c035417007d03a80d7c419a0a004882200217a07f827813809204501f80f60720350168075d00d5067832414409904902441140880247903c41da0e6061028a000e106c03541a00cd0500182500a803400f40700290047883841840a204c824812208c0450042000f207883b01c80d006102c015e0a20387e83c41d00e106802c00e1da0d50648264110085c720c202d0108075b00d5069031012807d03c81d7c41d00d806783241100870247f83d81dc0de06d834019e0c605f01f809dfe0fd06082bc140040e805c02d41600a9053022310152094046022010bfe0f1074034019e0c10387302b81500a704300bc053fc0ef075033815c0a70377f83c41d80d006783041600708003fc1820bc058028007e021a603300fa061027813408800cbc03e010007903a01a00ae038be03d41aa0b504001f40f206c02e00f3fc1e20ec07083401600af0387b03601a40c605a02580ac034fe05a02b808203f01a4b815c03e01800bc04c00e006d3019806c02e013c09a0440067e03d01c00dd06c03541980c404e02500b8054da06082fc16e09e04e0248115fe0da06082fc1380920456d030417e0af04e02481159a0c905a8264110085c205a9051027804401e,0x17a0173c16e61682162c15d51572151c14dd147a142313b2135b12f8126e121811a7115110ed10d5104b0fe80fb90f630f000eb70e6b0e1f0dae0d650ccd0c430bfa0b960b3f0ac20a3709e10998095908f60893080907c0076a072106cb0675061f05bc055804f40490041203af034c0303029f023b01a4014100eb0095004c0000)))) else (if page < 30 then (if page < 28 then (0x4b815c07f02780f806002f013003bd01b80d806a833412808502a5e01f008003e81e40ec05801c00d7801800a104e026011e020fc07c02000fa07a03c81d80e806c02c00f0071ea0ea07303541840b50517c83cc1b80d706a83100a9ec0de06b835418c09602b4d016807402a80f0070035002f883241840b8054829014409204500a2000e106e036019e0a00307403601ae0d506803241840a204c8248114048fd078830417c0a00204001e20ee0760324160070d706a82e016e0a004c8250031ec0d806102f81700b70510280132096049022806c018fd06e833417409e049022a5c0ae03f81c4076030017809bf41f00e006402f01700b5050026411008502c00d00315fc150028cf06682c0140091044021f1c830813e042f907a03841b80d506202500a9c0c0fa07903a81a80cdae0c906102e016e0a2050026412408a00c6db04e816bd81bc0d806b83081700a2050026412c0920450158031980c803601a00b80580280134092011002c001820be05c0280081fe0fd07c83d81d00d806a81e3f41f20f4076037018207ca403200d006102b8140092008003d7f05a00d2aa052019008a03401600a004f0268124014008aa808a02480a4014009a603300fa06c02d814009e04d0064d816c07f02b80f80700370130066000fd07a03b01c20d505e01f2aa052019008a03401600a004f026812402200a0045801c007d03c81840b005002680831c830808401de605b02d015c0a704300d2d815007601f00e006e03001480980480160047083341600a004882200215502500a804501a007002f01480280110007883b01c20cf05781c3201500980480224011bc0be053828013e087d806102e014e0a2050026412c0920450062000e106f03541a00a0030554088024011405002780c00400110050022e01600a9052023c10e028f205b02d01660a204900dc06b0007e83e81d80e006602ec0f80618003c41d80e706802c00e1550114029008802801355011402900c80280135501520a704500bc04e00abf03f80fe07a037015c09e03e01bf903c41d40e906102a4145a00b0048823011002f007801fbc16c0a7051023c10c026d506482901180880428057fc1fa0f6077037817c07e,0x192f18be185b17ea179416fd16a7165115fb1597151a14c3142c13e3138c13291278122211be110d10e8109210600ffd0fb10f270f020e510dc70d7d0d1a0cc40c530c2e0b940b480ad70a660a02095b08ea08b8086207cb077506f5069e0655060c0582052b049e044803e50374031d02d10285022c01bb0165010200ac00560000) else (if page < 29 then (0x53019807d030813c09a049002fe83e41d80dc06a83040f93407e83e41ea0b402a80f0070035002cd016807401e00dc06a02400a7c835c16e09904a0220031e00ec070037019a0c806202401180500267403841b00cf064822010e048fd07c83a01b00d506082e00f17807c02000f206802b8124070037aa8110048022809e030010004401800a0046a83401920c604401e40d2029f806402000f207403401600a004902200e0011c20df06782e81380920454802180ae04601800bc04c02000c8044018008003fc03580c205900cca015006801b80c00520240047f83f41f20ec07303901840b505101f3e41ec0f40740360182078fd07c83d01d00d806082d40f1d60cf06683241180850264401c20c1050814002200e00470833c1820b7050027c10f4806401a00b004d024804400b2e05701fc09e03701800bc04c00eb604c025c12408f043005ba01c20d70680324110087024554045006402200a004d702400fe04f02480f807a02f0088022c00e004001840b60580280083541700a004c8258110018d8060826412c09404400629812806602a00d806802e014009a03801800a4018005ff07e83e81e80ec06081f3e81820be05d82c815f2e05701b807c030017805c00f1804c0154092038010006400b1804c016007002000c805800b880c2054828813209404902301140858802400c204d0180080022008cc05a905d028813c02288024009e04d0180080022008a001fc0fa04101c00dc060020aa80cc04802280d805c02a81340920300100044015700af054829011008701450018004101b80d406002f0106a833415209904402175419a0a904a022010bde0ed07382a4110028fd07903b41cc0c20517402d41600a90530264111f20f507503981aa0c205152019007903401540a00490088017b817c0bd057823805d7807c02000fe07903a01a00ae055bc03e010007d03c81d80ae05501c554088024011404f02480c0040011005554045012402200a004d54045021805e011007802bb81da0be057823805d28054016409203801800a404c024a603300d806102a8134092011e806b83541a00cf06482200916007002000fa06102f01600aa02088024009a0490180080022008,0x193b18d718811803179f174916bf165c15f9158814fb1498140113ab130712cb126711ea1194113110db107710210fbd0f4c0ef60e930e470dca0d660d100cba0c080bb20b690b050aa10a3d09c0095c091008ac084807a1074b06e7069e0655060c05c3056d051704a6045d03ec037b02fb02af0256020d019c013800d500640000) else (0x8003841bc0d806a82800c005da603300e206c02e013408801100652019006802c015409a04900880238419e0c205802881400920488228110010f806402000f206802b814009e04901c00dc011c20cf06082dc13e087c804801e40d0057028013c09203001780440180089483e010007903b01a00b0038ff07883841b00cf0500182e00f004001c40d004d01800479819c0c8063830811204f024f0303f81f40f606603270303901c40da066f605f02e016e0af04c821c06df20d505e02d414809901a7c835416a0b204c80d3b817c0bd05802bc14c02ea8053828810e029013fe83740c205dd506482e016a0a004c82581117c07e01f40f206102680d69a0c003e81840820380180082000ee06082f81700b0057828011c02ef107403841920c105c02c01400700207e83841820b805802800818e0b6057029c144026cc04801f40d8061026811006002000880233012006c02e014009a0440180080022008f907883841840a9051028012409104501c00219c0bf053823c114086007520190068030815409a0490044001f20c105a82c0140040980480184092038018006402c0110064001fa0f406e02c40f97007802000e20680308134061fe0fd07c83b01b80bc03e01d7f41c20d0066831011804cc803401600a0049022009002800c0040016aa046013008a02c00e006e0350100064014008e1064830417009904b02200311006802c014008c04401400600200088030011d80e106a833418809102655409402a011406802080c005202400c802b841920c206082dc144099049022810e018e806c032418808f0438122000c105f02bc14c0a0047010005dbb8b4e0c2051016808403a011007ae00e906482a410007103601400619a0c906102a4144094049022810b5502500a804501a007003701800a40140088802400e204d01000440114d06a01d00b805802a8110029c20cd05802801220870086c02e014009904a021c0311804c01840ae03801b8080032005ec06e035419a0c90488230099fc0e006f83681ac09e03f4a410804d0248090028008002f903c41de0e4067821fec1ee0ea07303901840a28003e41d00d806b82e016e0788c02600ae0380100064028008b003800fa07103081540a002000cc001e20ec074033c160070,0x19e0197c190b189a181017791730168c162815d2156e150b14bf1480141d13c7137e132812df12b0124d11f611921114109710410ff80f6e0ee40e4d0df70d930d3c0cbf0c750c110bae0b580ace0a3409d1093908e3085607cc077607050692062105b1052404cd0469041303bd034c02e90293022f01e60190012c00c800570000))) else (if page < 31 then (0xf507603641aa0d006682300992e05701fc06002f015009801d2e05701fc0de03001780a804c00ecc20c204e8168085fe0df030817eaa032012008a04301a00b0050024811006002f0100044015fb03f81f7fc1be0d705d0284138085a403200d005802b8124088008003f002a414e08403000db0010c0840207f03e01ee0f207483580fe07988033c11e087018008002200c00478024010007103401340400110045f81fc0e106f835c10007f03b01b807dd80bc05d82c015e0a40467883b01d00cf05781c00a37c07e02000fe07d03a01b00cc06402100f004401e00e002bf41e60b805b82d4148094f707982e016a09401a70837c1ae0ba04e02481157807c02000fe07903a01a00ae049afe0fe03f7903a81d20c906102a41457906401a00b005002481180111404a01f40f207500e00540095f8aaa092bd816807401e00e002a4e05a01d007803800a8a816807401e00e002bf81f40f6066032010804401e00e002a2c09602b00d803c0170034a40ec06e034019c08c037014ff03b81be0c005b02c014c08e02000dc05dd80dc06803341120850267f83841b00d50668324140060aa812805402280d003801b80c00520110054a015006802480e0060029002d5409402a011406802480e006e030014802ac00fd07003740c205e02c01400410007e83e41aa0cd05e01f2980e806c033c1920c404401b00b8055028013409000ce806c035c1aa0d0064830814409204502200910007e83d01d80bf05e027813809204501f3c41d20c105e02e01600a004882301100400084001fe0c105e02c013e0910207f83c419e0cd06082c00e10007f83f41ec0ee07303901840be05101faf20a804801a00a00380148080022008cf06682c012208c044004001ffe0c105e02e01600a00207f83f41820bc05c02dc160040ff07e83d01d80c104f027012408a03e4001fa0f907b03a01820b503c53019807d02a8134092011da06082f413c0920456402400d005802a813409203001000440110007083601a00ba05002781380920450183b816e0b005782a814c07f02080ff3012007d02a813409203001000440110007883b81d00be05802bc14c07001774036019e0cd0648308144092045022010c048bc03e010007f03e81e40ae05501c4001fe0fd070833417809e04e024811407c,0x1a4019dd1979190818c9189a17d917b6176016ef16a61677161415a3153314b5145f1409134a12f412ab125511e411bf1169110510a1107c10320fe80f9e0f220ecb0e670ddd0d870d240c970c330ba60b350ade0a2c0995090a0873080f07b9072e06b0064d05f70594051704b3045c0413038902fe028e0211019300fc008b0000) else (if page < 32 then (0x1fe0fd075833c19a0aa9702b80dc03b01b80c005e026e806f037419e0cd064831811c08802701235c19e0a604c8238110087a603a01b00c906302200d806102a814009a04800653019806c02e01540a004d00600168208402a811006a00c0040016000e106e03601a0099020808402348064015c0aa0500278124088008fe07802000fe07a03b01c40dc06c02800f80619c09e048023c10c04f008f203501900c50420113fc1fa0f907b83981c80b504381f3601840b80538288140099049022810e01890043014009e049018009802c0110070030010007a483e00f207603a01a00b0038bc03e00f207603a01a00aa03700cfe83c41dc0e807082c00e1c20d806a834818809402e8153981800b6057029c10c04001bf203501980c80628308093e00c804001e40e206802a8134092011004611061027c0850007883b81d80e104881c2000f207883b01d00e4068030815e0a2ff07e83e41ec0e805c02d40f10007e83d01d80e105e02e813c09204501f2c00e003f81f40c205702801240414c06601c40b8055026812402326053011c06c028013808800dec0e106c035c19e09602b011ff41aa0b805a8214069c00c804802000d006102e01600a004901000440100078003e01e20ec068032018a0b005401e40e0049bf83580ec05e02c015c08c016aa80c804802280b00500248118088030017808002200a8003e01e20ec068032018a0b005401c00d14906802c014008c044014006002000880300110007903c41d40e4068033c1920c2051021c0e10007c03c41d80d005802a00f2069024f903c41d40e406c03401920c2051022010e048a483380dc05e028013c08c00ed404201e40b805802a811006a00c0040016000fd07883901b80d006102f01600a203e01c2000f1076037c1a00cf06582c00e19008603401600a0049023009802c00e004001e200e105082640600200088038018008c0054829c10804001b53819c07f037015c0a004f024803a000fd07883841bc0cd0500182aa032012008a04301a00b004d0248110060020008802a000ff07d03d81e40f1072030817c0a203f6402180d005802b812408802600b00380100078003841bc0dc06802640c1c20d705c02dc14009904a0062aa022810c0840026002a413209404281540920450207c0218108078a6032418a08503881700aa04d008c001fa0fa07603841780ba04f024811407cbe03f010007d03a01b00b802bb803c00fa0710340140082030b803c00fa07903881a00a00308802400a00300100044018007,0x1cbd1c741c101b861b301a8b1a1a19b6194518d4183d17e7179e172e16a41600159c152b14d51472140f13b9132f12fd12a6122811c5113a10c9106510010f9e0f550ea40e0c0da80cf40c690bd10b390abb0a2409c00936089e082d0796071806cf065e05fa054604bb042403cd036a032b02bb028c021b0190012c00c800640000) else (0x2c0140091044021c0e20610288042e00f003f81e40e206c03400bed4132028f107082801220880428043ec15c0ab0454001e20e106a83341400990306402400b00500278124088020008802000fc009004001fc0c2058028013c05e0200088022000c105e02e016007f01f80bef80fc04001f40e805c018d3025811c088043813c0920478003841aa0d00668280132060d706a82e014009904a022010f0007883a01a00b003e81b7c41d00cf06682c015e070bf04001fc0c105e02e015e08003f81e40dc05e01be382d5828804511040010407c03c01c00c00417907201d00d8068032811006b90090034016009a0490180080022005be03841ba0d504001f40e806c01e7302d815c0a7045f502fc15c0ab051022bc01c008003e81c40d006102c01540a0030010554045021810800ae905481c40d37807c02000f206802b80dc03310048014009e03000880300100078803401600a004c8230110050018006402a0110060023c019008003881a00b004d024804400b55029a08a042011004801400600280115501e00cc048022810007f038817009a04901780440156106602400d805c02801340600200088017c01c008003f81c40d006102c014009e020fd076034019e0cd05d02781380920460228099e20cf06102881400920488228110010e006601f40f20610268124040005fa03f01ec0e406a02d00e803c01c0054001fa0f407003501980bc050027012208e04401f00c2010a703380dc06102b814009e0490077d03d81e80f306902cbe019808003e81e40d005802a814009a04901b80330016009104702200c205102481000219c0cc0308144093e00cc0308144093e20cd058024411c0880087e02a414e08403e00da900c804401a00b00500248110084028011006002000a0027c035010007903a01a00b805802a8110070014cc054829c10804c01b4b815c07102780c005e02a013003b341920b004882381100109702b80e206b01f00c005e026e106682a41320910440042aa03e019008a04001e40ec06802c014009e04d02480e00140088003c41c20d806b833c140060aa80f106c03501a00cc0648308144097049022811008402a813409000aa603300fa055028013409200cf107083601a80cf066032418408804382100aa04d02470033010006c030816c0a004f0268080019ba0d805c02d413a09904b0223c01c008003f81c40d006102e01600a004fdb45d30610300084040bc03e010007903a01a00b0037,0x1c1e1bae1b4a1b281ad21aa31a3f19b5191e18ba18631800179c173916e2168c15e715b5155114ed147013ff13c3137a12e312a41275121111a010ee10710ff10f3d0eb20e280d910d140ca40c270b680af70aae0a0a098d0951091508bf087607b7072006d70666061005ac055604880424033c02d80227019d013a00b000640000))))) else (if page < 39 then (if page < 36 then (if page < 34 then (0x1ec0f306c035c1aa0cf04b021c0adaa0d0066832814a04cd405a01f40f2075e807203601a80c9063028813c09c044021c108048e406a033018a0a204f027010e084026e602400fa06c030814009a0440180080022008a603901a80cc06402100b8050027011001bf01f00f5072034c168074bc03e010007f03e81e40d003701af4036019e0c906202200918d41b40c205d01fc0fa07b0330190085f00e004001fc0f207403081600ae04d01c0083b81c20d7067832411c04ee805e82e01600a904400a3c019008003e81c40d0058028012408803000470835419e0cd062029409974014409e04e008ad30270039698130018c680b401a5a804e0260038018aa811004802280a003001780800320118003841bc0d806a82e814009e04902280c19c0c803701a00bc058028013c0920460070023200d0058028013409202400a002000b680b005002441100870270130069ac0b603f81e40ef5f822009004381400920300107f83e81d80eb067830417e0aa04e02481150007f83f41f20d505d027813809204501f3f41f20ec06a830413a07c8003fc1f40f6077033c18209c04902280fdfe0fd07a03b01cc0e4061030414407cbd05c02c01520a0048822010e0280085202200c803401600a0049018008002200c003e602d4828807402200f7f83981840c105f82a414e0a204e0248114086003e2029013a0990440217b01b80d006202d011804c01a6b02d00fe07903b80d2980ec06e034019a0c404601f40d805502801240234d04201540880350120030010005d405a027012a09204502100abf00c805a01c40d2034a403200d0058028013c092008003c001fa0f407603841ba0bf05e027812408a03e5301ba0cc03601540a004d002e401a00b005002481100480140088016980cc03601700aa0500268016c014009d0488238110010fe05f82e816c0ae04f7382a414e0a20490228109a00b4058028011008501a0043fc1fa0c105c02dc1600a0fc07603801a80cf066831013809104601840aa04c8003fc1820bc05c02c007e037017ff83f41f40f3067830417607e03e7f83e81820bc05d82c8155fa0f4076030417e0b7050827813809204501f3fc1f40f707603ac1ba0db05f82aa40108055028012406a0300120080022005ff07e83341820ba04f027012408a03e4d816c07601f00dc06a02600b55406a022810807402e01600aa049012005002200a,0x1b411ad11a881a4c19a8192b1894180a17b4174316ed166d15d61580152a1493143d13fe13d913b4138f135012d0124511ae113110c11085101f0f950f0a0eb40e290dac0d2f0c970c4b0ba70b5e0afb0ab20a0d099c093908f0087f07e70783070606a2064c060305ad054a04f4045003df036f0319028202120188010b00a70000) else (if page < 35 then (0xafe0c00207783541a00cf066831c14a04cbc03e00fe07903b01a00c204901c7c02d00f207603a01a00b003c01c00d4048014d806a82e0140099043808402bfa0f10708324152070fd070837c19e0bd04e02481150007883841920b8054829811007088821808c037014806401c008003f7833812005e028013c09a0460178044018008e106f82d00fe07903b8138069fa0f107083601aa0d00500182d010e0340024001e20e106e03601400510248047f016804101e80d2000ff07c83c41de0e807203601aa0b8043f883841b00c906202a4110048ef06f83541a00cf06682940990007803841b80d806603201400900300142000fd07603841a00cd05e82841320870300132f00f806b030013209704382000f2068020006620090018009c040011006002000f6c0b40490218068029013c4015e08f043814006001100600224010805002200c00480140088038018008002fe83541800a904c8100069fa0f907403841b00d505c01e2d816804101c80a6680b403e81e406a02900a5e01f00d605b02d010006802480d0053f20d806a832418c0a9044012008bf80f0066032010007103401600a004902200c00117007802000e206802681240610007883b01d00bf05e02c01480a204602280e11107f02000fe076037017807d680870148096000f1070832417a0a90384a4120050018004401c00c0047e83e41d80e106a83040f910048014009e02f00880300115c090037014007c02f013004401c00c0047e032010007d03a01a00b005502681240780110044001c20d8068033417e0ba050027012408a0307883841680a00440218068010cc06402d00fa06802c015406801100452019006802c013c092011004001e000ff07b03c41de0e406f030817c0b305101fb0415209903080a2bf03c41c20c2051026412408c0450042920fe04001fc0f406e02f00fa000fd07603a81cc0e406e03601aa0c205e02881280548003c41dc0ec074033c19a0b0f106882d012204e01a4001e20ec07402c00c2051008cb815c07f02780dc05e026008c001e20ec07402c015c07f03780bf200d006102c013409202400a002000bf00b404001f40f206802c00e006a02400a57e088024010e0500178080014008aa811004802280a002f0100044014008fd07883981c80d5061030414409e04e024811407ce006402000d006102c015c0a004f02480800114806401a00b0050024811800bcc0e406b833c19a0cb05c02dc14c096044021c0ac036,0x1c281c031ba01b2f1a981a3519ec1989191818a7181017ad174a171b16aa166e15e31580151d149213fa136212f1129b122a1193113d10da109e10470fc90f590eb50e510db90d550d260ccf0c6b0c150bb10b270a8309eb0988090b089a080207c6074606e2063005cc0583051f04bb044a03cd034302d0025001ac011500b10000) else (0x12805401a005202600880168c0c6033015809c04700351018806402a013008a004f907083701a00c104c81834015209d04c82440219c09d047822409e011fd07883a01a00c10387e83cc16e0b505480d3a81b40cc0658308095b80bc050027412808cb605702a014e0860137302d815c0a7043009b9819c0c8063821808dcc0d6064031c10c046e605b02a014e0860137203501980c50420113901980c806282100895206901c80b4054029e702b813c08f043003ab813c090047821801da80b404e026012a014b404e026012a08400a6a02701300950420052d813c09804b821802da80b404c0254108014ce04f024011e0860074041fc0fc07c038018198090036017009e04d02200c0022008003f403001700a90520220080029013801e2209e03f813c07c02000f805801df00c005a02100ec06802c015408804001c0090028008002ee036c1a00cf06683100994806b0320180055028013c0920440200023f41e20e106683081820b005101f00e1f00d404001f40f206802c015408803801a8077f41c209d04c8216aa052019008503401540a004f02480a4015d00e707203601a80c905102781380880438210091fe0f107603841a00cf05801c3f016807903a8156200f1070834406002000880300111e08702700b801ffa0f407603981c80e106102f014409e04e024811407cd806b82dc15209904a022003155025008a03400e0060029013009002200aaa808a043013c02200f00573035819c0c706102d010c0348803381980b4057024812005001a00a4023d00d80680324110055024011400b4c06601b00a004f026811c08800f0067e83c41c20cd06102f01600a203e01c2000fd07783b01cc0dc06102f016a0a203e7402e016e0af054829011155019009004501a00aa04f02480c0040011005002000f5501f00c804502000f2076034015c0aa05002480e002200a0045c01e008003f81c40d0050027fc83c41520a605202641119009003401540a004f02480c002200c004001ef80fc04001fc0fa07203301900b405502100f007402200f00700152e05701b807c030017809802200788821809e0490130058022008003cd816c07f02b80f807003701780a40336808403e81e40880350148050018008002f883841800990440214080010,0x19fd19a6194f18f818a21859181017c7177e173516ec16a3165a161115c8157f153614ed14a3145a141113c8137f133612ed12a4125b12111187110a10990fdb0f850efa0e7d0de60daa0d1d0c790c160bda0b690b2d0a7c0a19098c093308d0084507d5075706da064f05f905450477041303bd0326024d01dc016b00ed00630000))) else (if page < 37 then (0x17807883b01d00e1068030016009904401c00d205802481035018008403c81840b004d022010006a00c0047883841a00c406002140fa05d02a8103601800b4054828013209604402100fa04402000600180088c02600b00570100064028008003c001f20f107403601a00c205c02c01440780387f83e41ce0c9057821ffc1da0af053023805dd00d806803241840b805102801320920450120031d00c205b82c0152099049022811002888813c0920370178064022007aa8128070826411406801c00dc060029008802aaa052026c0c805b01fc0d0057028013409203e01c00dc04c00a0047883bc19e0c205b02a414e0a204f027012408a003d5409402a011407102480e006e030014802ac014009104602200e2061028c001fa0f107483701a00c205e02c014407c0384a4108055026809003200c00400163005802a80d405202000c80580114904801a00a003801800a4048020008802000f0007f83e81ec0a104f81fb001420990308100043fe0fd07c83d01cc0e406e030814407cb4054828013208603880a4029fa0f106082e01520a003880a7801900a905002200e2061028fe83e41ec0e806c02e00f1fe0fd07c83d01d00b805b81e3c01820bd05a02000f207103401840aa05001a00c3241680b0050022010a04c01a0043f41a00cd06202300c205d02aea82a4132091044021408bfa0ec05d82c015e0a40467082a4132029e405a02a014a084b5054826406a019cc04e024011a084f205d02d8166032f205d02d0166032ea05982b8157d40bf055829fa4152079034d082440c2021f007481a4053f20e903801a6aa002800c004b905401e4073de0bf055822bf81ee07903bf502e815c0abf907a81f40ebfe0bf01f80dfc41de06fafc0900087802a00e206c034014009e03801b80bc052008ec075037019a0c4061027409804ae106b835419e0cd0500183901980c8062821009a049ce064031c14e08602781276016e0a9050026410e018f907083041320940438063fc1e20ec074038415e070ec06783341940c90428133901a80cc06282100aa04d,0x17ad16ee165715da151c14ab141313ca138112dd126011fc116210870fe30f560ef30e5b0dea0d790ce10c8a0c410bc40b610afe0a9b0a4509e2093e08ce086b081507bf07900754071806dc06a006640635060605d705a80579054a051804e904ba048b045c042d03fe03dc03b7032002b0025a020401ae0158010200ac00560000) else (if page < 38 then (0x7f83c41c20c105a0264069820b905a026406c034aa814905402280d003801780a4014008e106c82d013209003c814009e03801a0047741b00d506803241700a004c822010e04800c4a40a0030010004401c00c0047883841680a004f82200680109901a00a2f80fc05a02000f407403600f00696809e02d00e806801e00e4401680af047821009203401800473816805102480d0023e20cd05a02c01100870308144092034aa811004802280c2049017808002200aafc110048013c09202f008802000bfc0f807b83bc1bc0d806b831816c09603b015bfc1f20f107703b01a00a9b4058024411008703881840a2034f407603a01ca0c905202175016807502e8114069fe0fd07c83981b80c205e02880f9fe0e805802bc1520a6047022010e02e01457e067833415208e0440042900ec07083401900b404601e40d006102600d0022005aa80ae054829c12008a037014007c02f008803801800a00452419c07f037015c0a004f024803aaa032012008a034016009e04d02480c002200e0057e83c41c20d50680280132060fd07883841a00b405002640f206002c81240697e07f03bc1c20df06782d010007903700f8069de0af04f024011e0860074d816c07601f00e006e016007801fd416807903a80d2bf15502901100640240114068027812c0920440180030015f20f105c02a41480880146702b813c08f04300bc00fec0e106c02dc168099024811c0680078883c01680ae04001c40a004f01a00c004c00ee806002d41600a90440210080036e805802a414808703c80e40334806401c40d005802a8134092007fc07c02d010007d03c81a00b805801b80d402928057829c10e03801800a4048008e10600284080021008fc83a01c20c90630244110048aa814d045021008803500c80300140088003fc1fa0f907303541920c205802bc14c0a204701f005d0007c83d81e80e806a83240f1920c00288124081c20db068033c19a0c40264041f00f1070830016807d03c81a00b0040012006400be20c005002200a204902000430015e08803081440920400087c02a010007d03c81a00aa04901c00c00520240047c02a010007903b01a00b004901c00c0052005f405e02d41640a404c80d3d81bc0d8063030012c0560207403601920c004c821c0a20480200043a01b00cf064822009a045002d5404c022810807902c011005201900b005001800a980420160088038012006402c014006002000bc20cf057828012208c0447c03000d204902000a7f41aa0d0066831011804c,0x1cb71c611c181b981b0e1a771a1319b0198e191d18c71856180d17901710169d160615b0154014ea14a1143113a7134e129c11db116a10c310600fc90f310edb0e6a0e2e0d6d0d170cc10c440bac0b3c0ad90a6809d10960091708b408340775071106d5067f05cd056a0507046303cc0376031302960233018c00f5009f00560000) else (0x9402d015006801c00d00600240045201900b403401600a004601a0022000f905b82d015e0a002000d2000f906082dc15e0a0020554088821409e04601b80a40320110050023e41e20ec07403841920b00384001fe0fd07b03981c80de06102bc14407ee006e835019809f02e6e02f014009d04a0216000fd07c83d81d40e807303601840a203c57e07883a01b00c906102881400920450220090010aa804d0248114014006fd07c83a01a00b405781c00695f81f20f107403841400880380042220a801c00c00520260120023601700a2050026411008700c0056f80fc07c83d410007d0360170079b00d606a82d81680a004f022010c03400c4001d00e106c03401920b605a02800c004801a00638419e0cd06082f413c09c0490228099f20c905a01e40e00349483f81de0e106f833c16808403e81e40dc04401a00bc0480190060022d015c0a804801b8070034014808002200c003d041680a804801a00700340100046000e106c03401820b8058028012408a0300102520f004001c40d004d01800466010c05802300e004c02000c805801c008003d841f808003e81d00b8031aa811804c01600aa03801b80800320110050023e41e20d5066832410e048dd05a01840ba034d405a027013009502a8067f41f20c1058028013209103c8047541840b805a0288140099049022811005601a0063c01c008003e81e40e206102c01340520208003e41e20ef07303701780b403e00d2d0068011004d5408882a013006802c00e00600290100064014008f107403601aa0cf06482d011004801a6082e016e0b405802040f206102000d3e41e20c906202641220880247f83e41820bc05b828008155019c0cc05a02b815009204802280d005001c00d00520110050022e00f003f81e40e206802800be000df06d03041700b005002481140409402d015007902480e006802fb403c8104072034aa812805401a009203801800a402e00a0044a01820bf05a02a00d003801a00a4022008b402480d0013680340140062000ff07e83d81d60de06781fa900d705b82d014c08e044021c0d006102800d0033a00a904882381180870087603701aa0d0066832810be60de06c035c1aa0c605b825b5016809c04a821c069a80b404e025412408401a0016300d706302d015e098048822010e05801a0080028008a4035c18e0b404201a00b0034008ff035c1aa0c105b82d014009903f81e40ee05601a0062f80fc04001f40f406102680f2aa044012004d02480c005e0110050012f00f8078830417c0b404c81e40ec0680308160070034,0x1d381cc71c561bf21b9b1b0e1aab1a2019d7198e1903185c181017ad173a16d6166615f5156b14c614491400131a12831212117a1116107f10280f8e0f380efc0ea60e360d920d080c8a0c5b0bb40b370aba0a570a01092608c2084407e007a40717068c065d062e05ca052504cf0479041603cd036a02b802470196013200b20000)))) else (if page < 42 then (if page < 40 then (0xbc03e01c20d705c02d01600a004c822010007f034010007003400c5e41c20b404c81a00c203801a5e01f00b404001fc0d005801c00dc069d00c105b82d01100340144a015006801c00c0052024004801ffc1fa0f407883b01780a104f024811407ca4032016e0b404c825c0d00610280124068008f606f035418c0b404b01580690007702e01680b0054810006c0340175201900b403401600a004401a0023fc1ec0c105b82a414c09601b6082fc1680a804801e40d005001c00d0060020b405402400d005001c00d0060020002d54023811402e0150057f03c419e0b705a02a40b404101f80d00391107883801aa0d005b82d00f204902000e406802800c8047c41bc0dc06b83541a00cf06683101840b7054828812408a03c815809803900cc440aa0490120064018008002fe83c41c20dc06803081780b005101f00e10007883b01c20d806782e81680a004f027012207d0340124068011aa814808803200d005802801240600200088030014004ae04301b808c03e01800bc04c016007002000fc20c105a0244082034e106c82d009a0490238114069d40e106d03381960c20608184083e20e907303841b00cc06082d015209c04881e40d804f02681240880340080033c41d20e607083041680a904881f00e006802c014009a04901a0090020005f107483981c20c105a02a412208703e00d002a010f107603a41c20d906703301820bc05a024410007903801b009203801a004000b7807c035016808003e81e40d004901c00d2500e106782d01500a004881a009203801a00c0021f20e90348126d0132095026812408a0348003841b80d806082e01680af05002700b204901a0066000e106e83541820b8057828013c09c049022a000e106c03401680a0030017409a034a604001c20d806a83401980a003e813c09a0440064001f80e1068033014009f04781f40c004d8003f01c20de06d03401980a004e01f40c004d8003e41c20d005a02800b204e02480d00334807083201680b005002440d0058028013c06801094038419e0b40540280122079034012407003401800425208602b812404c019007002000f7107083201680a805002440f207102c00e00680300085f82000fe07083701b00a004001fc0ec06e030013c07dc20b405482640692805b02d015006802080d00600089403e41820b905a02a00d004101a00c0011d00e106082d012208803800d0021c20c105a02440d004101a0047e41e20c10548290110028aa804701380280095502920a804501a00a004902080a40320110050022800f907083041780b0054828010003c01c0064023550190098034015409a04901c00c00400190088028011fa0e106082f81700b00505e01f00d406082d014008804001fc0fa06801c00d0031680ae05401b80d003e01c00d0060029007002000f820b905a02a406c034e106682f01680b003e01c0069f20e106682d015207001a4001c20de068033416805902480d0033d00c205c02dc1520a20490244114028f606f035c18c0b404b01580a8034,0x2278219f213b20bd20671ff61f6c1ed41e711df31d821d1f1c881c0b1bbf1b351a7619771913188917b016fc1665161c15b91549144a135812b411b5112a1085105610000f4e0eb60e380d930d080c700be50b400a8e0a1d096b08b9087d080c0781071106ae06580619057204cd041903c30311026d022401c1016b00ed00700000) else (if page < 41 then (0xd4066032016807d03401600680110044a01680a803400e0068030014803c0112805a02a00d004901c00d0060029007fc83c41d80d006782bc1220709402d014e0a204381a00820300148022500a8053828810e06801800a4048008d50680324168091030817406801dec06d834016808c0248114068005fc07003301680790308124068020002f082d013209101a7403601a00b4044013c08e034003d54027804401e00a00255409402a011407903400dc06002900500229814808803841a20cc06402d012206c03401400680300100047e41c20bc05c02d014009102000d2bf03c41840a2050026412408a04401840a2049b803c00fe071034018409f1006802c014009104602200a003001000300115502500a804501e40d002f01480640154807083201680b0050024411006802c0140068010a603501980b403e8124068011a6033016807d02a8124068011a703380dc05e028013c08c011003d201e20d105a02440d00580280124068008ec06c034019e0c906202d011e08804281c40c205101a5a01c40d203400c4a01820b905a02640d004101a0022aa03381600ae0500278122088042813c05e0100057c83a01c20c105e02d015209101a7c83cc1ae0d506302580add00e106082d012207001a00a2d012a08501a006402b50098034016007002901300800320160044001820bb05c02dc160040f907a03c41ae0d505c02dc0f1e20ed05a024010006102f01600a00340180080011f20b905a00e40691007883bc16809002800d006002000cd54066024011406c030815409a049018008002200aaa814806401a00c205802b81540a00490050022e20d505a026412a04d02480d3d41d80d506802d012a08c02600d3801980c003881840aa04d022010407001994030417e0b405401a009203801a00c0052008fe06b83541820b405002640fe07903b815806c03400c4001820be05a02800f203901a00a65c10006082f01680b0057028013206e02000d006000ea403581900b403401840a004901a002000fba0d806a83401920c604a82200914807e83e41c20dd06c034019c0c805c02d014009903401800a003400c55402b812408e00a0025c41c20cf05a02640d005001c00d0060011f1070836019e0c105e828012408a0304a01e20e106082f816809902000d2900d806a03381900b805a02801380990340140068018f107083241820b804c82481140600207c03841820b905a026410007f03401840b00348003e01c20bc05a02c014009904001fc0d006102c0100069f00e105a02640fe068030812406e034d406602d012007d02681240680300100044011f20f106482d0068018afc5540a482a012008a03401840a004902080c005202000880280115f81e20cd061028814009904902280212908003c41b00d506782d014009903601800a004101a007803800c,0x20481fcb1f4d1ecf1e6c1dee1d701d001c901c131bd71b671b1b1a8e19c2195218b8186117c9174916a4164015dc156b14e0142f13f3138212db126b121511b2116910df108810250f810f450ec70e200d860d220cb20c280b900adf0a6e09bc093108c107db078f070406870616056404e7045003910314027d0234015900d90000) else (0x1fe0f907403541820b805b81e2aa0240114086028013c092030013008002c0110050022bf03a01840b805802a4144092048022810805502801240600280100064014008afc55408c835812008a03b01780b0057028012406002000c802aaa052019006802c01540a004f0248028011fc0fb07903a81b40ba03f81980c8042011007803800afb03f81ec0cc064021008803c01c0054a019c0b405401b80bc04f026812407003701a00c005e02900cff83f41f20f107783081820bf05101f2980cc05a01f40c204f02480d000bf20f1074038416809103e81c00c204f02480dc0699c0b4037017809e04d02480dc06802f01300640090007f83d81e20de06082bc0fd840be05802bc1520a6052828812409104500bac00e004001fc0c205c02b80800330007883a019a09103860024010006102681040780380088023e41820b403c81840690007402d00e00610288124069d20b805b82d01600a904882200e206f01a00b8051f20b403c8184068029aa8148088032012006802c014009a0490180044014008d805c02801320960428063e41e60dc06d83601aa0c402a4a01680a804801a00a004701c00d00520200044441900b404c01a00b005001c00d00415f819a0b4054823811004e01a00429011806402d013006802c014009203801a0083401680b004882200c204902280d00436809c04c0254108019002f403601a00c905a02200aa04d02280d2c00e006482d012208504001c40c205502800d0040019a003000e206102080f006e03001055401380280120048003e81da0e106d030417c0b20490228081c20da06082e81420920457f83ac19e0cd05d827813809204555408882b815008a03400dc06002f0148044014008aa812e05700f806002f015009802200a0024401c20c105a02840a004f01a00c2d012203400c7c83a41920b905a01fc09a03801a0047e41e00b905a02a010207f034014009a03801a5a0264122034ff07e83e41d80ea07483241840bc051027813809204501f32016809904880d2d013c07d030817407403400f7e83541920b40488130069f20f705b82d00ac0348003e41d00d705b82640f16007002000c205e02d81600aa020f907883a01b00d006103041600a204c81e00e1f20d006483041680b004c81c0069e20c905a00e406e034014ff83c41820af050023808002e9402d81680a80340104068029004554064831c11404f023802be41d80c105a01840ba04d01a6782d015208e04401c40c205101a5540078028012004f107703a019a0910387883341400910470222920b405401a009203801a00c005200fb4048823c06800f,0x1dc51d621cae1bac1ade1a5119a01923185717da176916c5162115bd152614b5146b13ee13a51341129d125411a0114a10e7104f0fd10f5e0ec60e490df30d760cc40c530c140b890b330ac30a1c098f091e08ef087207db07ac06ee06b2064f05f905b0055904e8045103e1038b032802b7025e01fb018b014c010300ba003c0000))) else (if page < 43 then (0x4001e20dc06c02d00c005602700d2f811808003e41d00e106a83041700b404c02000fe07d03881a40c805c02a012408a03701a00800100049403e41820b905a01c4092034018554088832418e08a042813c06e02900c80440140088883a01b00d005a02600aa04801c00dc0680290100047e41e20ef073038419a0c105a01f00695501d00b805802a414808a014002800df80cc04001f40f407102a813409203c008d7e2aa0530290110066032012008a03601a00a004f0268124088030006002a2010007403841ba0da06c034019c0cc06483041680a004801b00a004802000e00680300148067c41d00b805a02a40fe04101f80d0051e20c906102e016e0a90510248114028ff07883041700b70500103f01980c805a01a00b005501a00440112805a02a00d004901c00dc068030afc0f107083081520a2049022810a0410108067c41c20da068033c1820b404882300dc06801c00d0060010004001e9810007083741b00d006602d014006c0280110068005d005a02c0140091043813006801094832016809803401600a003801a00829a0b404c01600aa05001c00d00600200088032000ef07603981c80e106a82f016807c01a7883241820b404401e407203400cc001c20d8068030417a0a004f02481140608003841b00d005d02d014009c04902280c005601a4001c20d8068030417a0a0049023c1140609804201600aa04401c0090032016006002000be20c906082dc16808801a00a2e014006002000e206e03401400820380180083a016e0b404881e407203400cff83f41d80dc060827813809204501f2b815006e034014007c02f0148080022008003c001f20e105a02440fe03f01a00beaa03200fe07d03401840aa050027812404000a00452410006102f01700b00500107c03c41a80c805a023c0fe07d03401840a20340107c03c41a80cd06402d012208f04281fc0d006101c80d0021f20f1074033c16807003080d00210007c83041780b405801fc07e034017d54066022810806c02e01540a004d0120064014008002f403901a00cc06482d011e088043812006918064831c16809802c00e006e0340100047241680af04882200e206102880d2c00dd05a028410006102c0140068020d706782dc152091044021ec00cf06402d015c091038818409c04901a0046d015c0a00388184092034008fe83c41820b705802800814c06602d00fa06c030814009203400600169012e08c04401680ae04881b80d00580280124068030010004401d55025c11005702400dc05001800bc05201100700280119e0b404780d002200ff006701fc0e2068030814009e04600755407c02a011408003c81d80d005801b80c005200a0044a419806c02e0134092044008d841900b404c01a00b005002480e0068020f805a026010007f034016006e0340100058011f20b805b02d01600ae04400d0050004bc832016809803401600a004901c00d00417008083fc1e00c105a02a412208703c81c40de06802800d3a01700a9047821c0511904801400400110070023041680710348184092034e006602d010007d03601840b005002480d0040005,0x2383231221c4215320ac1ffa1f7d1efd1e731d7e1c4a1bcd1b501afa1a7d1a0c1972189a17e8177816fa166215d7156714dc143713ac131512b2121a11b7113a10a310320f8b0f270e830dc50d550cd70c230b990b0e0a9e0a2009ca093208cf087907ee071506610618059b04e7048303f8036102e40259019a015100fa00a40000) else (if page < 44 then (0x3fc1f20e806c030416e0789702d015c0a804801b80a004f01c00d00600268003681820bc05782801380920450102000c105e02d014007f01f80dc069980b404201b00b805502800d00520190047083741980ba05a027810806c02800d00480190040016a012006e028013c07c03801b80c005e0290088022a00dc03e01c00c005e029013003801a0088882d010e05502680d005201900600229c0f9070836019c0c605a01b809a03400c805c01c0079402d015008703400e00680300044a01c20b404c821c0d003801a00c00111807083641920b401c00d00411807083641920b404c01540700340107f83781ae0d506302dc12c056ec070836c19e0b404601300692808802a012006902800e00600290100044010007e806c03401920c6044821409155022208502b813c06e02900c8044014008b4054026012006802c014007003401800800332808802d015009003400e006803001070832416809101a4001fa0fa07c03c81d80e407082f016807c03c80d3541920b404881f0098034ff07e83e41ca0bc050827813809804902280f8020a003000fa07102080e0041c20c905a02440e0034e106a83401780b405801f00e00348c033c1920c705a02600f203801a0080023de0df05f823c10c00e9404001c20d806803041700b405002440d003801a00a4023fe0e106082e016e0a00204b81a00b805b82d01600ae054824411008603700f80680300147603841b60d006202d011804c01a7f03ec1d40e706d02e80f51805a02600f205802080d002c0118802d00e206101a00c00320110070032800e106082d00fe07d02080e006e0340180066000f107703ac1d00b405780d3fc1f20f107403841ae0d5063030815e0a605101e00e11105a021809e04901b80d0052019008c001f20f607503a01cc0e106a8308144078a482b80dc06801b80c005e0290070023fc1f00f107603841bc0d006403041680b005482000e803801a00465c12805a02b815006e01f00e006e0340180023c416807101a4001fc0fc07c03041680b005002000fa07403701b00cc06402c010007003701a0078039fa0f106082d01600a002000d806955023009803c8154070037010006402200a0044441900b404c01e40d005001c00d00410007603981c80dc06082d013c09c03e00d3c41820b805b82d014007e02000d32016809804801a00b005002780e00680300107c03841ba0cd05a02a010006c03400d00320088003841bc0d5068032417409e04902280c17807c035016808003e81a007003400cc001820bb05a02c00f203901a0066000c105d82e01680b002000d80690007c03841b80d406803201400980300162000f907083781aa0d006082e812408a0304b81680ae037013c06803001500980230006082f01700b001080640237e07f02000fe07d03b01b80cc064027810807c02200e002a220e805c02d016004f024811806e0340140064022004,0x20fe20a820101f921f211e971de61d421cb81c3a1b881b171a991a3519b7195418f1184c17e9175c16c51647160b15661510146c141513cc135c12d1128811c9117310a710370fe10f700ef20e5a0df60d450cc70c3c0bbe0ae60a4e0a1f0905089507fb077d06f2068205eb055404c9044b03da036902de025301d5017100b20000) else (0x55407802b81520a7048022810007103701b00a004901800bc02200a003fc83c01d60e807083701aa0d306603201820bd05a02bc12006002800d006002800c8046980f907083701820bc05a02400fe07103480d0023fa0f9070830416809003f81c4068011a684001f20c105e02d012007f0388134092034008f083341820b403f81c4069f20e106082d010e05501a006002a005f907083701a00c105a0104068021008dc42000f906082d01500a004301fc0e204902000d003200ee106082f01700b405002440f00348883841ba0b403f81c40dc04901a0046aa052019006802a814009e04900c80280112e05a02a414e08703f813c068011f907083701aa0cf06082800c1c20da06783341820b805b82c013c09c0490228098040be05802bc1540a6044821c05dc20c105a02a014207903401600a003401800478419a0c105a02a4068010e1064830416807f03880d2980dd06602d00fa06c028011006800cbc03e01c20d906482d010007d03c81d80710006d03041780b4050027012408a02000d005ddc0cf05f02bc14c09f01764831416804501a6082e016e0b4050022008003601a00b80516807f03e81ec06801e00e55405a02281080340025f01c20dd06a83041700b705a02c014008003f81b008003400f0073841ba0d506082fc1740b7049022bde0f1c105f81fc07f0107c03841ba0c105f82d00e206801c00d003c01c00c8047f01f00dd06a02d010007a03400e0068019bf03f81c20df05d02d013808003d01e40dc04f01a4001c20c105e02e01680a901a00840230006082f01700b401a00a0042011,0x1247115f10460fa10f240e7f0e290dac0d2f0c700c000b820af50a840a210970090d0876082007ca074c06c1062905d30597050d04b7046b03920322030c02dd021e019400ef00710000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  let w := (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
  w
def rawSeed (i : Nat) : Nat := mkLits 128 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2852 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue) (i)
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue) (8586+i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val) < 8586 ∧ rawSeed (0+i.val) = rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val) < 8586 ∧ rawSeed (64+i.val) = rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val) < 8586 ∧ rawSeed (128+i.val) = rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val) < 8586 ∧ rawSeed (192+i.val) = rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val) < 8586 ∧ rawSeed (256+i.val) = rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val) < 8586 ∧ rawSeed (320+i.val) = rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val) < 8586 ∧ rawSeed (384+i.val) = rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val) < 8586 ∧ rawSeed (448+i.val) = rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val) < 8586 ∧ rawSeed (512+i.val) = rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val) < 8586 ∧ rawSeed (576+i.val) = rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val) < 8586 ∧ rawSeed (640+i.val) = rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val) < 8586 ∧ rawSeed (704+i.val) = rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val) < 8586 ∧ rawSeed (768+i.val) = rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val) < 8586 ∧ rawSeed (832+i.val) = rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val) < 8586 ∧ rawSeed (896+i.val) = rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val) < 8586 ∧ rawSeed (960+i.val) = rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val) < 8586 ∧ rawSeed (1024+i.val) = rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val) < 8586 ∧ rawSeed (1088+i.val) = rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val) < 8586 ∧ rawSeed (1152+i.val) = rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val) < 8586 ∧ rawSeed (1216+i.val) = rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val) < 8586 ∧ rawSeed (1280+i.val) = rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val) < 8586 ∧ rawSeed (1344+i.val) = rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val) < 8586 ∧ rawSeed (1408+i.val) = rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val) < 8586 ∧ rawSeed (1472+i.val) = rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val) < 8586 ∧ rawSeed (1536+i.val) = rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val) < 8586 ∧ rawSeed (1600+i.val) = rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val) < 8586 ∧ rawSeed (1664+i.val) = rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val) < 8586 ∧ rawSeed (1728+i.val) = rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val) < 8586 ∧ rawSeed (1792+i.val) = rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val) < 8586 ∧ rawSeed (1856+i.val) = rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val) < 8586 ∧ rawSeed (1920+i.val) = rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val) < 8586 ∧ rawSeed (1984+i.val) = rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val) < 8586 ∧ rawSeed (2048+i.val) = rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val) < 8586 ∧ rawSeed (2112+i.val) = rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 64, refAt (2176+i.val) < 8586 ∧ rawSeed (2176+i.val) = rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg35 : ∀ i : Fin 64, refAt (2240+i.val) < 8586 ∧ rawSeed (2240+i.val) = rootMask (refAt (2240+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg36 : ∀ i : Fin 64, refAt (2304+i.val) < 8586 ∧ rawSeed (2304+i.val) = rootMask (refAt (2304+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg37 : ∀ i : Fin 64, refAt (2368+i.val) < 8586 ∧ rawSeed (2368+i.val) = rootMask (refAt (2368+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg38 : ∀ i : Fin 64, refAt (2432+i.val) < 8586 ∧ rawSeed (2432+i.val) = rootMask (refAt (2432+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg39 : ∀ i : Fin 64, refAt (2496+i.val) < 8586 ∧ rawSeed (2496+i.val) = rootMask (refAt (2496+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg40 : ∀ i : Fin 64, refAt (2560+i.val) < 8586 ∧ rawSeed (2560+i.val) = rootMask (refAt (2560+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg41 : ∀ i : Fin 64, refAt (2624+i.val) < 8586 ∧ rawSeed (2624+i.val) = rootMask (refAt (2624+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg42 : ∀ i : Fin 64, refAt (2688+i.val) < 8586 ∧ rawSeed (2688+i.val) = rootMask (refAt (2688+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg43 : ∀ i : Fin 64, refAt (2752+i.val) < 8586 ∧ rawSeed (2752+i.val) = rootMask (refAt (2752+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg44 : ∀ i : Fin 36, refAt (2816+i.val) < 8586 ∧ rawSeed (2816+i.val) = rootMask (refAt (2816+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i < 2852) : refAt (i) < 8586 ∧ rawSeed (i) = rootMask (refAt (i)) := by
  by_cases hp0_22 : i < 1408
  · by_cases hp0_11 : i < 704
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
      · by_cases hp5_8 : i < 512
        · by_cases hp5_6 : i < 384
          · have h := seedPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
          · by_cases hp6_7 : i < 448
            · have h := seedPg6 ⟨i-384,by omega⟩
              rw [show 384+(i-384)=i by omega] at h
              exact h
            · have h := seedPg7 ⟨i-448,by omega⟩
              rw [show 448+(i-448)=i by omega] at h
              exact h
        · by_cases hp8_9 : i < 576
          · have h := seedPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
          · by_cases hp9_10 : i < 640
            · have h := seedPg9 ⟨i-576,by omega⟩
              rw [show 576+(i-576)=i by omega] at h
              exact h
            · have h := seedPg10 ⟨i-640,by omega⟩
              rw [show 640+(i-640)=i by omega] at h
              exact h
    · by_cases hp11_16 : i < 1024
      · by_cases hp11_13 : i < 832
        · by_cases hp11_12 : i < 768
          · have h := seedPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
          · have h := seedPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
        · by_cases hp13_14 : i < 896
          · have h := seedPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
          · by_cases hp14_15 : i < 960
            · have h := seedPg14 ⟨i-896,by omega⟩
              rw [show 896+(i-896)=i by omega] at h
              exact h
            · have h := seedPg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
      · by_cases hp16_19 : i < 1216
        · by_cases hp16_17 : i < 1088
          · have h := seedPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · by_cases hp17_18 : i < 1152
            · have h := seedPg17 ⟨i-1088,by omega⟩
              rw [show 1088+(i-1088)=i by omega] at h
              exact h
            · have h := seedPg18 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
        · by_cases hp19_20 : i < 1280
          · have h := seedPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
          · by_cases hp20_21 : i < 1344
            · have h := seedPg20 ⟨i-1280,by omega⟩
              rw [show 1280+(i-1280)=i by omega] at h
              exact h
            · have h := seedPg21 ⟨i-1344,by omega⟩
              rw [show 1344+(i-1344)=i by omega] at h
              exact h
  · by_cases hp22_33 : i < 2112
    · by_cases hp22_27 : i < 1728
      · by_cases hp22_24 : i < 1536
        · by_cases hp22_23 : i < 1472
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
        · by_cases hp24_25 : i < 1600
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · by_cases hp25_26 : i < 1664
            · have h := seedPg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
            · have h := seedPg26 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
      · by_cases hp27_30 : i < 1920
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
        · by_cases hp30_31 : i < 1984
          · have h := seedPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · by_cases hp31_32 : i < 2048
            · have h := seedPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
            · have h := seedPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
    · by_cases hp33_39 : i < 2496
      · by_cases hp33_36 : i < 2304
        · by_cases hp33_34 : i < 2176
          · have h := seedPg33 ⟨i-2112,by omega⟩
            rw [show 2112+(i-2112)=i by omega] at h
            exact h
          · by_cases hp34_35 : i < 2240
            · have h := seedPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
            · have h := seedPg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
        · by_cases hp36_37 : i < 2368
          · have h := seedPg36 ⟨i-2304,by omega⟩
            rw [show 2304+(i-2304)=i by omega] at h
            exact h
          · by_cases hp37_38 : i < 2432
            · have h := seedPg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
            · have h := seedPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
      · by_cases hp39_42 : i < 2688
        · by_cases hp39_40 : i < 2560
          · have h := seedPg39 ⟨i-2496,by omega⟩
            rw [show 2496+(i-2496)=i by omega] at h
            exact h
          · by_cases hp40_41 : i < 2624
            · have h := seedPg40 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h
            · have h := seedPg41 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
        · by_cases hp42_43 : i < 2752
          · have h := seedPg42 ⟨i-2688,by omega⟩
            rw [show 2688+(i-2688)=i by omega] at h
            exact h
          · by_cases hp43_44 : i < 2816
            · have h := seedPg43 ⟨i-2752,by omega⟩
              rw [show 2752+(i-2752)=i by omega] at h
              exact h
            · have h := seedPg44 ⟨i-2816,by omega⟩
              rw [show 2816+(i-2816)=i by omega] at h
              exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<8586, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2852) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<8586, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2852
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)




set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8a906df83d2c11260895034583bbc18de065f01a98015407d60a6b05cf81074183611530a40805d4188a0db681f5c236c2b9608ef098e823ec11520dbf07a58224c112a0fd106d28485c11be03c701f2c0f541b4d031d82e685384159e0a07039583f44083a05a3059d404d600e208fb03c1829f4114213d30241814c40b9a0135047f80f9c05f214e105678281c1d2e072b07e881074167602fd8a408571205f309d302728239c286e08db0038822842b9608ef098e852a4116e08fb02e68120c27a607830454836fc1e960893044a80be404ba061f012784ec411ea0689034582bb411ee029f031a857ec202208df06d380284061601c90a748057c2ab902f984508120c00e208fb03c18139411ce15f90a1b8236c2b9608ef098e852a4116e05cd09e9829f411520dbf07a58224c112a02ed047a8183c1b3a06890576818d42bf608df06d380284021601a7093384ebc18dd02ed84e98236c11de131d04548057404fa15f709f68276c034e11530572404d6286e08db00388572c11de131d0a54822dc11f605cd024184f4c14fa07830454836fc1e960893044a8336c0e4e072b017480f9c22d206890576804d205d308fb05668236c2b9608ef098e852a4116e05cd024184f4c14fa07830454836fc1e960893046a8225411da15c909ed835b4026b08f5031f857ec02ba025d046f84bec27d900718ad28588c11de163d04788081c00e208a109e98120c14f602ed0174804d407ca08ff054782d5c177a14370a55404d62c4608ef0038822842c7a08f10241829ec05da02e903c085294116e13d3098e8569411aa08a9044a823b4026a025d030f8098c049e08f5047b80be411b609a5089f80c9c2af6146306e382a1c151a142907ab804640d1e160f047340be60f020a7b0241813d4163e0bbd06e38299c150e0a8d021083d5c146e10d2809ac588c11de00710450858f411e20483053d80bb405d207810a52822dc27a602070ad28235411520895047680be4163e0134817cc23bc040e131d0ad2822a41b7e0f4b04498236c134a113f019584fb4032a015f08b384894128216368176c2284294a08b704778081c2b4a08d504548225411da10a9047e80fac04d602ed058f8236c134a013109d4844fa05db08a10a52822dc11de08fd013580fac215215a5046a822a4112a08ed009ac51641df2032b08c8823ca00e316230477858f411e20207098e8569411520dbf07a58224c112a09a904a5801c4215208fd01f583f541dda08f5019180c9c065602ed07b2800b429aa0487013580934116e08f7097884e94285e147d0a33804d41bc608e68176c58f411e216230038842a42b4a09a9047e80fac1dda03b501c680cac064e0323047784c741faa08f504a58081c139a08a906df83d2c112608950a5284f4c09060a7b045b809ac27da0db308228065411e6122509e8805d40b8210bb06378021c011e009906ce82d940d2208ff0141858540742099704c580b7c2c220b750473804742c1102df847e8319c27f6138b09bf401c6135216230477858f411e202070ad280b7c05d20071027a850dc2af614ab09a6401c62c4608ef016f80ba4294a08b7053d8120c27a607810b1e823c4129609a9010382734263a15a50454836fc1e960893044a8518c1b8e0b570543823fc07ca0bb1019180c9c0656032d0806823d40c1e02ed017c84c7c023208e702848142c2a460b4d09a7858b428ca08f30038836ca05f302ed016f8120c27a60a7b05ab823fc2c7a08f104a58588c11de02070174826a42b4a03e505d880cb4201a08f5030780ed40656032303c08371c2c16146304cb85294116e09cd04548225410560833041884d3c28ca05c100438023c11e61615017c80e8c1fda06f9041781cca05db02df024184f4c14f60b57047f858f411e2094b0b11823bc040e02e904d48569407ca0bb101968403411ea060f01958518c151a0a87053381e041b8e14a5045b82734263a08a906df83d2c112608d5044a823b411b60b1f017680bf4250a13bd06d9823ca05fb02df024184f4c28c60a61046d829ec115208d5047682254163e04af05ab823fc2c7a08f104a58588c11de02070174826a42b4a03e505d880cb4201a08f5030780cac0652032303c08371c2c1609cd06df83d2c112608df0a9180bec1b1a134f006b8009c28c902ed84788403411ea08a9044a858840c4e0b4d00af834140a16150c8174c29ec11aa08a9044a823b405d602ed046d813d4163e10e50a2340b7e0f02163d04788252c1352162304778081c139a131d0ad2822a41b7e0f4b0449822542c8208ff01f280c7405061041046f829c41582144d017580bb405d202df016a8236c25e204f5017e8121c08e2067b001583c241d92072d004280e9c11ea015f05cc82d342afa09b70ac640bf62c7a08f104498588c11de08950454836fc1e9608ff01f28569405061041046f829c4129609a9010384c741e86002b0784858cc11ea02f9017e8189c0c6a13bb068283b4c082608f287a1c23fc07ca163d04788588c11de08d30449822a4112a08eb004b8021c011e160306e383d0c132e0a8d0682855c416870627047a42b060f0208f104a5826a4040e09cd098e8569411520dbf07a58224c112a0eed07b280c8c064e032d0243800b42af6100d0b10823d402be0627031a848941a0a000d06e3823cc029e00970a0c822da063b1641047f80f940f0209a90b11823bc2c7a08f1010384c742b4a08a906df83d2c1126031d077683d940646032b024385354055e061f08ad40c762c8208ff01f281e04135216230477858f411e2020704e684c742b4a08d30449823ac289a1503016f80b541582032d00e280ec42c7e031d07008265c05f2048700438023c11e60f430b1682d0c11e90ac18b11823bc05d608db027a829d405d215030176851342c8208ff01f281e042c7a08f104a5826a4040e09cd0ad2822a41b7e0f4b044982354112a08ed0806823d40c1e072d039781bd40dce16430530812b416fe04a905608277c18360aa904f38278c0bda1645046f80bec2c8d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8fb03c18139411ce15f9053e84f4c0a6214370ae5823bc263a05cd045482254026a02b100f8823cc07d60727039581a240d160353051d80e4411fe041385668429207d708db0450823ec11520dbf07a58224c112a0b2307408485c0d920a6b046f82e7c083a099b060d852042719035384798239c11b608a10ae5823bc263a14a9045b823ec0b9a) (ReplayFast.packedGroup 0 0x1a9c23dc083a1011050183b0c13be08f50158c27c421fd013584508120c00e2))))
def a0 : List (Nat × Nat) := [(56,0x1c20c105a01fc0e2034), (154,0xf907083041780b905a02a010207f0340134068010), (344,0xf607983601ae0d5067822410e056), (367,0x2f012807c03041720b404001fc0d005801a00c0048008), (372,0x3f41e80e106082f01680a804881f00e00680280134070034), (374,0x1980c805b02d015007d03401600aa05002680e0068019), (380,0x7c83841980c105e02e41680a803f81f40d00600280134068010), (382,0x77837c17e0b4048823c10c034), (398,0x10007c83c41c20cf06682e41600a004881c00c0010), (425,0x5202000f607983c41c20d8068033c1900c205a02c01440a0049024411c08a04481a00ac04d02480d0020008), (498,0xaa817f05402280d003801780a4014008), (501,0x4001d00d006782d01600a805001c00d003e01c00d0020008), (521,0x8003f41e80f1070837417e0bc04f024811407c), (1441,0x1c20dd06d82d00a8034)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x44508b38276c11da08d502e382b3c0dbe06bf067381c1c1b4a08df00148364c2aea09a30350822a4112a0487023c811c426b2106f02e0826dc07d20129037cc4d44173505c18238811e409ca08ef04788171c14fa0783046a822a4112a08ed0a1e858ac1cce129d00b283fa40c1e0e1b02e085622088b0071047d823c4159e078306d28237c0b8e0a7d036f8485c11b609a3099b822a41b7e0f4b044982354112a08ed04ef8306c1416000b0af0811140cf7143d0a5c812de0a5e0dc7028583c42088b08df046d804e40252138c81d5c01c411f60a7d03c1823c415d208ed046a8171c159e06df035f8339c004a07070272800a4174208ef05db8236c026a08a9044a822dc0902061d025b81114087a0e9506cf8136c07560ad902e0c535c16910445845b8120400e208fb047882b3c0f060da5046f8171c14fa06df090b8268c266e08a906df83d2c112608d5044a823b413be0c1b05058534c001600a3095b857840876044507888311c0b4f106f006b412de116e04810038823ec11e20acf03c18369411be05c7053e81b7c242e08db04d182ba405ea13370454836fc1e960893046a8225411da14b500508050c096e09df060d8534c0016005b095b84f52096f08b70240823c414fa07830454836fc1e960893044a83a541caa03ab0972835ac07d70a8d09ac40eae20ea0deb01c8c18ec261d00258038823ec14fa07830574823b411aa05c7056781b7c0d7e0ce706d28237c1b261575090b804d4176e08db04d182e8411de02f5099b822a41b7e0f4b04498225411ce00a100a180e44090204f7030e80eac136e114909d180fa401ce015b006b803742b6a015500088002c1302097f001283fc40126009d060d848942802063b04ed84c341d2903ab8038823ec0f06013505db8171c14fa0ba104778236c15d202f5056781b7c242e0da50476823540d7e0ce701c8813dc09020bcb01d58371a072308df04738050c11b600a104d184cdc11520dbf07a58224c112a08b7008c83ccc01ce010b08898035c1b6e000b047b831bc1836060309c280e4413b60d5d05ae850fa07570071047d829f40f060ae90476823540b8e0acf036f81afc19ce11b306d28485c176e08db05d0823bc05ea0135045482254150e0a8d028c8145c21360e67051980e44116e061d023181a5429a606310855823d2072308df04738050c11b600a104d1822a41b7e0f4b04498225402320f3300738042c01ae0db70005823dc18360603038282bfa00530071047d81e0c11e205c7053e82b3c0dbe1217009a82edc11b609a305d0823bc15d202f50454836fc1e960893044a84f4c29520483045b80e4417220dc7054680eac1b4a135902858239c02320f3300668039c034e002881d5c01c411f6078304788171c14fa0acf036f8120c27a6039106e381d8c17220a07090b8364c11520895047980eac11ce0509028581b441e220ac505b940eae026a0071047d829f40f0608f105d0823bc03f613d3024180e4417220a8d06e3852a4116e0a0702e382b3c0dbe121705db8236c13460ae9017a84cdc11520dbf07a58224c112a011907998033401ce01a70014858c41a0a08f50ade818a40c1e054509de84fb2072314a9045b8120c00e208fb03c1823c40b8e0a7d056781b7c242e013505db8236c13460ba1047782ba405ea13370454836fc1e960893044a81394286e072b047383ccc019a00e700d3800a428f208f300fd858c411ea0631075681514174a026309f6400a6295208b704d1823bc11be153f00508444c01ae13b10013800a4299101358038823ec14fa07830454836fc1e960893046a8225411da08a10ae584f4c2952048302e6823bc116e131d07638236c026a08f10a7082b3c140e0da9074b80bd41fa2041d04ef8306c290209e702c7856f40b3608f300b880d4c09ca143704738454c009e0c43057240d4e172202fd86e380be6146e0f10809ac01c4114215cb047784c74295208b7047d81734090613d3053e81e0c11520dbf07a58224c11aa089504768236c026a0b9106e3829a414ce0a8705d48582c1fa20b9f020e80bd4242e0763060d85204146e04b7046f8476c2136099b00518169c0d7e138d006b84ec419ce013101d581c1c05f206030307823dc11ea005100ae83e5a05f313d30038823ec09060a7d065d823fc13a60b9104cb829a40b9a0783045482254269e0b4901f38523426bd0135846d801c4114215cb047784c74295208b7047d8173409060a7d03c1822a41b7e0f4b04498225409ca14370473804d414ce0a87054682ea4173e041d017a81c8c0e560c1b08a985204009e0ae5072784eac188608f700bd80bb61eae05f2809ac139400e208a10ae5823bc11f605cd024184f4c14fa07830298804d427820d370a7082c8c0dba08ff03b1829ac173e041d0a40828dc096e15c508ed8426c2a6a0a19050884eca026b08a10241801c411f6078302728239c2bf214370ae5823bc263a14a9045b8173414fa0135030f8183c0e5608f5069b8538407d608ff0479807c405d9013584508120c00e208fb03c18139411ce15f9053e84f4c0a621437046d8572c11de131d0a54822dc0b9a08a906df83d2c11260895009a829ac173e041d060d8454c29020a37002782b94188611d1008584eac02e20afd047b823cc05d3035707e1404d6026a08a10241801c411f6078302728239c2bf20a7d09e9814c4286e14a9045b8572c11de05cd07e881b74242e0763039181c9c0d4203530479807c405d202f9013180a3c0722111d09d740be600e208a10a1b823ec14fa078302e681b740e4e15cb04778120c09ca13d302988239c2bf20723035080d4c11e601f1017483f440d1602f9050383a5c05fa041c81c8c01c4114215cb0477807c4295208b70241823ec14fa0263014785234275e02cd015f80244011216148174c0ba411fd0353847d822841fa2121702e68364c11ce08db0ae5823bc263a14a9045b822a41b7e0f4b044982354112a08ed081c836940d7e08df05548266c1b4e00a100738042c034e0d6106db8103c06a5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6290318812dc11ea08e70ad5858c2075700290478801c411f6078302e3829f4159e06df06c9855d4176e08db05d0823bc15d202f5009a822a4112a0da5046f8009409ca03ab022281704096e052f0533857820b8308db04d1826dc027203e900948025c0df10445809a801c411f608f105db8236c14fa078305d0823bc15d202f50012813940756) (ReplayFast.packedGroup 1 0x88b08ef057480bd41b2608a906df83d2c1126089502978371c14ce0763036882b140b1a))))
def a1 : List (Nat × Nat) := [(18,0xf9070833c19a0c105b02d00fe034), (20,0x7c83841820b404881fc098034), (154,0x3e41c20c105a01fc068010), (372,0x1c20d806b833c12c07f03b815808e037), (374,0x3d81c20d806b831817409c04b0248114056), (380,0x3681820bf05e824811e08a), (382,0x2000da06082f41700a0049023c114040), (425,0x4001f20f106d03041700a0049023c114040), (456,0x7083741a80cd05a025410e034), (469,0x7c838419e0c105a01fc098034), (501,0xe106783341820bd04f024811404c), (546,0x10007883bc1d80e1068033819a0c806082e01680b005702800fe070037014009e04c02000d006002f014806401c008), (603,0x2000da06082e016e0b00500248114040), (723,0x12e08003041780b805802b80fe06e01800bc04c00e), (736,0x2d015009003f81f40d004101a00bc032011), (829,0x2000e106d03041700b70580248114040)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4f9047b81cbc0532035581aa808ca009b0135099b800a41296020902418121c005600e3004281204116e0071047d829f40f0608a906df83d2c1126121700268057c244a044f02df81b241d020ba9046f829942a66000b006b838ec014600b3003b8236c09f204ac8227c224c11520dbf07a58489422ce0071047d8485c03ce01a3009a800a4075608f5030780824090208b7024384cdc14fa0783044a823cc1b660171000683e7c11ee00b90af6803de157a11e6805cc224c11520dbf07a58489402e211670042822dc266e1187003b802e406ca04f90397856040e2608e68026c04d4266e002904a5808240906048700158071403460071047d80eac11ea0a3704e98183c05ea07830454836fc1e960893044a8066c21ea162100268306c20e601750abf40136026a002904a584cdc041204830243800ac038a0071047d80eac11ea0a3704e980bd42c420481045b811e414fa0783046a823b413b611670a62801340d7e0e8103618386c159611df06e94013613b604790240822dc22ce14c503d1801c411f60135001480eac11ea0a37099b8082405ea048702418274c1d92028104a5800ac038a162103fd843d4100201c300d18066c27da07d1007180214100e0f73030781fdc0fda07d703f281f7c0f5a079f03d5811c40f2a07830410829f42c1a0809046a823b40f8207e3047982f5402e6016d03ea81fc411ee0bd700e881ff4009a01d503cc8113c0f4a0e3701b2813e41026072d073881f2417e2072f06b781bd40dce081b040581c540e26081d08ef82c44101e07c50473817b40f7608df072880464022e05d50058803dc0f6a07cf03f481ecc0f7a078e8227c23dc0c1e08fb046a822a4112a08ed0227851141a8206dd033a837c40bee071302e88239c143600490560c257c25d9004d84ed811e4090208b708b38531411ea060f0038804d4005202f502388121c11f60a7d03c1822a4112a0a9f036282aec157e11df046f800540bda05d1050d83c4412be153309768313c009a00490473813940a0604d8851bc23fc10670acd089940eae041202f50240822dc090e048304a584cdc11f60a7d03c1822a41b7e0f4b04498225402ba025d01d5820cc00560f0900428068c11fe019b066d82a3c1fba05bf0342819d40cfe08f3099c841cc1fde0173055d8306c244a08f7001c817cc110b044f003d420ce090604870240822dc04ba03ab00ae8082405ea0471023c84cdc11f60a7d03c1822a41b7e0f4b0449822541306098904cf8268c11be08db027a820c4170606e304798299420e615728418c236c04ba015d010484cdc14fa08a906df83d2c11260895036481b1411e61073060d8489413b60b7f0a98829941482027d013f8566a07571337047d81ab4244e08db04d183c3a05eb0481045b8121c09061337047d829f40f060bb705d08171c159e0ae9046d823bc0dbe0d93017a8268c04120e010aba80214034601c504e9811140756082b847a8118e04ba0efa81d5c282c159e05c7099b818c40a8610af01d54111611b609a3099b823bc1c0200cb04a5822a41b7e0f4b044982354112a08ed04ef83074227215eb082c8057c00da0c3c81d5c18c4159e05c7045b822a41b7e0f4b04498235411da093102a184c4c244a0ac506738386c1be60dd3047b8510400fb024f093b400a6026a13370038823ec14fa07830454836fc1e960893046a8225411da08f105db82e8415d208db047780bd41346002901d5823cc03f6044502908118c090204870a58822dc1b4600850065804a4105e0eab0af583cd42642007d047a825c413be1441059b4148611de01fb046d84cdc11520dbf07a58224c112a061d0307822dc105608f48231c1114026a0071047d829f40f0608f105d0823bc075608f300fd800a4176e08db04d182ba405ea05c7056781b7c266e08a906df83d2c1126089504768118c0d2a163903448366c280a00cb09d184e840a42058d05718299c110a053705a78140c11ee0a0d07ab41486158a0a9b09e74118e088a01350038823ec14fa0783047882e8411de03ab0479807ec005205c7056781b7c1b261575090b82edc11b609a3057480bd4266e08a906df83d2c112608950314818ec0c6208f50290820bc116e04f7029b8118c1e21082f80fd820ae272e16308231c23d4115208950a098069c2746043b02318534c215505218477823cc03f608db04d184cdc11520dbf07a58224c112a052106828237c002a05c1045b8504c035201a30a8d4111600e208fb047882b3c0b8e0a7d03c18235411520895047681114116e0481027b8187417960dc7053382a1c151a0583050d84c9c1466069502318534c0c62130f04ef4160e0c52069502a2c2a6c0b190445809a801c411f60a7d03c1823c4174208ef01d5823cc03f6002905db8236c13460ae9017a8171c159e06df099b822a41b7e0f4b044982254088a08df02a281394286e072b047383ccc019601a70a1a852c42c620099069f823d20a8b08ef00fd8236c134608f105678171c266e0a7d03c1822a41b7e0f4b0449822540a8a08e7008c83ccc019601a70a1a852c42c620099047a8183c269d05458477823c411520dbf07a58224c112a050909bc850f416ea04790238852c414360a6700d1818a42b7a163102c6823d41536054509c284fb2088b01350038823ec14fa0783047882e8411de03ab0479807ec005205c7056781b7c242e0bb7046d8268c15d206a1017a84cdc11520dbf07a58224c11aa08950476800540b0604450588812e41b8e14b100658068c03ce0da70a2d858c41f3e0119047a823dc11ce06e70a1d4160e11b609a3099b81394286e08e700a1857ca088b013501d5823cc002a0071047d829f40f0608f105d0823bc03f605c7056781b7c242e0bb7046d8268c15d202f506c984cdc11520dbf07a58224c11aa089504768111408f204710a588032c034601e70a5a8516c2c620f9f0473823d411ee143d0318850ec1eae0a1b070d8160c0f0305d1037cc2b0c1a9d04458479801c411f6078304788171c14fa0acf036f8485c0889) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb98014804d404120893099b8252c0906048700158068c11520dbf07a58225400e208fb002682e0c11e60db3053e81e0c0dc60a650591819d4075608f5030781204116e0933005c8013c00a200530473823dc09ca071306f881cbc241602f102568236a017301710497808ec010a0481045b8121c026a13370038823ec14fa0783003b802e406ca) (ReplayFast.packedGroup 1 0xb9833f823cc15920acb005c8306c244a09db00af8531423be019b06e9805cc02da0e1b047b8113e0e220ca701b2c27f41be1))))
def a2 : List (Nat × Nat) := [(20,0x3e41c20c105a01fc098034), (38,0xf907783a01c20c806082d014207f02c0124068030), (62,0x11804c015c09202000c8050010007), (92,0x5540a403e41e20ee07683a01c20de06a834419c0cc06403081820b4051028413809804501fc0b005402801340920340180064014008), (123,0x1de0ce064031c10c046), (378,0x1f20e106683041680a10380134068011), (426,0x15607b83580fe05e02c015c08c016), (434,0x7b03781ae0d5063029c10e056), (469,0x7c83841900c105a02840e00550268124068011), (546,0x3201680a804802100d004d01a0080032011), (551,0x1f20ee074039c1bc0d706a831810e056), (561,0x14806401a00aa04d0248064022008), (656,0x3e41c20d906402d01500680278104068011), (674,0x76037c1b80db068033411804c), (705,0x2000ec070836c1b00d0066828011804c), (892,0x3bc1d60de06e036c1a40ca), (960,0x7783ac1bc0dc06d835c1aa0ca), (1045,0x5201a80c805a01a009a04901a0064022008), (1047,0xaa80c805402280d0055027812408202900c8044014008), (1048,0x4001e20ef07403301900c105c02d015e09e04e02400d805502681240680280120080032011), (1049,0x3f41f20f1070835418207c), (1090,0x2300d704c025c10e0580100064028008), (1307,0x7c83c41c20d506082d00f8034), (1376,0x2ec16809e02d00d003c01c)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x14d8038823ec0f060a7d013882b14005201350104801341346044501d48069c0196094b099b822a41b7e0f4b044982254116e146d030e800b412ca0ad9091385354055e11f909a78053402a200930444823fc146e141d047a84044048608f68444c01340052061d0038823ec0f0613b901d480724026a09d30b0a80e84259208890a2b42b660c3a004d0014804d400e208fb053e81e0c11aa08ed05d4834dc0dba127505e5835ac11fe099901f7826dc012613b90b0a80e82088b00cb04a584cdc11f60a7d03c1846bc158a08ef070081114295d0ac5847d8235411da13570395c1aac0c3212748222c252c11f613370065846bc034e0a7d03c1822a4112a0e010ae584f4c28c60cbb05d4823fc244e044509a78187c0c1e052d877d823d2088b09d3006584cdc1c02020900e48069c129608a906df83d2c1126083901318547c27ad027180e480334026a002904a584cdc00e208fb053e81e0c11520dbf07a58224c09ca04f70a1b8239c116e02710ae58173411de02090222820e4013202630aac84d1c17d613c1047a848940dba0a3704cc8547a088b0029009a801c404e215cb04778082411f605cd09e9813dc116e1437027280724034e004d099b81e0c11520dbf07a58224c112a04450296823cc0f1e12270395836cc2c62068b057681a24049e08f5031a823dc2bf60ab3854383d5a0f1f15cb0477823ec0b9a13d3053e81e0c115208950a7084d9c175208ff0298851540a0a050f047a82d340bd7060f05d2409c609ee08b70a1b81394026a09a300e48032c009a002904a584cdc00e208fb053e81e0c11520dbf07a58224c112a0271004c8025c088a052d0479807d4005a000d060d8489413b61139092e823d40c1e0a3704e9817ac11de134502e581aac177e0aed0ab6417ae13a6094b0449822a41b7e0f4b000684894266e0895060d8276c24ba08f50307807d4039201a7047d8057c1d1a006902f582ba4038613b700ea81a5e0b96019a82f5c50dc266e14ad091384fb20a5b1437027280134005201350038823ec0f0608a9044a816fc004a04bd06d2852b40e5609990534823bc15da068909dc82f342bf60635047a4111611ce010b00738237c028600a10889836dc11e608f7017ac180c20210271827b822dc09ca08e70a1b804d41346010b0065801340052094b099b801c411f607830454836fc1e960893044a839b4235e0e010719823cc11de06ab030c82ea4097a068b0afc8237c230a0c6e8026c04d40052094b0038823ec14fa07830454836fc1e960893046a8225411da048102418121c08f20471045b80bd4009a08ef09ab8172c0d56061905d482c8c0dba1275090b82b24159604e5027a814b4286e051f04738236c04e208df09a98062c2a6600a1060d8039c0216111306db8276c178608f3047b831bc21ee055107d980eae0e0a0bb88138c235411da08fb047781aac0f06061909ab829f40b961275027a8236c134604e50473850dc0dba0acb056482c8c116e13370454836fc1e960893044a812f40d8a0b110479838bc2aee08f5070d856b40e0a0adb056e82b7c11ee14bb0aed8189c183a01918a62817aa031708db04d184cdc11520dbf07a58224c112a08df09a9802841836113900634013600e20135001480bd4090208b70238811e4090e048304a584cdc11f60a7d03c1822a41b7e0f4b044982354112a08ed01048013426ae05cb0355818641a6e06dd093a823fc133204e5027a850dc11ce08db04d1800ac010a00cb00e283ccc03160191087a83b242c4200770349809c405020049002a84bb411ee006784af83d5a009b0029009a80824090208b702438120c129613370038823ec14fa08a906df83d2c112608d5047680eac11ea004d03568489c0d2e06a1046d811141346093104ed800ac244a00cb00718068c0e2a078f00338251c015a115300ca813940a12026b0127823dc287606e7070d81fa616220b0c8033c4cdc1296020902418121c11b609a300158068c01960481045b8111413b608fb053e81e0c11520dbf07a58224c112a0ae5027c8046402520bdb003341e3e026a0071047d801340d5a12270449822a41b7e0f4b00148120c090e0481045b8111412621225099b8252c041208db04d1800ac019600e3038a8068c13b603ab047a828dc14fa0783044a8170401460da7027c8046411ce05090033c2dd414d20da50479836cc00ce14fc838ac236c13461337046f81c46001601878051802e60186006384bd83df2009b00290038823ec026a03ab047a828dc13a6060f010480bd4090208b702388121c0906094b099b829f40f0608a906df83d2c112608d5044a823b40172002b00268032c01c601c50131809ac049e08f703888237c030e12750397816fc0e2608f30473836e40616001509358050c17c60c1b0912825ec12e609db00af830f400c6003308e284bb2030f08df0014801c411f60a3704e98183c026a020904a581e0c11520dbf07a58224c112a04e5027a850dc11ce08db079980284030e11130b10855fa0e230481045b8093c11ee026b099b8120c090e002b00e28032c11f608f5051b8183c08e20479053e81e0c11520dbf07a58224c11aa08950476812f411e605d50272813d4286e051f02928239c11b60f330ad7844e4030e09db08b38382425561621091b853140e2200a1078341c460c1e06c50360856b41c36070506e98338c1a820aa9050d82acc1ec105d5846a823b40e5e072d038281c440dea0e1b0588856ca017303ab047a8082405ea0481045b84cdc11f60a7d0454836fc1e960893046a8225411da099f04d18237c11b604f5005c824bc12660f91051f812b41746049104738013c097a08f300068461c1cad04bd836482e0a017304f50307811e414fa0783060d8489413b60b7f02468541c02be0a65052882904097a04c1036e8477c16220d05033f85342009b0071009a800a4075608f5010480bd4090208b7023c8121c0906094b099b823ec14fa07830454836fc1e960893046a8225411da002b00d18013416460b830371819d40171) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8950104805340b7e05c702e58173411e611a10016800341836122504ed844e41d1a0151045b8481c0c3a1177021484c3a02a30e8d00af8069c24ba0069047a84fb40336060f09e080bc402da05d5047b4053600e201350014801341346027102228069c266e08fb053e81e0c11520895056280534013200970ac284d3c1752061f03078489c0a59) (ReplayFast.packedGroup 1 0x29b0a7d03c1809c4029a08ef02e582b12029b0071009a800a4009a09a30138811140196094b099b823ec0f0608a906df83d2c1126))))
def a3 : List (Nat × Nat) := [(38,0x3e41c20c105a02840fe034), (49,0x9702b80fe030017809804a00e), (51,0x3841be0d704e024811403b), (92,0x9704a015c0a803f81a006002f014809801c008), (166,0x2520f907883841820b403f81c0068029), (195,0x9704a015c0a803f81a006002f0148038010007), (197,0x9402d015c0a804801b807003701a008002200c), (200,0x7a03701b00d506902d01380980420150032005), (378,0x8003e41e20e106b833c140060), (469,0x7c83cc1bc0d806b835418c056), (546,0x12907c83841820b805a02800e004d01a00c0040011), (606,0x3e41e20e8070833c15e070), (746,0x8003e41e20e806c035c1aa0b805a02bc0f0034), (757,0x7c83c41c20dc06a8280122060), (843,0x2900f107083440b00500248118088008), (904,0x9704a015c0a803f81a006002f0148044010007), (906,0x25c12805a02b815007f03400d0022007), (917,0x8003e41e20e106803241840b805802880f0070), (967,0x14c07c83a01c20c105a02bc1400910380180068011), (1012,0x3c81e20eb072030817c0b0057829814402e), (1369,0x70837c1ae0c105e827012408a), (1378,0x2000f907083401920b805a02c00e0034)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9a302e5823bc0b7e08f302e6800a4042205c700a68013412961337053e81e0c11520dbf07a58224c112a00b50036823d402ba118d060d84894019e113108d08454417b60ed28067c44e413b615ef0b1d830f200db013500148252c009a014d0108801c411f605cd02df823cc0b9608ef008b804540d5a1227005a8239c134605c7099b81e0c11520dbf07a58224c11aa0895051b8274c019e08df08d080c2c002a0da700718079c038a0f9f096581c5411ee0c1b091281c4c089609db089c8057c1cfe114f0a3a8588400da04db026c81a3c116e12070541810a41ead00cf8014801c411f60a3704e9804d41296004d00a6808440b9a05bf04798172c11de0117008a81ab4244e00b5047381b6413461337053e81e0c11aa137b0284826dc0a6e0a5304448064422ce11390a3b847fc18a200cf025f4064600e208fb053e804d40052094b002680844022e078300a6817340b7e08f302e5823bc022a06ad0913802d411ce137b0284814dc14a6088900f381b6411520dbf07a58224c11aa089504768277c1836000d0222822dc085601908222c01c411f60a7d03c1801340a120537052984dec022a06d9091381ab4022e014d009a84cdc025204450572802b41e150191847682254115208d504ef823cc1f2614d3047b810ec1f3e11cd01858385a016b09a3099b822a41b7e0f4b044982354112a08ed079b83984023200b5089c822dc13be0c1b0a698003400b60fe2808ac04d4022e09a30038823ec0b9608ef02df823cc0b9a002901088171c029a004d04a584cdc14fa07830454836fc1e960893044a804540a5e0cbb06e3829a4151a08ff0371812e4226211a1001682f6c0a1e0d05036281b04001a0c1b09128276c2272052d0307806420a5b09db04e9822a41b7e0f4b04498225411ea130f013e854c4240e08b680c8c268c266e08a906df83d2c112608d5044a823b427760e1b039680bc429ba011b0a3381a3c24d2087f054c80644116d04b98038823ec0f06004d008a8371c14fa052f053481b8c0ec612170b05832ec11fe0a8d02e5823bc0b7e08f302e3800a4026a08d504548225411da03d100e283c4c11ea060f0296812e40a1e06c5036082f6c27760e1b039680f8c29ba034d09d3414b600e208fb02e5823bc009a0a7d008a832ec11fe05c70014804d4038a0f13047a8183c03ce00e303c1814bc14d206e3090b8371c2c160a8d05438045c134605bf04798084411520dbf07a58224c112a08df000a8358401ae0f9f04738028c11ee04b7060d81c4c1eae05d10225817d2022b01170038823ec0b9608ef02df823cc026a002901088171c029a004d04a584cdc14fa0783046a822a4112a08ed008a829a4132e0a53054382a34151e051b0371823fc242e09d301f482224034601e700e280e9c1e2608f5030781ce4243606f5037382e6420ae03a3058880a0404f2068f0b0a8237c1eae0011029641ce611de072d039c80bc415d608770a4f85242111309a302df823cc0b9a05c7099b822a41b7e0f4b044982354112a08ed0898846bc2342002d004b80034003208b7060d813040417061d07f240456026a011704d1801c411f605cb0477816fc11e605cd0014808440b8e014d00268252c266e0a7d03c1822a41b7e0f4b044982354112a05370b058082c088a08b7030e80454226211af08d0800b4029e147b00068006405e20c1b03968276c22721207065584aac0daa113d0511848da0dab06d505dd40456022e0071047d829f40f06004d029b8582c088a08b7030e8082c026a09a302e5823bc0b7e08f302e6800a4042205c700a684cdc11aa08ed00ab8068c03ce01c501d380454285202dd017380bc40e5e072d044482b5411ea015d078983fbc11fe08f707ee81bb40e26121705888239c2be608de8444c00a4026a0071047d81e0c11a608930475828dc13a609b701f4805540126008b08a582fc41eb901158479804540256114905ed85274061600150296c3e7c11ed0445809a8268c00e208fb02e5823bc0b7e08f302e6800a40422133700948025c1c0201570121823d4146e027184db80fa402a9024384778268c266e0e0104a5822a41b7e0f4b04498225402ba025d0af7841cc1835020b809a8045c13460071047d8172c11de05bf04798173400520211002684cdc14fa07830454836fc1e96089309d28580c116e0e0100948021402ae020b051b823d402ba025d071c841cc2449020b84db80fa4272901178038823ec0b9608ef02df823cc0b9a01350014808440b8e004d04a584cdc14fa07830454836fc1e960893046a8225411da08db097881ab4116e024301058269c2ad60e0100ab8071404e2053702228306c244a09db05bf8057c29f60a6304b88290411ea0c3d09068183c146e003b04e9826dc07d20e7f0b1084e540d1e11ed02f68045c14760a9906848239a088b00e30978822dc11b608a906df83d2c112a092f0499805c4001a0f910ac0828fc11ce0bdb02568125417460dfe8138c01c411f605cb0477800a40486013502e684cdc041609a707008079c02ae08db0356855ac25e208b702df823cc042205c7053e81e0c11520dbf07a58224c11aa08950476829a4132e0a61054781b8c16fe08ff090b8277c183603e90784824c402e2000d00aa823d42b020f9f00978183c11ce0e87047b4082e00e208fb046d81ab40b7e08f302e6804d40052021100268252c266e0a7d03c1822a41b7e0f4b0449822540416052e80a8c12b416fe01508121c4bc4116e0071047d8236c0d5a05bf047981734026a002901088013412961337053e81e0c11520dbf07a58224c112a1601004b8082e14d20a6106e381b8c095a0b7f0b058054609661217060d8237c001a12ce80a6c0134026a002904a584cdc00e208fb053e81e0c11520dbf07a58224c11aa089504768032c029a08db0978813d40d5a08b70a218054414d20a61089b82ea41d0206e3025682dfc11de020b04798277c1836113100068237c1ad204b30ab082d7a02a308db027a823ec0f06160105de8269c0889014d80388053411f5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc3b08a78031c2342019b000c8126c20d50115845b823bc04ba09a3099b822a41b7e0f4b044982254022a019b00b88306c244a09db089c8552a022b01a500d1801e4005a00390a34401b600e208fb02df823cc0b9605c70026804d4266e0a7d008a81ab4244e006d030f8183c0a4208f5065d8559200db0071047d804540db212270356804d4022e) (ReplayFast.packedGroup 1 0x22b0dbf07a58224c112a015d012e8090c022a006100278015c1836122504ed844e42bde))))
def a4 : List (Nat × Nat) := [(54,0x7c83841a20c105c02d00fe034), (90,0x9403601700b40540280120068028013c09203701a00a402200c), (103,0x2220f9070830416808702a81340880340148030010005), (138,0x9403381980c805a02a013009204802200aa050027813409203801b80d006002900c8044018008), (166,0x4a41f20e106082d00fe034), (168,0x55407883bc1d00bf05c02d01600a9052024011405002780f80680280088030014008), (261,0x7c83841840b80538288140099049022810e018), (312,0xa001fc0fa04101f00e0060020), (874,0x3c41da0d1057829811c02e)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa6906d24033e11da08d5047d81e0c14fa061d0978813dc022a09a309d28525c28da020904a5822a41b7e0f4b0449822540a120537053482ea40dbe0da5035082c4411e60707005a84b2c1dca11a48034c01b4029a004d009a84cdc00e208fb053e81e0c11aa08ed030f801a4116e1407097884e9409ee08ef008a8084411e600cf06d2829a417960537028485242019f08ed046a801c411f60783053e801b40c3e0069045b84bc409ee1407047780454026a09a309d2851b4029a004d00148252c266e08a906df83d2c11260895046f8369c04860e01007181c541836122509038057c019d024380a780abc269d00cf8978844e422ce09db00674084611da08d50038823ec0f060a7d00368187c00d208b70978813dc280e08ef008a800a4026a020904d184e9428da014d00268252c266e0dbf005a8239c042215eb04ed8459c240e0bab021e844e406ce015f04f9852640d420243046f84b8c019f00cf061e810c411e90243853e814240a6e0d5f0534834e20423013500148252c009a014d0038823ec00d21407047780824116e146d027b84e9425e2061f0476823540f060a7d003680454016a08e704d184cdc11520dbf07a58224c112a09df060d8534c001a002d00718068c0e2a0509021d84fcc2aa20536808ac4f0405e212748034c187c00da004d009a801c411f607830454836fc1e960893044a801a422ce122507c88064404ba13b101318093c11ea0171000681a2c15da0689047b80a7c0cae0f1105a6818d420220115044a822a41e220029009a80824029a004d0038823ec0f06021109e98518c177a15fb0272850dc11b608df047380c2c29e102118036804d40052094b099b801c411f60a7d03c1800b4239a01e700f080c2c242e08df036f8075e0a0a0e0a80c8c01b4029a004d009a800a4129613370038823ec14fa07830477857540d560ac505d482c8c09ca04f50a1b8485c11ce08db0afc802a4134600fd0479812f426a615a706ae804341b6e0c6e807ec268c11de094b099b822a41b7e0f4b04498225403ea000d0016845bc2af215dd0a35401a60c3e006d00a680134026a002904a584cdc00e208fb053e81e0c11520dbf07a58224c112a092f04988306c01fa08ef0aea82e840d5613750562834dc17860acb0272813d4286e08ff0b0c8478411ce08db04d1825b4018e00a1046f812f411e613b700e2830fc00d20e6c807ec224c112a08a906df83d2c125e0c1b030f801b4009a013500148252c00e208fb03c1809742762026301278057c11ea068b057681a2411ee0a3703188195c1e22063509db8072c038a00fd008ac269c133e161c807ec00a4026a020900268252c00e208fb053e81e0c11520895007e84f4c28c60bbd0afd814c409ca08db046f80c2c11ce00ff800a8358201fb133706df822a4112a113108648237c012e15fa8036c0534009a013500148252c266e0071047d829f40f0608a906df83d2c21b20893046a8225411da08eb02df8171c042205cb02e6823cc11de006d0272813d409ee143704738236c116e09a3079b84f0405ba02e701788045411ea060f051b8274c03ba093104b68057c01fa00c701318093c014208f7046f803fc07a2015700e2830f42b6a1621001d82e9c0d1e029f032b8193c1e2215fb0afc8284423da10eb053581b8c242e0190807fc01b409ea08db02728239c029a013504d184cdc286e002904a58084400e208fb02e6816fc11e605cb0477813dc116e01dd04b68031c014208df04498225411520dbf07a5824bc183608d5076e803f402be093102e38045411ea0a3704e983cdc05e213c10026829f40f0608ed08d7800b425d6009700348021c011e1493036a83a9418660c3f0b0a81b8c2c1601c3090b81b140d8201d7007f40776134613370454836fc1e96089308b3848942b5e1048807ec01c411f6013500148053400da04f50a1b8139411ce04f7045b817340b96133706d1816fc0b8e0211008a823d40c1e0a37007e8236c11de094b0498825b402be1287046a823b400e208fb02e5823bc11520dbf07a58053400da143702728239c026a04f5046d8224c112a09a3079b84f0405e2133704b68031c014208df0014816fc0b8e021102e6813dc022a08f504798090c02be019b00b9824bc18360edd00b6823dc2b62081d03f881f540f7207b303e8824c4116e094b06d18183c146e00fd075f820040f4a09d307b981fdc0fda0813040381f1c0f5607b703e282f540f3e07d703f281f7c0fc6004d03d781e540f0608210b06820240f820033001d81e8c03ba008501e88055c038a00770ada836e42c4201c300df8021c0f9e07fb03478074c03aa01d10b0a8195c0f3207fd05f384bb40736039701cc804f41036080b062881f2c078e09b101ab81ef40853081103c94077611aa08ed0038823ec0b9608ef0454836fc1e96014d0036850dc09ca08e7009a813d411b60893044a8268c1e6e13c101788237c005205bf02e3808440b9a04f7008a823d411e6017300b6823dc2b620a3704e9822dc009a094b099b829f40f0611af001684bac012e008700ea8077c03ba06d5075285854038606e30b0580f6c032102438038823ec026a002900a6801b409ea143702728239c09ee08b702e68172c266e0da302df8171c04220115047a8183c146e00fd04e98236c11de08a906df83d2c1126089504d183cdc05e213c104798013412960a7d03c18235411da01a501ec806b4034601cf003c801dc2b6a113108d0800b412c600870006800642c2a0c1b09128524c2272015f09558070c0daa0ea500ec8075c0dc6160b00c8c1b140d8200ff81e380d5c2b5900fd846d8268c0b9608ef02df823cc0b9a021102e38252c266e08a906df83d2c112608d5044a8013c00ae0049002a8306c244a09db089c8057c018e0edd0050803fc01fa08df00c88066c03460c3b0030846ba0323015f04ed823dc13a6094b099b805cc176a0b5b000c84bac229e03d100e2800cc03861615008bc074c03a203c6808ac236c1346133706d1822dc11de08f304a5822a40229) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x290026801c411f604f7053e832ec11fe09d303c1814bc14d2089504548187400da134f0a46804d4029a0069005a8237c11da08d5097880454134613a50a4b851b40412133706df83d2c112608e70012852d41b921302805ac23b411aa08fb03c1829f40c3a12f1027b80454134613a50a36808241296133700678239c274600b50297823cc0423) (ReplayFast.packedGroup 0 0x4b))))
def a5 : List (Nat × Nat) := [(18,0x3e41c20cf06082d816809903f8124080034), (52,0x3e41c20c105a01fc0b2034), (54,0x3e41c20d106082d00fe034), (90,0x4a01f20e106803041680af05002640e00580268124068011), (126,0x7403601a00b4048021810a04f026812006e0340148064022007), (127,0x25c0bf05701b809e03701800bc052011), (138,0x10007c83c41b00d006102e01600a203801a4092029), (139,0x17e07f01fc0f4076027812c08e03e), (200,0x7c83841b00c105a021810a07f02400d0032007), (235,0x3b81da0c105d82bc11c02e), (238,0x5a02400a004f02480dc06802900c8044018004), (264,0x4001e20e106782f415e070), (532,0x8003fc1fc0fd07e03e81f00f707a03c01de0ee07603ac1d40e807383981ca0e407183881c00df06e036c1b40d906b83501a60d0066032c1940c806383100f6)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x112e8094c009411fa0071047d823bc0b960a7d069b823fc07c607830574823c42baa08a10094818040c1a08f7047a843ec1e06027d01bb80edc2bce018b85a3804d6010e008f0b0a404a611be0025047e801c411f608ef02e5829f41a6e08ff01f185754114207830574823c4129606dd056582c8c242e0ba9099b822a41b7e0f4b044982354112a08ed0094823cc1a4a06c306a08062c0322057502b68586416f609e708f08277c183a113904f78031c019613550618835740b6200330719800bc0d160011023882b2411e208ed009a8286412be11ef00d984bb2032315d5045084cdc11520dbf07a58224c112a055102a9815340b3a0c1b047b835741cc9014d82ba815b413ce1200809ac23bc2baa08a104a584cdc0b9607830454836fc1e960893046a8225411da133305a682dec1602014d0243811e426a60e67060d804d42272136280c5c2b2c14ae09990478823bc2baa08a1099b8172c0f0608a906df83d2c112608d5044a823b4014200a300538239c183609db05e1839cc2c3204030580827c423c2012f077a82d34029a0487023c8399c1d96069280a6c57541142133702e5823f414fa0783063481a540d120097032f8099c041e1438809ac35741c6606928097c140c098a0af3056d8135a025308df0012823f400e208fb04778172c14fa0d37047f80f8c2baa08a103c182ba411e2094b036e82b2c1592099905918485c175213370454836fc1e9608d3044982354112a08ed0475807d4226200cb01e88038c038a00290473801a4014600a5060d82f0c2c320d0d068d85884038602810349806c40ec205a5014f81b4422da0aa5055e83ebc0806145b0172801b4079e03c900a48585200db034b01a2831fa00d308a1046f8005400e208fb053e81e0c2bfa00d70026c138420dd002980508444a004b0071047d829f40f060135099b800a4009a014d0036801a4004a08ef0aea81aac280e06190a4b84dd4158a0ba9059182b2c09ca04f50a1b8485c11ce08db0afc8268c02520d5d00978237c2b4e00a10086836dc18de01f50af9404be00e208fb03c1829f400da0025047781aac1752004d0a03804d40052014d00348525c16461375056582b1409ea143702728239c025200970298818641aba0a3b004c84ee415da0bbf046d8268c13320ba10aea8252c266e08a906df83d2c11260895025e8141411e60b4d00fa823d42ada15f70af78064418350129846d8268c11f61217047781864280e06ab0aea8252c266e08d504768062c097a0b110479838bc010a1577003b854b411ea0057002a80d5a004b006d0026800a4026a13370038823ec14fa0783046a823b4004a08b7009484f0415d20ba9069b82c8c0dba08ff053282b24038e08db0a21813d42c060bbd05bf814dc05ba04ad04d3826dc07d20157055f812cc1b5a0f0909ca8134c11ea012f0ad64071e00e208fb053e81e0c00da012909e081b7415960ac904cc82c8c242e0d37047f82ea415d20025045b800a4026a0209003480534009a1337046a822a411da09a301788093c09ca04f50a1b8239c2bf201c7004b8021c011e00990298858540ec6025d01ed8072c076215a7025e81b14162208f306c5823dc0c06070509dc839742b5a121b047a80e7c2bee098b04ed8454c018d025d84d180824129613370454836fc1e960893044a83c4c11ea060f057681a240c6a16210afd8057c030608df0ad38459c244a00a100058013c188d01c784d1823ec14fa0783036e82b2c14d60b23090b834dc11fe0ae9045b808241296025d047a8183c038e039b025e80e6411e601dd0218c057c276d039b84d1822dc266e08a906df83d2c11260895046f8569c014200e50063844e417d60c1a81ccc23ec0f1e04bd0a75823ca038f1217045b80824129613370454836fc1e960893046a8225411da01c700e58071400ee0beb0ad38380428ba0057002a8306c162209f501abc511411ed025d8aab85152049f02f104d1823ec14fa13c1069b823fc0f060ba9057484cdc11aa08ed008a856142c6a060f0a04404a6004a08b70014804d404120069003680534009a13370038823ec14fa07830454836fc1e960893044a80974158a024f0479836cc059a01a3016e804a411ea060f051b80d5c272e052f09a7829a40132148d01cbc0f9c06cf028f015f40d5e11f60783053e82b140d5a0ba90a23802d4172102dd899b823ec14fa0783046d81ab428860ba905c885614134e0e008127c04d4029a025d0034801b4005213370038823ec14fa024f0307823d41df601cf00948236c270e06ad0a2a834dc11fd0129809a800a400d21337077d806a4029a025d0012822dc0412006d0026801c411f60a7d03c1822a41b7e0f4b04498225405ba011900948239c0a5e137905d481ab40e2a0c1b0912844e405cf0039086740b761346025d045b84cdc11f60a7d0454836fc1e96089309c98025c2b0a0dc705d481ab4263d025d8454836fc1e960893044a8139409ea143704738236c13460f328127c0094116e0029009a8082400da004d099b801c411f60a7d03c18235411da024f046d81ab428860ba9093a82e442b0a012f04d3856741c01024f8012822dc00d2006d00a680134005201350038823ec14fa0783012e802d4049e021102974097614fa078309e98518c2b860cbb06e3829a4150e0a8d008c823fc27b2050b04734093e11be013504d180094116e00290104801a400da004d099b801c411f60a7d03c1822a41b7e0f4b044982254016a052f06e384d3c14d20ba90b05802640dbe06ad082c8485c2a821224805ac268c116e0209099b804a4012e14cd07004009600d2006d00a68013400520135099b801c411f60a7d03c1822a41b7e0f4b044982354112a08ed0a368525c25e213a5027b8187413460115005a8237c1b4e0243047980094029e0e01082c8038c0e2a12248121c0054259500258026801c411f604f7053e832ec11fe0783029782a34150e08ed046a801b40c3a12f1008a8525c00d20135099b822a4112a0e67034a80094096e00cf83148189c28fd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8a9044a823b411be0129046d837b416f604e10710812ac11ce0dad005883b3413b60571063b8480411e90129846f823bc2baa08a10038823ec14fa07830574823c4129605cb036e82b241646121705d484cdc11520dbf07a58224c11aa08950476804a4116e0481030d84bfc1602126f02b68138c157a08e709ad81b442bf200a10107834bc1c1a) (ReplayFast.packedGroup 1 0x94c2dec116e04e1025582ecc11ce0491060d80d34001a004f00168312406ea161f0a35402c600e208fb053e81e0c11de05cb036e82b2c14ca0ae9047882c8c11aa))))
def a6 : List (Nat × Nat) := [(18,0x1f20e106082d00fe034), (20,0x9702b80fe04f01b80bc052011), (38,0x10006082f016e0b005481fc07e02f), (52,0x9703841820bc05b82d015c09003f81b80a004f01c00d0060026), (54,0x6301fc0f207703501980c80480238108044006), (88,0x1d00e106082d015c07f02400e0068030), (90,0x6402d0130090034016009a04902080d0052011), (103,0x3841ba0db06402d00fa06802c00d0022008), (148,0x55407c03a01c20d006483081820b905a02c015e0a90520288130092048022810007f03e81e40a004f01c00d00600280088030014008), (151,0xf306082f01760b7055029812c036), (154,0x5a01fc0fa07b01a0084032011), (166,0x3a01c80d806a03401980c9063015409a048), (197,0xbe03f016808003f81f40e805c01a0084032011), (289,0x554064024011406802c013c09a04901800bc02200a), (371,0x3200d005802a814009a0490120064010005), (435,0x16004001fc0c205c02c014009e020), (459,0x16003f81f40c205c02c014009e020), (536,0x29810007083601aa0d006602800fa04f0268124018005)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa7d045b8120401a2008b029884c7c01ce052f02718239c11da0895046a822a41602061b02e5836fc1e960893047f84f6c27120acd031f818ac11e20de50afd8485c11be142300148002c11e60c1b00eac276c2015008b84778014c01a208b7030d8120401620071047d81ac42baa08a1099b8172c004a08fd053e81e0c11520dbf07a58224c11aa0895047680fbc011608ff0ae484e24159a08f504788379403aa04e30a258239c06f2034d067a84fea03ab0b01053e8118408be053708078488413d2009384f5829b2011708ed04778225411aa08a9045b82c0400a600b10038823ec0d5e06b10aea822840116009d00c884d441c5a12fc8045c26dc004a08fd01f7823bc00a600d104768225411aa08a9045b82c040c3604810058801c411f606b10aea82284266e05cb03c181a2403aa04e30a258239c02b6037901d4838b4271e00930045841d40c6e12c9014cc585411e2028384e980e8203ab08ed04778225411aa08a9045b82c040c3604810058801c411f606af046d81ac42baa08a1099b8172c004a0a7d03c18117c0a6e131f01bc84e3c085612f704ef4034611da0895046a822a4116e0b01030d8120401620071047d81ac40b9607830547823fc01a2052702308064415da068b051a83c4203230025047e80f8c116e0481046a822a4112a08ed09fe8320c267a138e8068c009411fa0a8f047f80f8c14ce0a6104768225411aa08a9045b82c04090200b10038823ec0d5e08db0358857541b7e0f4b04498034409c60517047385054069a037901b580dc4271e0339066c83074032202af015584f9a032315d504508224c11520dbf07a58225414c20a6704768235416020cd9060e8252407aa01c900658009411fa034d0547823fc07c60071047d829f40f060a6906f28485c151a0a87097f8186c0902133702e58436411d610750a0b81a2415da068b0478823cc050609d300fa858140382002d0875807541e7d00d184768225411aa08a9045b82c04090200b10038823ec0d620025047e829f4282213fd064184ffc11ed00b18038823ec0d5e08db03588009411fa0a7d03c18235411520895047684c8c18ce01310a4a822dc11ce0481097f82c0428220dcf0754854840a5e142501f6823dc13be08ff05348298414ce160b01a58091c05160cd906f2843ec015b1217067c4014e00e208fb04778172c004a08fd053e81e0c11aa08a9044a823b4175206dd05328014c26460c67029781204116e013106f68236a00a70025047e801c411f608ef02e5829f41a6e08ff01f185754114207830574823c4129606dd05658295c13320b2305d484cdc11520dbf07a58224c11aa08950476802c40d8e06c9036282c4411e601f500948014c05b602dd00c880b94068a00d105e1815d413be0c1b08a98468c13c6000d0051802b40a1205d300168130404fa0d3101d38473423ea039d050b811c4136e15fa813ec09f41fb500d18476822a411aa089505bd8009400e208fb02e5829f41a6e07830574823c405b601290aea82284164606c90479807d40dba0acb058881b1c11fa08ff01f18252c14ae121705d484cdc1b7e0f4b0449814fc0ac209df060e8126c13de09f10068823dc0ba60d1302fb81c64053e08e702808561420c203d1071740346114213370012823f400e208fb053e81e0c04a2034b014c80d5c11ce05090260803442276113081abc028400aa04c10b05814240792050101e9856141c6d03458038823ec0f0608ef02e582c8c0d8e06c904798064414fa0ae9047885754114201f50012823f41a6e08ff01f18252c0dba0a57090b84cdc11520dbf07a58224c11aa08950476815ac0ada053f0a478277c0936055704fd823dc04a2034b014c845b40982160b05ed80f2400aa0fba8172c23c411de15d50450807d412960a6b099b822a41b7e0f4b044982354112a08ed024082c041a6a056b04ef830742c32113909db80714208e0c3e80c8c009411fa0071047d823bc0b960a7d069b823fc07c615d5045081e0c15d208f104a581b7413320b23090b82ea411aa08a9044a823b4116e0191024082c041bd208e70afc84d6c0ad610cb013c80a3c2c3203c901ed8343205bb08f1047782354115208950476823d404fa02dd045b806441602115302b58530c13b611e0816ec23c42baa08a10479807d412961337047e822a41b7e0f4b044982354112a08ed012f857dc126209db09128454c001a00a300568250c2392050900168530c0982008505bd82c04239a15b90238831a205b708fd047f80f8c2baa08a103068186c04ba08f5087d822dc06ee03b7013e8062c2bc900538477802c402520071047d829f40f060ae9047885754114205cb059181b2411e601f5036e826641a6e08ff099b8014c13b602db03068186c11ea08b7013e857da05b708ef0058804a400a6113908b38276c00e208fb053e81e0c15d208f10aea822840b960b230364823cc03ea06c70012823f41a6e08ff01f18252c0dba0acb052b8485c266e08a906df83d2c11a60893046a8225411da08eb05e18586423c2024f006380324255613a505bd80b6c05ca0e6b08b8822dc1c9a152f0a478138411ee08e708658094400aa02990944845b404660033026080f7c2c1615828127c23c4019601c9007ec52c4276d00538477802c402520071047d829f40f060ae9047885754114205cb059181b2411e601f50476823540dba0acb058881b1412960999090b834dc11fe13370012822a41b7e0f4b04498225413be0c1b0006800b406ea01e700e28071c049e0b01045b809740aea00fd08d18523c11ce0719066a83124051e0299014f8014c0d26068b02fa80a0c08f20a9502e98192204bb08fd01f1818042162161e8127c23bc11da057102b581804234501c78478858640a7e0d0d013e823d2032308ef046a822a4112a08ed045b812040c3604e30937404a600e208fb053e81e0c15d208f10aea822840b960b230364823cc03ea0025047e834dc11fe03e304a581b7414ca13370454836fc1e960893046a8225411da08db0978804a41bd9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6350afd828ec11be00290050823cc18de010308088017426ba0e4302a88507a055702ab015784fa205bb08ef0038823ec00a606b10aea82284016206af099b8236c0f060a7d045b8120401a2008b029884c7c06f208ed044a8235411520b010012823f405ba03e309c740b7611ea08ef0038823ec00a606b10aea82284016206af099b8236c0f06) (ReplayFast.packedGroup 0 0x17611ce00e7008580de4069a02dd0ae480f8c27f602ab034482bb40d16))))
def a7 : List (Nat × Nat) := [(41,0x7403841820b403f8120068030), (46,0x25210007c03c41c20d806803241820bf05e02d81680b00540280132092048022811007f03c81c00d004802000f807003401800a4030011), (69,0xe106082d00fe04802080d0060018), (73,0x3b01780b00550254118085), (86,0xfe07c03c41de08003f81e40ec07403401780b003e), (88,0x7483841920c105a01fc072034), (104,0x1d20e1064830417a0b403f80d0060018), (126,0x29811008003841b00d506803301820b403e814009e04d02200d006000c), (148,0x3a01c20c906082d015e07f01c00d0060028), (200,0x7083041700b404401fc0fa06803080e0068018), (227,0x5301980c906282d010a07d036013c06800c), (234,0xf107083601a80cf0660324184088043815409a048), (295,0x9484001c20d806a83401980c105a01f40a004f02200d006000c), (302,0x2f00f807083641920b403f81f4070034), (318,0xe106c03541a40c404a01f40ba04d), (321,0xbe03f010007d03d017009a03c), (332,0xbe03f01980b404001fc0fa05c01e00d003c01c), (365,0x1f80f807083641920b403f8134070034)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8ed0039804c42aa60b7b046d401ce004a08fd0008809ac00e200530aea8228411f605cb098e829f40f0608a906df83d2c11260895007e8236c05e200cd0479807ec2c4e0129057482c8c0dba0acb003981b14265501298aea8228401fa00710012823f400220053046d80bc404d600cd0479807ec2c4e08fb034c81a8c00e500cd8012823f4002200fd046d80bc404d60071002985754114208fb02e584c7414fa07830454836fc1e960893044a804a40d3206a3003981204090e047902388589c266a02dd01a280824019a08f109ac806da02530025047e8004401fa08db0178809ac00e200530aea8228411f605cb053e81e0c15d20b23036e823c40d860acb01048589c00e500fd80388009411fa0011002985754114208fb02e584c7414fa07830454836fc1e960893046a8225411da0b7b08ba844dc0d5e08ff057482c8c0dba106501f1823c4242e0a65056580b6c041200fd069281b0c0d9208df00948239c028601dd0255836b41b1a0ecd04ed8459c0aee015f08f080944286a10f5076480f440c6e12c503494094611e20487004c83574277212c501ed82e1203bb08fd01a6809ac2baa08a1098e80bc427f60af701ba821e41aba0e008094c23c411da08a9046a8225416f615d504508172c263a0a7d03c18552409c2087b043984d3c2b0a143d023c811c41e120e670ac9823d201fb0071047d829f40f0605cb035781b7415920a6505918485c11da08a9046a8225416f600110479803f42a9204e1043e8465c1a421170807ec00442baa08a10038823ec14fa0783035782ba411e202090012845d405b6094b047e823fc07c6026b00298172c11ce034d009480bc403ba102d01b58057c11ea037501c2803f2025300110aea8228400e208fb053e81e0c0d5e0ae9047880824129605cb036e82994164608ed045482354112a0b7b0012823f400a6131d009483884095608df06d6858bc00bb00e308984014e2baa08a1047d8172c263a0a7d03c1822a41b7e0f4b044982354112a08ed04d38267c134608df046d84bc416f611370357822dc27f20b23036e809ac2aa608e703648299411e604ab05d9812cc09220c1b0298805c4009e000d024384d2a00230025047e801c411f60a7d03c1822a41b7e0f4b044982354112a08ed0477857540b9608a1099b80044130e098904cf8268c11be08db097882dec22ea06af045b84fe411fe0ae9059181b742aa608e7047881b2414ca02db0479812ac1766115f02b68124413be0c1b00e38523c009e000d06254004611de15d50450801c411f605cb0012823f414fa078304548225400a606b1035781a640d4600b1002e801cc09020487023c811c405ba02e501a280334019615e700db829a414ce0a87054783c441bca08ff0a1a856440022039b05a680dac11e6034b0af08083c2afd01b78aea80b9411f605cb047e8235411da01b7047a8564404be08ff09ed809bc06d101b78af38575405ca08a1099b823ec0b9608fd0ae480e6c11e600110ae384fec06d60077047380d2c069e08f70637806ce08a205f28008c0e6c11e608db0aea82284266e05cb0454836fc1e960893044a823b404ce0251047b80d041432095f0abf831bc0a9a0631031b823c41296002f00158546421ce05b1090b81b240d7e11ef046f84d4c036e01b300088306c244a12ed04ed844e41376039f801983132073715d5045084cdc11520dbf07a58224c112a0e2f0736823c40733094f01abc18c417290345846d85754114213370454836fc1e960893044a83cdc28fa0ae506d3857ac263e15d704738237c266a049701338094404be08f7047a80d0414320d73096182b9a06830f570ac940ce60d4606990566818cc1bca06c1088d40b9606f203750aeb40b7611b608a1099b8009411fa0071047d81e0c11520dbf07a58224c11aa0895047680f8c06ba08ff088382b34151e0c81047a82e3c2ba6025f037584cd406da03790aeb401ce11b615d5045084cdc00e208fb02e58009411fa0a7d03c182354115208950476801cc07de03e301ae80fb411fe0acd0547854841bce0fa9031f837942aaa0c69047384c7c11ea061b01bc83f7c0682068b012ec28ec1e510073846d85754114213370038823ec0b960025047e829f40f0608a906df83d2c11260895003980de407c2037501db84dfc1e6e0d3d06d384c7c2bae098f04738237c012e00870047802640a621521053482a1c151a08ff06f2836941a2a1615090b823cc0746160506ce843ea00e70071047d8172c2baa0025047e81e0c1152089500398265c150e0a8d0547823fc04ba159100fa8099c04a206890345823dc055f065705a6407d611fe1591045084cdc11fa10d904548225411da08eb01b480dac0672034b01a4823dc1eae0d5d034a81a2c0c4e06310875823c4260a015b81d3838ca00e715d504508009411fa0071047d829f40f06007304738056c06d6034b00fa802640556085f0aec8083c03fe08f1047982b3c27120da502e08237a055700250038823ec14fa07830a06831a203eb08f70300823f406d208fb02e5829f40f0608a9044a81a240d160c6f032b809bc169a01f50281814c204df08fd095f82354115208950476823d42b2211b10566818fc235501f58aea82284012e1351047d8172c14fa07830ae4818c4136e08f105ee807d409c615d880adc236c2baa08a1099b801c411f605cb0012823f414fa07830454836fc1e960893044a809bc04ce0251012f81a240d1608f7047a818dc0c6206350319831bc202206590ae4823c41eae01f504a58274c0a060531004b826dc26a20e6d00aa8032c03ce03a70a3e8533c0742008b81de8078200e708db0aea82284266e0071047d8172c004a08fd053e81e0c11520dbf07a58224c112a146709fd8412c0196015b01378099c04be06890345823d40c620c6f0ae4823c41c5e15b50039831a200bb08ef0029802c400e208fb03578236c0d6215d5045084cdc0b960025047e829f40f0608d504548225411da08b702408186c160200d10045814bc0a6204e30b0580174263d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x68b07b184512019b0071047d829f40f0605cb036e826641a6e08ff0574823c4175200b10012823f400220073045b84bc405e208ed044a8235411520b0109d28186c090200530aea82284263a0191022f814dc277213bf0a89850a201630073045b81204004a08fd0038823ec14fa13230633802c41da100738012823f400e208fb046a822a4112a) (ReplayFast.packedGroup 1 0x66c4e940c36048100298172c14fa078305d4834dc164608ff090b80f8c019a04e3047380d342ac615f90a0580de407aa))))
def a8 : List (Nat × Nat) := [(8,0x1c20c105a01fc090034), (41,0xe106483041680790380124068031), (46,0x9782400a004f0178044018008), (57,0x3841920c105a01fc068019), (69,0x29c0ce03f81ec0bc050027811807e00e), (88,0x3841920c105a01fc072034), (102,0xfe07c03c41d00e1064830416809903f81e40e006802480e0068029), (173,0xbe82400c204d0180080022008), (217,0x7b03781b00d706302dc0ac017), (250,0x17808003f01f00e106c03401740b4050027012008003f81a00b003c01c00d0060019), (302,0x4001fa0f4076037c17e0bc04e024811407c), (341,0x1c20c105e02d01500a004001fc0d006102c0100070034), (343,0x70837c1ba0d706a82e812408a), (370,0x17905a02a012006801c00d0060020), (412,0x8003f41e20e907083601aa0c906102f01600af05102500e0054), (416,0x8003841ae0d5068032417409e04e0248114060), (427,0x3c41c20d5066832411804c), (460,0x3c41c20d5066832409800d), (463,0x4e02100b804401e009004001d00c8030010005)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa8300ae8325c274a018f03da81ecc0f7612bf040b81efc0fa207ab045b84d04202205a502d18165c0b3a080b002a81e8c0fe607e103cd81f6c0faa07a503c54093e03ea0071047d81e0c0d1601d9014e803f4016200d10afc8009411fa034d000884c7414fa012909d2822dc209603e1012781b7c242e076101e44093e01fa0025000884c74016208fd01a6807d4025213a500ec822dc00aa150f008e8412c06ee0be504b180e0407c20071047d81e0c0d16029d0068857e414fa0a6b0566823fc2b6a0531029781d9415ee03cb090b8585416460087025282d64114101f58038823ec0f06068b00ec80a740d1200fd0058803442bf20025047e80d340022131d053e822a41b7e0f4b044980bcc05e20ae9069b82c8c0dba12f10a21823c411fe121703b082664116e08a101f180f24023a005504a58082407a603d101eb80f6c2b72002d0b10814c40a5e015f026784b04244901d98038823ec0f06068b057681a24016200d10afc8009411fa034d000884c7414fa08a906df83d2c112608f70637840440caa0659032b8076405e602f1057482c8c0dba08db0a21823c4242e099900c78228403e213b901e48252c07a203db0686800b403bb015f0a344076600e208fb03c181a2c11ee0657032c8195420220c6f057681a2401fa00b10068857e4004a08fd01a68014c0022131d053e822a41b7e0f4b044982254031213a5045b80474031e036b057b80e0c242e06df0567823c4036f01f106de4063e004a08fd0038823ec14fa0783046a822a4112a08ed01f780f8c11fe0acd08f9818fc15de0d93036f81a942bf60cef090b81b44154e15d280c4c009411fa034d000884c7400e208fb053e81e0c11520dbf07a58224c112a08db0a33804a40236037901f780f8c06da0531047f84afc082500fd8038823ec0f0600b10068857e4004a08fd01a680044263a0a7d0454836fc1e960893044a8068404c2025b0135809340d12068b047a822dc18de0631031b80a7c2b92146d097884e9425fe08f101f18228402360f3304a58274c041200cb00e480f54005a01c100ec80f2201a300110012823f400e208fb03c1822a4112a0a8705468034404c2024d0aa740346004a08fd0547823fc07c600110038823ec0f060ba90179802c4069a0053098e8033c01a2012909d2822dc023a036b007e802642a150129847e822a41b7e0f4b0449822542a2a08da8067c299c11fa08a906df83d2c112608d5044a823b411420d3b00c8822dc11b61467008c83bc201630053000884c74004a08fd0038823ec14fa078304548225411ce00b105348299c150e0a8d054782ea41b2606df047f80bcc02520517028d814340a160bdb028484d3c096e02610067822dc031e018900c8804c411b5018f8012823f4151e08ff01f1801c411f60783053e829a40dbe1217000882ea405e60a8705338265c00a608a9044a80344031e08f505a681a540ca2064f0479823dc002a12cd05c44063e11fe033b00c74064611aa08a9044a823b411420b1f06784063e11fe131d0893844b40b0500cf890b836fc11aa08a9044a823b4274a111f035c831c41cce00cf034a404a6004a08fd0038823ec0f06012909918319c1b8d01298012823f401620a8f047f80f8c00220071047d81e0c175202f30473804a425fe04e306e38063c04c213fd042f84c0406d20c83087d84c1c11ed018f8012823f400220071047d81e0c175202f30029829f414d20d9309d281ae4154208d5044a822a411da0dbf05338447c11ce04e3097f82a34150e0aed0345803f41e220f57051a83da41bc1012980588299c00e208fb053e81e0c11520895045b804a41142041d0aa680626004a08fd0008801c411f6078305d480bcc00a60a7d05348364c115208d50450823b4112a0cf1058f81ae4138208db06548299c173e09df04f183ef411260dbf07a58306c04d6018901bc80e0c275a08f300fb84eba031308a10012823f40022026b0547823fc07c60071047d81e0c14fa0a69036f8485c175202f305438299c132e0053098e822a41b7e0f4b086c8224c112a08ed047580dac179e159101a4817940c4e063108758557c11e213050479840a4075e0dbc8094c009411fa0011045b809ac01620a8f047f80f8c00e208fb03c182ea405e60a8d05438265c11ce0053098e8034401fa00990a85855642b3a01f509e98371c09c202df046d851f4168900fd8012823f40022026b0547823fc07c60071047d81e0c175202f3054682a1c00a608a9044a8505c0d1608f307ab823dc06960b5305c44034611520895010a807ec282e08f28058c239c00a600110012823f400e208fb053e81e0c016208b70135803440a62053709e980fbc264604e104508236c012e02f1005a80b942bb208f101b58085403f6116b059d40346116e08e7002980044263a0025047e801c411f60a7d03c1822a41b7e0f4b04498225409be0bdb0281814bc27a603ef0991822842b0a00d108848033402ae02f305ee834dc22c500d18454822540412021508b2823c40c76112a8066c228411520dbf07a58224c112a159d0884402c60022131d0012823f400e208fb053e81e0c28da12f109d28138c114202f10297814dc07de012b0a148142c0a0603790039845941fe213e88039c23f411520895057782d34278a08fe8029c0044004a08fd0038823ec14fa0783046a822a4112a08ed02e58014c00e608b702408186c160200cd0068802c411ce0ea906438138c13be04250758814bc0a6e0a3304438140c1e1900b180388009411fa00110029801cc019a00d10058822dc25e202f109d28186c090208fb02e5829f40f0608a9044a80d342ac6140b01bc81a240d1600fd047f82b34258e063f09fd80db407de12bf012e814c201fb0073045b812040c360071047d81e0c0b9600110012823f425e202f10a0581a2c0d1213a500588014c2ac6037904768225411aa08a9058085754114203e309c784fec1cde063100c78062418de08f104a58093a019b00b10012823f400220073045b84bc405e20071047d84bfc0199) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x80f03fb81f9c0f5e005303eb80044263a0795040a8208414fa160d04048235411520895047681f0410020689057681a2c03b2029d03fe807d4100a024f01f780f8c0f9e053102978206411fe15c909c481d94147604cf063382b3423e6063f032082bbc0fde08f503ef823c4103a018903e281f1c1b2606df03528129c093e15fb079481fe419de) (ReplayFast.packedGroup 0 0xecc0a8c2a150189807e801c411f607830058803442bf207cb0012823f4069a))))
def a9 : List (Nat × Nat) := [(41,0x1c20c906082d00fe034), (57,0xbc03e01c20dd05d02d013c0800340124070034), (88,0x1c20d806803041680a003f80d8068030), (102,0x6402d013009003c81a00a003801a00bc040008), (103,0x7c03c41c20d005e82d014008003b01a00b003701a00c0020008), (104,0x1c20d8068030417a0b405001fc068030), (126,0x1c20d806803041680a003f8164068030), (148,0x3e01680a804001d80d005801b80d0060008), (196,0x1c20d806803041680a003f8180068030), (199,0x3f81c20dd06d034019c0c105e02d01520a004f02040fe034), (200,0x34017a0b40548280068010), (219,0x15502900c804501a00b004f0268124014008), (236,0x179070832016809803401840be05802480e0068020), (238,0x2aa013c09a049022804401e00a)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x27017980bc415d20ba9069b82c8c0dba14430478823fc242e099905658082407c6003502fd836740be208f7014e81d84069600b50a1a853e407a20075003b82f4c079e004b00a5c489400661614805ac009400220071047d829f40f0608fd017982ba411fe08f7005a80d2c07c6121701788236c05b202e3045b8014c263a08a906df83d2c11260895004b8021c011e160302988585409c2160b01e68239c07a603d701ef8568c00aa0be506db84afc0466023704a38060c02da0c1b0912823cc13b60e8b001d8477c026b05db02f3402d611fa03e30a2a80e141e050035847e823fc07c608f1045b84c7411ea158b087d851541e12027f01d88062a004f00fd045b8009411fa00110058809b400a6131d0038823ec14fa07830454836fc1e960893046a8225411da003501f780f8c11fe0acd08f982a3c23361521065d8379c0dbe025f0ae4831a411e208e702518582c24421217031f819040c5608f5077d84e4c14da15fb00d48073c11be0bcd04c08037401b200af00138306c13b61236801ac03f4116e00cf0012823f4002200b101368014c263a0071047d81e0c006a08f502fd8367411ee034b01b580f8407060b890479802d4159e08f101048064c27a20194805ac225411520651032e83c440cb60025047e801c411f60a7d03c181b7c1b4a121709628237c02960d110298400d601fa00cf0012823f4002200b101368014c263a0071047d829f40f0608a906df83d2c112608950094823c4159e06df001a817840bf60d9d031882b8c11ee059701a584ba4232500358038823ec004a08fd0008802c404da00fd0094823c4159e08b700678014c263a0a7d03c1822a41b7e0f4b0449818942b1605f9005a818a40c7208ff08d88581c2b2215a901c780ddc06ea0381001a8239c026a159e801ac22dc263a0a7d03c1822a41b7e0f4b04498225409c204b709e98025c136e0075070880554006a13e30479404a6116e0053000884c74004a08fd0038823ec14fa08a906df83d2c1126015d077d84e4c04120383004b839a427f615a108d8402d6116e005300088009400e208fb053e8235411da08db00948564427f608ff047382a3c23361521047884f4c01690129898e80de40706137f077d8263c2b2a08f0807ec009411fa00110058809b400a6131d0038823ec0f0608a906df83d2c11260895097884e940c2206050178823d411ee034b007e804a411ce04e300c480fbc2326036b09498082403f6037901bd8489411e208f3038a82b3c1b4901298012823f4002212f1017884e9400a6131d0038823ec14fa08a906df83d2c112608d5044a823b424d2012900d380f8c1df608ff08de823c203130025047e80d2c002202f1098e801c411f60a7d03c1832ec1b8e08ff0a1480f8c06f20e12807ec009411fa001101788014c263a0071047d829f40f0608a9044a84c8c18ce011b0297832ec11ce0a6904cb8299c11fe11b1025b83ef407c6112d0ade4033e004a08fd0008802c404da0053098e801c411f60a7d0454836fc1e960893044a80fb401fa00cf0a36818440c0a140f0450823d411ee021501a58464c2862132301c1832ec23620f548067c02c401fa067d0012823f400e208fb053e81e0c116e024f036e8097c031208a109e98033c03eb0c670098814bc032208da8067c01c411f607830058819f414fa00fd045b8093c0dba025f00c48228427a600cf0473807d4032204e10297407d600e208fb03c1802c40cfa0a7d007e822dc049e06dd012f80624114213d3036f8485c004a08fd0008809b400a6131d0454836fc1e960893044a8236c18d20fbd0533842cc173e041d01028306c290201d905f484f0c081a155f046f84e342ab20961009f80524012212ec80ecc0814263a08a906df83d2c11260895047980a3c1b7a017107d64033e00e208fb03c1802c40cfa0a7d007e822dc049e06dd012f806240dbe0025047e80fb40022026d002984c74069a13fb006780f8403b215f900fa4097e11f60a7d046a823b411fe025185478497a031308b7004c80044042a0071047d81e0c14fa00b1007e8093c0dbe067d0012823f407da026d002984c7411520dbf07a58224c0312025f0128820e41e1e1435082c823d40346122502fd8508204a308b7004c8085411f60783053e81b7c263a08fd0454836fc1e9608950137850d4107a0a070128842cc13220949041b8459c1f2213ed02a180ebc054708f5087d82ca204df08b7004c80854263a08a906df83d2c112a01a30ace8064c26460c6702978299c216612d102a48584a04bf00110029802c4004a08fd013680fb401fa08b7004c80624042a0071047d81e0c14fa024f036f8485c0cfa131d0454836fc1e96089304c08263c132a09d30128850d40196037500718068c2b3a02df00ca84c8c023a052f06e38239c17b60a670b058142401ba12d109cc4094611f608d504548225411da0a07085983edc106e0b1f07da84fb2031308f104e980622049f0025047e80fb40022026d0029801c411f60999056682b3c11fe024f004c80622049f0a6b05348009411fa03ed0038823ec14fa0783046a822a4112a08ed045082d6427a6052f058f8319c0555018984788081404f2131d0454836fc1e96089308938372411ea122502fd823dc0516153b06e0403f6004a08fd01f68004404da131d0038823ec14fa07830454836fc1e960893044a80bcc05e20ae9069b81b7429b612f10a21823c411fe0999045b8228404f200990715850e411ea028b0068c17ec11ed00b1800884c74004a08fd0038823ec14fa07830454836fc1e96089300588062401a202f3017882ba41a6e06dd0a6d84bc4288608f1047f82664116e08a1013c8047412960099075f83b24009e13688068c009411fa018901f6803f400e208fb03c1802c401a215f901a68014c0022131d053e8502c025208b7008e80dac071603e101c080e0c03b201f5059181b7c159a0acf047f823c42b6a02790102814bc057e0193025280264298e08a080fac29f40f06121701e481d8c1116053080ecc0a9c03b1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa8d05d48582c0a1a04b7036f80bcc242e0035031481a340c9e0e67054d823dc11e6058d00f880054259a0dbc801ac0f8c04da131d0454836fc1e960893044a823c4224e0209047a817ec1b3a08f7014e8399c069608f301e480f641b790027807e822dc019e0025047e800440162026d002984c7400e208fb053e81e0c11520dbf07a58224c112a) (ReplayFast.packedGroup 1 0x9e0f0608a906df83d2c11260895007e822dc004e132306338563c023a0ecf02978371c11ce0bdb047f829a414ce))))
def a10 : List (Nat × Nat) := [(19,0x3c41c20d906803201820b405802800fe07903801800b004901a00c0022008), (88,0xe106c03401820b405001fc068030), (90,0x1fc0fc07783901c20dc06b03541820bc05a028013007f03601a40bc05801c00d0042011), (103,0xe106803041680a003f8184068030), (104,0x1c20d906a82d00ac034), (148,0x3841820b4050026010007f03401600aa04d01c00d0060011), (154,0x7a03cc1b80d506202500a8053), (165,0x155016807f03e81ec06801e00c8054014006), (236,0xce06402d00fe06e03401840b004d02480d001c007), (250,0x8003401820b405802800f204001c80d0032010), (296,0x8003f41e20e906e03401840c105802880f8070), (337,0x5f01f80d405a02000fa0790360184078034)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbeb0027828fc010e008f003c851041e9a0c5b07a2831641366097506284074611e209d304a584c7403361621068d82e140386016d01ca8074c03a208f701e7806f60bf60b4080ccc009411fa016f0008801c411f6002702e3817340b9e05bf04798004c07c608f104e980544031602f1046d8138411ce034d0978822dc05b202e30179806841142094b002984c7414fa07830454836fc1e9608d304498225411d60015000c8003411be1493060d84894091a015f075281b542c1606e3090b806442b060281004783b22032303d901ed8063e233a019a80c5c228411e20053000884c74004a08fd0038823ec11520dbf07a58224c112a018300c5822dc04d612cb080980034069a0c1b0473813842bd5018b897884e94263e141480c1c252c019601a700e4800b4001a122500af855ba02df01510038823ec004e05cd04508171c11e2094b02df823cc0b9e0053000884c74004a08fd053e81e0c11520dbf07a58224c112a052f06e3829a414c20a8705468582c0162016f08988090c0196026b099284e94116d016f80a88009411fa001301f1801c411f6002702e3823c40b7e08f302e78014c0022131d03c1822a41b7e0f4b04498225411be0bdb068280d341dee08f707ab8404c04da0261012d82d0c0d1d01518012823f4002603e30038823ec004e05cd04508171c11e2094b02df823cc0b9e00530008829f40f061323063383b3c0a5e0dc705348265c14c20a8705468582c0162015105ed804740236131a80a8c274c1142094b098e822a41b7e0f4b04498225422620243077980e9c04da0261012d80d8c11ee039d047a83d5c1dfd00b1845084c7411f608a906df83d2c11260895017980bc40dc60151046d4004e004a08fd0038823ec14fa08ff000984c8c18ce0cba8009c23fc151e0071047d82b34004e05bf00088009411fa0a7d03c1822a4112a00b101f7854841bce08e700098068405e602f1017180b6406c20fdd09788485c0ec6018b00b781d4418f6063f03158326c1a0a0c710675405be25e208b7044a848840ec61217047382b340b9a08a102df823cc0b9e05c7098e82a1415860ad700b78079c030608df063881b4421360015037e82aec157a0a3b051983e7c27e10183856b82b0c150a12f1045b8225424420763046d82b340b9a08a102e3823c4129608a906df83d2c11a60893046a823b411d606c50588812cc191e0ab10255823d414da018304f0848dc010e008f0509853d202df0ad705618228411e2094b098e822a41b7e0f4b04698224c11aa08950476823ac1c02002d08988021c011e000d046f853cc18360b1103a28276c15620a130094c48dc14d900138038823ec11fe0025047e802c407de0de701ae82a3c159a002702e6822840b8e08f102df823cc0b9e0053000884c740f0608a906df83d2c112608950009822dc04d60dbd012180e0c11be036d028781414257e0fca8009c01c411f608ff0012823f4016203ef06f38582c07da035d054782b34004e05cd04508171c11e2094b02df823cc0b9e0053000884c740f0608a906df83d2c11a60893044a823ac25e213a5097f84be4263e012909f48032c034e01c901ea8096c049a002d047a823dc0026000d063d818cc1836122503478276c2272015f074681964257a019904b18070c02de01df04e88033e29e603c68058c23fc151e0071047d82b34004e05cd04508171c11e2094b02df823cc0b9e0053000884c74004a08fd03c1802c4019e12f109d284bfc0252025b01358093411ea063303a784afc031e037101bc80dd428f6002c80c7c23dc069a14268094c2284263a08a906df83d2c1126089506de8520c259500cf8058823fc151e0071047d82b34004e05cd04508171c11e205bf04798173c00a60011098e8009411fa07830454836fc1e960893044a822dc04d60129001a823d4257e0db48058c23fc151e0071047d82b34004e05cd04508171c11e2094b02df823cc0b9e0011098e8009411fa0a7d03c1822a4112a01a1017980bc405c602d907ee84bc4242e08b7006780d34031612bf01b780dd41c02002d08988025c003208df06f38524c0a1e0505005883e22031708b70038823ec242e08ff054782b34004e05cd04508171c11e2094b02df80044263a07830454836fc1e9608d304498225411d60b8f03a7835b40eb20ac30319818fc11ea0183004b8021c011e0de70afd853cc150a15bb03684060e235e008509a34033e004a08fd000880bc411b602f30547801c411f6002702e6822840b8e08f104a5816fc11e6131d053e81e0c11ce04e10a9084e442c02156b028482f6c235e0e49082e402c600e208fb001381734114205c7047880044263a0025047e829f411a60893047580f8406ea0e01004b8021c011e152106f3853cc11ce160b0672400d6173a0dbc8013c0044004a08fd0038823ec14fa0783046a822a4112a08ed0058809b4004e08a109e9852a4006a08f1007e8033c11fe0acd08f982a3c19760de7092f8364c0dbe02f3063485724094a07630320818fc0c5608f50979844a41df20f2900ae8063c279212bf080f4033e00e208fb03c1829f4004a08fd00138228427a600fd001a823c4295200cf00588014c002208a9044a80f8c13a601830634829a414ce0a8f036f81074242e148109da83c441f6208fd01f182284295208b700c484f0c0ca2037906ce85642031308fd01f182284295208b70136823cc03e213af01c1807b42b220f9f00684060e11f60783053e8228427a600fd0454836fc1e960893046a8225411da0191058f84e7c19121079077c84f1c183900fd8450852a403ea08b6801ac009c114214a9045b84f4c019e0025047e800440162026d002984c7400e208fb053e81e0c11520dbf07a58224c112a0acf0574858941d2e0a0701798236c1f7a0c1b0098831a4151e08ff01f1800d411ee05fb047a8562c252a098f0aca400d611fa08db009884c740696017501b580de40706137f00ca8065c131e01bd0aca842ca004f00cf0012823f4002200b101368014c263a0071047d829f4004d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x11af00ab856d402aa08e70270855aa02df01510038823ec004e05c704788004c13a60025047e80f8c0b9a08a104a5816fc11e605cf002980044263a07830454836fc1e9608d304498225411d6016f00c58068405e202e3016c8236c25e204e1045b8239c069a019900168021407a2037500d18071406de0db9019a843ec03a2015f08b3848941f22) (ReplayFast.packedGroup 0 0x18b8038823ec0b9a08a102e3823c412960011098e80bcc05e208db0978822dc012e))))
def a11 : List (Nat × Nat) := [(9,0x7083041680a003f81f0068030), (19,0x7083401820b405001fc068030), (26,0x2aa03e019008a04001e40e806802c014009e04d02480e0014008), (88,0x10007602fc1700b4058029012007903801a40a004f02480f806800c), (103,0x5f81fc0fb03f81d80dc066032017808403e011007803800a), (126,0x4001a00c105a02c014007902000e4068010), (148,0xec06602f01600aa0520270120084), (168,0x7083041680a003f80e4068030), (183,0x7083041680a003f8100068030), (193,0x57e2aa04a41980c804802280d8068028013c09a0490180044014008), (196,0x1f00e106c83381900b405802800fe07d03701a009a04901c00d002000e), (197,0x1c20d106082d010007f03e81e40d204101e00e0068030), (199,0x29814806603200d8058028013c09a049022003c018008), (200,0x17f06603200d8058028013c09a049022003c018008), (222,0x8003fc1c20dc06b8354140060), (232,0x2fc14c0a404001c20d506603201680a004001fc0fa07603a81600a004f0248110068011)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4870012823f409020053036e80bcc2b3a0e57000c8268c11b60893044a822a41b7e0f4b00068306c091a00730912822dc04d6150b04d38260c08e204790260814cc14aa0a4902708286c11ce147109fd8428407c600390ae4823d200e70a53028c8130200270025047e801c411f60a7d03c1823541152089504768004c00e608f302df8023c1142103909e9852a4163e00fd046d831a413360a6900c44023e00e2002500088014c0026007304798023c11f605bf098e823f414fa0783045482254134e099f04d18082411be08db0978836940d920151045b829a4159a0acf059180d34023a026b0298823fc05e6050f028280f8c224e036b047a80e0c2a160b4d00ca8064c013213d103444023e11f6078304788023c159e099f00c4c369411bd007380098014c002200250038801cc03f601f10047401ce00260053000884c74004a08fd0038823ec14fa07830454836fc1e9608930039823c40b8e0ae901798023c134e099f04d18236c25e20151045b80d34023a026b005a80f8c1dee036b047b80e0c2a161631004c823d402df063102fd81a22016b08fb053e802c611fe0a8f09c44023e11f608f105678171c11fa0a7d03c1836fc11aa08a9044a823b4114216250a0184f4c140e08db07de803f4083a099b0ade831a411be0079820583c4200e70025047e801c411f60a7d03c182354115208950476801e4114213d30a548173401fa007309cf82ea4163e0c688039c009411fa0011003c82284295208b70135801c411f60783053e8173427a600fd002984c7411520dbf07a58224c112a02f306de8069c0706008f063484c9414d20a67054382a3c11be0da507e882e7c083a08ff090b8306c2902040b01f1807640312007303444023e004a08fd000880bcc00f208a10a54822dc04d60071047d81e0c14fa05cd09e9803f40026098904c38260c00a608a906df83d2c112608d5044a823b42c4a0bed058f81a6c19121079077c82c241fa20c1d0a408485c02be13cb00c484f3200f30013002980044263a0025047e801c411f60a7d03c1822a41b7e0f4b044982354112a08ed04d38267c134608df046d84bc4116e026b00a880d34023a0079047f82b34151e119b06f3834ac0a1e0505057784f6c0e9e075102e684afc010e02f307f0836f2010f0ad7047d82b34134612f1045b8047404d608db04cf8237c130e0983098e822a41b7e0f4b04698224c11aa08950476823ac1fba06c50360812cc16220c8f04e082ac411ea113d02558057413c20c1d091b800e41426095b075a830bc0e8a02d905f0853ca00f3001304d184bc4116e0025047e801c411f6078304d38267c11b60151008e80d340022026b046f8262400a6131d053e822a41b7e0f4b044982354112a08ed01f18404c05e602e3016c82ba4288600b102988379c14d20a61054382a341d0206e309028485c0d8200b504ef8306c009e000d00b880744010e008f086e8568c11a608d5061182fcc181e1615045b80474069a098904c3825e411da0d5b0475801e4027a0c1506088304c17ea0c0d06148300c142e0c0504958301c125a01af06dc8315c1ba10079819a824c407c608b704698224c11d6158301e980f7400f201e50a20806c418b60f4c805ac1234176609ef0752402c6002609a7044a8224c11520dbf07a58009411fa0011098e8014c07c60071047d81e0c133e09a3046d80544069a12f1045b809ac023a101301798510c01620a7d057480b6405c608df04c48261c130608d304758582c0a2e0511028781414016a0a650531828fc0dc60c1d0afa8485c0d82015f00ef80dbc21f6016f00d08023c0386158308f6800ec186501a180af82624130e098504c18068203bf098704c180f84186e003380198560a016b001304cf8237c0a2209a7044a8224c11520dbf07a58009411fa0011098e8014c07c60071047d81e0c134608db00a880d3425e208b7013580474202602f30a21802c40a2e160b0270829f415d2098904c28234c11aa08ed047580184159a00b501b7837dc06ee03b7083680a042c2a008700e9c012400ed00b58038823ec11d608ed044a822a411aa08930469836fc1e960783053e8009411fa0011098e8014c0026099f046f8268c11b612f1045b8269c02a203e301a6809ac023a1013017982ba4288600b102708582c0a2e0511003082b240a1e02d90171843ec016a09df060d82e4c001a01c300e8c541417d501c381f18268c25e208b704c4825e411a60893046a823b411d6008700478585421ba0c2905fa8304418020c0d0601830141256092d06e880c1403620c550ac1402d60026099f046f814141152050f044a8009411fa10fb05a6823ac11da08d504498234c1b7e0f4b0038823ec0f060a7d000884c7400a609a3046d84bc4116e09a700a880f8c069a026b008e8404c05e60ae90a21802c409c2160b028b8144400c202d9017182624130e098504c18276c22ce048d05d98057c13de06d505dd8485c016a016f00d0c35a4032203cd0ac180e5412b6039e80b7c0f44034601c500e8402d600e208fb056682b2c002609a30978822dc004a08fd03c18269c133e08db00a8804740022026b04c4802640d120d9d02fd80a7c0169006181f180d3404d6011d080980b6405c602f304d18267c1312098704c181b8c227a12170259812ac13c209df060e848dc1266015f04ad8560c07a203d701ed80f8403220c3300e180dbc1ad2006100d880cd421e601028058c004c130e00110012823f400e208fb053e81e0c0a5e0dc70534829842c1600b080a8c239c17b6002782708371a00270053000884c74004a08fd0038823ec11520dbf07a58224c11aa089504768009c0b7e05c702e68173c11e608f104508004c07c609d300a8805bc0316018300d08096c04d6024d047a822dc11ee13a50af48512c274609df021583e4a034308a1002980044263a0025047e822a41b7e0f4b0449822541b7a024309658404c0352000d01a580d34069e0c1b047b8239c17b615eb0b17813840333044b026c4062e136e0025047e80f8c0315) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x130241822840022099f046f801c411f6078306d2823cc03f609a3046d8009411fa0481045b809ac08f20487002984c7414fa08a906df83d2c11260895036e80bcc2a16159d072b80064001a0c1b0246801cc011e0bdb068280d3427f6036d01f184afc1ada08fe8047c01c411f60a7d00098120c1142099f046f81e0c1b4a08f3000884c7403f6) (ReplayFast.packedGroup 0 0x21e11b608d504548225411da08ff03a781d4415ae0b0f06c48021a011f))))
def a12 : List (Nat × Nat) := [(9,0x1c20c105a02800fe034), (19,0x4001820be05b82a4140040), (25,0x17e07f02000fe07d03b01b80cc064027810807c02200c8054014005), (48,0x55408003f81f00f107603301900c205f82f016c0b005782a41480a2049024011407f03e81e40e0050027813409204201f00dc06202200c8044014008), (57,0x6082f41600af053028411c02e), (60,0x6d030417a0af049024411e08a), (67,0x8003f81e20ec07083701980c805f82f01740b4058027813809003f81f00f2070028013409203701a00c4050011), (71,0xec07083401820b403f80e0068031), (88,0x7083341820b405801f00e0034), (90,0x38419a0c105a01f00e0034), (183,0x8003841ae0d50680334140060), (196,0x10007883b01c20cf05a01c006802e), (197,0x3841a20c105a01fc0fa06902080e0068030), (204,0x7b035c17c0b805b829810e036), (232,0x4c02400b005001c00dc0400190088038010007), (233,0x11804c0160070037010007c032008)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf4b044982354112a08ed04ef8306c0016007700428068c016a0209078783e6c032a08f502a584f44128a0b4d02eb801ec288205ec805ac23c4141615e0803bc2284263a0e0100178253c2bc1006980248013c00c2001302418228408e20479024380044004a08fd0038823ec14fa07830454836fc1e960893046a8225411da006900fd8173c042a0209047981b740dbe08f106d2846cc242e00b509ac8237c07c6007704ef8306c1416000b0af08286c020204e1051f841bc287a0a6d04db825dc18e601548080c228411be000b046d84d4c264a00a30068c25fc010f00e7006d401de004a08fd0038823c4016a03e3000880bcc11e60061000981204116e026b02438120c11f6078308b3801dc11b602e509498564406960631047b817ec2afd00778012823f400e208f1005a80f8c112a08a90009811c408f21359047d81afc242e001101798013c090208b70135829f40f0608d504768138409260d890837801dc06ee03d301b585644258a034b0318803440d25007788b3823c4090208b70238811e4090e131d04548225400ee0e390226823d41abe063102918140c2c560e6702be8175c00eb0d4f057082b6c09b50069802780184004a08fd00088004c090208b70135811c408f2048702418014c263a0071047d829f40f0608a906df83d2c1126089500348306c244a10c900428068c299a0077003a838e405e602f10226824ec11ea06dd074081b8c27f208db00cd81a140cea067f0479827d413e604e100b6812b411ee0a4106b3817cc0ba20abb050d8566c0316143c8034c013c00c20025047e8004400260481045b809ac090608a102438014c263a0071047d829f40f0608a906df83d2c112608950497824cc1f220069046f84424019a000b00428032c01c601e701d380bcc00ee1325057483a042222094304a2838ec09c208f104798079403c2158707dc841bc037601b901dc80efc12fa0a8f01d0823fa00d308b70135823ec0f060da504798565c05e602f109fc8236c13ca0057827082e8a00930025047e8004400260481045b809ac090608a1024384c7400e208fb03c1822a41b7e0f4b044982254023a0049002b8306c03a201af00058062411e5005780248004c090208b70012823f4023a004f00308004404d6048304508121c00a6131d0038823ec14fa07830454836fc1e960893046a823b42192008500718533400ee159f017980bc400aa0101002b823d40dba0e81037184fe411b608f70342819d411e6121704fa8138426220b7f053082904162200688024c004c090208b70012823f4023a034d0008809ac090608a1024384c7400e208fb053e81e0c11520dbf07a58224c03f605cf0104823cc0dba06df047883694236602f3090b802d411be03e300a180122009f00610012823f4002200130240822dc04d6048304508121c00a6131d0038823ec14fa07830454836fc1e960893047380d34023a003b00438237c0286017300fd8173c041208f3036e81b7c11e211b301798485c016a03e30024c0dac2a1e037701f08013c0092007500a580f3202e708b7047e8239c023a034d013582284263a08fb0454836fc1e960893044a84424019a008500d180bcc17d60077003a81b741d0206e309128015400ae093b0342819d411e608f700cd805cc0be6075d09704021e116e08fd04738047404d608a1098e823ec11520dbf07a58224c112a0da50479807ec1c2201af0acb80214244a02f3003a81b7412760685033a8021a007708b7047e80474069a026b045084c7411520dbf07a58224c112a0999056582b34159e08ff047883c2407c6094b01048380411ea008501ba8071417d60077003a80dbc18361225002a800ec127612bf04ed823dc23be162100e1c17ec0bc900618012823f4002200130240822dc04d6048304508121c00a6131d0038823ec14fa07830454836fc1e960893044a8269c133e09a3046f8236c00c20a570532829a4159a0acf047f823c407c6020900478239c069a011d00e1823cc0b7e06c9059180bcc2a16036a80e1c0474069a02090135806bc03861013060d8147c05e6048d0b1482eca011f04e10578401860026048304508268c11b6099f046f8269c090208b702388009411fa0071047d829f40f060da504798018418ce011d047382f6c091605330039829841b320fea8030c004c090608a104cf8237c00e208fb03c18369411e609a3046d8269c090208b702438014c0022131d0012823f414fa08a906df83d2c1126089500478171c11e20061053082a3c0a4a08ff01f18070c11ce13ef036c82e8a038701fb013580d34035e1013007ec306c05e60b7e8030c01c411f6008f02e3823c40026067503428120c1142001104cf8237c0f060da50479807ec134608db04d38009411fa0481045b809ac090e0053098e829f411520dbf07a58224c112a006102998138411ce034d00d78306c244a048d00af8021c1cae001905858485c0db206c50363803f2010f08e7047d8369411e608fd045b809ac263a008500d18533400ee019b01798015400ae01730371848140d8a008680d7c003403a100fd8012823f411ce034d0038823ec0b8e08f10009819d40d0a048304508004411e601fb04d18236c133e08df0240822dc04d60487002984c7414fa08a906df83d2c112608950476824bc02be0c1b0246803f409820a51025583bac13e2008700d2c05b400aa01a180cd80546034a0076807ec009411fa08e701a68004c0cea0685024182284002208f300fd84c74003209f704fd8395c03ce0f9f0043c332411ed00618038823ec011e05c704788004c0cfe06850241822840022099f046f81e0c1b4a08f300fd8268c11b60025047e81204116e026b0238811e4090e0053098e829f411520dbf07a58234c112608d5044a823b411d6160b028f814440a0a050905ed83414069a008701f18018420260a41051f80bcc183a14c5090681b8c11e208a104cf8237c1346098904c18235411da0b110418823d40bae05ec8043c23c41142099f046f823ec1b4a08f300fd8268c010d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8950574818a405e60aeb089284fb42c6208f7060d8489412760165047a817ec0ba209db08ea817b200eb08db045482254143608b701358228411f608d50476816fc1b4a0e8107338364c0dbe08df017981a940d7e0aa9003b8276c22ce0493082c823c42bc2129d0314815f414c6016507f4812bc0bae09f1003a401de114208b7098e822a41b7e) (ReplayFast.packedGroup 0 0x5ac17b402da05d1047b401de03f608b7013584c7411f608a906df83d2c1126))))
def a13 : List (Nat × Nat) := [(29,0x1f00f107683841900b404c02400fe04901b80d0060020), (36,0x3b01c20c105a01fc06e034), (39,0x1c20c105b02d00fe034), (43,0x3a01820b705782a4148028), (48,0x1c20c105a01fc068031), (52,0x3b01c20c105a01fc070034), (58,0x2000ec070833c1900ba05c02dc1680b004f027013009003c81c009203601a00c0050020), (59,0xa404001c20db06683201680b004e02600f20700278124068011), (67,0x9482b80dc03001780a804c00e), (71,0x8003041780b705802bc152040), (90,0x6e036c1b00d506202d0128054027812408e034), (104,0x9482b80dc030017809801c00d), (126,0x2aa02e01600a905202280f206902480a0014006), (168,0xa482600b0038010006402c008), (208,0x6402600b00500248118088038010006402c008), (210,0xc804c01600ae050027812408803801b8080032008), (215,0x4c02400b005002780e006e02000c8044010007), (225,0x7a03841b80d706a8310128054)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x895058f84c8c026e00cd047c8020c1b7e0f4b04498024401b206af047784c74032a0dbd09f6823c400ee007106a34036628be08fa8048c07dc03fa08ef0357823ea0113006f003282404264608e9053d852a4116e01370066823e4266208a9046a823b4112a0131046d82c7c0106008904ef8024411e6028f015b8334403ee01ff0922823ba012314a9045b804c411b6013704548235411da0895058f84c8c11d20a7b00448277c147e04af024a8122c1406089306df83d2c1836006f003282404023a16170aa2848b4019a08f9004182f14001600910478816e4009208fb093080362009313230474822a411aa08ed044a852a4116e0131046d82c7c026e011d0b0b8267c14f609df051f812bc0916006504808033411f214dd0aa2848b40d5e0048806cc267c266e08fb017d84ca406460329059283aba0123099f099b823e411d2094b0107836c4006208ff019185484265208fa8044c01bc00ca09010991823a414f614a9045b804dc019a08f90998822a411aa08ed044a804c411b60b1f00418022411e610cd0a938337411ed0089847c80a3c056e0cd10100807fc2ab5006f803282404264608e904548235411da08950a54822dc026208db058f804dc023a1617053d8033411f213310a6e85514245a008306df83d2c11a60893004c802240122006f060d8124c217a04af064e814d414c6050906ba82f141e4e14810479823ec20fe09a1018580a3c26521517080280ca4065e00d7006c8078c1f8a097304de83d1a00df08f90a54822dc013208a9046a823b4112a08db058f823a414f60dbf07a5824bc12660f910501828fc212e0d7505e2812bc29020ec5029a8371c151e06db03c440196264608e904548235411da08950a54822dc026208db058f804dc023a1617053d8033411f213310aa2848b401060dbf07a58224c212a1567078d823fc11f60a6905308299c134209cb02578498406360493024581254248e032b01998277c183608f50070801bc01320d75003282f14290211db051c823cc18820a3100be805fc2bc608f68070c23e41b6202b5047884d0c0a860b3502c4823cc0b8a08ef098e8429a019b08e900068120c2b820900803bc23bc263a08a9046a823b4112a0b1f0a54822dc1b7e0f4b04498459c244a0f9104a28280c147e007b0a2083294155a054902a583f5a00e3132304748014c11ee08ef098e852a4116e154500988236c245a08a9046a823b4112a0b1f053d8020c026e02cd0161836fc1e9608930497824c412760c1b098484c2c009e08de8029c0b34058614a9045b8026411de0215013584c7411520dbf07a58224c11aa089504768014c1836122500388239c00ee151109f68065415d60131049d805dc11e608db003d8101c163e00b582498018200ef08d504548225411da02f301788236c163e13f88038c04741d250053816680b0c295208b7004c823bc042a026b098e8370417a602f3008e8551411cd004f8a54822dc013208ef010a822a411aa08ed044a82c7c04d6099f098e836fc1e960893060d84894092609490027800c42902001504798549c11ee0053016180b3427da0195049d8157400d3007b0030c113416b5005384798018411de1525047d8014c001a139d02418566200c303fb09984014e11e614a9045b8026411de02150a9282c9c11f60901067483c8c28dd004f84498225411520dbf07a58306c092612250a54822dc013208ef010a8235411da0b1f013584c740582008500d18567427da019507298386426460131049d8059411e208f50998812bc00f60a07053283ab4056a02b709a1808bc216608f7020b84c5a009308f90a54822dc013208ef010a80124115208d504768225411b60b1f013380fb41b7e0f4b04498277c18360a3f0005812bc092a0053015a80adc009e028f088b4014e266e02c1016180b1c059a00608027c280c11f208ef010a852a4116e0267004c84cdc2686004f002980ddc06ea03830030c00c42a3a097f07bd4014e264608f904778085404ce03ed004c84cdc00c200e101e08037c06e6097f0029800c200c31323047c823bc042a026701f680264266e00db006b825fc0786003101b98014e034613e1096c84fb2009f13370071806a4006213ed04a5823c4159e054902c440126115208d504768225411b60b1f0477852a4116e08f9013380fb42a22150b064180adc06d608f7014780f0c078208f302e18549c2b7e00e500d485322007702550701400be001600a300178263412fe00c30012c039c1ef90013804c843540196145a8008c1c1c0dce0b488006c22a41b7e0f4b04498225400e208fb03c1829f4004a08fd000884c7400a6001302408120c090e04790238822dc1142026b00308013c001a0a690567800ec11e2020907008068c009208f302df801a405e606d30b138065420b214cd02708459c244a13230ac784fbc0016017b0047801d61cce11d902d5401a600e208fb0024823cc0b7e001100308004c090608a1024384c74001a0acf04788380401c60209053482994009e048100298009411fa0a7d03c182c8c242e06c9046f801d411b604e10837801a200eb08b7098e80bc4026200cc8034c237c11520dbf07a58224c112a08db05bf812b41836049508c4401260022006100098120c11420487098e801c411f6000d0567823c41c0201a300718082414d20a6500278009411fa0481045b809ac00a60a7d03c1822a41b7e0f4b0449822541b7a02f301788236c09c20ba302568237c092a030b000a8169a001b004f00308009411fa0011000981204116e026b02418228408e2047902438014c263a0071047d829f40f0608a906df83d2c112608d5044a823b40092006906338563c02620a1b003a823cc03f60e1100d18079c00ee08f106de80bcc0dba06e309fc81a140cfe1217005a8277c183609e304f38003420e60f9f00ae823dc198208f4805ac2254114208930454836fc1e960e1100d184c74116e026b00fd823c41b7a02f300988236c11aa08ed04ed8459c256214c50a7d8057c148208f508ef802d40335) (ReplayFast.packedGroup 2 0x65048084c8c11d208a9046a823b4112a14a9045b804c411b60b1f009b804742c2e154509168033411f20049047d84934265100498037823cc011208a9046a823b4112a14a9045b804c411b60b1f0991804dc019a08f90474840e4009200530a93823da00df0089016680b0c0666006f003282404295208b70aa2804c411b6122d04548235411da))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x154500988236c245a08a9046a823b4112a0b1f0991804dc019a08f90474829ec023a1617003282404011203330037823cc009206af065c823ec043a13288024c02240666) (ReplayFast.packedGroup 0 0x32c4ca429b20d768024c52a4116e))))
def a14 : List (Nat × Nat) := [(6,0xe106082d00fe034), (8,0x7c83cc1e20d806a82e016e078), (9,0xaa80a804802280f2068030814006002f014806402200a), (18,0x9482b80fe03001780a804c00e), (23,0x11005702a012007f03400c005e0290100044010007), (29,0x16007002000fa07903081780aa020), (36,0x2dc1680a004881e4072034), (39,0x6403041700b705a02c015c0a904881e40d006101a00bc022006), (41,0x2c20c806082d0122079030815c068011), (48,0x31816e0a6047022010e017), (50,0x2e00f007482e016e0b405802a412208804001fc0f20710340140068028), (52,0x11806302dc14c098047022010e0580100064028008), (58,0x3b81c20d006783181740ae04f0270124090045021809c00e), (59,0x8c03a41900b405482440b004702280d0040004), (72,0x3a41680a9030814409e034), (90,0x31816e0a9047022010e017), (102,0x3841700b705a0244080034), (108,0xb803c016807f034018409e034)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7700b9854a4056e0b2d07e4836c40b860295047a823dc11e2054309ef4062e009e090107b98207400de08ef03eb84c8c11d20049024281eb414f614a9045b804dc019a08f909988207c29ba08150aa2804c411b6122d0402822a411aa08ed044a82c7c0f2e0803004181fd4023a07c303da81f240f9e07ab03e0802440426021501028085c0fc208f30404823ec0f3a08f103f385834140e0acf081284b9c16fa0f1d0a9c8277c0f76079902a1828fc1c4607d308598163c250204af053685104285a134302f1817740b2a059902bf81604103604950917841dc246207a1040681fe40fda07eb03ea81ffc1b1207d903d881f340f7e102f090f81c6409aa080f03f981e9c0f21017780278240400de08ef0991823a40092046f0242829ec295208b7009b8033411f213310a6e85514026208db0916822a411aa08ed044a82c7c01060dbf07a58224c14d20a610533814a41e2204af02498277c18360931003d8569402e605c3036f805dc042a0205020f823c42a72059b00bdc18b4262501778498823bc245a08f9003b854a4165a0db10859823d40a8608f0803bc23bc263a02c30166801da02e708ef098e823cc01220171000d80a3c061610d08027c01bc11de132304748012408ee0485053d852a4116e01370066823e42662154500988236c245a08a9046a823b4112a0b1f0041836fc1e9608930027829a414c20a870547812bc11fe049302458125413be0c1b046f824c400f615a500aa823cc2416001b0048823bc112608950454836fc1e960c1b00b8823b411aa09df098e823e4220a08f700ca83e941ee2071b016681144165a138080aac29ec0b860d1e80a5c23bc263a03250195801de00ee13ec803dc23bc263a122d047d8084c00f5004f8037823bc263a1323047480124090a0a7b0a54822dc026e00cd047c84cc429ba154500988236c245a08a9046a823b4112a0b1f00418355c1e3208fb047f8084c009e06bd0557812bc0926048b04ef8237c1262007b84d083e0c21c603250195801de00ee137c8027c4c8c11d20a7b0a54822dc026e0d57047d83c6411fe09cb0066823e400de08ef010981434263a0049024284cc42a8a0131046d848b4115208d5047682254163e0083008e836fc1e960893055a82adc157213eb025782944147e09df060e824cc089609f70a80823dc09861105046f8013c29950071855582db40d79006f8991823a4009204770237822a411aa08ed044a852a4116e0131046d82c7c026e00cd047c829ec2a8a06af047d801bc1202007b00fe8087c25ba020d04798277c11e2148b050183a7c0a7a0e590a2083d4423ae0b7700388295c14d200e500a4c286c0203062d08e040396098a108c803dc01bc120214a9045b804c411b615450357823ec264608e90024811bc090a0a7b009b8033411f213310916822a411aa08ed044a82c7c0106007b00808124c01ca04af047a829841e3208ff08d8841441d06013f813a84d22020308f3047d822a411aa08ed044a8236c163e08f90a54822dc1b7e0f4b04498277c18360a3f02578122c092a08df04d080bfc00360d7708ed84ad406520333006d8035c056a02b70723825fc135a09690adb84bb42032027b047840396264608e90037824040a1a14a9045b804c411b615450357823ec00920485053d804dc019a08f90998848b4115208d5047682254163e00830249812bc14ca0a610531814cc1e3208ff007280ccc2a120d768072c23e42a520db10748823c200f7006f0480852a4116e0131046d855140d5e08fb0991823a400920485053d804dc019a08f90998848b4115208d5047682254163e008302de801ec0926040702578299414c20a63078c84c5411fe09a906bd84144066608f50a94836c411e20089829c82cd200f7006f0480852a4116e0131046d855140d5e08fb0991823a400920485053d804dc019a08f90998848b4115208d5047682254163e008304ef828fc095e048b046f8268400f608f50923841441e3208fe803dc52a4116e0131046d855140d5e08fb009b822a411aa08ed044a82c7c264608e9053d8277c147e04af02458237c134200cd047c84cc4245a007b075d83e0c2ba1007b847682254115208d504ef814fc295208b700988236c163e0a3f05018360c11260dbf07a58306c264608e9053d816f4026e04af02458237c1b0e15450357823ec1342049500378240400920477023781214019a08f909988537401060325019480cc40666038d01da854a4056a02b707238530428e6066f003d84bb401120973080d401ee116e028d04b3823dc00f6054d02fe84c7416c50089886e822dc026208db0357823ec11be09a10991823a41202050d09168020c11a608d504548225411da08eb0976830a412be097305fa8286c01b600df060880bdc060609ab04d783004181a0c030602824ac125a0089047b8014400f6093f0072816cc0ac6010101a880d1c06be0d81077384bba020308f701b9808d4257e05d902f7403960b0e0a9d07a881c5c0ecd008982a681c6c1a59006f8a54822dc026208db0aa281abc11f6132304748012408ee046f0242829ec026e00cd047c84cc429ba122d04548235411da0895058f8020c00de0329019980224207a02b5015b8391c11e6028b0149816f411ee152704ef828fc298204af047a8122c092a1473046f8038625da00d984d083772011308fb04548235411da0895046d82c7c019a08f90474829ec295208b700fe854ac043e12dd0106823cc11be09df04788522c134202fb050183a7c2b7e14410b0580524027e11d70a50823fc00e20a69029981e24078a14a3015c401c6041a08f1029e807f411e6021f059a8177c289d006f8a54822dc026208db0aa281abc11f6132304748012408ee122d04548235411da0895058f804dc019a08f9053d8036411e600650a9584b742916020d046f8277c082a08f1083e83a7c0a7a099904e585104166a08ff03218475a00cb08fb0991823a414f614a9045b804dc019a08f9099885514026208db0916822a411aa08ed044a82c7c00c9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8db058f84c8c11d20a7b0249812bc14c6004f0480801bc11de131d002481214019a08f9099885514245a008302038549c11ee0b27002980ccc059a13150a288019200f7017700c58013c1202006f047784c8c11d200490242829ec295208b7009b8033411f213310aa2804c411b6122d0041822a41b7e0f4b044982354112a08ed04988489400f6) (ReplayFast.packedGroup 0 0x173887e8286c03c6012f02c28362200a714a9045b804dc115208d50476822540262))))
def a15 : List (Nat × Nat) := [(39,0x3fc16e0b404881e4072034), (41,0xcf05b82d012208703c8140072034), (50,0x2e00f005b82d012207f03c8140072034), (55,0x32416e0b404881e4072034), (56,0x1f00f007683a41900b805482200d0028), (59,0xb083a41900b405482440d005802800d0040004), (61,0xb705a024410a07d03c80e406802f), (68,0x7603701aa0cf066832411804c), (108,0x4b815c07f03880ec05e026), (112,0x9702d015c09e03f81c40b4034017809803c01c), (114,0x7f83e81e60c105e02ec16e0aa), (128,0x36c1aa0d0067833418804c), (159,0xb083f010007d03a01840aa031), (164,0x3541a00cf066831017409e04e024811404c), (165,0xb883a41900b405482440d005802800d0040004), (170,0x3fc1e20ec0678304122070), (185,0x14e07883a41b40d5068033819a0c206082f016e0aa054829814a0a204f027012c09204501b80bc050027813006c00e), (187,0xbd05b82d012207d03c80e406802f), (189,0x3b01b60d50680334194085), (197,0xbc05b82d012207d03c8144072034)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdc700968031a002f088f01fb8233c151e03ff020080fc411a202b7044f82294050a0f4b044880b7414ea08b306c8829c4116a0a5905278297c135205130111822fc1162032700658039c01ea01c9011e8442408e6132d06e3804b409da001704978002c183a002d0a8d8252c05fe03030461823141ffe066d058b8360416360caf03918008e0a8e0c92800bc22cc116e096b05078227c114a028507a58088c111e0891045a8364422120095086b80ab4054a02a90159802841352095d050b80fc411a203f7046781004117a08af045f822c405021225060d8005c002a00230462819b4162e0b6f096b827c4088e09ff02248232405be00d3018f83ff41302099304e6842e401ba08c3060683cbc180608c706028010c180e00f10112803e4046d00d380508034c06060dab03878360205bf08c5017580bbc062608c107fd8230c037e1371030984a2a05bb03f7046782a3c07fe040101f882344056e089f04d48144c044608a5014283d2c111e08910298814cc08e60a2f00dd8139409ea0d91045c80b7401960d6906cd800ac221208c504a4822d4162e122505c0824cc015300a908f140b7607e208d1028980fdc119e0a8f01ff810040a6601bb0276822dc12d604e5045c8223c056e089f045280a141e96089106c8813d4025a05310515811c413520a0f045f822c41e6e1263006380bbc118200a90050802ac183608b50260849c424e60a51052584b5c25460b1b076d842fc18f202db829d8324a05b3076f0390814ca056f0a7b079240a16116208bf0457822f405220c1f014280adc1842095104aa836bc059b10b905fe8303417ee0c03061580afe180a0a17060340ade14220a0f015b40a06113e08b1045f822bc117a02910447822941ad2002d0046802541292122507a5830841422028080d6c0cac035a1546815bc22c4117e08af045e80a441ab60c1f0142838c4182a0c0d05fe8300c17ee0c0506158254412ae0dcd061040aae049a0f4f068c40a9e054e048f036282a9410ca0a73014e8286414220a15054182b9a054f048f034d829cc1a520869051e81b14154a0a9f0432813340996083f04f18220413be11d304f7827d4141e0a25050e82eec16160ca7043880a9c0e020883092781d440eaa0c9e8153c123c10ca06c50585821c415460a9f0539832bc193e0875076040a7e0dd20b13039a40a7610ce1234814ac2b3c22310281814280a0202a709a700a98055e02ae0d9a8149c1b242c3502918613835341fa60bf68142c254c117a08af045f822c4050a0a0f06ea8417c18410285860f8256412a6095f045e822bc117e08b106a6838c41ef20c208140c307c117e0d5b045e822bc11620d4b060a8308417fa0a0f0680409fe1daa0d1a813dc17f41e55026f82dd8381204db0a2d054781d3c1442108a8123c0d2c05160247067c409ae0df60aa1037f409a6112208bf0452822c42ad208b280a7c121c029e052e8096c04b409f208ba8130c268c06ea0379012fc030404ab0ae504c684552049f09a301ba80de42bbe0f1e811ac14f42406059302b8408c614fa0783036e408be124e0131044d822b41ea60f4b044e8364411ca110900058028c019600e300ab8031c12f6098b006d8485c164606e101fe829f4175e09208110c2b3c043a0f5f029e808841416020f02c7815f414860ca5079d83964042a0a8b08f9829f414da11150370848742462078302c9828440992057507bf8192a045304050663408061a5e0f048090c0484025612f080ffc25bc12da12f0800cc2534064e032d07204003e001e0019000b846b4183501fd850d8377c238101f5823e82a3c295204eb06818376a03e3047d053d84cfa03db04f307128391413ee104e80f3c448411b901e587bb819a4052a0665033883a3a03b703f9007d8370c111a0d7a807dc2664159a031a802fc270c1156117f07a58225c11ae090b00938098401e60375004280b04244a13dd001b801fc01da00f1019b8317418be0c6300f28017c0462022f00f3835fa00bf005f044b822641156117f07a58306c1386037501608245c1e82055f007d847f41afe01db00f3c2184056d01e584a88255c12ce0285015f4078e0c860dfc80efc490c1d6e02b480cec0764183a1225029e82514033a022908fd40766032613e500ca404ce0266133480e2c3764114e0f4a80ddc13d409ee08b280dcc25341fe5018b848382414120608b900ae850aa02ef077908b084b7a02e7049305008056618ee090680a5c2494123e102304da852fa026f025701348398c1246056b066b814fc1f19011d825d8238a019b150705e88108a0107112303b4401ee05e602f109c1401de27a600cc8037c0b0c02b20377015b8019616c2005381e180daa009f0291015b819e420f100498a54822dc11aa08a9044a823b4264601370098804740106154504748033411b60a7b047c82c7c245a14dd099880124090a046f023b801bc009e090100b9801ec11fe005304ef824c4147e04af055c805dc029600770032854a40d4a077f05668566a02ef0a03047f823bc115208d5047682254163e0a7b010980854040a0217047d823c4083e06a50883854da00a7006f0477822a411aa08ed044a852a4116e0131046d82c7c264601370066823e411d20a7b0249812bc14c60a4100bb823cc080e0053010a8085c262901778a54822dc026e0131008e84c8c11d20173003d823fc009e09010037823bc263a0049023b811bc090a0a7b0066823e426621545046d848b4010608a906df83d2c112608d5044a823b40122028f015b80ccc059a00650a7b81a6c220e08f480b9c22a411aa08ed044a8236c163e0a7b046f82f6c091614e50257401ee009e09010037823bc263a132304748012408ee046f0242829ec295208b7009b8033411f213310aa2804c411b6122d04548235411da0895058f8020c023a0dbf07a58224c02ee018b003d8277c183a049302578299414c60a510029823cc220a028f0185854f411ee02b7047a8112c066602cd016780b4400ca13ed0a28836f4262e14ed0a388520402e5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x891045f822c40a2602b7044f80b7414e20a75045a822cc1b220017045c813940e1a0c6b092b811cc14520a2f039e8442409b2076900658029c157e0d23065982c6c12660735091281aa423fd0017844780fdc119e0a8f01ff8100407e208d1015b8227c114a028507a58224405ba0a7504598364414e208b5052c8297c13520513011180fe4117e08b100508005c01a6000b000a84894118a096d08ff819b4018e02eb017782c5c025a0111046084b5c1b8e08b7076d811c40de20e5b072f8184c1926053b09b84034e116a08b300508223c113e08a5014283d2c11220d9104d48034c01c614b5018782f8c01ae097b05a58031a01a7088f044f82294050a0f4b0448822cc1b2211090016811cc131a) (ReplayFast.packedGroup 2 0xa7811180fe4117a08af045f822c405ae02e1017580bbc118215ff0924853fc1f9a0623030381a1c0dca08c7045b8232409120043050882884187a12d700b58059c1546049d046182ccc242204dd026c82cd42466044d0462803ac1662028900da83194044e035b011b4005e07ee08cf054780fc411a203ff011180fe4080208a5014283d2c111e))))
def a16 : List (Nat × Nat) := [(7,0xaa808f045004401e00a), (11,0xf9078030413e09804081c40c2018), (12,0xb8833015006c03401700a004d01c00c0052005), (17,0x3d01d80e80728334148085), (36,0x16e0b404881e4072034), (39,0x160078837c12208804282000c2058028013c040010), (41,0x2f00f804001fc0f206802f816007e038), (47,0x2220dc06002d013208003e01e40de06a03401900c2050026012408e04001e00d404802000c8030010006), (50,0x1780a003e018008003f81e40d005f02c0104070020), (55,0x2320f8070030010007f03c81a00c20580280104070020), (59,0x3841820b805b82d0122034), (61,0x3081700b7054828812409104501e40d2049), (65,0x4001fe0f607883901bc0c205f02cc14407e), (83,0x2c015608883fc1fa0f907b03b01820be05e02e016e0a104f026012008c043821010207e03e01c40d206101b00a404802000c0030010005), (84,0x7302d81500a704300dc052007), (102,0x1d00d005c02c01520a0048822010e028), (125,0xb803f41da08003881a00a0030), (142,0x7c03b817c0b005502380f002e), (144,0x4c81e4082039), (150,0x1f20b904c00e4052018), (153,0x55408882e415009803401600600290100064014008), (155,0x1f00e806803241100780308164090019), (165,0xa003f01c00c0054829c10807c03880d4060020), (167,0x8003841820bc05c02c0072021), (169,0xaa80c00480228100050027810407c03c0100044014008), (171,0x1550282090045014009e0300100044014008), (172,0xe8068032418c0b60440150090036), (185,0x1d00d006482a414e0880438150090036), (187,0x7f83e41e20ec07403901b00d506802e0152087), (197,0x3801a80cc06002d81300710308124070036), (206,0x5540a4051019a08a03a81a00c8058028013009201700a8028010004), (214,0x52418008003881b80d005002080e0060020), (220,0xa082100aa04d02200d4010005), (221,0xf906082e4050018), (226,0x1554150028), (236,0x15502900c803401600a004900b8054014008), (237,0xb803f41f20f406e03040f207103401840a0030), (239,0x16007e834019a0c404602000c205802a8140098020), (241,0x7e83d01b00d5066825010a054), (242,0xe006f833c0c205f), (243,0x1fc0c104c81f80c2028), (246,0x2aa035419a0c1054828013208f045022003000a), (248,0x3f41f20c104c82440f2011), (250,0x7e83e01c00cd06082641220880428160068018), (254,0x3f41a00cf066831017409e04e024811404c), (255,0x26404a005), (256,0x7883a01b00cf06683241840a20490228110048), (272,0x1e20e806783341920c105a825010a06102e0144068011), (276,0x1920c405a8250122085), (279,0x1fc0ec074034015c0a804801f80f207003081400600290100064022007), (280,0x3c41d80e80708340182070), (282,0x3bc1d80e8068033c19a0c90440214098048), (291,0x3f81f008003f81e40e806e03401840ae03e), (295,0x2f20a804801400700290100044010007), (298,0x12808802a012006801c00c00520250100044010007), (303,0x94044015009003400e00600290100044010007), (304,0x2f20a804801a00700290100044010007), (308,0x3c41920b805b8260050018), (309,0x1f80f807a8350168074), (310,0x4001fa0f4076030417e0b7050824811407c), (311,0x7883a01ae0d50678324110048), (317,0x3a01ae0d506803241840a20490228110048), (319,0x6603000fa061027813408804101c00c004000c), (322,0x15fc130018), (328,0x5ab0610288084022), (329,0x3c419e0be057829813e02e), (330,0x4001e20ee074033c19a0b0), (334,0x7903c41740b605982a40e2029), (335,0x2000f907983a01780b805a82900f0034), (339,0x100078839c1a80c205e02e016c0b505782a414409804902280e2029), (341,0x7c032010007903a01a00ae0500248118070008), (347,0x4001fe0c105e027c122040), (351,0x1acc13e05a), (358,0x6382d4830814405a02100e804401e), (364,0x8003fc1f40f907a83b81820be05e02c00fc040), (365,0x3d01d80e807283341920a4), (366,0xf906082c013e09804081c40c2018)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8b102988141c1bbe08c304e68040c0596000b04a58381c1ac201bf046080bfc0a820b2b07968231205970891045280a141e96088f049783074140608bf045880acc1656000506aa80bac1d8502b3849981084178a12b88156c2244114a028507a58223c125e0c1d005082684117e08b109318031c1182000100028227c14f602ac8152c13d4126604e500dd822e4014208cf0695847ac112208a5014283d2c111e092f060e813b4116e096b009682684151e08bf045883c5c1c7e0a0903238191420ee073d039d8230c118e0103053d814c414da121903ab82794148e10bf01528092c24c600c7046080004055b0cb90a2482312054b001d000584272049701c900738230c139a00a104d0822fc116200df06b0825fc05fe01bf04628057411820cad00dac153c194d0103844f800040016094b089a8031a00b3001701fb8233c151e03f1046880ffc04460401045280a141e96088f0448822fc11620703038481c341c3e12d7045c8092c125e0c1d00da822d4134201030086801640376012d027a81c840e461263085f8230402130a47096d401660e1a08b9045282244119e08bf045881c240e060e1f054784b5c036a08b5005781c2c11920059038782c1c16ae0dc7053d829d40a0e0755044f822cc1bbe0cfb00008002c118608b704a58420c0212002c8086c1c34117208a504488233c117e08b1038481c0c1c3e0a8f096b806d4116a00af03858232400b20933076d81c3c14420683057a8337c03020cfb063d81c8416360a7b0915822dc118e0533084881d6c0ebe0d07054b8331412ee1083016580434166200df04628103c128205ad02d4816f423c901b5854782f041af20a2100da4040e021603f1046881c2c1192070d045c80164116203f7046782a3c117e0709096b81c0c1c3e070f01ff8088c080208910452802bc02060a21034182bd419be0cfb0390822dc03020a7b08488420a0303089f004f812220207070d045c802bc1342010b00738032c112208a5014283d2c111e092f060e81c2c119200590499822c4119e0a8f045f81c2425ae0703070f81c3c1a5601030527829ec14ea089f0459800040016002d0a8d8310c12fe094b017f8060402ea00df04618231411820b07029e8191c0b6a0cff0a5381c940ae90103845c814c41e36121900dd804b40205024b81fb8233c117e08b101f8823440e120703070f8005c151e03ff011180fe4080202810695822d4054a024b044f829ec0a620f1b03aa81c840ea50281845280a141e96088f091280fdc119e08b1054780fc411a208bf038484b5c1db6070b046481c0c1c3e03ff01118100411220a21057a8337c19f60c7b037981c84116e08c70021809040502089f053d814cc0a0e0ddf04618273402ce02a9874c8428a0503070b04648233c117e08b1038481c0c1c3e08a5044884b5c14420af5063d8231c0482028507a58223c244a0cfb045b8010c12de0cdf038e81c7c0de60683049883b6c2102009f014082304091202d305958106c233e022a8152c2294050a0f4b044784894126208b1046782a3c117e0709096b81c0c1c3e0891015283c5c1c7e0647032281d54118608c706e3814c4139a016704a6806ec09da0a7b0075825b4116e089f06c8842b2054b09a1044882294050a0f4b04478306c244a070d045c8233c0de20721045b82d5c12de0a7b053a8227c11660d9100508029a049708a5014283d2c111e1225045880fdc119e0a8f01f882344117e0709096b81c0c1c3e001701ff8088c0802089101628072405020d2b045a8092c062600eb057a8337c0e420b1b05ab8371c149e1089068340a06114a028507a58223c244a093104488306c119e08b1045f81c2425ae0edb0385823240e060e1f004f828840d060af5066f8122419f60c7b037981c7c0e3a0419045b8231c12de0043012082cc4210208c5065e82302049701c9007380c9c0e1a08b904588233c151e08bf038484b5c0e060e1f04d482244114a0d2b012580c7c130209cd05f18230c002a064706ef8231419be14b7058d4092e116208cf0547822fc0e1212d703818387c112208a5017f80c34118a00eb057a8337c0e420b1b05ab8371c149e10c680a2c233c11a20d2b005082a3c112208a5018f826641302099304e6803741186014505a582c1c1e5e0b1502768231c0e7e08b706f78377c1d71022584588436c115e0c2905fa82fec119e0a8f046884cb41a5600a104b6824c4117a0891045f8229405ae02e1017780c4c061e0ffd011281c240d960f15045b80444044e0a1100758304c181a0c030602824ac125a023d068e8297c14ba0e7d08f680114239d023d806e8405c12fa0d71011dc03a4020e00ef84ea803ba044f0af5086040896119e0a8f0468822fc1ab608af044882294116212d7007582bd421ae0c2b05fb82ff4182a050708478371c162a0e1f00dac1c8419bd00eb832381914118610a304634029e119e0a8f0448822fc114a08b107308031c05de012d0088822dc0de20f15038181c241fce12d7070f8291419be0a25026340296114a028507a58223c244a096d04a48224418360d9104d48005c07ee08cf054780fc411a203ff011181004117e08b1045c8143409ca070d0635814cc013e0a7b08848032c014e00c30a3a8029409b209ff02258113401d612d700b5c28840d0604888075c2324114a028507a58088c111e089101f8823441172050d01fb8233c151e03ff0200813940a660a7b06358027c221201a3052e8297c129209a9000b822fc11620aa30552803ac195a0b87046082d3c15ea024507298059408f20a21073a8230a01d70aa5046480fc411a208b90286813940e1a04dd011d80b04064603f7046782a3c07fe04010299829ec18d60931000b8088c07f208bd0457857fc29fe0fcd065381a1c049608c7045b80c0c0d960489002180c7c118a0a11061e8271c13920b310144848cc044e00eb007cc08dc01a70c6501ad4029e047602c101f8823441172050d01fb8233c151e03ff0200813940a660a7b052e8297c18d6070d04b6824c4014d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb2b04628089c05c70a25065240b7e037604ed045b825ac09ca08b90050813d4025a09a101fb8233c151e0223044882294116206ef037281d1c0e4e072904638365c05be0a4f053d8147415e6010306ef8230a05bf03f7046783b6c07e208d101ff834ac055a01c900d38039c112208a5014283d2c111e092f060e8028413420a8f011181004117e) (ReplayFast.packedGroup 1 0x172c34ac112208a5014283d2c111e092f060e82684044608bf045880b2c0016094b070383584037e08c1017f80c0c0a82))))
def a17 : List (Nat × Nat) := [(44,0xf907b83c018209804081c40c2018), (82,0x1f20f006082a0130081038818406c02f0148060022006), (83,0x4a02000ff07c830415009e04c021c0f807803880dc0600290130090030008), (105,0x3d80fc07803b81c80d4066032010806c022), (117,0x14c07e837413a0980360140030005), (119,0x13405a01dc0e603c01c00d4064024), (124,0x15607b03580fc07803901a80cc06402f01600ae05202100d8044016), (129,0xa804c02400a004d01c00c005e0290130090030007), (132,0x1e80ec0740394192085), (134,0x4001fe0f907b830414209e04c01f00c205002000c0030007), (162,0x17009a04b82000f907b03c019e0c1050027813007e03e01c40dc068028010006e03001780a4030005), (181,0x37414209e04c02400c2020), (192,0x70028413c09c04c02400c2018), (218,0x3d81dc0e8073833c1920a6), (274,0xa604d826812e08003e419e0c1050027813008103f01f00f0071034814008003701800bc05202100f0070030005), (275,0x8003fc1fa0f6077033c18209e04e024811407e), (285,0x9b04d016c0b403980f807803801b80d404c024), (286,0x1c0c26c13409702d81680ae03881b80cc06401f00e006e03501800bc04c024), (293,0x2520f907b03c81dc0ea073833017e0ae05302600e205c02a814007c03701780a403000e), (320,0x3e41ee0c105082781300810388184030006), (338,0x8003fc1f20f607a03b01ba0c105c828013c09803e01c40b805002000bc030007), (340,0xdd06a03300e806c02e01600aa0500268110028005), (342,0x4a01820ae054028013c09803880e006e02f0148090030007), (345,0x1840b0057028814009e049024411808a04400bc020007), (357,0xa402c015c0a004f0260122071030815409a02f0148060020007), (367,0x1f20f506e83041720a004f026010207103080bc030007), (369,0x3741880a404e8230110085), (370,0xa6052025c10007f83f41ec0dd066030417e0b0052028013c098048823010207e03881b00c205c02a813408003701780a4030007)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8b104b580444018e00c5093183644061e02ef04608227c0e6a072f053d81bcc0dde06ed0372818640c460607029983c6c118e08c90283811dc245610850461809cc002a0b31015d823140cde0009098c82aa2002b02c701698358418fa14888004c1b2c044d0005849b82c8418f9000184d08005c07ee08cf054780fc411a2022301fc81004114a028507a58223c112208bf0458806ec025a04e5027a813b4117208b70050825ac00021225060d824c4000a0021057a8005425ae154305b882a7c13320ad3037781c9c0e5208c304638059c04e601bf00e4842b424c6000908da82302002b08a501fb8233c002e089101f88234400420af5020080fe4134201bb027a813b409ca08b9005080a141e96088f000084894183600050498822dc12d6012d002c82a3c044608b10015814ac0a3e0683058a81dbc0eda0181046280c0c1eee0a9309158286c0ce615cf091d80054014e0dbb0004823040c0e055700468031405de0dc5087c40236134203f704678088c0802032701628039c03920095018f82664011a0d95020484062014f040101fb80fe4044603f104688005c037604f50272822e409da08b704b582244114a028507a58223c00020c1b04d080284244a000504678008415ea005900158147c162a08c50341806042456001503b683ddc15260673029583b6c025a0a8f005380b1401ea01c9015d8182c012a121304cc8264c18f6075300a2c39ec118d009581f882344044603f901fb80c4c05d602ef06aa805fa011b099904c08365417c60a07091f40056014209a1045280a141e96088f044883644002a12f50053400ae0042040101fb80fe407e208d1000b82684037604f5027681394117200a1045280a141e96088f00008489411220c1b0002822dc12d60059046780ffc0446002b044f83644014e032700658039c01ea010b00e48442c2262008d004a82314044a0227018180512005703f7046780fc411a203ff069582294002e0891001082bd4080203f904d0806ec09ea04ed0272822e40142028507a58223c00021225060d80014126208b704b580164151e0223053d814c42432050706838421415de062f05498230c118e077104e68059c0086030308518072c039a10ad006b803741b2200090204825f4206606f3073c40086080203f701fc80fc411a2001704d0806ec09ea04ed0272822e4014208a5014283d2c111e0001091282244183600050498822dc12d6012d002c8233c07fe0223045f800840dde072703948231c008611cf00158191c14420a2704618273419320167007580724215a126306c88002411820ea7044f807ae14f604208015c0164002e03f7046782a3c07e208d1011180fe4080208a5014283d2c111e0891045f822c425ae01ef044f83644014e00cb00f5800ac1186009f0506847b203df04770502847b2004300a104d08233c151e08a5014283d2c111e0891045f822c403c208c304e6807bc1b220dbb00048227c11820a7b023b832e4213a0d2b029882314004209f904fd8486405fe00d701948072c063e00eb017784b5c16e2024b83ab8329a03df08cf00f08230c139a096b005082684151e02850447822fc116200a700658072401d612d70646829ac03d6004508f6811dc08f6110a80f5c24c418620e8d00b382304118e069d00f4c184c1b8901e18569805f60c8e0dc28002c22dc12d608cf054782244114a0991049c82534126a08c3005382b4c01ea0e7903798370c00070647066f40006037604ed045b825ac09ca08b90050813d4025a09a1002c8005c07ee08cf054780fc411a2022301fc81004114a028507a58223c112208bf0458824bc183a024b02958147c05ca122b0241811dc15ea0b1503b781db4118a030307bb8006c0002017d0001824fc000a08c100f080b4403d201eb00f780314062602ef017d81cdc1b8a0cfd00bf81b94118e08c304bf8365c199e0be30464838f41ee102fb83948188c1e620b7080bfc2304119e0891045f8229411620dc5067e8231c11860ccf013982324160a066102aa8193425ad017d8111806ec025a04f50272822e409da08b704b58092c134200a10172848ac0a3e040101f88234400b208a501fb8233c002e0891023b82bd4162a076f018181db41eee000104628006c0906052b014283d2c111e092f060e80fe4117e08b100638039c039201e900f0805fc02fa01710464823041aaa060707b880bec060a0999078b836540e4e0cfc8182c3554118203f1046880fdc119e022301fc82244117e08a504588484c05de0dc5067e8231c1fee08c2817dc0c0c014209a104ca825fc2be2121305f180bbc19c206cd09b640006118a001b0050826840002041b020c8031c019601e9001880784132a017f00be805c4242608c9046080bce0c0e0b2e8172c2294050a0f4b044782244113e009f00008031c055b00cb08844092e112208a5014283d2c111e092f060e806ec09da08b704b581394117204f5009682684002e03f7046782a3c07e208d101ff8088c08020d2b01568032c01ea02e501258297c14ba0a7b075e8550c113e06f308f6800040016002d021b826441cf1024b800b806ec025a04f50272822e409da08b704b580fdc119e03f1046880ffc1a5602ad00738032c014209a105478088c08020531090c8092c113e0001000580b2e1a1e002c8125c22c4112203f7046780fc411a203ff069582a3c117e02e5096b82a8c0802053108298141c09ca08b9090c82a94002e01bb0096813d409da08b704b580ab4034e00e704998028423d608a5014283d2c111e092f060e8268400b20223050180bcc118e02fb046180b2c04e6000b012580c0c1ac102fb854782b4c210a0a6d04f5847b205e706ef065b810d423d902e5800b806ec025a04f50272822e409da08b704b580fdc119e03f1046880ffc1a5602ad00e48069c01ce00a104d080164151e0223020082244114a0edb016f80a9413320a5f0532829ac15a6053104618141c020602e5046381914196d02e5846180fdc119e0a8f020080ffc0a620edb01f880b9411a1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x59000b80fdc119e0a8f01f88234407f20401045280a141e96088f044880054116e06f1078a81ccc05de057b0460836ec0186097104b68131c183a0433021c82bd419be0b71056982b441db6067d032682a4c00430cf3035d40056014203f1046880ffc080203f7046782a3c00020b5104d080164002e022301fc82294050a0f4b044782244117e) (ReplayFast.packedGroup 1 0xae183a08b707e081bc41e2a04c7046381ccc05de0433012c815ec19be08c1095782b4c118500158050800041342))))
def a18 : List (Nat × Nat) := [(0,0x1f20f006082e4130081038818405e018), (1,0x7f83f41f20f4076037419a0bc04f024811407c), (2,0x6a03300e806c02e01600aa0500268030012005), (4,0x8003fc1fa0f6073833c18209e04e024811407e), (10,0x12807c83c01820a804c02040e206101b80bc052018), (16,0x4001fe0fa07803a41c80de06402a00fc068), (21,0x5540a404001fe0fd07c83d81820bc05c029013c09804902280f8078038818406802900c002800e004), (162,0x9a03f41f20f506a02d013003c01c00d4030005), (190,0x7e83e41e80ec066830413a07c), (240,0x3f41f20f4066830413a07c), (244,0x7f83f41f20f60740354192078), (245,0x3041400910470230110010), (247,0x1b80c105e0274128091), (293,0x7f83ec1ec0e8073831817e0a6), (342,0xaa812904802280a002f0100044014008), (357,0x97044015c09002800f806002f013004401c008), (377,0xf906b83401920c604401c40d2029)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1501f88234407fe03f7046782a3c000208b506bc806ec09da08b704b581394117209a5027a804b414e2040105e08144400b20017011182294050a0f4b044782244117e08b1096b81b340ede0769057a811dc08f60a1f044f802fc01560b0b06538003c1672059f08e6402ae111e08a5014283d2c1122089f06c8822fc116200ab024c8031c13be0c1b00658069c1c660d6906cd8230c128208c5059a8199c0a7a05490464823040482019a805fc223c114a028507a582244113e0d9104d2822d414ae0ad3025f8230c01561363074d40056000208b5053880fc411a203ff01fb8233c151e0d79020082f040a220059000b82244117e08a5045881c9c017e00c9096b800541b8500c9876d828840d060af5066f81db415a60ccc805fc0fc411a203ff01fb8233c151e0001045a835e4037602ef0276822dc12d604e5045c8269409ea012d020082f040a220059000b8088c114a028507a58223c112208bf045883cbc118609cd005f83b6c14420af5058a81dbc118a0301018f80c9c00320e9d0061c52f4018900bf853881444151e12d7073e8005615720ab506a94000600b2001701fb8233c151e03f1046880ffc07f204010448822fc114a08b100008005411660a75029983c6c0a0e00bf037781cd4196e069f051084b5a017f03f104688000407ee08cf054780ffc080200150459829d40a660507078d8268400b20017011180fe4117a08af044782244117e08a504588231c017e12d7076d828841bbe068300bf8060411860b1f04e68030c0d6e06b5018f823040656032d01298057421460fc708104030e118608c70459829d4114a028507a58223c11220f15039a81cbc095208b703798096412e20a3f0168402fe002a08b3053a8000413420059000b80fdc119e03f9020082244117e08a5045881a7c1e2a072f045b8028c163e089f0015c0ffc07e208d101fb8233c151e08b3053a83c6c0d0e08b10452822fc112200a3058f8060414420b7b04608100416a20533028382a8c243a0223004f800ac114a028507a58223c112208c30052c2734286500a3825482e34147e10988015c141c11660a75046782a3c114a028507a58223c112208b1056984214141a0a6d03a8811dc12e20a3f03ab8307421321087065382e340aca08c0800ac000413420059000b80fdc119e0a8f01f88234407fe022301fc81004114a028507a58223c112208bf0458800541172050d063583c6414be0a5d052c829ec14ea089f005283644013e092f005184424183a02c100658068c005600c3017580bbc1182072f0a7f818640c46060704638060411920a21050e84b5c017e08c3029e832940ad20588805fc234404e60ccf015d82314017b0f77058b4005607e208d101ff8100407ee08cf05478000416a209a1002c8088c07f208a5014283d2c111e0891045f822c401420015053a814cc1e361091005e8058c08ee0a2100658038c01e601a3044f84b5c00560d91034f83c540e6a08b7037981bbc022208c7006480c3c1ac200dd0005825f4051900bd81f882344000203f7046782a3c07fe0401000a829d40a660507000b82244114a10c5020080fc407ee08cf000b8016402fe08b1000a82294117e089101ff8234400020a8f053a83c6c07f20af5008180604163e0533028384214118609cd08488028416a209a1011180a141e96088f0463809cc0216032b00d4806ac039e031f006e8427c05d602ef005f802f412fa097f060e823041e2a0735058e822dc039706f301124042e002e03f104688000407ee08cf054780ffc08020015053a814cc0a0e0891045284214118608c701398016402fe0f1b0458822fc07f20af5008180604139a0b51011180a141e96088f00158042c0e6a072f0046809641e2a06f3045b808f4039602d1860e8010c129a0167000282c6203970b1f053a8268412620a03051f80b44244a0ca500e58159c1b0e0d608168c2c7c14ea093104ed8280c147e1225025883294216e056707c580024083e02c586c38476a047b004708eb408961bde0e79060e8011c03270a030693405fe11a20891045280bfc0606022704624042e114a028507a58223c112206b7035a823041b760ec28081c1a1c0d0606790925833cc25ad0015805080fc411a203ff020080fdc119e0a8f000082d4413420059000b8088c07f20891045280054064e00cb0073803d4034e01c900158040c24960733017781bcc0dde06f10463822dc0222017f00c983c0404490103800080054034e002b00e48042c01ea00e7006580b14064e00a101f88234407fe040101fb8233c151e0b5104d080164002e022301fc82294050a0f4b0447802340af6061903118181c0c260f15039a82324118e08b7037980444044a08c300bf80c3c05ae02e1011e8058c160e0b57006e829ec12fa01030146c37bc2449023d84d080fc411a203ff020080fdc119e0a8f05a8802841ffa08c3013982734116e01110111822f4115e10db0448822fc114a08b10168814cc1e320f1b08488341c0302023d04b0848ac125a02bb014683a8a05a308c3046782294050a0f4b04478224414be0a7b0aa18040c04cb10a3091240896119e0a8f05a882244114a019308428141c1b8e0533053d80602032708b7046380284151e08a5014283d2c111e064700b18283423da0b0705ab8011c14f611cf073c8227c1262097d0a59405fe000209a1002c8005c07e208d101fb8233c07fe0223020082294050a0f4b044782244118609cd013980c7c05fe030304628089c02c60b57053d8227c0206094b07fa8489202c708a5014283d2c111e0891023b811ec113e00a786c884422011b0059000b80fdc119e0a8f011180fc4080208a5014283d2c111e0891046080bac1b76026500ca8064c011a08c70797817fc118608c9004ac057c2835008d84608064c11a208a5014283d2c111e089100b08058c29ee0ec3060e8231411860ad3050582cd40c8e0ddf057a8141c1629002b802c8005c07ee08cf054780fc411a203f9020082294050a0f4b04478224412e2096d04b5800ac2449) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xab06c883cdc194e00cb02c88366c1189000181fb8233c151e03f1046880ffc07f208a5014283d2c111e0891002c80004116a0d7900dd804b409ca04f504d2822e4002a001706e28184c1182008d00d38498a002f03f7046782a3c080203ff01f882344000208b505e08144400b200170448822fc114a08b10463802fc144200c9057a832d2017f) (ReplayFast.packedGroup 1 0xac35e427ea01bb00968139409ea04ed037781bb40dca0721039380b64117208b7046383f3c29ce0f21057a81d1c12d60477023d8287c113e))))
def a19 : List (Nat × Nat) := [(0,0x7c83c018209804081c40c2018), (10,0x55408003fc1fa0f907883b81d80c206082f81780b0057828814209e04c024811407e03e01a00c205002000c003000a), (21,0xf6074039c1b20c105c027813008103881840aa03501800a0030011), (74,0x15500ae04d024811c08a00a), (81,0x1d00e705c02c01520a20490228110028), (82,0x5540660240114071030815409a049018008002200a), (83,0xaa811004802280a002f014808002200a), (94,0x10007f83e41ce0cf05f01f80c205f), (97,0x15502500a803400e00600290120028012004), (177,0x110060828413a09802800bc052018), (201,0x1880a904a0244110085), (229,0xaa813407e83e41ea0c405a02a412208a044015407803801b80d404800a), (274,0x2aa04d01880b4054824411408803a015407803801b80d404800a), (286,0x35016809c04c02540aa035), (306,0xaa814c06e83300d80550280134014006), (326,0xaa813405a01d00aa03c01c00d4014006), (354,0x6803381600ae04f024411e08c044021805e007)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x42f00b481792037f042f02778185422860d63037b827fc02d310070685401ae247a0919048f809e413a6084904a68001c03fe08990455845fc1e96089704978306c1262006b048e803b4039a153100df82454254a016880e6c0814041e090f031084a3200d7123d048c809e4129a000700ff824c404ce006b048a800e406760b188035c48f4123203f50133809e41092094d000382264121a08d9045582cf403fe093108bf83d2c112e020301678410c00d602b5067b840dc041a020f00e68244a0407027904e982264121a08d9045582cf41a3601bf048980834040a020f00e6c246c121e08a303578350a02d308e90277828f4085e123d048c82264121a08d9045582cf410ae0617077181bdc1dc20a5b05408210401da073109598134402470f59091a403b6123e06b7035a81ab4121e091b01318409c134a03f708a040156122a123d048c8247c04f209d3042482534000e08990455845fc1e96089704978306c12621239002a8410c230601bf048e80834040a020f030b8246c121e06af094640156122a123d048c8247c04f2094d044c8243411b208ab059e845fc1e96089704978306c1086015f00b48243c0c2a00550481803b4059203ad076b824740d6a0bc902b5843b4122e084b048980a24049202bb015e849540132085d01fb80f9c26d600f186588249a01db08990455845fc1e96089704978306c1206043d0273824c41f42090f030a8247c13720123091c848f41232027904e982124121a08d9059e803b401e2114704208247409b606b506a481c340e26056b0876821740f0e091704258244c265e0289012484854057a009904d1840fa00ab09150487818541086091f04dc848e4247a0919013c82264121a08d9045582cf4039a0e7908a38214c123a06b5027d8450c1792056b087681cb40e620845048b8212c1226085d042a8015405120249059f40736122a090f030a8210c247a0919048f809e413a60849044c8243411b208ab059e8235c121601cd011f80eb41dae091d035a8450c1792056b087682114122e084b04898015405120249011c807041b72023304268275c23ba01b101ac831820137094d001b824c402ce0c3906364025e254e090e8018c29fc105a06ad057d8209c1352139b025584aec105204e9041a813c41d9a105508f48569413ba093304ed827e413fa0097044b824641222117f07d08244c290a0f4b01018026c1c961225001b8252400620085075983a1410760bb5048b4025e14fe082d035682bec0ef209a9004b857341c4e0909080e83db4163606390a4280b7616d60b70816cc123425a9000181fc80004119902d7854781ddc1a0e009c816ac263c131200c189fb80302048b0245088240b4e0ee606a7034f8494c19660b1b038e8338205a3074103a18339a059b0f85046540a960cda0da08140c2ae423c502598335819841e21025383368198c1e21024182c58230a04470a8b0276814da043f0a7102508129c1b8e0537043183b7a0257122300958371a043b060d079c400b62262002d00078382a039f0b0305bc83a240ed501c9855582abc14d901ab84b584fdc16a901a98a7b8187c04b6073280d3c016c1835009f85cb84dca013b009d004f814c20337055702ac8514c1835017f86fa82d9c091a09df029f810e40bd1016d846584134245208b280b1c05b415d6103108818522202bb099704db82d4200b7005b08e8404e614de0e29024682f62023f06cf036480c8202230a9108cc4043e20ae063104e98230a021b021d010f849840206041e8085c351c204a01038510837e2000303ff0000822ea01eb0d3301664007e0282001f006a403ce126200450075c25bc185900e784e68252c1df900e384978361c01bb0a03060e4035e05aa02f7057c4035601aa0979006b4032e0272099d006b403260dee143a8063c13fc023e010f0062c09a4117100bf84da83644023e14de8055c2b1c243900a1824184d92005702d7017083ba2002f08bd0457822fc1162092b06028300c181a001704aa8256412ae10b9086b4005e117a08af086d822fc11620c09049482eb418160bff05fd82fd4184a10d704a88254c1d450015835584a8200030891045280fdc07e208cf046882a3c00020a7d056680b74002e001504638430c18e900178000829f405ba031901f88234407ee08cf01ff8088c0802089104528005c0e420cbb008680a02002f0acd054784fd40ea6075506f34005607fe03f1046880fdc119e0a8f000080234117208a504488100414fa02dd002380054197601bb0096813d4002d001581ff80fc411a203f7046782a3c0002008d045c8229411220401053e80b74008e08b7018c82b3407f208bf045884fd40dda06e5065180054037608b3029981ab400b2072f023b82884113e002b096b4023614fa04e506ab40056114a0891020080fdc07fe08cf01f88234400020a7d016e8011c116e096b0458822fc159a0a8f09fa81bb40dca0ca3011180c5c06320015045a80a141e96088f005080444002e04f502998016402c6047700658469c113d00478566829f4151e06f109fa83b02002f040101fb80fc4044603ff000080c5c06320a7d016e80054116a00a1046782b34062208d10448822fc114a08b1045b825ac018a00cb0073803d4039200170a778145401ba097d002c8011c02c60cba8023c22941122040101fb80fc4119e08d1000082b3414fa02dd0458822fc29de0059045b82a3c050a0f4b04478147c011a0dc30379837bc1cf20c1d002384dba011b008d020080fdc07e2022301ff80004062e0319053e80b74002a08b5046782b34062a08d1045280a141e96088f076d803ac0e8e02a5091240236080203f701f88088c07fe0001018b80c6414fa02dd000a822d4119e0acd018a82a3c11a208a5014283d2c111e0751071f80b7c01d61224802cc2bd41a0e1543054981dc2002f08cf056682a3c11a20891045f8229411620de709fa8058c0dda06e5057a83e62002b08cf0566829f4151e08d1045280a141e96088f0448822fc116206c70288800541781) (ReplayFast.packedGroup 3 0x4b853c807fc1132090d046c822ac167a0b69070e82474245a06af08878243a00730273049882734041a1530801bc00dc0072114d048a4001e1092094d091e82464000e089904868236411560b3d00ff845fc1e96089704978306c123e09d3013c801ac10860167049d8057c122a00550487823a40c2a04ef0217806fc123a026701fa8012c0ae6056f0425848b40af2091b04d283a842676038d092a8419c22ae0ed88025c247c247a0919048e80fd404ce0131048a810bc09de0615013c8274c1092089904868236411560b3d044b8154413fe055704898119c122e01f3004080ad4201202c3016780e2c0766007f00e08012c0362016904298345c21d2036f05a3826cc13760347042c840d202d3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x127d048e813ec0d5a077b00e683a040e5a0913031081824237e090e8035c2264112e08ab08bf83d2c1b1e123d048c8245403fe0849001c8246c159a003704a68095c02ce0931013982c6410a60c3504978306c10b608e90548828f409de04c709488109c10820c7903ba8012c0ef609210246802dc1f420493048e823840232034d002ac050c020d) (ReplayFast.packedGroup 0 0xd70b19061d8214c0072091b053c82b3400d6))))
def a20 : List (Nat × Nat) := [(0,0x9804081c40c2018), (3,0xfc06002a413204d02000a4032005), (10,0x8003e41ec0f40788354192078), (11,0x6ee06d0270130018), (15,0x9702b80dc04f01b80bc04c01f), (21,0x1c0c0fe07d03d81c40d2029), (22,0x15502200ee07682f815e090045014009e0300088030014008), (24,0xa003fc1f20f1075039819c0c205702a414809104401c40c004c017806402200e), (27,0x7e8300152099020006402a005), (28,0x2aa0330114071030815409a02400c8028010005), (35,0x8003fc1fa0f9078830416a09e04902280f8040), (37,0xf106002d41520a604c81840b004d0200050010005), (42,0x13605b01fc0ec03801b80c805e026), (44,0x2000ff07e83d81dc0ec06082fc13c09c04902280fc07c), (45,0x2d813c09804b821806e007), (53,0x55407e83501980c0054826411408704201840b805802a813408804001480900320140060028010005), (70,0x3fc1f20f106082f016e040), (75,0xf9074038418c0c00488220090040), (77,0x16807d02a81340700350120064010005), (78,0x80030417c0bc0580184042011), (79,0x8003fc1fa0ea07303901bc0d706102bc14407e), (80,0xafc0f907883a01c20c104882200e0010), (85,0x7782e815c0ab), (95,0x2aa030012008a040018409a04101a80a402200a), (96,0x9402a00d003801800a4048007), (98,0x3c41920b804c00d8050018), (99,0xf9078832415209802080e406a018), (100,0x7c83c41ae0d505c02dc16a078), (101,0x9702b80fe06e02080bc04c00e), (106,0x4b815c06e01f00bc04c00e), (107,0xb802000e206c033814009202f), (110,0xaa80910468228014004), (113,0xaa80d00580244114088017803c014007), (115,0x53019807102e0134088011), (117,0xb8821008803500a0030010005), (118,0x7e03e41d20cc06002a40c204402000a4032008), (120,0x2000f907803a01b00b704c81f80f0070), (121,0x5c412a04401a8030010005), (122,0x2d4830814405a02100e804401e), (129,0x3801ba0c0050826011e020), (133,0x3c41c00dd06683001600980488220040010), (134,0x7003741800b004c024411808803881840a2020), (135,0x2f80e106e835413008003e81d0078018), (136,0x2000fd07783b01cc0dc06102d414407c), (143,0x170077833c15e08003881b00d0030), (145,0xf705d02e016c0b50598250068032), (149,0x80030417c0a805001e4072029), (156,0xbe05c02bc15208e044021c05c028), (174,0x4001fe0c105c02bc0fa03d), (177,0x155029c14806703200f206e03401840b0057028013c09200a), (180,0x1f80f407003601aa0cc06202e016a09904b02200b8054), (182,0xf007482600d2018), (191,0xea07303601aa0d206483081820b505782a414409204502200a8028), (205,0x5540a7035c19c0c906382280dc05e028013c02200a), (211,0x55405b0278130097045021806e00a), (212,0x2aa05202000f907b03d01c20c805c01a00aa0500278124014008), (213,0x12805401e40d003801a80c0052007), (223,0x7e03e41c00d506603241880b5054826411008702e0150090045), (228,0x1d20e505e02c015408c), (230,0xf90740300132087030814409a040), (231,0x4001fe0ee07303901bc0c205f02bc14409e04e024811407e), (257,0xa603541980c005482640fa061026811008000c), (270,0x3fc1c20d50668324140060), (271,0x10007703a41820be05782a4140029), (273,0x4001f20c105f02d41600a0), (288,0x7603701940c404c0230098018), (290,0x38019008003401840ae0500278124040008), (297,0x3fc1be0cf06082f412408a), (300,0x3fc1be0d706082f412408a), (320,0x1d20b6054029c10c026), (338,0x3fc19e0be053828013e087), (358,0x17007802600fa0680280104060018), (360,0x7f83ec1f20f1074830814407b), (361,0x7f83f41f20e906e030815e0a905101f80f803f), (362,0x4a015006d03400e0052007), (363,0x3fc1fa0da06082c01380920450184042011), (364,0x1fe0e805802bc15208e044021c05c028), (366,0x4001fe0fd07a03841b80a1049024411407c)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xacf002284aa4008609150318811a414f211b3049082474247a12f1083d8225c113208ab07a58383c183a094900ff8243411b20b3d00c6809340696003f049d80594030a10e100fc8240c022601f307ca81df40f0a110d048f407e609ce0ca0801fc24641236091105db8247412260acf053c846cc1242046900c680d2c049a123d097883dac121a08d9045582264167a003f048183e8424da04e7065f81acc095e055d00cb843f40706059306bf81e140dbd003f848c8246c12220bb7048e8244c159e0a7908d98248408d2018d01a5809340c6204750236848f425e20f6b04868236411560899059e8044c03e60f95001f81df40f0a0a0102ae8247c1bf6038300cb848b40dc2117d0255407ce123609110567829e42366092105db82474121a08d9033b8197c15d20da5036f81acc11c2121702cb8050c0b1a0af7053380f8c24be091e801fc24740226092101a58244c123208990455845fc1e960897060e807fc121a08d9046b8242c1afa05b107ca8485c0d92057d03be81e1411c2091f00a1837ec07c20c3701e4800fc052e029b086e8301c20060c2880c6c2484123a0f6b04868236411560899059e8245c0ca6043f02ad83fe41be2006b065f8426419090161810c808541232091b010482444176e091d053c82b3c0436090d046c822ac11320b3d09168063424fd0043848d829e423660921048e848f425e2107b044b822641156117f07a58383c183a094900ff83dac121a08d9059e8096c00860161061d830f4186e01b100f9848b424fd01f3844c822ac22fe0f4b044b8307402c20043048e8096c03fe0f6b048682364167a019702ae832fc1206011301a68470a0363041107b38049e133e08e08022c45fc1ed60195090a807ec12260215048c8086c0432091b010482444159e0a7908d982484176e091d091e84bc420f60897044c822ac1e960e0f060e825240f3e01ff094f807cc03f201b1048a8010c02c2033f061b83eac0c7a0bef048b80d2c1eaa11c303c28049c1f2a06df02d1801120363091104898246412360bb7048e807e4159e0a7908d982484247a12f1083d822641156117f07a58225c183a01ff07b58243411b20b3d03088483c259201b109048432c123e00450481826e4067a09f70089845e41276127880fcc2464049a025b048b8483c12290045848c8246c12220bb7048e848f425e2107b044c822ac22fe0f4b044b8307403fe0f6b0022824ec02c20915030884b2420d21209048f81e141206011308864011612260919048d82444159e0a7908d982484176e091d091e84bc420f608990455845fc1e960897060e807fc1ed607d7048682364167a07d10022830ec186e019702ae832fc1206011301a68470c06d6091503c2841a2008b07f503d481e6c100a07af048982464123609110567829e423660921040e848f420f607c105db82474102a12f103da85834101207e103ee81f9c1002090d046c822ac11320b3d03cb81f3c0086004503f6824540f460611090784b240c621069090484d8408ca07f3048b8432c1036091f03fd81a440f0a07c50481813f4088209fd04ff8322c067a0f73032f8207c06d60c9503e381e940f6607d5040581ff40712023700fc81b5c0b5e0f3d02c0815fc028607d906c481f2c0f1a020d82ed81faa03f30a79056781b8422ba04aa80f9c45fc1ed60195090a807ec12260215048c8086c0432091b010482444159e0a7908d982484176e091d091e84bc4112e0899045583d2c1c1e0c1d04a4807fc121a08d9059e848b4031a0185036e83d7c0dc2126d093f81e1411c21217048180f84186e014301a68010c07920915032f81844038306310348406c6123a091900ff84b2420d2129b048f406561132090d046c822ac167a0a7700b88246408fe01950489807e403f601a3894c8246a032b0171048c8243411b2089904558375c1df202090488405c6042a01f708158059e080e091280afc2264121a08d9045582cf41f1e01318920824520233090f00ca8065c040a054904884006e1156117f07a58225c113200e3000d802ee0b860912804cc48541346021506e08021624b2008180d1826341f01006b848b84a3c15ba05f68028c243c113208ab08bf83d2c112e092f060e8244c02e211b7000d80a3c1f59003d848a82444007a090f044c822ac22fe0f4b044b824bc183a0a3f0499848f41232025706c78243411b20b3d00358212c0b9205b7090a8244c013209a300b88465420e60e110178802ec1f1e137708c38247408b20457048180144231e048b06a88245c11c209210a4e8217420e1006b848882b3c10a20a79048a800f4121e08990455845fc1e96089704978307414160a3f0499848f41232090d046c82cf40dba06e1066982174109e092100358020408a6045b022a811741aca11c7071a83e3c157e054700428228c083e046b041183614096a11db035f8168c0b3605a105548163404ee01190a718245c0e32128e808cc23841336085d091e80b1c076600db04c0825dc12fa0a6d03a48247c2396039d042b81c1c10a607308042c2afc10a20a79001e8243c1266123d048c8095c113208ab08bf83d2c112e0d8f048682364104a09a3010a841cc12261063035f8238423d20aa9088483ee40582008504a282cb424b6091f08f8823a200d709110567829e410a206dd042e82454007a090f044c822ac22fe0f4b044b824bc183a0a3f0499848f41232025706c78243411b20b3d0a308500c0132082504d1801ac1086107304898418c11c2110907dc83dd40582008504a280bc4165a125b048e8041e123e00b78676823a200d7091105678243c113208ab08bf83d2c112e092f060e8282c122a0919085a8162404ee0d5907df81dec2505003d844c822ac22fe0f4b044b824bc183a0933048682364167a0847068183a7c0a7a0459022a800f424a2091b035782e2a000f006b0003401fe03fe0949004c820941346021509ee8432200d708990455845fc1e96089704978306c006e01ff0498848f412320915012b8363c129a084901398059c00d5) (ReplayFast.packedGroup 2 0x11b304908011425520043048a800fc13f209f700d880dd402c2018d019e80f8c030a0f5504818245c24da04e700fc81a940d361101087e4063612360911056782464121a08d9048f81df422b2119a80c2c0f8c21dd01658571817940bda057f01a18323c21e1003f88bf83dac032a1215010482444042a0919094f8086c043201fb04898246c176e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x6de801fc4a7c1156117f07a58243411b20899059e8225c1ed60c1d00ca8485412920215010d8082403f6021907078246412220913048d848f4176e0acf053c84bc4123a) (ReplayFast.packedGroup 0 0x21c1a040b26))))
def a21 : List (Nat × Nat) := [(3,0xd406002a413204d02000a4032005), (13,0xf106002c012208802000bc01e007), (30,0x3c41d00d406002a413204c02000a4032007), (31,0x3001520990420144092040), (33,0x3c41d80e106e834019e0cb06382c0142070), (40,0xce06403000fe06e03401840aa05002000bc052007), (53,0x7983781b00c606002580ac040), (63,0x2bf02a4132087030815409202900c8044010005), (64,0xa482400a00300128080022007), (66,0x52412006802800e00600290100044010007), (76,0x2bf0320120068030815c0920380148080010007), (91,0x3f41f20c004c8214080034), (93,0x1e20d1060024409c040), (131,0x3e418009904281f0080034), (140,0x5201900c506002140d006102c0118080008), (147,0xc00570100062011), (152,0xc00548264122088042815008a040), (175,0xc00548264128091042812408a040), (178,0x1f00e607203701b00d5068033c19a0c406102d014409403c8150098035), (179,0x180091047821c09c040), (184,0xc005802441100870308144092040), (194,0xbc03e00fe07d03c81a006e035), (209,0x6002801100700288124080010), (216,0x2200cf060023c10e0400100044018008), (224,0x7083781b00d50680334140060), (252,0x5b82c01520a404c822010e028), (262,0xe983cc1aa053)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x2870a4d404161156117f07a58225c007e09310912802cc1232090d046c82264167a0215094b8238403ee091301028244425a6001d01098246c25320a2b07128245411460a7705678282c042e11f700cf828fc253e0903005780414123e0ce9081d82484151201430536825dc027606ad0359824741996034d00a080dfc06f6037d01c18037c1306098504cd841ec25e2033f00898420c044a093d04a2804620283034d08bd835fc0237011b0978404ee120608e1048d833a4124201430455845fc1e960897049884894015e0a770a708521c19b6121701198247401aa02f101a68046c06f6117a8082c240c01660919010a8243411b208ab044c82cf40426091b094c845fc03ee091301028244425a60a2b0451829dc159e003f05058085c23ee0f4b044b824c4244a0a3f00208538419a6148709328166c231e058d03a58472a008300b3048c8243411b208ab044c82cf4007e0205048883894122a0275010a84a5c11c2117f07a58225c1262122500578084c12361299092a807dc122612d3000e828ac11460a7705678282c042e11f700cf828fc253e06ad035982474067603f5080080e2c06f6038301c380edc057201e500828248419861093083682d1c0a9209bf0116808ac13b2013d006f8036c0282013b04e28351407260f4901508010402ea12f106dd80462027b098107c340416028600d5090b80eec0dbe0b4703a6829b412ee00df04c282624074900b384868236411560899059e802cc12360207010c8244401d310150451402ce247a12f10455845fc1e960897001f824c4244a129f04868236411320b3d046b8242c14f205cf08c080854041201fb010c8383c1222091305db8389414160acf048e824542366025b019f82484031a09b901f1802cc1206011301a6837ec06fe037b01c180edc032a0bdf010d808cc0dc206a50359808dc032e11bb04a38251402f210830082804f4028e00e908c58273c20b50237848e8243411b208ab044c82cf41c4a0915012d848f425e2107b07c781524085a127b0956408ce12060a79051f8276c0dae06c9036183f640955021b88d9824841b4a06df04708485c0017000b0107c02bc03e70143006a40656159e063903be816341f4e0f9480c6c243411b2089904558247c0c72077d08dc8466c02c3117307ca402ce121a08d9045582264167a003f08c0845fc1e96089704988489414f2123d051f8324411c2000b04cf8139c095e00b3093681acc03f6091302e780864041209110567846cc12420bb7048e84bc41c4a0915019f8096c14160e0f010a84a7c137203e3002180dd406f6038301db83df41302097704bf829b4008a016101ce81d342372117307ce405861156117f07a58225c12621225031e849ec17de054907b78245a008b12a907d14010e14f209110567846cc12420bb7048e80f8c1132090d091e8236411560b3d093681acc09ce12f1071282454067e0a0b05e3838541afe0917090f8194c0c0a11a90221817cc1b9609ed02c48010c0b1d) (ReplayFast.packedGroup 3 0x8e100fb8244c040a091109698007411460a7705678282c1c4a019f010b802bc008214e106698521c2706086f0490821b40b36003d00a1803540b1a058f016380dec10d609ed015c80a2c122e0e77048e80bc402810041805982464121a08d9045582264167a0215094b8238422fe0f4b044b800fc1262122500578242c11ae08a3010b847dc0426091b094c807dc12260205048884b4c145610df05f982fe4182e0c0b05d6824a424aa001d07128245414ee0acf05058067c147e06a5034d81ab40d660041048e8247c19d2103b04908332c14320a8900a18050414da038b01bd80df412ee0a4d006a8037c0612030704c1826141312099b083d84bc4067e011301128152418a60c190496830240233))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xf5b0536823a412ee0125019f8036c0083037b01b440076020a04e7005982464042a090d046c822ac11320b3d01098246c2532125508bf83d2c112e003f049884894252e) (ReplayFast.packedGroup 0 0xaf81f9823841336091d08e580bc40e92))))
def a22 : List (Nat × Nat) := [(5,0x9702b80fe06e01b80bc022007), (14,0x3001520990288124080037), (32,0x9783e010007903a01a00b0038), (33,0x5e01e20e1068033c1800b7054826410a07d0380160098040), (34,0x4401c20c005082640800300088038018008), (87,0x10107f03e01e60ec07003741800b805b82c015c0a404a02300fe06e03081600aa04902000a404c00e), (89,0x3841800a904c8144092040), (116,0x7083341800a904c8220080010), (130,0x30016c0a904c8144092040), (140,0x16007002000fe06102d81600aa020), (141,0x9903c80e406e034), (158,0x5f01f808003e81d00b802b), (160,0x5e01f009904001fc0f20680308160092037), (176,0x8003f41c20dc068033c17a09c04c8248114060), (198,0xf1070834019e0cd06002c013208503e01c00c0040), (202,0x7e83c41c20d0067833416009904601c00c004c), (249,0x9702b80fe06e01b80bc04c00e), (263,0x9702b80fe06e01b80bc01c007)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val) < 2852 ∧ newAt (outRef (0+i.val)) = (0+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val) < 2852 ∧ newAt (outRef (64+i.val)) = (64+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val) < 2852 ∧ newAt (outRef (128+i.val)) = (128+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val) < 2852 ∧ newAt (outRef (192+i.val)) = (192+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val) < 2852 ∧ newAt (outRef (256+i.val)) = (256+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 40, outRef (320+i.val) < 2852 ∧ newAt (outRef (320+i.val)) = (320+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeEq (i : Nat) (hi : i < 360) : outRef (i) < 2852 ∧ newAt (outRef (i)) = (i) := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val) < 360 → wantedMask (newAt (0+i.val)) = get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val) < 360 → wantedMask (newAt (64+i.val)) = get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val) < 360 → wantedMask (newAt (128+i.val)) = get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val) < 360 → wantedMask (newAt (192+i.val)) = get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val) < 360 → wantedMask (newAt (256+i.val)) = get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val) < 360 → wantedMask (newAt (320+i.val)) = get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val) < 360 → wantedMask (newAt (384+i.val)) = get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val) < 360 → wantedMask (newAt (448+i.val)) = get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val) < 360 → wantedMask (newAt (512+i.val)) = get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val) < 360 → wantedMask (newAt (576+i.val)) = get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val) < 360 → wantedMask (newAt (640+i.val)) = get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val) < 360 → wantedMask (newAt (704+i.val)) = get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val) < 360 → wantedMask (newAt (768+i.val)) = get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val) < 360 → wantedMask (newAt (832+i.val)) = get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val) < 360 → wantedMask (newAt (896+i.val)) = get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val) < 360 → wantedMask (newAt (960+i.val)) = get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val) < 360 → wantedMask (newAt (1024+i.val)) = get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val) < 360 → wantedMask (newAt (1088+i.val)) = get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val) < 360 → wantedMask (newAt (1152+i.val)) = get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val) < 360 → wantedMask (newAt (1216+i.val)) = get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val) < 360 → wantedMask (newAt (1280+i.val)) = get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val) < 360 → wantedMask (newAt (1344+i.val)) = get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val) < 360 → wantedMask (newAt (1408+i.val)) = get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val) < 360 → wantedMask (newAt (1472+i.val)) = get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val) < 360 → wantedMask (newAt (1536+i.val)) = get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val) < 360 → wantedMask (newAt (1600+i.val)) = get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val) < 360 → wantedMask (newAt (1664+i.val)) = get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val) < 360 → wantedMask (newAt (1728+i.val)) = get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val) < 360 → wantedMask (newAt (1792+i.val)) = get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val) < 360 → wantedMask (newAt (1856+i.val)) = get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val) < 360 → wantedMask (newAt (1920+i.val)) = get4 s23 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val) < 360 → wantedMask (newAt (1984+i.val)) = get4 s23 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val) < 360 → wantedMask (newAt (2048+i.val)) = get4 s23 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val) < 360 → wantedMask (newAt (2112+i.val)) = get4 s23 (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 64, newAt (2176+i.val) < 360 → wantedMask (newAt (2176+i.val)) = get4 s23 (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg35 : ∀ i : Fin 64, newAt (2240+i.val) < 360 → wantedMask (newAt (2240+i.val)) = get4 s23 (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg36 : ∀ i : Fin 64, newAt (2304+i.val) < 360 → wantedMask (newAt (2304+i.val)) = get4 s23 (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg37 : ∀ i : Fin 64, newAt (2368+i.val) < 360 → wantedMask (newAt (2368+i.val)) = get4 s23 (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg38 : ∀ i : Fin 64, newAt (2432+i.val) < 360 → wantedMask (newAt (2432+i.val)) = get4 s23 (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg39 : ∀ i : Fin 64, newAt (2496+i.val) < 360 → wantedMask (newAt (2496+i.val)) = get4 s23 (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg40 : ∀ i : Fin 64, newAt (2560+i.val) < 360 → wantedMask (newAt (2560+i.val)) = get4 s23 (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg41 : ∀ i : Fin 64, newAt (2624+i.val) < 360 → wantedMask (newAt (2624+i.val)) = get4 s23 (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg42 : ∀ i : Fin 64, newAt (2688+i.val) < 360 → wantedMask (newAt (2688+i.val)) = get4 s23 (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg43 : ∀ i : Fin 64, newAt (2752+i.val) < 360 → wantedMask (newAt (2752+i.val)) = get4 s23 (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg44 : ∀ i : Fin 36, newAt (2816+i.val) < 360 → wantedMask (newAt (2816+i.val)) = get4 s23 (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i < 2852) : newAt (i) < 360 → wantedMask (newAt (i)) = get4 s23 (i) := by
  by_cases hp0_22 : i < 1408
  · by_cases hp0_11 : i < 704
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
      · by_cases hp5_8 : i < 512
        · by_cases hp5_6 : i < 384
          · have h := newPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
          · by_cases hp6_7 : i < 448
            · have h := newPg6 ⟨i-384,by omega⟩
              rw [show 384+(i-384)=i by omega] at h
              exact h
            · have h := newPg7 ⟨i-448,by omega⟩
              rw [show 448+(i-448)=i by omega] at h
              exact h
        · by_cases hp8_9 : i < 576
          · have h := newPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
          · by_cases hp9_10 : i < 640
            · have h := newPg9 ⟨i-576,by omega⟩
              rw [show 576+(i-576)=i by omega] at h
              exact h
            · have h := newPg10 ⟨i-640,by omega⟩
              rw [show 640+(i-640)=i by omega] at h
              exact h
    · by_cases hp11_16 : i < 1024
      · by_cases hp11_13 : i < 832
        · by_cases hp11_12 : i < 768
          · have h := newPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
          · have h := newPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
        · by_cases hp13_14 : i < 896
          · have h := newPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
          · by_cases hp14_15 : i < 960
            · have h := newPg14 ⟨i-896,by omega⟩
              rw [show 896+(i-896)=i by omega] at h
              exact h
            · have h := newPg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
      · by_cases hp16_19 : i < 1216
        · by_cases hp16_17 : i < 1088
          · have h := newPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · by_cases hp17_18 : i < 1152
            · have h := newPg17 ⟨i-1088,by omega⟩
              rw [show 1088+(i-1088)=i by omega] at h
              exact h
            · have h := newPg18 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
        · by_cases hp19_20 : i < 1280
          · have h := newPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
          · by_cases hp20_21 : i < 1344
            · have h := newPg20 ⟨i-1280,by omega⟩
              rw [show 1280+(i-1280)=i by omega] at h
              exact h
            · have h := newPg21 ⟨i-1344,by omega⟩
              rw [show 1344+(i-1344)=i by omega] at h
              exact h
  · by_cases hp22_33 : i < 2112
    · by_cases hp22_27 : i < 1728
      · by_cases hp22_24 : i < 1536
        · by_cases hp22_23 : i < 1472
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
        · by_cases hp24_25 : i < 1600
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · by_cases hp25_26 : i < 1664
            · have h := newPg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
            · have h := newPg26 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
      · by_cases hp27_30 : i < 1920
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
        · by_cases hp30_31 : i < 1984
          · have h := newPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · by_cases hp31_32 : i < 2048
            · have h := newPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
            · have h := newPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
    · by_cases hp33_39 : i < 2496
      · by_cases hp33_36 : i < 2304
        · by_cases hp33_34 : i < 2176
          · have h := newPg33 ⟨i-2112,by omega⟩
            rw [show 2112+(i-2112)=i by omega] at h
            exact h
          · by_cases hp34_35 : i < 2240
            · have h := newPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
            · have h := newPg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
        · by_cases hp36_37 : i < 2368
          · have h := newPg36 ⟨i-2304,by omega⟩
            rw [show 2304+(i-2304)=i by omega] at h
            exact h
          · by_cases hp37_38 : i < 2432
            · have h := newPg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
            · have h := newPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
      · by_cases hp39_42 : i < 2688
        · by_cases hp39_40 : i < 2560
          · have h := newPg39 ⟨i-2496,by omega⟩
            rw [show 2496+(i-2496)=i by omega] at h
            exact h
          · by_cases hp40_41 : i < 2624
            · have h := newPg40 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h
            · have h := newPg41 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
        · by_cases hp42_43 : i < 2752
          · have h := newPg42 ⟨i-2688,by omega⟩
            rw [show 2688+(i-2688)=i by omega] at h
            exact h
          · by_cases hp43_44 : i < 2816
            · have h := newPg43 ⟨i-2752,by omega⟩
              rw [show 2752+(i-2752)=i by omega] at h
              exact h
            · have h := newPg44 ⟨i-2816,by omega⟩
              rw [show 2816+(i-2816)=i by omega] at h
              exact h
end C6SharedPacket
open Replay ReplayFast C6SharedPacket
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi
  by_cases he : i < 8586
  · exact h i he
  · have good := allReplay (seedInit f h)
    have q : i-8586 < 360 := by omega
    have rr := routeEq (i-8586) q
    have ne := newEq _ rr.1 (by rw [rr.2]; exact q)
    rw [rr.2] at ne
    change Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue) (i))
    rw [show i = 8586+(i-8586) by omega]
    change Replay.Sat f (wantedMask (i-8586))
    rw [ne]
    exact good _
