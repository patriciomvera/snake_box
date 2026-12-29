import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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



namespace C6NextNew
open Replay ReplayFast
def refAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x88c3fd0a1c28d0dc02840a3c3730a143ac0a3036f1b506cc1b006d31b2c6bf0618188063832e1b446cf1b286c51af86c91af433c1af03140130313050814c07cc12f057c20404d424e05201ea1b1c6c41aec1bd1ae8230020c22f08b86b901281bc01240760258098025c07901e0077 else (if page < 2 then 0x89c1c206dc1a1042009a01f003f1994664194c69c17305b6186c5911868540162454d16e853d16205321494524148844c113444e12046dd1b706db1b606d61b386c310e46da0f2c3cc0f3846a1b646c20ed83b90ee842a119c3381b5c6d51b486d01b346c81b186c109782600974408 else 0xe5030c0be82f906d41a5068c6f510043ed0fb03970e5835b0d603460d0c3200bf027009b0265099023e08f023b07781db06ac1a6125848f122c483120847a11e046f11b046b11a4468118445610f443010b842c10804120ffc3ea0ef43950e4c3870d4c33e0ce43170bc829a0988232)) else (if page < 5 then (if page < 4 then 0x120048d12286ed1bb06eb1ba46ea1ba06e71b986e51b906e31b886e1155c0e3199c0d215602d10b346b51abc6b11aa46a71a805921a6c68f1a34584196063f17ec58714f8527148c52613f44fb11d82ff0bf81c107001bf06b41ac097035209683c7096c351088833608743a90ccc1b6 else 0x173c58e17c8543180453a186042f166059710ac5be16fc52a17c452d158467319d0550181c61d127853901a86f2081800d0c1c116125c3be07700ed11606ef0cb0249156400b0a406ee14dc69a001000200181b40e983650d3432811b83c211d444b09201e8117041c100c0110fdc47e) else (if page < 6 then 0x1bcc414002004e105c3550d5834e0ca43a70d983c30fe0404101434f0ca842d0f103a80d9c4160c6831b1724123198c69f0cac3040cec24014ec52802505bb1474643191451f148061914d865b130468c0ad80910ef03d003b000e0b3840d0c2006f01443db03140f6016c089019c053 else 0x22c145020405a090833101cc3b4121810f044410c073c1d0078835d0d803610d703270d103220c0c211031804f0ad430609600d903800c401c033412bc183151c057102c6f00c081af01503160c5433d047c22111280750d0006e10cc0070bf46f114f040c115c1a9006c4130c041ae))) else (if page < 10 then (if page < 8 then 0x1540ee01641b20c345830bb02e401402d0190025908ac182032818402ac2cc091426804802730d2426f0c9023707a41d610541e4111440209dc24a0bdc2f8098c17d11d00ff06a806814d43e101700c202e81a8061c04b07e059b0cfc3181164170030c087000c09d0ae020b00680a2 else (if page < 9 then 0x2b02c5028c05603a460401a4374087808a023006008201b1017400a101c1390cc05cd07d425f04c41fa0ee03b511fc27109983f6110001503441810114392065c390069c54901601120b8c2ed0f34326110c31e09c834a077c26d074c3420d7c3470e8051c06884980f4c3d20454521 else 0x16403d506ec3e00f883e5017c47315180930838599163c253030004d0c0011e0b10254030438c08c40b318086df08906de024023f027049b007055606e8311021811d0b845b7002463e11c469e1a246a41bd02bb058433a15481be022000503ac49c042401703500d5031c0a502c00a6)) else (if page < 12 then (if page < 11 then 0x1180b5090c07e085001900500be03900f2029c04702b409507d80f1021064a12a03ef0a3820a0c4812111e408216045b5043824f0f182c9029065d05286e0079810b01080850e206060b4c4720c2c2e50ba02f10b9824109b81e000303b701f43c506905ce091044811244a10794247 else 0x15705a7177c5dc15bc5d417545e013f061318a064819706a806683f913f86aa18845ea17a411407503640c6432508f423a07101c90460110044c34811044a401940120b882e014fc15512543050c28455125049301900dc07d045406c027f0ecc0d30cd41c503c05b403403da05c807f) else (if page < 13 then 0x19b45f601ec03900f059e15b410304002940a5465717d05fd143467e19f466e172863b18f0659156803d19dc03a10743fe1a003fc0fe840914cc4f81a3858a19e469419f0690157855d157c6750664560040400118986471a8468617ac07a16b05c618c85f015985b119385e219785e5 else 0x1190630033840a0c744d312b01241a7468a0ec03ad0a90418110830f003c1fb0eec545116856e19bc22802e03cf12a82290b1822a053c68b195452f084c68219e84ad1614678178c55316c861014b854110005041a4c6ab146045d10384380e10385041c10617dc5f50fec406066c67f)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x108c462010c5191a5c666039c20901ac67605181a01a644251ab85c80d5c1360e0060c0fd04ff1394020085c1440c3813806cc15304f412b0b2805e072823807440710dd83f50f5c3f300b031002000aa0120169023818b00a818a106401e0f200df14545160f6037108b051b14145c4 else (if page < 16 then 0x9d042719c449902ec0de162c2830dc82cb14b04e1153c0f708604110ae8503147802e03d446605243ae07fc044008403e1ab050e143c3541a583230e0c3b210a0424130861718bc54203682a517e856503e832f170c21f16185e402c45a017b851a118c45f067c41002486ad1a6024b else 0x2a00990f0059a1098429014866b0f7c2af0d2c56c1408246073855112981cc198839c11ec45b191038115c052b12f05a213602330a8010519441cd16f4668117801f13484d7136454414d050a13b4041033406d094441a0f7422d14c45b90bcc17710d42cf018818c108454c19b039f)) else (if page < 19 then (if page < 18 then 0x183c3d40f583820a643b115d018f06e43a5010010406745a30a042d211185f303d06460fb80101654511159c46519303aa0bc0514163038b0a5c24d1740569052c5bc00c041e06783370e6423615545c508d04840e604ab141c3e4008801d0e90485111042217045170f2448c02d05fe else 0xa0815a06e01fc12480130b580240a7c32d02dc16b0b0421a07b003109f020f057016409ec17302bc0b905e039b0198029056c10207184a30da40cb035c0b219483f10fc83eb038412d0f0416e067040f0d7826909405631a5464d03bc0f300d028005402d716a02c70b202fb18340db) else (if page < 20 then 0xa7429c05344b40b784a211f4190064833213901e3140061e12e436d07641c803e02860dfc3a213585a401b0036167c5b8188c39d0df05f9178419119846500f9c5640ebc0d61698508190449f0ddc4a008542570ba402f00ec38a027c0e6062417505d80ea051c032008c03307c81f1 else 0xd140f90efc2dc045c16f17a02a80a2016d0db8451164c59c0f284bd1800568179c5a1078431c05742ea0d8c4c8055c2a718280280b740ae04a44ce046c15101844b5058002709d81620e6823512200cc14181650d041cb081c2960c8415800582d407ac1370e3c2b31424452107c55b))) else (if page < 24 then (if page < 22 then 0xe7809b09d4125079c0fe04a809e02800a102a427805b04de0a2824c18b8132047026a0768205042858215ec59412742bc09f42890ab438911803780de826b129c4370b9c57a09e45730e8c21c03741f901d008d075c02604c047c19c017c055816309540d8054829b04684ae0df8195 else (if page < 23 then 0xe843d912cc3d103884b10a881d20dd43500ae429e0b602da07f81f0080413b00b42a308642100e184dc08944bb1708220167457e04b060300ac605139c0bc00600bd03ec0fc0c240fd0da036c124460e039463103a036b13c0037124043206581190df443e0958436114c2981950035 else 0x49c4e2163408f04a04b607b413a080c4d500942c309843590b7c13f0adc15404d01c70ac01dd13741400d882bf13b82a604f02eb07bc4d1135044f09e8200033c1fd0aa82d513d416806144f310d063a0a842f40bd42f60eac2b20ac42b40d682ac01c849a02fc2c2043416707dc37b)) else (if page < 26 then (if page < 25 then 0x1ad06b818486b019ec6b31880141048861f086c391137c3e60a482930fa429109f82db16ac5ed0f8c5fc08982520fa021219680c90b000c819082be0bb85010bbc53814302390af41710aac15e02d851204b817a18d03de144c45013302d905a855405644cd04f84ba08341ee0858126 else 0x1a044e01a104bf197c5c019a4622139861c15dc51017fc57c172c31f14a45d2179854a13a04f913a4616123862c19c85b315fc5da160062415d85ae1ac862918e44f61a486561a884fa18d460b17bc4701a945c719a868314c06881adc57918f46b618b457d18946851a8c68718d8637) else (if page < 27 then 0xde418d12c84c40f704b717b028b16c05af0d3026707544f419244a516b418015d44da12244ea12a461113dc5a5064c38d131c3f0174c5d8133c4f212c054813c44cb152c4ec182466013bc62b176c5d9193c4eb111c54e15ac56a12f84c0121c5f8182047718e057818cc62a1774615 else 0x1bd84c607604d0070c43105fc17b0ab814e142c20c05e44e316a82a917585d71a9869115c8614106c62710f017e10ec4c315884db05d036a050c57110e85de10fc64b00e05d11658202018c1330650166066038e12e04c511b44ca13245a9)))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat := 1
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x40010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004000 else (if page < 2 then 0x40010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001 else 0x40010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001)) else (if page < 5 then (if page < 4 then 0x40010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001 else 0x40010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001) else (if page < 6 then 0x40010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001 else 0x40010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001))) else (if page < 10 then (if page < 8 then 0x40010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001 else (if page < 9 then 0x40010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001 else 0x40010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001)) else (if page < 12 then (if page < 11 then 0x40010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001 else 0x40010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001) else (if page < 13 then 0x40010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001 else 0x40010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x40010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001 else (if page < 16 then 0x40010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001 else 0x40010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001)) else (if page < 19 then (if page < 18 then 0x40010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001 else 0x40010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001) else (if page < 20 then 0x40010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001 else 0x40010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001))) else (if page < 24 then (if page < 22 then 0x40010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001 else (if page < 23 then 0x40010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001 else 0x40010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001)) else (if page < 26 then (if page < 25 then 0x40010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001 else 0x40010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001) else (if page < 27 then 0x40010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001 else 0x400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then (0x790308164033e40c2059024ff01f80bc03ffc07e03700fff01f80dc05ff80dc05e01ffe03f01d807ff80fc07602ffc07602f00fff01f80ec06ff80ec06e01ffc076037017cec25f3b08fcec22337097cdc23f37088e202d0148047101780a4023880bc05a011c405e02d014cbc25b2f094cbc23f2f08ccbc2232d08fcb4223d80bc05a02b948447380bc052027bc052027003ee02f014809f08084032011c202100e80470808403a0198403a019008e1010807c0238404201f00cc201f00c80470808403e01d8403e01d008c201f00e80663e11d8f84663e1118403e01b00bc742236c07601f00df601f00d802ed807c03a01bec03e01d00dc642235c03e017003ee01f00c805fe01900b801e100880340130807402200d9a02d0088036d00e804401b24052011004c900c804401348064022009,0x99f09710943091508e708b9088c085e0830080307d507a8077b0765074f07390723070d06f706ca069d06700643062d0617060105eb05d505bf05a9057c05660538050b04de04b004820454042703f903cb039e037003430316030002ea02d402a7029102630236020801db01c50197016a013e011100e400b60089005b002d0000) else (if page < 2 then (0x4c80665c02f2a01591008c7803e3401b1200985002ff83ec1b60bbfd07d836c177fe0f706b82dfe41ee0e706bf083741b609de106c835c1337e0bb05982afdc17e0b704bf582ec15e0abbb05782ac117ba0a104e82568413a095046ed827c13a09b9f04e826c117b20a104c82566412e095044e482a4112087a904c822410f52091044821e040fa079030c081fc0f20618103f81f40c30207f03e81e6fe17dbf85e6fe161bf84eefe12fbf847efe111fe07b03b817efa161f606b02d80eff81ec0b603bfe07d03d80eff81f40f606bbc8586f2111fe07702b80dff81dc0ce037fe07903b80dff81e40ee057fe07903b819fc81a40ce029b084eec212fb084b6c2129b0847ec211db08466c2111fa05d0268077e81840ba01dc205d0268077e81840ba04d,0x91f090a08f508e008cb08b608a1088c08770848081907ea07bb078c075d072e06ff06d006a106720643061405e505b605870558052904fa04cb049c046d043e0428041203fc03e603d003ba03a4037603600332030402d602a80292027c024e022001f201c4019601680152013c0126011000fa00e400ce00b8008a005c002e0000) else (0x3b01b80ced0148096b011ce023e806402bb009d4027da8eaff80f806601f00f004cfe06603200fc04c0247e033019007c0260123f01740b603e00e806df00ba05b01e0074036cc06402b80980480176602e815c04c01d00bb801900ac0300120059740b605600e806c02cba05b02a00740360147f02d80fc036011fc02780f007300f66032013c04c024007be013c078011807ab813c02e011807ae815809c01d00b0039fc09c03f008c0395c09c017008c039980c804c0130090018fc05d02600f803a00c7f02d80fc036009d7027805c01e009c04103fe07ffd03efd81efe40f3ee077f503af781bfb40dbd606be9034f3819f940cbc2061df02fee81776c0b7b2059d502ae88147240937e03fb901cd980cec40635e02fad016d580aea40534e027a1010cf807e7403b3601b,0x96a094a092a0917090408e508d308c108a90860081707ce0785073c06f306aa0661061805cf05930557050e04d20496044d041103d5038c0343030702cb02b502a0028b02760261024c02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000))) else (if page < 5 then (if page < 4 then (0xed60f803c76b07f01fbb583f00f9ac0d13ab8d0fa20cbfa18cbba18cbf978c6f970c6b8d8bf78d0bf37e8ba77e0ba3740b53698affdc0bb05802bc14c08e9701b807c02f011803a000fd07d03e41b80bb8003081780b005001f008003e01a0077702f81600af053023ac008003081780b80500105800c205e02e01600a0020fd07c83d7dc1d20e7eb073f583979c1cbf60dd06dec835c12fb60d7db06aeb8357d01780b80590290129ea0b9bb05b82ceb41520a59d04c82572c13608ba704b821e5c1120878b043c582161c10bf40f2075d6023ce023ee05700bdf02b805ec815c02f6c0275c027f407a01dfa03d016fa02d00efd01e80efd01d8077d01d80b7c80e4033e4072029e4052019f203901bf2037014fa015,0x8b4088f086a0845082d081507fd07e507cd07b5079d0785076d0755073d0725070d06c4067a063005b3056a051304bc049a04780463044e0439041703f503e003cb03b6036d03580336031402f202d002ae028c02770262024d022c0218020401e301c201a1018d017901580137011700f600d600b6009500740054003300130000) else (0x1fc0bf05d02d815c09ef606f03601ae0c604b4001c20de06e0340141780a004e826812808cf607703a01ce0c60536502a813408e046022fe81dc0ec07583281557c04001f40f406c02e7c03641ac0d40640263801b20d606a03201317804001e40ec06802c7e03741b40d40660273f01c00dd06a0330139a00b0050024411c0888003841bc0d80680283601700a004c8250111c00a104f02701300908003fc1ec0ee06f02fa000ff07d03b81bc0bede050027c1340960477c03a41cc0e406402a3f01da0ea0720330159980ac04e0234114084ea05d02b015608a8c01840ae0370100064011d00e07fc0f206102800dc03e0199401c80d406401b80c005a029009002801000496013407803001680a80496c09001b0043201500980448218109c00cc06402e80c003acc06402e813003a00c4b807c03701800bc05402900774037681a80cc064e046b19701b807c03701800bc054029b4c09c00e7702f81600af055023aaa002800c004bf02000fe07d037017807601fdd86afda05d027813608afe07c03dc1cc0d6e406a03301900440120050018009c80b405602a008802400a00300121a022009002800c0048f81d007803801900900298d8bf20b601b6362fc82b805d7e8ba20ac0165fa2e882a00513089320ee03765e31a82e807530c1e8074e046ed0700182d415fc13801cb5057f04c0063961c0c1c8064db46b106a0153581a1c19804caa808a0420028009a20cba0c802476907e03e00f8078,0x10ed10a4105b10110fc80f7f0f360eed0ea30e5a0e110dc70d7e0d350cec0ca20c590c100bc60b7c0b330aea0aa10a580a1c09c509ad095808c00869083a07f107a8075f06fb06bc06a40640061b05d205a0053c052404e804ac043d03ce0384032d02fb02c9029702650233020101dc01aa01780146011400e200b00071003f0000)) else (if page < 6 then (0x76a381f6a03901a80cc06402d01580a95806c02200f005c0140060027803001000740340140088038018008d620d702d0152fc82d815c03601763605b02b806c02eba60ac0165d305400a2fd82d806d7ec15c02ec6e0ba01d65f0640123448330099ab819804cbf00ac0165f805400a36d83680b597017403ac680b601b63405700bb5883581a805602a5d105602a0058028bf40ac05400b00510007e83d01b60bb04ec600b002900f806402c0118003f41e80e106d82eff81f00f707303665804d01e00bc05a02a014ca009203801800a404c024b081e80dc06c0358128055748afe0b604e00d8039a00b0050026c12208bb705802a4148099043cb007602f01680a4019f80fb07502e81376c09e04c025c10dfc0f807b835816dfc0f807b839816d6c0ae054029c10dcc0b6054029c10dd40ba05702b01577409e04e026c115f80fb0750368175a809c04c0254109f80f807a83901a90007903b01d00c205e02c01400700208003e81840bc050010007402800cbc02000f207603a01600717c04001f40f407403600f25c06e01f00c005e02600743009801c0080034014004b002000c205e02c01400416004001840bc05c02c01425806c01e00c005a02a0124a0070030014809804800888014004001100700300117e04001fc0f406e02f00fa3c05e01f008003e0160074b80dc03e01800bc05400e88014006002000880380111002800c004001100700323005801c00800320140044400a00300100044018008,0x111310fb109510330fb80f860f470f080ee30ebe0e990e740e4f0e2a0e050de00dbb0d960d710d4c0d270d020cc30c840c450bfb0ba40b5a0b1e0ac70a700a1909cd0984093b08f108b50879083d080107c50789074d071106d50699065d05e00570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000) else (0x6e01f00ec06002f016809001c00c9400dc05e02d01480640232c01e00bc05a024008802e20050016808002200e0045a82aa838013806000e4a00d003701780b40532801b80bc05a0290045e00fe07d03c812406fcfc1fc0fc03f01f2e9027012001c0085d204f024003c010ba4098048006002155413c09800f0062e9027813001e00c55507002600c0018b4e0cc057013005d5541f80ae03e00baaa83f815c07e01755506602b809802eaaa0fe05401f805169c16c0ac01b00b2d382d8150036014703011ff03e81e80f206102f017007802000cdb01780b003e01b809804001f00c803b801800a404c024010004401c00c0044001e40e806803081780b005001c0082000fa07903380dc06002901258010007d03081780b002000ec780bc03e01d808003e01d0074b80dc03701800bc05201f0074780bc03b010007c02c00e9401e409203001480900117804001f40f206701b80a7701980bc056028013a0940480213f81f40c204d01d80c005a024008ee02f014009d04c82337014007c030017809804001100700235881f40da066026f57358eb1011eb1009d001c00c004001900b005002200e00463405702a006e027c6c5d105702a006e027c680ae05600ec0575f8120010bc01fc0fa07903080dc033ac41c0060aa802900880280139701d80a901d00b80592801c00c00520230045f810007f03981b80bdd000e405a02b015002400a0030013b501680ac054011f3e376dd82b414009d04a022fab1c0c0fa06d0330137b51abc0d40660324d816c03e01c00dc04c013eac7032aa04b80dc06401f00c005e02d00700135783800c005a02b0153b51abc047c08d5e013,0x13031294123d11e6118f114310f910af106510260fe70fa80f690f2a0eeb0eac0e6d0e2e0def0db00d710d320cf30cdb0c5f0be20b670aea0a870a2309bf095b090408ad085607e60777072e06b20673065b0643062b05af0570052404e504c004690444040503b9036f032502b20273025b021201c6018701300096004a00250000)))) else (if page < 10 then (if page < 8 then (0x5802800e006002000c805002200e0044b80dc03e01780a805200e88014005e029010004401c0088003081780b605001d808003a014bf45d105602a004bfa0f905d82e01640a404a5d204f0270130090010dd204f0270130061010e801c00c0052024010004401c00c0046b10b003e010006102f01680a00208003f81f20f407403981700b6ba4098048018404201d9d02e807c03c01d808c0352c03600f005a02a01200463c05e01b80bc04001f00c803a5806b02680f006002d01200462006102480c003201100758010006102f01540a0020aaa0fe04e01f803955415809e016007ae802400215541fc09e03f007aaa83f015807c01655507002780c001eaaa0e0054018005155413c09c00f0072e8026003155415c0980170063b5169c0b405602a55507f02600fc018aaa0fe07001f80c15541fc0cc03f0132e8027803d74013801cba05a70115d22d4808ae9169c13c02200f5d004e0260042011d62073cb812e05d02b815806e01f00c001d3a05d00f807803b015004e3007903080800320160046e82e813609504563405b02b80fe03fbc03e01c008003e01900b005001c008bc05c01f00ec04001f00e805001d10030813406002d010004401d1e02f00f804001f009fd03c818409202d01480465007902480c0052024003c001840bc05002680b403a019f80700364190098cb80ba05702b00578d016c0ae054009fab1c0c1cc0e40330192000fa07a03a01840b004d01e0080023b80bc03e01800bc04c02000f805801d2407803001680a80480200088038019f00f007503201500440120050018009f40a004d018008003a014008803a000fa07403081780b605001d8082000f206102f01400920290100066aa04b80dc03e01780b405200e0025e02c00f806e02900f806402200e,0x146b13ef1398133412c41285122f11e31197111b10a810440ff80fa10f4a0ee60e820e2b0dd40d950d560d310cf20cb30c740c350bf60bd10b920b530b140ad50a960a710a4c0a270a0209c30984096c08f908a2084b080f07d0075406e50681063705e2058b052804ec04ad046e042203a5032902ad023101c2015200e2006f0000) else (if page < 9 then (0xc205e02680f807601f00e804401dac42c008003e81840bc05002480834014006002901200800320110077002d014809804001d0088038011a007c03b01c00bc05a029013003bb81da0eb05f02d81600af0545b00f806e030014808c02c008fe07d03c81b80bc05c01d80bfe81e40c205e028013405a019f807802000f807402600e0066e01f00ec05e02d0148038019f40a004d01800740320110044001e409203001480900400198e01f40c202000e8068029d80dc05e02d01480380116403a01b00cc0140060025f010007d035816c09b1802b812403e019008ca009203701780b40530007f83f41e80db04ec600c20490148074033a1c19807d02e815803b1c03e813403a019008c700c205b01d80740337803f81f40f205801bde00fa079030815c06fcfc1fc0f803f01e3a083e013c07800f555054027805001eaaa0fe06401f8091abc1c00730304b80e406e03200f806e03001780b402400e0024780bc037010007c03400e9401e4092030014809002374005a025009002800d8d015c0a804800c71a02b8150031008df805602a0120031b602f00f8070037013008003e013bb05802bc15a0a40465001f00dc05e02a014808002200e0045d204f02601200610108042e80278120061010dd004f0260120021ed617c07e03e00fe05c01dd5507e02a00f8028aaa0fc07001f00c155415c0a801700a2aa83f013c07c00f55507f02b00fc02caaa0c804c012003155419009e024007aaa82a013002800c55505702b005c02caaa0e0057018005d5541c00ac03000b31b15541980b602600db3415a08d04357e2aa804a2810c084d6217e04001fc0fa06e03201780a803ed6217e06a02000fe07903701900bc05401f555057024005c010f705b02a014e086,0x14081399132612b7124911da1177111410b210500fef0f8d0f2b0ec80e710e1d0dc70d7d0d330ce90c9f0c550c090bbf0b750b2b0ae10aa20a630a2409e509b3091b08c4086d082107e207a3076406f406ab062f05d60597055804ff04c004810442040303c403850346030702c80289024a01fe01cf01aa01880108007b003c0000) else (0x18e0b604c025f9f9abc2fc0fe07e03e00f006e03201840a803ecb813605d02d815c0a801c005b1a02d813c07f01fe5c05d02d80fe03fcb80ba05b027807f74013809802800e006002d0100058022008eac6af039fc83501780b7050027413208ccb80ba05702b013c09c01f00c004000cbf00a804001e40920300100067e01ee0d906a0320131be0b604f026012f6003081780b0050026808003b1e02f008003e0130075d02aa801eaa008fb51554120010b003f01f00cc06402000c205e0280120041a1c2c00f806602000c205e028008003b780b803b017808003e01d00a003b1b17442500b605702b01500680185d004f02700b601b80030817809a03000e804401d8e0b6054029f589740aababcba055507001e40b2019ed46af2e815562006102480c00520200088032d4155415c09c01700730812407003000c805002200ec8054026012e08904275638197e8aa812e05602a00dc06401f00c005e00e0026f03741b20d405f028013e08eed60fe07c02d810006e02f00f8070037019005bb583f81f00b603701840bc03b01b809a2002f01480800320110070033589748aaa0900085d204f0270120061010fc83681b2099d5e07203501980c80220050018009740b6059f570397c83841b40d9da06b0353a81cc0e4ed073f8003e81d00d806102f01700b003c0104b807c030017808c03e011bf45d109602b015004d01e00c0055ec0de06c035018c0be05d827c12c08eba009e04c00dc02f4007c03001780a804c0200088038019ec0da066032008802400a0030012d80ec06e01f00e006e03201800bc04c00ec8054029c1300890425a82aa8240024010e8011e03901780a803e01b808003e01d00700131a02e815806e01f00ec064030017806801d0007f03e81b80bc03b017808003e01d0076e02f00dc06002f014808003e0190076e02800f806e02f01480800320110076e02800f807602f016808003a011007790280124060029010006402200e,0x166d163e15a4153e14ff14c0148113f413cf136c12ec1286123d1201119d1153112e111610e410590fd90f6a0ef70eb80e550e260e010da80d760d120cc60c640c1b0b670b040a6a09ea0986094708fb08cc08590837081f07f007ce07ac0794071706c0064d05d00591051504a6041c03d3039402fa026d01e3016700eb006f0000))) else (if page < 12 then (if page < 11 then (0x31a04bc07603001780b404001d008801a8013407803001680a8048020008803ae915541c009c03000731a174025011805702a013003801b80c00400110056b132e85801980c804001fc0c20540280080033abc25c072037019007c02f01680a404400e0027203701a00c803e01b80bc05a0290090038009970bf012e05d02b00dc03e017804401d8d00dc04d01d80c005e02d013009001dac425c06e03200f805e02d014803b401600a003001480800320110077202d01580a803600f005c00d4006002d011808003a01100765e2e884b01740ae05602a0019fc0c205b01f00ec05401d00cd701a007603701780b405200e9600c005e02d01200740170007f83b81bc0d405d82dfb81760b705802bc11c084d6065d050027413204c0245f80fe079037018406e01f8003c812406002901000666c0b603f81e407603701346005202000c804c0230807f03e81ec0f20779600ec05a029008802fe41ae0a004f82641290007c83d81aa099aaa09c0480070021fc0fa06101d807c03babcba055509d03f81f80ba01f00f0077ac42c00f804001fc0c205e02801340411002680c005e029010006402200e8003fc1f20ee072037817c0bbba05550960470078030016808003a011e7c555d625d22aa826003155413009000c0042e8155400b740aaa00bd0c12806402b81580a801c00dc061f00e9072032018e0a8d6216007c02000fa06102f0140041740aaa0739601ec0d603c01800b4049ac4ba455504e02600c2021ba009e04e018404374013c09c04c0086e80278130061010d55066027009801caaa0cc04f013003d5541980980260062aa02641220890030013b585e01fc0f804001d00b0037bf00a804c0240013740aaa13a05d01e807c03c01dde02c00f807002000f80640270007e83d01d80e104edd22aa83e013807800e6af2e815541c0060ed45d02aa83800c1a00b004e826412208e04276a3579748aaa09800c6b12e9155413801c,0x163615b6153a14ee144713ad1313127d11fd117d110a109b10390fd70f710f0f0eac0e550dfe0da80d4f0cf80ca20c4b0c010bb80b6e0b250ae80aa90a6109e1096108f0088c080c07f407b507760751072c06b9067005fd05d80581052804e904aa046b042c03ed03ae036202fc02bd025701f501ab015f012000e1008b003f0000) else (0x57827c11f4209f04cdf82dc13f7e0af04fd0827c1237e0a104ff0828413f7e0bb04fc48216e41537e0bb057df82ec16f7a0bbe9072d10268046681263410bda0e5bd056c001780b80580282f81780b80580282aa82b012002c0085550560260058018ed455505700baaa82b015002c01455507c02a00f0028aaa0a804e00a003955415009c0140088039c08d5e5550508088038018aaa09c04c00700315541c00900300042aa827812001e0085550540240050010aaa0f805601e00595541f00e003c0183e41bc0d4066827c13a0990470212fc155415809c04801400600200088022e804440dc05e01f00c005e029010007c02200e0025d004e02400c2021ba009804801840435e0ad054827411774017409c04800ec05e02d010007c023dac1fc0fc07c02063e0b603380f807603701800a40497407d03580f807603201800b4049dac1fc0fc04081875883f81f80e0040eb107e03e01c0081bf0555056027012005001e00c00400110047a030816c07c03c01d80a804001f0076102480dc05e02d0148074033dac1fc0f80408186000fa07902480a404001900a5d004e026010007d03c81840bc03f010007f1a02b813c03f01bdd01e80dc03e01d80c005e02a00d003af008003f81e40e806701c00a72f15fc14202200e006357955025c12c09403f81f007e037019009a03001780b405200e8003f41c20de06c83401337807c03b01800bc05a026010007c03400ebf021010007f03e81e40dc05e01f5801000790308178092020008d001d80c005e02d012008002200b,0x11c711a511831161113f111d10fb10d910b710a2108d106b10491034101f0ffe0fea0fd50fc00fab0f6e0f320ef30eb40e820e430e040dc50d790d200ce10ca20c630c240be50ba60b360ab60a0f09d00991095508d50896082507b50776073706f8066b05ef058d054e04eb045e041f03a2033e02f2022401cd014400d3006f0000)) else (if page < 13 then (0x8082fc17b0105e8287481240132005a80168413a099a104e8246f00f803fe011007e102f807ff817c03f0105f82e6fc1720a1e5052d28217b419a0cbeb066832ff417b7a09dbf05c82c6fc17a0b1f905cf703781a00ca063023a4801734193a005b2055ca049d5066d5024cd024e5026e4831c113c80d40660320109b20d5d504aea8327d41abba0cd065ee83572c11f8e08fd1047f7831e88124023de08fbc02200ffe06f017df82dc15f720b7ef06fef8346000be0580282c8124013c20a104cf0828413b0005f02f01700b08002f81780b805050826412372099ff05f82dffc17e09fff05f82effc1be09f,0x7640741071e06fd06ec06da06b80696067606570636061505f205d005bb05a605840562054d0538051604f404df04960482046d045c04480434041f040b03f703e303c103850370035b03460331030f02fa02e502d002bb02a6028502700250022f020d01f801e301ce019e017d015b013900fc00bf009d00880066004400220000) else (0x6ae032ff83f416e0b08f015c07c02000f806401d9409b980c805702a005c028d405f027c13a0849f04782123c06101f007c02c011fd07c83a01b1c20df06a7f03e81e80f205c01f00f006ffc0fa07902680ec06fac41a807d03c81840a804d01680835881840be054fc070033019007c0304b807c03001780a804d2e039019007c03701800bc0540120070028009f40f206102480740336e0379d04d0264119d58e060e403f81bc0c97c0a904e8247fc1f20e406a02fbf80c005e02a010007c0351002480c0052020008803aec0772208f0424001fc0ec02f010007c0356004001fc0c205802480823c07f017808003e01ab001fc0fa06100e8047fc1be0d48003e41ca0d805c6c0274132088b002000c205e0248080033ca0cde5064d7823c109e80bb05b82901299a0c9df06a027f7816e09f04c823a000e105f02ec1330005d82bc1533a09904b02236c19608bd604d025ca8217941abea0e5e5042e9032df028ef02fef03380bf781ac05fbc01f7c01f0105f8286fc17a0a1c2051024e1028813708144023a20cb,0xc4b0c330c040bad0b990b500b140af20aa80a790a5709f509ad093a090808bf087507dd079507800751070506d6069a064505ee05d905b70561050a04c004760454041703e80391037c03670345030902f402d202960259022901fa01d801b701a2018d01780163014f013b0127010600e500d100bd009a00780057003600150000))))) else (if page < 21 then (if page < 17 then (if page < 15 then (0xd6065d02aeb032e819758197400bac0cba085d6065d06aff83f41e80dc05deae05b01b809803e01800bc0520240075d004801b80a003e01b80bc05202000cf603701780b405201f0046b032e83301910006102f012406002f00c8047570144023ab81abab80abab81cb0007082f817009dc680bf01b00bb57044005e02900f8064023ac40de06903200be000be05682a72f8130091a00b0048823810bc80be05782a410955005e00f002702357858010007d0308140040019dc03e01b80bc05a02900c80465006501c00c005202688012406001f00c8046c208003e81d00c204d01000740291002480c005202000f80462004901800bc040019008c901680a404001d00c8046c007f03e818409a020c203e018007c02c0110045d0050807003174014201e00e5d00508078031fc0ce04901b80a4048008bf01fc0fa06101d80bf5701300917e04001fc0fa06e02d80fb581974098048e406402d01580a804c02400480092e01f00ec06002f016809a2005001800b4040011005c40092030010006402200e880140060029010004400f55022005001680a4040011b0030014808003201400880325c07f01b80bc052011aa811002680c005202000880125c06e01f00dc05e029008eaf07001fc0be054aa80110078013ab1c0c2fc08003f81f40c805e01f00ee3c05b01f00ec04001f0076482173410b7e04001fc0fa06b02f00fafc08003f81d80bc037017ce80f403e01e00ec06e01ad5c085b8050026412c085be05c02c013e09d,0x1144111f10fa10d510b0108b104f0fcf0f4f0efb0ec90e660e410e290e110df90dbc0d8a0d310cf20cc20c9d0c610c250bf30b800b1e0ad40a8a0a1909c2096b091608cc08770845081307e1078c0742071d06c60694062505ce0577052004c90470040e03c4035e030702c80296021601bf01aa0195013e00e700900078003c0000) else (if page < 16 then (0x2e803fc1a809d042007b8119740b40568003fc1f40ee06a02fb401600a004e824410c08488013406002d010004401dac423c05401d80dc04001f0076c0274132096d6212e037019007c02f01680a403f7e04001fc0f205e01b80bf2f85800fe07d03081500a0020b704f8264128088ee05f02c015e0a604277035c1a00ca05c02801320940474b80fe03e01800bc05400ecbe16004001fc0c205001000672f81840a3f40f407903081780a004d01e0082e815c0ad0488217fc1ac0bf04b821b58955023c08402a00f806e02000f80125c06701f00c005e02900765f035019a3c07f01d807c03a011d6065d03f81f40f206e01d80de000fe07901b80bc04001f00ce5f002eb12e8027810800f0024d002eb032e8396e01600a90530216d81600ae05482172f02fc16e03a01b00bbb515541ab55415004c02400a3ab1c0c0de064017df810007f03d01e407c037cbe05a02b65f02af2035013a09a04c8258109ca0bc05802b41550007f82f016e0b0d0058028012208cd6211e02b015007c02000f807401df40f206102f013405a020ac0540297541580a004e82431a02d81580a802480f8076030017803b7013407603701780b4053aa0bb050027c13bf40f206102f013405a019f405902b4152094e106a827fe813406002d010007402200e8002c013a0998003fc1780b705065f042e5f032eb004281975819740a2011d6065d0308146000c205502800f004001d00665f072e5f06add006a82ec13e01c,0x10ee10a2107010260fd00f790f130ee40e710e1a0db40d780d2f0cbf0c680c020bdd0b6e0b320af60a760a1f09fa09b0094a08e708cf0883086f084a080e07d207860761072206e3068c0667064f05f905bd0580054404d1047c045a041e039e0349030d02b8027c025a01f801c8018b0173015b0136010400d2006f0057003f0000) else (0x1ac0cba11001800a4040019008803ae8026813202d0088037b81760af05680ea000f907283801a80c804c6b032e81c80d406602d015b5881f40c205d02b5d004e0260070030010005802200c0044001fa0f40730370179980c805d02d813c07f01fdd0088027813809002680c00418d01760af0520230059c80d4058028013a091b0050024410b7401bc0d405f027c11c08400e5d005b823803c018de04f826812c08eff06a027c13a08e0425d006a02f810801e00c4001fe0e406a02ef2e037c1a80bc04e80e806ddac1be0d405c01f00f1ac40fe06f0327f03e41e80e8073038416dac41f206f03200bf501a00a904f82474016009f04882235016e09f0488213501760b704e82675016e0a004f8212e915fc14202200f00735881f40f206102a0124052020a200f8003fc1c80d405bdd005b825011001e00c4001fa0e507003501980bc04e7f83f41bc0bbcba085032da804800bc02400f0026a02bc13e09d0427703781600af050027c109a80bb050027c109b60a004e8250119980ac0480234115ae0b8050026410bc80b705802bc109ac01980c8002c001fc0f207402b80f804001f00c803b1a02d815c09e04e02600bc0380100023f81f40c205001d80bc04001dd6207f02f81532e85f81ca0e004001fc0f206e01f76b07f03f01f008003700ec06e01ae505c02c0152088fe07e03681760b704d5d82dc160021b002000c205e02c0080023aa09e030817f5785801fc08003081600a0020c203e01b80c003e01900880225c06e01b80c005e02a008e5d0728157941780b00568232000fd07d0394179978bf20af055829c074036,0x1289121611ca118e113710de109f101f0fd50f7f0f190ecd0e840e550def0db00d740d2b0cdf0ca20c490bfd0bcb0b750b360afa0abe0a820a460a0a09be09580944090708bb08570828080307b7077b072506e906ad0671063505f905c7054a04ca0468043603c30350031402cb029c0245021601b0014e00f700d2009600590000))) else (if page < 19 then (if page < 18 then (0x5f02dc1600af054eaf0bf03901c008003f81f40c806002a00fb5885f81a808003f81e40c805401f6af07f01bc0c802fcba0fe02f807f5785f81c008003f81e40c806002f00f806fc80d405782b4140091d6212e033019007c03b01800bc0239701740b605702b015003e01c00c002dec0bb05b829806d9741980c8002e6032012001f007eb006603200a20118003841a009d04ce5d09b016807c03801b808c03fabc2c00fe04001840b805001055507003301900608003f81c20d50506b12aa04b80dc03e01780b405200edf06a02f81780bb05c02deaa8214098048cba5d002d007c0320170050013941780b80590270131d00b805802a410bca0b005482641239741980c8035019a000ff07703781760b78003f81f40f205801f00ec06f5a091010fe03e01780b80590217541700a004c825b2e04b81740b605702b015003e01865d070017c03fabc23c0e002a00ec05e02000f8076f016e0b0050027f5417409e04e8246e805840a0030016808003a011dd06b026f5784b80e406e03200f805e02d014808803e004e006603200c0055cba0e00288047e01980c804c00e40539701ec09601d00dae802ec11c01e00e5d006a02ec13e09d0476f02f017609f04edd006a02f810801e00e76b077035017c0bb03f01f32e03e81ec08401d00da7413208f0427082d813c099042d7821407f8d8aa80ae04f003c0098d0aa812e05702b015007f01f00380098d8bf20bb053025806ddac1e80dc05d81f80f9fc0e006603200fc060d600e502aff83f41ca0e006a02735410b7e04001fc0d605e01f00eeaa83f81980c803f6802480e0060029012008002200ee505c02c01520a6,0x12f712bb122e11bb117c114a10bd107410010f810f450f130ed70e980e5b0df50d8f0d500d130ca00c4a0c180bb20b690b2d0af10ab20a680a0509e3099a095e08eb08b90846080a07ce0768074606ac0670063e05f505b60577052b04ef04a3044a03fe03cf03930371032502a50259020d01c4019f0156014100ea00ab003c0000) else (0x10007f03c80dc06002f013007f5884780a803b01b808003e011d5e5d02aa83f81f00b6040017807c03801b809804001f00b6b032e81f40f206102f0074033ac41f00e4070035017c081eac7032aa01900c205001d80c005e02000f804401c004d6216007c02000fa0610280082aa02100fe06e02f014005e02d010007c0320110026b132f83500fa07903080b4052020cbe12f03e81e406002f01680a7e813405a029010004401d974ba0161070027807c030017808002397c1fc0f807203801a808001f00835819742c00fc07002000c205e01000675819741fc0fc07002000c202d014808003a019d5e16104001fc0dc06401f00c005e02d014807c009ac4cba0fe06a033019008003c818405e02000feb104001f40f2076030814007002000cc001fc0dc06102b814007602000f8046fc1740150098048018407c037018007c0236008f02000fe06102d814005e02000fe5f0b003e010007f03c81840bc05001000472e97401f00e004001e40c205e01800a404001d008803b5819741000790308178098030014808002200eb002000fe06102c0080023978c6c5f9072827413203a01b55408801400600200088022bf04780bc03e01d80dc04001f00880123c05701f00dc04001f008dd00708350176084008803ee8023c10801c00c6a031c16c0a004f827413008e04265d2aa04b81ca03e01d80c005fac423c05401f00ec04001f00c803bb51ac0cba0fe070020007c037010007c03a00ecba5540880330190030010007402200e8003fc1f40ee06a02deaa8354098048aaa0e50260123941c006002601231b17e425c0d405d81b807c03001780a403e00eaa811002800c004001d00c80472f18d41dc0af05680ebb51974c6c5d007f02b813c09801f00c0040011d6008502880472e8330190061028e6032015c06102880bb5783f813c06f017807ac0080030813403e01dd505c02a01400990487e83e41ab0007f83f41dc0de05f02df2e955025c06e01f00c005e02d014803b5884b81f206401f00bc05a02900755409701b807c02f01680a4009da8d5e65d09700f806002f01680a404401fd5e5d02aa85801fc0fc0700074023974ba016007c038013c09804001840a0020b7057827c133ac0cba16004001e40c205e0260083579974ba05550b0038013c08003c81300412e01f00c005e023e505c02d81600ae054eb132e955023c0d406603200bc03e010007c03a00e,0x1b751b121aac19eb1985192c18781812176b16f81692163d15bd154a14ca1430138912ef126f11f2116510e7105a0fa60f0c0eb50e4f0df60d760d1f0cc60c870c170bb10b3e0aa40a2409da09a80976093a08a0083a07ee0754072206e3069a064e060405bb0599054204c2044f03e9035c02e9025c022d01ba012d00f000a70000)) else (if page < 20 then (0xed66b032e83fc17c06102f00b4052020d6065d03e81e40c205e01680a40412c01800b405402400e8046f815009f04c82401097481c80af04f0244108061010f202d816009e04c824411c084ed60e507001f00f197025c0d405b82b00dc03e01800bc023970aa80ba05b02b81580a801800bc0236c08003f81f40f203b01b80c4053d00de068032416c0b005702b4152084aa806000c580264122085e505d02c015c0ade406a03401600990488212fc02b0120031017d702b015009804800c40317401c00d4066025011808800e00632e85f82580fe07e03901c00d405d02dc1500a004e826412008403000f806002f016803b801740b603000fc05e01ffe07001bc0c002fee07203781a80d006402f81780bb05c02dc15c0a804200da000e4070835013a084fd07c835013a099c680b605702a00dc03e01800b403e008eac7032aa04b81c00b605401b80c806001f00c005e004d50560274133fc0f90708267841760b805802befc838417c0bb04f80e806d9781740b603f80fc05faa0bb05b8293e41c20bb04fcb81a80bb05c02dc0dc03e01800bc023fe0e40708350177fe0e4070835016fc80af05680ff941600ad04e0243b59ac0cba0fe07e03e00dc03b01bf6b07f03f010006e01d80bc04001f00e803b5016e0a004f8266dc14009f04c8216000fe07c832418e0b6fc07c83801a80bc054028013a099048023010997c2fc08003f80ec05f960ac04e0234109ac4cba16006a82000c205e0280080033ac4cbe16006a02000c20540100076e904001c80e106a0278138090042008758955023c08403f815006e02000f801220050010004401c005c6816105b02b815006e01f00c3ab1c0c0c805e01b80bc05202000f806402200ef206701f00e006002f014809001dd58e0612e03200f806e02f0148046fc15502200ac0540140040011d625f808802b0150050010004758835010007f03e81900a803e01780b404c00ecba5d005b02000fe07d03c817807c037010007c03a011d625d008f027813008402a00f807602000270331b174425c0ae05601c80c803e01b8048022004cba55406603200fa07903700f805e02d01480135819742c208003e81e404001d00ceb032e82000fa079030808003a019,0x196818e81875181e17d5176f170c16cd164d15cd155d14e014bb148c145013fa13bb136512f211d6118011441086103c10000f800ecc0e9d0e6e0e320dd90d8d0d5e0d2f0cb10c750c390c0a0bce0b5b0ace0a920a560a0c0975092908ed086d07fa077a06fa06b0064a05b0054104ce04680402036802b40227018000e600730000) else (0x5d107f03901c00d405d82dc1600a9042020007c02cc6c5d105b02a00ec06e01f00dc064030017803aaa838017406001d7002781380900300086aa82e812003a0086b12e8038013809804001840bc0500180080023760b705802832f83f81c80e006a02000fe06e030814007c03701780832e18d02000a001f80bc03f0007f03c818409203701780800238d0bf010005f024006202fed60fe072035019208e04081872e02e816c09e04e0263fc1f20e50700263589974ba00cc064027813008404001fc0dc06102800ef5017609f04882135c17c0bb05c02dc14dc80af04c8246ec1700b005782839416409d04cf002600c0018bf00e501600a20009d04c82000c205e02800f804001f008eaf2e803fc1c00d40480210043ac01fe0e105700bbfc1a809f04c8213581974ba00e004c82000c205001f00ec06002000f80475885801980c805702000fe07d03081780a002e0107282e01600ad054d5408f01fc06e02000f8074022004ba40d405f02c01320900420184043ac4aa80e004001840bc05001800a404001d008803b2e15541f80f806e03301900ac054027813809004602000c205001800800300118003901c20d404c8212aa824010a010bf055505f02b015009804802100a003000f0046fc155415809002800c003a0190088022bc13e0990480212aa838013002100f80472e974823c0e406a026410805e01f00ec06e02000f8070022004ed45d22aa827803d55415009c02f012007c03b01800a003e011cb80d404e8264074036ba00fc070021403c01ced60f9072035019208e03e6b132e833019008003f81b80c205001f008003e01900770027813a099042eb10b003fc1ca08003e81840a001f008e3407282bc13209004700b80599701b80d800e00632e02e816c09c00f8067f81c005f00fe34057823806c0289d04c82000c205e02800f806002000f804757974023c0e003001780a803e01d808003e01900700135819742c010107f01f80c205e02800832f17e41740b600f80740336c07f03c80f806e02900f80640237e01dc0b7057827c12008a018f0232e82000fa07903081500a003b01b8083e01c009f04c8217b583f81600af0520250102061d6008502ac001fa0f9072035019208e,0x196b18c4182a17eb17a2176316c9169a15e6158d151d14c4145e141213d6132212e6129d126e1232120311d411a2111710b1107210360f820edb0e9f0e2c0db90d120c100bc60b940afa0a7a0a3e09f2092408e50858080c07c0076706b3067705f705910552050604d70498040e035a02da0281021101ab011e00e2007c00570000)))) else (if page < 24 then (if page < 22 then (0x1978bf20e105f027c074036d5e5fa07f02d815009e04801b80a80300178080032010007555066032013c01eba455504c01b807c03001780b404001f00e8060023da8aaa09800c65c05d02d815c0ac03f81f40dc03e018003aaa844013c030017808003c01d00c80472f844006002000f80740320110076b005602700bc03e01800b004001f00c804401dac0cba11001800b404001f00c804401d740aaa09c02800c005a02000c804401d978aaa17f06a02b00dc05e01f00c005e029010007f2f02e816c0ac04e01b80a003e01b00bc040011e106a02dc13e084ed617e07f03f01f008403700bc03ffc07603001780b404001f00ef082ec16e0b0cba55506a827006e030017808003e019008d5506a824002155416c09e01b007aaa82d813003600c65e05d02d815809c016007c033300900300060021c80d606a032014009f04e8252000ff05d82e01239702000ff072035013c09c04c64031c15009804482131b83f81f20e005d02000fe06102f014007c020c6e0fe07c03901c00d405d020005e02000fdf907f02d807e02f00ff0232e034017409e04e026012208e04001840bc02f0106342bf04d825c12805b02b815008403700f80615541aa065cbe5550bf02e816c08003f81b80bc03e017d5505d02780fe03f017d5505d027807401efd07c83901c00d404e82381099741fc06102fdd006a82ec130061010c001760b7048dd82dc10007f037017806002f010007f901a80a90500247901a80d006402f81760b705702a0108036cb855405d02b013c084037018406002f01480672e058410007f037017807c03a01b008003e00e80030817809a02d00e80672e02e816c0ae05602a007c03001480232e17401a80ba050026410806e01780b405200e0065d006a02100fe03f0178062aa01fc0dc05e02800c005e01f00c80440097401c00d504001840bc05001800bc03a019008f6b06a81f00f1fe0fd072035017d74813809803080840237401f80f803e01e00dc05e02800f8076030017808003e011d6065d2e8038013c09804001840a003e01800bc03e011ed616007c82000c205e028008003bac41c0080030814007c03b010007c03a00eba055505b02040f205e01f00dc06002f014808003e011ed66b031a83fc0c205e01d00b4052020d6016007e038013c09804802000c2010d806402a013a09904a024010997017409e01f80bee8027813a09904802000c205e02800f8060011,0x1b9d1b441a831a44199d196b18de185e17eb175116d1165115aa151014d4146113ff13d01343131112d21293122d11f1118e115110eb10a210080f7b0f2f0e7b0de10dbc0d2f0ce30ca40c410c0f0bc30b930b160ada0a5009b6091c08c60846079f074606b9061f05ed05b1056504a403f0037d02f0023c01bc013c00d9009a0000) else (if page < 23 then (0x7c03901bc0d405d82dc14809f04c021006ddacc6c5d10bc03f81f00b605702a013a09904001fc0e806e02f00fa020e407003501760b6056028013a09904802132e85f82020fe04201fc0dc06403081780a803ed605d108083f81c80e006a02fc17409904802100fe07d030817805e0210077c03901c00d405d02dc15a0a004f02741320900426b132e97482020fe07203801a80bc0580278132084030817805e02d0106b132e97482c210107002f01700b004f024010805e01780b4040018d620e406a02c010808003f81f40f206102f00ec05fac42020ba030817807602f016eb02e884041fc09903f01840bc03b01076b35819741f80f8030817805a0290105d108003f81c80d405801f80c205e0106b132e83f81f00e406a02ec16009804202000fe07d030817805e022010eb12fc84041c80e006a02ec1600a104802100bc02f0100078033ac410808003f81f40f206102f008003a019d620fe07e03e010808003f818405e02000f80672e95501c008003f81840b002f0168080032011d5e55408083f81c008403701800a802f010007c009ac0cba10103f81f40f206e030817807c02d01065f04202000fe07d03c81840bc02000cf6a35819741f80e407003501600ad04202000fa079030817807602000ce5e2e884001c80d405d02d815802f8003901a80b705802b815809f04265f08003f81c80e006a02c00c205e00cf2035013a0910424001c80e106a02e813c09dcbc5d005d02d81580a804f027012002f00cdd107f83901c2098e40708350123978bf20ba05b02b015006e02800bc04001d00c8047fc1f60f407203701b40c805f02e81600ad0545f82aa02b015009002800ec06e0290100044009fe0e406a82d81600af0547f839015e0a90426b132e98d8ba0554066032016c0ac054027810807d03081780a8030017808002200ed625d02aa027810806402a00dc06002f0100038009ac4cbc65d2e815501980c805d02d813c06102f00c005e020008803ae883fc1c80e006a82c015008102f00c005e00eba20ff07203801aa0b7054020406002f0076b107f83e41c80ba05c01980c803e01d80c806002d0126b132f97e8ba20ba05b02b81580a803c81780a003e01d80dc06000ed605f907f83901a802ecbc5d108003901a80ba05b02b006002fd6265f08003801600818003901a80b605702a7e81b80d603001780b404c0240077f82ec1700b0e5a6b12e892601bc0d005e02e81700b605702b015006402f014007803b01b80a404800ed605d108003901a80ba05b02b0150030017ff83901a80be05802135898d8ba20b605602a013c06803200f806002f00265d07f83801aa0b70580206e883fc1c80d505b82c010006102f5fa2e882b0150031008eb107f83901a80b004e021010006100865e2fc82e816c09e01f80bff81ca0e002feb10b003f01f00e0028008003b9741ca06102ff6b07f03941c00980408187f81ca05f00fff83e41ca0b7eac7032aa04b80fe06401d80c005e004,0x21cb214120661fce1f341e3f1d9b1cb31bd81b311acb1a4b19cb194b186317951708166e15d4152d14931413132b12b8124711c7118b113410a7106810390f920efb0e610e0b0dcf0cc00c190b3e0aa40a1709630888083c07bc0770072606b70688056c04df049603ef0396032302d7025701fe01cf0169013700de00af00800000) else (0xba055408083f81f80f806a02d8158084030817807e02f01000600230007c83901a80bb05b82b8150084e406f034017c0bb05c02dc15c0a804b5d82dc10007f03e81840bc03c010007402200cba055408083f81f80f806a02ec16e0ac04201840bc03f0178080030011e406a02f81760b705802b41320900426362e803f81f80f806f02d815809f04802380c205e01f80bc04001d00cdf82aa02b015009002800c004c02000c80471b1740aa80fe07e03e016c0ae04802100c205e01f808003e019fe07e03901a80be05d82dc1600ad04e8212aa046017c0bb05b821010007d03c81840bc02000f8064022004cbe0fe07e038007c020cbe17c0bc03901a80b004201fc0c201dcbc5d007f03901c00ba058027810806001f80bae803901a80ba05802100c2021cba5d007c038013c080030817807c0370100064023fc0fc07c02e80f806101f00e8041f80e4070035015e0ad04f0274132084030817807c029010007c0230107e03e016c06102f00f806e032010007c032011ba00e407003501640b005782b010801c00c65d08083900fe06102f00f80760370105d007f03e01c80e006a02e815c0ad04f024010807f03e8184076018e406a02c015e09f04265d2e8038017409e04202000fe07a03081780a803e01e00ec040019008e5c07203501740b0048821005d9741f80f803f81f00c203e0107203781a00be05802bc1099741fc0fc07c03901600ac04201f80c205e02800ec05c020cb85d02aa03501740ac05402100dc05e01f00c005e02000c8046e803901a80b004c0244108021cba0fe07e03e01c008403701800bc03e010007403300072035016c0b0056028013e09d04272035016e0ad0548274109da41f80f804081fc0c3974ba00fe07e03e01c009804202000dc06102800f805e02000fe5d2e803f81f80f804e02100fe06102f00f805e02000f80671a17401e80e407003501740ad054828412008402f00f804001f00c803b2e83f81f80f803f01840bc01d00cf022e803e01c00d005d0278138098048823810006102f00f805e020b003f41f20e406a02dc10806102f0140041fa0e406a02c0109740aa80fe07e03501740ac05402100fc06102f00fc06002f01680a4040011cb85d009603501740ac04200fc06002f0120047e41c80d40580212fc83f81c80e006a02e815e08502f65f07e82c32f97481fa0f9072035016e0b104c02100c205e01480832f97e4ba40fe07c03901c00d405702b0120084030817807c03b01800b805a029012008afd17441fc0e407003501740b004201840bc03e017008b2f17e8ba20fe07203801a80ba04201840bc03e017008b5884040fe06101f00ec06fac0bf45d107f03901a80b004201840bc03e01d80dc041ac0cba10107201fc0c205e01f00ec06e020d605d107f03901a80b003f01840bc03b01b8082fc83f81c80e005d02c010806001f80bafd84001fc0e407003501760ac054026410806e03080f805e020cba5d22aa027812007f01f00dc06002f01680a4011a80bb058828013a099044021358997c2fc0fe072035011c06102f00dc05e02d014804801dac4cbe0fe07c03901c00d401f0083b584001fc0e406a02ec1580a804802100c205e01800bc05202000f8064021974aa80e003700f806002f01680a4040011ed665f07f03901a808e030817809002d00e80671b17e42000bc05001fc07e02f,0x2620254524d4245723c022d8225b217320e620181f8e1ec01e741df41d5a1cf41c4d1bdd1b051a6019d319531878182f174716e1167b16251564149614301389130b12b51269119b10da0ff20f7f0ea40e190ddd0ce80c4e0c120b9f0b7a0ac609aa08f6084207e9073506a8060e058e04c0041903b602f50282018d010000660000))) else (if page < 26 then (if page < 25 then (0x3fc1df0107fd882a7e41d20e7f90748326020ed074d882b6e883f81c80e106f02ec15c0a804f80800320118c00a404001900b00500230006a02e815c0adc685d0070835016e0ae04f8240040019bf010006a02e815c0a804800c7901c20d405802801099741fc0e406a02e816c0ae050027c07f7e41fc0ba05700fc03f8dc1fc0ba01f807f901c20d405780fefc83f816c0ae03f80fc03f7e0ba00ac054027013009001f80e006002000fe5d07e03e01c80d505d02000fe06102f00f8076021d505d8280133760b70505f9072035417407f01fd88296f00d605d82dc13608003c81d00c2019cba0fe07e03e41c00d505b81840bc03e01000772e02e816c0ae01fe5d07f03f01c00d503081780a003e0100067f81fa0d505d6af07f03f01f006102f014006e02f010007c03200ec685d007f03e01720b605702400c203e0106af07e03e010006102f014006e02f010007c03200efe07c835416d9741fc0f806a82ec0c205e01f0082e802dc160098048008680122085ba00d405d8260120021f906a02f81760b7058827c115f00d405f02ec16e0b104f8216e8037817601e00e65d07f03e01a8085030817807c020cb855405d02b81580a802800f8040011cba0fe07e038010a06102f00f805e020c6a0fe07c03901a80ba042818407c02000f8046e803f81f00e407003501740b705802b813e085030817807c026010004401d740b005702b410b8d41fc0fc07c03901c00d405d02b810a06102f00fc04001d00c8046c00fc07c02141000790308178040011f905f02f01618d016c08503f80feec16e0b0042f6b07f039017609904202040c3c80e006a02ec16e0b104c82132f97401fc0e407003501780b004201780417402000e406a02ec16e0a8052026010806e02f00f806002f0100047f81f80e406f034017c0bb05b826811d8d0aa80b605702b015005001f00c004001f008fe83e41c80bb04c82131a155016c0ae05602a01200500180080032011e406a0264122084c685d007f03e016c0ae05402400c203e01780800337e0ba00f8056024010006102f00bc04001d00ceaf0b003f01f008003081780a002000cdd007f03e01c00d405b02a0108080030817807e02f0100074030011,0x1932191d190718f218d018ae188b187617dc1785174816c8166216191599154d150e14d2147913df1338130912e7129b12861208116e112f10a210730fcc0f3f0e980e690df60daa0d880d3c0cd90c760c370bc40b440ac40a2a093508f9081e07a0077107320703069d063a05ad04d2045503bb037202d8029c01f5015b00db0000) else (0x1fa0f9072036c19bf20e407083781a80a00424001dc0e50684001dc0ec06a02c0122084fd07c839019a0bbfd07283801a80cc04e7e83e41d20bbfd07a037015bc80e106a02bc1520848003fc1f80f807203781ac0cc05f02d81600acec07402bc1236c0ae0548217941700b0054829b841980c8048fe83e819a09dc6c0b101700a2bc12208c0445d82e014009f8002e015a0a0eb05e02c015a0a40464001c80d40548213e41d20d40660212f815e0aa0427c8354153ac420207ef907703b01d00afff07c83b81bc0d705f4001f20f40648267841b80d8048f082ec15209fff0760247b01d00d005802be000f905682472415a0a904cfc83a81d3f20be05e02be000e50584001d00d40580213fc1c20d5fd07c83d81d00b8ff07603a01c3c80d40688213b01d00e106802c39019a0bb05682a6f81780b805074108081f80e5de0e4cd05682a413b0007e83d01d60bb8003f41dc0e8066e482e015a0a90444041d20d18083f6c412301058c041f3de0afd1048d882be000ee07603a01a101070f08346000ec07403401610007703a01a00b0,0xc850c490bf30bc30b6c0b300ae70ab80a890a4009a80979094a090e08df08b0087e084f082007f007a7076a072e06ff06dd06b8067c063305f605c705980576053a050a04db04b9048a0467042a040803cc039d036e033202f602c7029502800251021401d7019b01780162014d01370121010c00f700e200a5008f007a003d0000)) else (if page < 27 then (0x7203801a80ba04f018007e02fcba17e09604a01fa0e407003501740ac054028013a09904201fc0c003e01800bc05a0118003fc1f80f507203801a80a004f02741320900424041c80e006a02ec1520a004f0274132084cba17e080838010807f037018007dc80d40500264122084bb05c02dc141dac2fc10104201b805e01fe10578266fc83901c20ae04cf082b813202caaa0b104f00a003d5541620980160063fc1f20e406a02c0109fa0f907703901a00bb05bfe83e41c80d4068026411c084d6065d05b82b4152099d620e106a02800fe07d03c81900a804901e00c0052024008f2035015a0a0048f2035017c0a004f82132f838414007ce405f02bc15a084fd07c83901bc0d406802ec11c0848003f41c80e105802a6000fd07c83901b00d405b82132f83f41f209d04cdfa2e884001a80d004200c405e011c6810006a034015c09004200c7f41c80d404f8274132084cba0d102601235819741dc0be050027eec15e0a904fc001fa0f90740390132084f907703841a80b00427283201520980480212000fd066828013a08cfd07203841a80b00427203501760ad0548264109fa0b005682901190006a02b4109c80bb05782b4153fe0e406f0350177c80bb0578213fc1ca0afb705782b413fac0cba0af054827ff41f20ee07403901a00b7fd07703901a80ad04265d0688182b4140099048823aa414009d048d4828013a091e406a02a414009104272033415e0ad050027813a09404273f08081f80f9d40e405b82c01520a4ee07383401980b005602a7b583e81cc07903afe83e41dc0d0058770394160091fd05f02e016100076034015fc80e1057827fe41a80a9,0x12f31290117410cf10440fd10f880f590f000ede0e9f0e700e310df20da90d530cf00ca40be30ba70b5e0b2c0af00a800a3609d20993092008ba0864083207e607b70760071706ce0684063b05e505a90579053d050104d204b00481044203ec03a3037e0342031302e4029b022b01f901b0015a011b00df00b00081005100220000) else (0x197caaa0ba05b02000fe05e01f00dc05e029008fa03901a80b805902c015c0a004f8274132084cbc5f92aa84041fc0d405d027c130084030817805e018f407203501740b805802b81520a004f82741090107f03901c00d405d027c138090030817805e02100e0063f81f80f807203801740ae050027c10006002f7203801a80bb04f80840230107f03901c00d4057027c0bc020008e5e2e884041fc0e406a02e816c084030817805e020d5e5d02aa83f81f80e005d00f807601d008fe03801a80a004e82172f17402020fe07203501740b605702a0120084030817807c02f0100066aa84041fc0e005d02b815006002f0080023c80d406582c01580a90427c03801a80be04f82672e84041c80d405802100fe06102f00ec05e020e406a02e81600ae05682a413fc80d405d82d81600ae054827eaa0393841bc0d58002f813e091ff05d82a75783f81c00cc064017c0a9fe0e406f03501740affe07203801a80af02fdd006a02dc13e021008ff83901c00d405d02b815009f02ff203841a80ba054027c130084e407083781a80ae05602a4130090ff07203501640a404f82132e15501740b605702b01500500100046e884001c80e006a02e816c0ac054017c06002ffe07203841a80bb0570084032011d405d827c123fc0e004281f80bf0107203781a80bb05b827f2e83f81c005fe106a82ec16fd58e066af32e95501fc0cc06402b015008003e80f806002f0024001780b7050027f901c20d405482801317e42000fe07203501740af054827012005e01f008003e019bf45d105602a00d00380100074022008c6c5d105b02b015005e017808003e019008dd105602a006202f008df907083401600af056826010a01f008e362e883501980c805700c40230007082b8132085018f2033016c0af04c8244109f00f407203801a80bc05902bc1580a004f0274132084ed66b032e97e42020ba05b01bb901a80b005782b41520990426362fc83d01d00e406a02f81760b705802b81580a104c8212ec13e099,0x16f1165715c0150c147513b6131f12c9124b11a4111710ce0fe60f590f030eba0e200dbd0d5a0d420d200cf00cce0c750c2c0be30b970b270ac40a5409fe097e08e408740845080907b2078007510683064605fd053c04bc042f03e3036302fd02b3025d01ac014600e300220000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1782 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<1782 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i else 0x800000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044000000000000180000000400000004080820000020000
noncomputable def wantedMask (i : Nat) : Nat := 0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<1783 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<1783 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<1783 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<1783 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<1783 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<1783 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<1783 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<1783 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<1783 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<1783 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<1783 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<1783 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<1783 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<1783 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<1783 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<1783 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<1783 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<1783 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<1783 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<1783 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<1783 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<1783 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<1783 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<1783 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<1783 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<1783 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<1783 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 54, refAt (1728+i.val)<1783 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1782) : refAt i<1783 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_14 : i<896
  · by_cases he0_7 : i<448
    · by_cases he0_3 : i<192
      · by_cases he0_1 : i<64
        · have h := seedPg0 ⟨i-0,by omega⟩
          rw [show 0+(i-0)=i by omega] at h
          exact h
        · by_cases he1_2 : i<128
          · have h := seedPg1 ⟨i-64,by omega⟩
            rw [show 64+(i-64)=i by omega] at h
            exact h
          · have h := seedPg2 ⟨i-128,by omega⟩
            rw [show 128+(i-128)=i by omega] at h
            exact h
      · by_cases he3_5 : i<320
        · by_cases he3_4 : i<256
          · have h := seedPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · have h := seedPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
        · by_cases he5_6 : i<384
          · have h := seedPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
          · have h := seedPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
    · by_cases he7_10 : i<640
      · by_cases he7_8 : i<512
        · have h := seedPg7 ⟨i-448,by omega⟩
          rw [show 448+(i-448)=i by omega] at h
          exact h
        · by_cases he8_9 : i<576
          · have h := seedPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
          · have h := seedPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
      · by_cases he10_12 : i<768
        · by_cases he10_11 : i<704
          · have h := seedPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
          · have h := seedPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
        · by_cases he12_13 : i<832
          · have h := seedPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · have h := seedPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
  · by_cases he14_21 : i<1344
    · by_cases he14_17 : i<1088
      · by_cases he14_15 : i<960
        · have h := seedPg14 ⟨i-896,by omega⟩
          rw [show 896+(i-896)=i by omega] at h
          exact h
        · by_cases he15_16 : i<1024
          · have h := seedPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · have h := seedPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
      · by_cases he17_19 : i<1216
        · by_cases he17_18 : i<1152
          · have h := seedPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
          · have h := seedPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
        · by_cases he19_20 : i<1280
          · have h := seedPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
          · have h := seedPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
    · by_cases he21_24 : i<1536
      · by_cases he21_22 : i<1408
        · have h := seedPg21 ⟨i-1344,by omega⟩
          rw [show 1344+(i-1344)=i by omega] at h
          exact h
        · by_cases he22_23 : i<1472
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
      · by_cases he24_26 : i<1664
        · by_cases he24_25 : i<1600
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
        · by_cases he26_27 : i<1728
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · have h := seedPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<1783, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1782) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<1783, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1782
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4b702b4c21940ad3073902b4c0ef40ad3011902b4c2f040ad3011302b4c12140ad302df02b4c144c0ad302e102b4c061c0ad30aa302b4c0fec0ad301f302b4c1df40ad3004302b4c012c0ad301f702b4c0c640ad308f902ba4121603f2048580fa8121603de048580f5812160c46048580f481216043e048580f681216042a048580f9812160efa048580fb8121611f204858242815a605a205698022815a6101205698025815a60fee0569839281ef2096f00ff025bc31b4096f00f9025bc12dc0ad30c6902b4c144c146d04b780fc812de03ea04b780f4812de168604b780f6812de03e604b783be812de11f201f68228c1a0c08a300ff0228c335c08a30cad0228c188c08a30c6d0228c041408a300f90228c371c08a30ca30228c1b6c08a305fb0228c2d4408a306f50228c044c08a30a390228c07a408a301ed0228c07cc08a301f70228c1144096f047b025bc07d4096f078f025bc07e4096f08f9025bc08e4096f02ff025bc07f4096f02d3025bc0004096f03fb025bc0224096f07e3025bc1664096f0bb102d240b4e0c4602d382e580b4e05a604b7810c812de03d604b78174812de00e20482823dc188c08f701ef023dc085408f701eb023dc086408f703f7023dc086c08f70001023dc11ec096f0045025bc0634096f03fb025bc04bc096f0047025bc3224096f013301494114603da0451834181146099a045182948114609c2045181de8114615d6045180fc811460efe045180bb811460b9e045180fa81146030e045180008114610fe0451810a811460656045181ff81146003e045180ce8114608a205688026c335c009b06230026c31b4009b01050026c371c009b031f0026c0f0c009b0a7b0026c1044009b09d70026c0f3c009b04b70026c07e4009b00710026c0154009b00450026c061c009b00010026c07d4009b03fd0026c07bc009b004d0334c012c0cd300510334c07ac0cd305510334c21fc0cd303190334c079c0cd3040b0334c2a8c0cd30845042340b06029a02c1835780b061b8e02c182f380b061b0202c1845280b060be202c1833480b0605820977816b825de03da097784a9825de0f22097783bc825de03de09778266825de043a01e484a9c0bac12a701e704a9c371c12a703c904a9c174412a7068304a9c041412a700f904a9c1bcc12a70cd704a9c34c412a7042104a9c105412a7005b04a9c28e412a7021d04a9c07bc12a701f504a9c07e412a7050104a9c1d04170502c180a680b060cd202c1834180b061b0202c186e380b060582095383868254e0e1e095384428254e0fda095385928254e0ee20953828c8254e0c86041a83b8c18840ee3079103b8c07bc0ee301eb03b8c188c0ee300f903b8c1dc412a701e504a9c086412a7021f04a9c01dc09090771831081dc6099a077183bc81dc603da077180f481dc605b2077181d481dc60ee202de83f6c06ac0fdb05f103f6c306c0fdb0c35061940b060c4602c180a680b060cd202c1834180b060bce02c1835780b06114a02c186c080b0601f202c186e380b0619ae02c1869880b06117602c1816081fb615ae07ed820b81fb6078a07ed82e281fb613be07ed82e981fb60e3a07ed800381fb6009602848160c0534058308bb0160c34c405830cd70160c1bcc05830cad0160c188c058306690160c1a0c058305f10160c179c058306af0160c229405830dc70160c254c05830d930160c0df4058301ef0160c07d4058307b50160c07e4058302390160c0cb4058302ff0160c102c058301fd0160c0784058302c103f6c354c0fdb0be903f6c07ec0fdb05a303f6c01dc0fdb07ed04bbc1dac12ef035504bbc022412ef053f03ab40b0603ea02c180fc80b06047202c1817f80b0603fa02c186e380b06065a02c1820580b060c4602c185c480b0612ee02c183b580b060eae02c1803b80b0609a202c1817680b0603ce02c081bec079406fb062301bec07ac06fb021f01bec086406fb021b01bec0df41303000104c0c010c07f5095380a68254e1176095386988254e19ae095383118254e0cd2095383418254e0be2095382f38254e0d5e095384528254e1b02095380828254e01f2095386e38254e099a095380fc8254e03ea095380f78254e12a6098185d48260602260981851c8260615d60981810f826060b9e0981820e8260600ee0981831081dc212a7010504a9c1abc12a70c3104a9c053412a708bb04a9c34c412a70cd704a9c1bcc12a7062304a9c19a412a7068304a9c17c412a705e704a9c229412a70d8104a9c03e412a70dc704a9c260412a70baf04a9c044c12a70a3904a9c2bac12a701e904a9c173c12a705bd04a9c107412a701ed04a9c031c12a5098182668260603f2098180fa8260603de0981829c826060946098185f982606180e098180f68260603e6098185da8260603ee098185de82606179a0981826482606130201fe845dc335c11770d31045dc1e9c11770d81045dc1abc117706db045dc2ff416fd066982f3819a60d5e06698452819a61b02066986e3819a6063e06698209819a606c6066980fc819a603ea066980f7819a603d6066980f3819a60af60669825b819a60e1a066983878237a096f0177025bc188c096f06af025bc371c096f06f3025bc335c096f0d31025bc0f3c096f0411025bc0164096f0001025bc064c096f0007025bc12dc0cd302f90334c00540cd301010334c31bc0cd300fd0430405361b8e014d80a1805361926014d864880536192e014d8152805361bba014d8083805361bbe014d86f0805360076014d801c805360cd2014d81758053605ae014d81e48053603da014d830480536140e014d84d78053618ca014d85f180536095a014d85cf805361bd2014c8334c37740cd301430334c32440cd30c970334c041c0cd30ddf0334c37840cd300390334c00ec0cd302a50334c324c0cd300f90334c371c0cd30de30334c196c0cd30dd70334c22ec0cd306f50334c2f8c0cd304ad0334c04640cd3066906f2c07941bcb0de506f3c37a41bcf0ad706f3c105c1bcf03c506f3c37ac1bcd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x14980a4812de03f204b784d0812de176205988228c188c08a30dc70228c0c7c08a303c30228c29ec08a303630228c104408a309d70228c0f3c08a300710228c17f408a309af0228c015408a3017d0228c11ac08a30b1d0228c002408a3050903b940136029a004d81608013618da004d866b801360f4e004d83798013601fe004d8026811460d0604518228812de095a04b7825b815a606fa056986c9815a616a605698174815a6163a0569811c815a605fe056980fe815a600e2056985f4815a617120569832e815a603a20569832a815a6156e05698153806f2096f00ff025bc335c096f06f3025bc188c096f0c6d025bc1abc096f0105025bc03e4096f0dc7025bc1334096f0529025bc14cc096f) (ReplayFast.packedGroup 2 0x14983418052619ae01498379805260c4601498636805260d5e01498082805261b8e014982fd8052616a2014983568052610c60149837a805260226014986b380526082e014981e28052615ee014982e280526000e0149814280526008e01498044805260aca0149815d805260d86014980fa805260f6a))))
def a0 : List (Nat × Nat) := [(38,0x7f03901c00d4057027c10805e0178080032011), (164,0x4001fc0e406a02e816e0ae04f82100c205e0178080030011), (166,0x10107f03901c00d4057027c0bc011), (352,0x1fc0e407003501760ae04f8178040011), (361,0x5d12aa82e81580a804e01fc0dc05001780a0040011), (446,0xc6c5d105b02b01500500178080032011), (552,0x10007f03901c00d405d02b015009f03000bc030011), (573,0x1978c6a5d108003b81a00ba05602a00a00300178080032011), (578,0x1ac0bf255507f02e816c0ac054014007c0300178080032011), (952,0x155416c0ae05402140fe0500178080032011), (1014,0xd405d82dc13e085), (1117,0x8003901a80bb05b82b813e084), (1193,0x4001fc0e406a02f815c09f04e026010806102f00b8040011)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x249829d8105a015f01070057c211c015f04ad0057c335c015f07a70057c3564015f06f30057c32b4015f06af0057c328c015f0be30057c16c4015f05b30057c195c015f06590057c351c015f01b50057c06f4015f02a50057c152c015f09a90057c16e4015f04a70057c2b44015f082b0057c26ac015f06a50329401360c46004d86e380136063e004d853d801360822004d84eb80136079e004d802a8013608d6004d80be80136163a004d8004801360a120772800fc371c003f001f0026c0b5c009b01ed0026c0134015f07910057c1de4015f01ef0057c1334015f021d00f240136003e004d816b8013603da004d8160801360d5e004d86e3801360de6004d8026802be079200af8356802be015e024980f280926043a024980f78092603ea024982b4807e2015f02c10057c007c015f02d70057c07b4015f06af0057c1bcc015f0dc70057c0134015f03c90057c1ab4015f05fd0057c3194015f014d0057c31b4015f04150057c335c015f04210057c016c015f017d0057c104c015f035d0057c1744015f04cd0057c07e4015f01f50057c07bc015f02150057c0874015f00af0124c351c0493035f0124c2da4049303390124c16e406b500af86e3802be099a00af80fc802be00b600af8656802be03e600af80fb802be0d0600af807c802be077a00af82db802be116e00af86ec802be000a00af86b0802be040600af82cc802be0d6204d88026c0534009b02c10026c31b4009b0cd70026c1e9c009b06f30026c371c009b001f0026c104c009b00ff0026c0134015f01e50057c0874015f01ef0057c07d4015f0b4f0057c07e4015f00af0124c0464049305fb0124c195c049306590124c2fa404930b890124c12b4049301d10124c2adc049302a700de402be0dea09528026c371c009b0cd70026c1084009b00010026c03fc009b0c6d0026c1054009b005b0026c1bcc009b0cad0026c1a0c009b02d70026c07b4009b05d10026c1abc009b01050026c03e4009b0ca30026c1334009b01f90026c1df4009b077f0026c07d4009b01ef0026c0854009b021d0026c28e4009b05b70026c0464009b05fb0026c17d4009b09410026c0bcc009b06530026c0134015f087f0057c0a04015f068f0057c03d4015f00090057c0d6c015f06610057c34e4015f065f0057c3224015f0cbb04d940136031a004d8299801360a62004d8270801360a52004d800080136030e004d802d80136002a004d80218013600c6004d82a880136049e004d818c801360a22004d812480136015e0224800fc0534003f02c1000fc31b4003f0105000fc371c003f001f0026c1e44009b070d0026c1c3c009b06a10026c17bc009b01ef0026c237c009b08850026c07ac009b06830026c079c009b004d0228c0a6c08a304510334c07940cd30b530334c07a40cd307eb0334c07b40cd3053703bc411460e1a0451838781146110a0451846f811460d060451814d811460f22045180f78114603d60451825b811460c42045182ef811460bde0451835081146099a045181e5811460e6e045184ee81146107a045183bc811460c1204518381811460206045184e18114601fa045185738114605a2045180c1823ba05370621014dc1e44053701ef014dc07ac05370705014dc03c405370623014dc03fc05370149014dc1de405370837014dc0cbc053703b3014dc1334053701e5014dc08640537021b014dc07a405370001014dc0854053703fb014dc01c40537004b02ba405260c42014983118052601f2014980f68052605b6014980f48052600e20149816f805260a26014982b880526009603fa8026c371c009b001f0026c1c34009b070f0026c2214009b06210026c237c009b06830026c188c009b014d0026c0b04009b0c6d0026c17b4009b0c7b0026c3404009b0b250026c281c009b05fb0026c1c04009b004d00a4c08fc029305d300a4c1714029300710241401361b8e004d829c801360946004d800f801360e1a004d83878013611be004d868080136110a004d863d801360bda004d80a680136164a004d82fd801361a0e004d85de801360f8a004d8084801360c42004d8341801360f22004d80f7801360e0a004d8311801360582004d860180136012a004d80268052603ca014986c78052603d20149814d8052600e202148026c371c009b05390026c128c009b001f0026c1c34009b070f0026c237c009b0d010026c2214009b0c7b0026c17b4009b014d0026c2c94009b05fb0026c341c009b0bbd0026c1f14009b01090026c188c009b02c10026c31b4009b01050026c03e4009b0a290026c309c009b0c050026c308c03d1001f83118007e029a001f81608007e18da001f86e38007e0de6001f866b8007e009a001f82288007e0292001f800f819a603ca066986c9819a616a6066980f4819a6163a066980f6819a60ad20669829d8105a0ad306f302b4c32b40ad305fd02b4c31940ad30be902b4c35841711053b811c814ee05fe053b80fe814ee0f1e053b8198814ee0f76053b81d9814ee065a053b83e6814ee1b8e053b856b814ee0ba6053b803b814ee1716053b805c81102003f04ad000fc335c003f0451000fc1e9c003f06f3000fc32b4003f06af000fc0414003f00f9000fc328c003f085d000fc0f2c003f0737000fc0464003f0609000fc007c0a7703bd029dc196c0a770d47029dc06d40a7701bd029dc0a940a77054b029dc26a40a7705b9029dc129c0a770ad1029dc20ac0a7709ab029dc1a940ca5001f86e38007e099a001f80fc8007e03ea001f80f78007e03d6001f825b8007e0d06001f83118007e05a2001f82b48007e05c2001f80c98007e000e001f81428007e003e053b8023814ea0ad30dc702b4c13340ad301f902b4c07d40ad301ef02b4c32b40ad301e902b4c087c0ad301ed02b4c08540ad3003d02b4c07cc0ad3077d02b4c07dc0ad304c902b4c23e40ad30dd902b4c3584097102d180f780b4603d602d1831180b4606b202d1816f80b4605a205698310815a603d20569824180852096f0059025bc015c05a1) (ReplayFast.packedGroup 3 0x1f10124c1e3c049302390124c0cb4049301f70124c23e4049302ff0124c102c049301fd0124c0784049302490127c1824049f024f0140c0a04058305010160c196c05830d470160c06d4058305a30160c06f405830abd0160c0a94058300b90160c1c640583091501ab40a0603e2028180fb80a060f1e0281847c80a0607660281819780a06065a028183e680a0603ce0281817880a0605da028182ba80a0601720b8a8127c371c049f032d0127c102c049f01e10127c08e4049f02ff0127c07f4049f01f10127c07dc049f078f0127c23e4049f03b30127c0cbc049f07cd0127c0864049f05cf0127c1724049f03550127c07ac049f0d470127c1104049f02e90127c168c049f00b904d3409261b8e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x24f80f58093e0076024f801c8093e03ce024f84ee8093e03ca024f85a98093e03d2024f82fd8093e0fd6024f80f68093e0a6e0d428124c188c04930ddf0124c041c049300f90124c371c049306f30124c335c04930d590124c211c049307a70124c0464049304ad0124c01340493003b0124c00e4049300af0124c364c04930b530124c2c740493) (ReplayFast.packedGroup 1 0x9261bbe02498083809261b8e02498651809260492024f83c88093e0e1a024f83878093e0d42024f82f78093e0bbe024f80f78093e11be))))
def a1 : List (Nat × Nat) := [(15,0xfe07203801a80ae04f8178040011), (38,0x10007f03901c00d405d02d81580a803000f805e011), (87,0x5d008003f81c80e006a02e815809f04802100c2021), (164,0xcb80ba05602a013007f02800bc040011), (292,0x4001fc0e4070035015809f02f00bc042011), (333,0x15541740ac05402140fe0500178080032011), (360,0x65e2aa83f81740ac054014007c02f014008003a011), (603,0xbf40ac05400c405e011), (692,0xd6265f32e83f81c80e006a02e816c0ae04f8264108020)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x377800380a1206c70c9701b1c050c06c703d501b1c107c06c703d901b1c0d9c06c7019501b1c212406c703cd01b1c001c17f1024980f98092603ee0249864b809261922024980a1809260d060249831180926180602498044809260342024981ec8092600ae024983fb809260ed60249828d809260c9e041880d0c325c0343014300d0c1a0c03430c9100d0c07cc034301f700d0c300c0343008900d0c02f40343008f00d0c188c034304e300d0c102c034301e100d0c06840493007b0124c188404930b5f0124c2f34049306fb0124c35c40493072f0124c1dfc078d01a1831180686199e01a1820e8068600ae0aec8046c325c011b0c930046c050c011b00190046c1a0c011b05e70046c007c011b00f90046c371c011b05390046c128c011b04cd0046c0efc011b0c150046c07bc011b01a10046c0234049303cb0124c34d40493024901b1c0a0406c702c101b1c285406c703bd01b1c0c1406c701ed01b1c07a406c702d901b1c0e5406c702df01b1c060c06c7043301b1c102c06c7036101b1c078406c70d1301b1c0eec06c7008501b1c127c06c7009500ea40d86072a0361816c80d86192e0361864880d8602860361831080d861332036184bf80d860d8602008182c07cc060b09690182c243c03ed02c1864b80b06192202c180a180b0600b202c1821b80b0606b202c1816f80b060b9a02c1821280b0603da02c1831080b06043e02c182ab80b0614da02c1805e80b060e7e072c8140c17a417e9024981e5809261a6a0249830480926192202498649809260286024982f38092601f20249808c8092617ea02498653809261802073a8046c0064011b001f0046c0efc011b01a10046c371c011b04cd0046c3244011b01430046c1a0c011b00f90046c03fc011b02490046c09ac011b008d0140c2a44050301ed0140c0b6405030c070140c310c0503080b0140c32a4050300f30140c326c0c79008d807c80236003e008d800c80236077e008d80d08023601fe008d8135802360492008d80f1802361922008d8649802360286008d8341802360bce008d836680236195a008d8311802361b8e008d829c8023600b2008d81408023603fa008d8689802360896008d81ac802360992008d803f80236034e008d80c5802361952008d80fb802360a1e008d8408802360696008d831e8023605c6008d80f9802360816008d804680b06011e02c1809780b0613d602c1822980b06041e02c181f182162050300ff0140c325c05030c910140c050c050306830140c188c05030dc70140c14e4050304a30140c188405030bbb0140c07b4050302d90140c10dc050303e30140c092c05030c450140c32a40503008f0140c08040503073f0171409ae192e026b8649809ae0bd2026b862a809ae17da025e8124c325c04930c910124c324c049301430124c371c049305390124c0464049300750124c01ec049301fd0124c344c0493044b0124c1324049305950124c07dc04930bed0124c07cc049301ed016c406860bce01a1807c806861b8e01a180d080926079602498124809ae049e026b839d809ae077a026b862a82dea049f06830127c188c049f024f0135c015c04d705670135c001c04d701930135c0eec04d7046d0135c07840815024f864b8093e1922024f80a18093e083a024f81e98093e0b7a024f83108093e0d86024f805e81612049303cb0124c182404930c910124c050c049306830124c14e4049301190124c01ec04930ca70124c07f404930d130124c10740493044b0124c1cec049304c90124c015c049307a90124c22dc04930583039840686192e01a1864880686028601a18341806860c4601a1807c8068601fe01a180a68068600f601a1831080686177601a180f68068603d201a184f08068605c201a183b580686155e01a1816c8068607c601a1862280686004601a183fb81cc2029b0c9100a6c050c029b068300a6c14e4029b01fd00a6c344c029b041d00a6c112c029b04c900a6c015c029b046f00a6c1dac0e610019831180066003e001986e380066063e001981e18006607a2001984eb8006603f20019803d8006603ea001980f78006603d60019800c8053619ae014d869880536096e014d81e7805360822014d80578053603ca014d80f480536125e014d80f6805360096014d83a2805360fee072c8057c188c015f05330057c1424015f05b50057c1d14015f07f7039840066063e001980fc8006603ea001980f78006603d6001980f3800661b8e0019800f8006607a2001981e18006600f6001984eb800660c460019807c800660286001986498006619220019864b800660b7600198152800660846001980d3800660b0a0019805b8006601720019805f80066074200198145800660d8a001980ee8006608160019807e800660202001981dc8006603c2001981dd8006603ca001980f48006603da001980f9800660efe001980fb80066015e001981b1800660f66001981bb800660032014d8182805360342014d80ce80536128e014d813580536043e014d8097805360bd2014d862a8053617ea0d828057c07a4015f01ed0057c07cc015f01f70057c0c7c015f077f0057c07e4015f01f50057c07bc015f007b0057c1f3c015f08230057c087c015f03050057c048c1029001f86e38007e029a001f800f802be020e00af86ef802be18da00af8124802be05d600af816b802be082600af80f3802be03da00af801d802be007200af81e4802be0c1200af80578093e0e1e024f83508093e0ef2024f84148093e15a205008057c0534015f001f0057c377c015f0c6d0057c371c015f02490057c1054015f01070057c104c015f003b0057c0f24015f09af0057c2c94015f04210057c05f4015f005b0057c0b5c015f01ed0057c3194015f00390057c0bac015f01e70057c0d74015f06af0057c03e4015f06f30057c02bc049f01e50127c0874049f01ef0127c0ba4049f01f50127c07e4049f032d0127c0cbc049f05010127c102c049f0ba10127c351c049f01e10127c16e4049f035f0127c0ce406c1) (ReplayFast.packedGroup 3 0x3c785b980f1e142a03c785ac80f1e03fe03c7849d8142a07430c9101d0c325c07430bcd01d0c07cc074301f701d0c140c0743053701d0c2d6403fd037780f980dde03ee0377864b80dde19220377864980dde0286037786e380dde07aa0377820f80dde1242037781ec80dde06ce0377856c80dde00ee0377853880dde03de037780f580dde03ce0377851780dde16e6037785ac807fa06c70dc701b1c079406c701e901b1c07b406c7024901b1c324c06c7014301b1c315406c7036301bbc0ddc0743007b01d0c188407430aaf01d0c015c07430a7f06c940dde03e6037780fb80dde0d060377831180dde03fa0377866780dde083a0377850880dde05fe0377818180dde00ae0377804480dde0b8e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xdc70124c092406c7036301bbc0ddc07430ac501d0c259c074301ef01d0c07ac0743021f01d0c086c0743005701d0c0e84078f01fd01e3c333c078f03c501e3c24ec078f0a1501ed40e8600ae03a180a180e86192203a184b380e8603de03a180f580e8603ce03a1864b80e86192603a1834180e860c4603a186e380e860c4203a185e680e860742) (ReplayFast.packedGroup 1 0x49301e50124c07a4049301ed0124c3244049301430124c1a0c049305e70124c188c0493))))
def a2 : List (Nat × Nat) := [(12,0x7f03901c00d405d82b810806002f00bc040011), (15,0x7f03901c00d4057027c0bc011), (70,0x5d008083f81c80e006a02ec15c08402f00bc040011), (87,0xba055507001b80c005e01f00c005e02d014808003e011), (166,0x1740aaa10107f02b00fc06102f00bc032011), (208,0x65d2aa84041fc0ac04201840bc02f010007c032011), (292,0x17442020fe07203801a80bb056027810806102f00bc040011), (295,0xba055508083f8158084030817807c02f010007c03a011), (309,0x8083f81c80e006a02ec16e0ad04f0260120084), (320,0xe406a02ec16e0b00568264120084), (352,0xd606362aa84041fc0b605702a00c2031017808003e011), (386,0x65d2e815541fc0fc070027807c030017808003a011), (432,0xed263408082d815c0a803f818407c030017807c03a011)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x171838e805c6066a01718025805c6000a017183fb805c60836017183278146202b301e500acc07a402b301ed00acc07cc02b301f700acc335c02b30d3100acc364c02b30dc700acc051c02b3062300acc14e402b30ca300acc056402e301d300b8c07bc02e3021f00b8c076c02e301fd00b8c107402e3035900b8c112c02e301710124c0bfc049303030124c13c4049302390124c0c04049309110124c1dec0493077d0124c27f40493004b0124c23e4049305730124c0dbc049307f70124c04bc04930c9d01e04076e03a601db80f78076e03ca01db80f48076e03da01db866b8076e1a6201db86c98076e0c4601db86e38076e0c4201db85c88076e043601db810c8076e15d201db84978076e0aae01db80258076e03fe01db83fb8076e0e8a01db817f8076e0472072c80e9c07d403a70b8900fc40566078a0159857b80566082e0159856b805660c420159838e8056603fe0159805c8155a029f0dc700a7c03b4029f014700a7c1a0c029f062300a7c14e4029f04cd00a7c14cc029f03cb00a7c07e4029f01f500a7c07bc029f01eb00a7c12dc029f014f00acc303402b3015900e9c07b403a701e900e9c0b6403a7039500e9c0b8403a702df00e9c056c03a7018300e9c188403a7043300e9c07f403a7036f00e9c102c03a704c900e9c25ac03a701e100e9c1cc403a703bb00e9c1d1403a7004b024f405660d06015986e38056603e6015981828056603ee015981de8056609920159860c8294a029f0dc700a7c1334029f01f900a7c07d4029f01ef00a7c07ac029f04b700a7c14cc029f00ed00a7c051c029f068300a7c188c029f053900a7c0564029f01ed00a7c07a4029f02d900a7c0e54029f02e100a7c0b7c029f018300a7c056c029f043300a7c1884029f040b00a7c112c029f01e100a7c2a2c029f03bb00a7c2854029f056700a74056e0c46015b838c8056e0b6a015b80278056e050a015b821f8056e0202087c80acc1a0c02b30dc700acc07cc02b3096900acc07dc02b304c900acc306402b301ff00acc075402b30a1500acc241c02b3008301de403b60c4600ed81ea803b6077e00ed81ec803b615b200ed8223803b60c4200ed86c9803b600ee00ed838c803b6009600ed83fb803b60d9e00ed828d803b60c9e04188074c335c01d305e70074c371c01d3061d0074c17a401d30bfd0074c183c01d301130074c305c01d303c50074c2bdc01d303670074c188401d30599055740106011a004186988010619ae0041800c801060d060041831180106003e004186e380106008200e98051803a6028e00e980ac803a606fa00e980f7803a603ea00e983da803a617d200e980fc803a6171200e9832a803a619e600e980e8803a6196200e98377803a607d600e98074803b6024200ed8253803b605aa00ed80768056e0df6015b80ed8056e011e015b80928074a02b30dc700acc007c02b300a300acc051c02b300ff00acc03e402b304cd00acc07e402b301f500acc07bc02b301eb00acc12dc02b3015900adc056c049301ed0124c07a404930959016c4056e0caa015b86e38056e099a015b80fc8056e03ea015b80f78056e028e015b83418056e003e015b80f98056e1522015b84b48056e1252015b82d28056e19ee015b86798056e03a2015b81038056e1962015b83778056e07d6015b80748056e0242015b82538056e09ca015b816780ef202b301f900acc07d402b301ef00acc03fc02b3068300acc03e402b30c0700acc07b402b30a9100acc166412510147803a8051e158a0147803d8051e028e015980f28056602b60159820580566077601e08051c0f54014703d90051c2b64014704470051c18840147007703a6401061a620041866b801060bce00418656801060c46004186e38010619460041836d801060c3a004182f48010611b2004185fe8010617f6004184ea801060c1e0041807e801060d6200418089801060146004180f28010603d2004180f68010603e6004180fb801060082015980ac8092600f602498310809260de202498027826f202b3053900acc107402b3044b00acc0d6402b303c100acc01fc02b303a300acc0054059900418089801060d0600418311801061ad2004181ec801060a36004180be80106030e00418000801060df2004183e4801060012004181d1801060656004181a680106002a00418023801060302004180bc8010600820159801f80566075a015981bd8056607c2015980ac812ba0147061d0051c179c014705e90051c183c014701130051c03fc01470d310051c335c014707a70051c371c014703bf0051c028c0493007b0124c1884182500a3829c8028e03fa00a382258028e06b200a382648028e00fe00a383ae8028e002a02cc8046c0064011b06830046c188c011b001f0046c03e4011b0dc70046c050c011b0c910046c325c011b008d0051c0794014701e90051c07b4014702490051c028c0503026b0140c0a0406430ac50190c259c064301ef0190c07ac0643021f0190c079c0643032101b1c34d406c7021901b1c0c9c06c7005901b1c285406c7036301bbc07f406ef0ccf01bbc24ec07b50363802c80d8e179a0363838e80d8e12fe0363804a80d8e0d86050a8190c07cc064301f70190c325c06430c910190c050c064303c50190c140c064305370190c188406430bcd0190c07fc06430d710190c29b4064300bd0190c1cfc0e59028180f980a0603ee0281834180a060c46028186e380a0607aa0281820f80a061242028181b380a0615b20281869a80a0600ee0281822380a0600b20281801e80a060e3a0281819a80a06012a0281800280a0612e60281839f81cb204d70c930135c0a0404d500a380f48028e03da00a380f98028e03ee00a3864b8028e192200a380a18028e1b8e00a3807f8028e180600a381358028e017a00a380538028e01460321862080c86158a0321810f80c8612ce01ee8051c07cc014701f70051c0f540147041f0051c248401470ad90051c01dc014703210051c1c240147072f0051c1124014700a301b1c09340ff9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xc9306e6400660c460019800f800661b8e0019829c8006600320041834180106011a0041866b801061a6200418020803b601d200ed80768053e028e014f80a78056603ca015986c98056603d2015980f68056603e6015980fb8056602b2024980b880926181a024985f48092603de024980f580926043e024980f38092604360249810c80926064e024980ed8092603fa024981b78092605fe024981818092612d60249811c80926122202498396809260096074480edc188c03b7062100edc1c7403b7038f00edc0cd403b7004b00edc03f403b700f300edc001403b707f700edc0a1403b706a700edc1cb403b700070280405c60c46017181e2805c60ba60171820b805c615ae01718310805c6007a) (ReplayFast.packedGroup 2 0x8d8311802361b8e008d81ea80236077e008d81e8802361572008d855d802360c42008d80f28023603d2008d80f6802360082008d866b802361a62008d8223802361b26008d81ec8023608d6008d8022802360012008d81fe802360a36008d8025802360d62008d8367810620083))))
def a3 : List (Nat × Nat) := [(12,0x3f81c80e006a02ec15c08402f00bc040011), (32,0x19742020e406a02100fe06102f00ec05e020), (70,0x7f03901c00d405d027810805e017808003c011), (81,0xaaa0fe05b02b015009e0178078032011), (116,0x4001fc0e407003501760b7057027810806102f00bc040018), (163,0xaaa0fe05b00fc05e01f), (173,0x174013206e02f014007c03701800bc05a029010007c022004), (184,0x55507f02d81580a804c014007c0300178080030011), (233,0x32f83f81f00e4070035007c020), (237,0x65d2e9155413207f02f014007c03701800bc05a029013008003e011), (309,0x4041fc0e407003501760b70568278120084)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8900dbc1b3c083501a186e38068615ee01a182e9806860c4201a180f68068603e601a180fb80686159201a180f58068603ce01a1829b8068603f201a183bd806860efa01a180fa8068612c201a1810a8068615d201a185d8806860e6601fa8056c371c015b05d30056c05f4015b0af70056c1884015b01ed0056c1a0c015b06230056c074c015b05990056c07fc015b01ef0056c0854015b0ae90056c256c015b028d0056c221c015b01890056c2654015b01eb0056c0c5c015b00ad00d0c21dc034301e7029b4056603ca015980f48056619ae01598698805661b260159834180566195a015983118056619460159823d8056617d2015980e9805661a46015985d88056618ee015980448056607be02e68098c026c02630d310098c335c026300af0098c1a0c02630dc70098c007c026300190098c0234026300ed0098c188c026304cd0098c1384026305310098c14cc026301f90098c07d4026301ef0098c07ac026304b70098c04c402b301fd00acc107402b3035900acc132402b3017d00acc07dc02b306ff00acc07cc02b302db00acc0e5c02b3018d00acc15f402b3073100acc1d1402b3002300acc011c02b3004b00acc018c02b304e300acc0f9402b307d700acc241402b304950288404c6013601318698804c619ae013186e3804c6099a013180fc804c603ea013180f7804c603d60131825b804c6015e01318341804c6003e0131800c804c6011a01318076804c60c4601318310804c60262015980ac8068603da01a181cb80686076201a180f4806860da201a180258068605c201a180808068610fa028480acc34c402b30cd700acc371c02b304cd00acc07e402b301f500acc07bc02b301eb00acc12dc02b3068300acc07cc02b3096900acc07dc02b304c900acc053c02b30bb100acc0c1402b305a500acc294c0779014f83418053e0b32014f80ff8053e14a6014f80ea8053e1212014f804180ef20263009b0098c34c402630cd70098c371c026304cd0098c07e4026301f50098c07bc026301eb0098c12dc026300af0098c1a0c0263001f0098c00640263008d0098c03b4026301490098c2a44026309690098c24a4026305990098c2ec40b49009b80578026e1b8e009b800f8026e0032009b80468026e01da009b829c8026e0286009b86498026e1922009b864b8026e158e009b84b38026e03d6009b80f38026e029a009b804d804c603ca013180f4804c603da0131810a804c603e6013186e6804c603ee013180fe804c61a2601318667804c616d601318225804c616aa0502804dc02bc0137014d004dc324401370c93004dc050c01370683004dc371c0137001f004dc00640137008d004dc03b401370623004dc03e401370539004dc14a4013704e1004dc14c401370533004dc026c026301fd0098c344c02630ca50098c112c026304c90098c069c026301f70098c1d94026301f30098c07b4026302db0098c0e1c0263013100a7c0f14029f014f00acc10dc02b30a8100acc0ef402b3008500acc0d1402b3008f00ea404c600fe013180c5804c60a1e01318408804c6062a0131804781bea01370dc7004dc1334013700af004dc05340137001f004dc00640137008d004dc03b401370c91004dc050c01370967004dc325c01370683004dc188c013700f9004dc18840137009b0098c0f2c0263013100acc2a0402b303bd00acc134402b3030500acc0b6c02b30bd500acc005c02b30dd900acc2a4c02b301d900acc01f40e6101318649804c6029e013180988056603da043680a7c176c029f01b700a7c32f4029f0d1100a7c0af4029f063d00a7c103419b101318020804c61abe0131810a810da01370621004dc371c01370533004dc02bc0137014d004dc325c01370c91004dc324c01370143004dc1a0c0137001f004dc00640137008d004dc03b401370623004dc03e4013700ff004dc2eec013701ed004dc07a40137009b0098c0b7c026304370098c144c026305b501fd4026e0d06009b83108026e01fe009b85dd8026e05b6009b84ad8026e1b8e009b82948026e0c46009b829c8026e0946009b85df8026e036e009b81de8026e1a22009b800b8026e02ee009b84d88026e1bb2009b840f8026e0262009b83648026e07f2009b837f8026e0eca009b81008026e013602fc80a6c007c029b001900a6c0234029b0c9100a6c050c029b0ac700a6c07ac029b0dc700a6c03b4029b096700a6c324c029b014d00a7c0794029f021b00a7c07a4029f01ed00a7c0854029f01a100a7c3734029f0b6d00a7c2dac0789014d80a1805360d06014d86e380536003e014d800c80536011a014d80768053601f2014d812780536077a014d80a78053603fa014d820e80536029a0159857b8056600ae0a8080a7c371c029f001f00a7c0064029f008d00a7c03b4029f024f00a7c0ef4029f053300a7c14c4029f04e100a7c14a4029f0c9100a7c050c029f096700a7c325c029f068300a7c03e4029f062100a7c053c02b3004100acc2eec02b3021500acc2a0402b301e904f04053e0c42014f80a18053e0d06014f83118053e01f2014f80f68053e05b6014f81cb8053e03d2014f84ad8053e13c2014f82b88053e0da2014f805c8053e012a014f80ba8053e003a014f86b88053e07ba014f81898089201db0abb0076c2a0c01db0c630076c07f401db01f30076c079401db04c900fb402be003e00af800c802be011a00af8311802be1b8e00af818f802be14f600af84eb802be1afe00af80fc802be03ea00af80f7802be03d600af8076802be19ae00af8698802be079e00af825b802be082200af8235802be015e014f80228053e0012014f80f28053e07fa014f80f48053e0096014f80f68053e0d9e072c8076c0c7c01db01f90076c07d401db01ef0076c07ac01db01e70076c007c01db00190076c35fc01db09d70076c371c01db0a7b0076c0f0c01db008d0076c188c01db01430076c325c01db0dd30076c108c01db04890076c08bc01db057b0076c02e401db0bbf0076c104401db00570076c01140fc9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x159817f8056606060159848880566047201598025805660fee0159836781cb2015b01590056c0794015b01e90056c335c015b0d310056c364c015b06830056c371c015b00ad00dbc0684036f0be900dbc074c036f0d3f00dbc353c036f0cd500dbc33fc096101a183108068603ca01a180f48068603da01a186c9806860c4601a180f780686042a01a180f58068603ce01a1810d80686043201a181fb80686008a01a180c680686090601a181bf806860da201a183f2806860afa01a1807a80686020201a18025806860db201a18367806860a02072c8056c1a0c015b0cad0056c188c015b0dc70056c328c015b0af70056c105c015b00ad00d0c0684036f05a500dbc348c036f0bb100dbc31dc036f) (ReplayFast.packedGroup 2 0x56c141c015b0a7b0056c325c015b0d710056c108c015b00bb0056c0644015b00ab02884026e1b8e009b800f8026e0032009b80468026e01da009b83118026e015e009b804d802b619ae00ad8698802b6026200ad80f2802b61b2600ad80f4802b603da00ad80f9802b603ee00ad80568056603fa0159820e8056606b2))))
def a4 : List (Nat × Nat) := [(77,0x3f81c80e006a02dc15c08402f00bc040011), (86,0x2e815542020e005d02100fe06e03000f805e01f), (118,0x2aa83f81740ae04f00fc05e01f), (166,0x10107f03901c00d405702b010806102f00bc040011), (167,0x1dacd6065d2e805802000fe07c02640c205e01f008003e011), (208,0xcbc5d12aa82e81580a804c81fc0a003e017808003e011)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2e10001c1ea4000701950001c241c0007072d0001c0224000703790001c000c011b073b0046c001c17f10019800f800661b8e0019800c802360f22008d8386802360e1e008d80f78023611be008d84428023615f6008d80f5802360d06008d803d802360c42008d80f380236011a009b804d802be03ca00af80f4802be03da00af8614802be0ef200af8648802be1a0200af8196802be065e00af8636802be053600af8205802be077200af80d0808320137070d004dc1c3c013708df004dc1a0c013705df004dc17bc013706a1004dc1c1401370623004dc03e4013704cd004dc1384013704c9004dc1de4013701ed004dc0b6c013701e9004dc026c015f0c6d0057c2784015f03b10057c0b84015f004b0057c15fc015f07f70057c0de4015f09dd0057c000c11ad009b80f68026e03d2009b83118026e01f2009b80a18026e1926009b86488026e192e009b86128026e03fe009b84f08026e0762009b804a83082011b070d0046c1c3c011b08850046c1884011b0afb0046c01ec011b08df0046c1e44011b01ef0046c1a84011b06630046c188c011b008d004dc079401370d8f004dc07a4013701ed004dc30ac01370c2f004dc195401370d01004dc0fd401370cf3004dc0454013701b9004dc32c40137021f004dc04e414f9008d8386802360e1e008d8442802360c42008d857d8023600f6008d846f802360d06008d8350802360cc6008d83828023601e2008d83118023601f2008d8266802360992008d83bc8023603da008d80f480236011a009b804d802be19d200af83b8802be086e00af81ca802be05be00af81e5802be066a00af82da802be144600af8002802be10da08d6804dc07a401370621004dc1874013705e9004dc06e401370a6b004dc2abc01370599004dc0fd40b49008d8266802360ef2008d80f6802360e0a008d8264802360e1a008d838780236110a008d83108023600f6008d83c88023603de008d80a1802361926008d864880236192e008d860d8023603fe008d83e1802361842008d8160826620033001f000cc371c003300190046c0234013700ed004dc026c015f04ad0057c09fc015f004d0057c1a0c015f00af006dc04c401b70cd7006dc34c401b707a7006dc364c01b70b53006dc2c7401b7078f006dc1ed401b70be9006dc074c01b70239006dc0cc401b7065d006dc074401b70655006dc183401b701bd006dc036c025b01710096c34fc025b0d4d0096c3324025b0c790096c0b9c025b03930096c04b4029b085100a6c0b4c06b1012d8311804b60e8a012d802581f5a01b7065d006dc34c401b70d93006dc188c01b700ff006dc0df401b702a7006dc0ba401b700db0096c24f4025b08710096c013c025b012d0478404c6028601318648804c612ce0dda8057c0064015f001f0057c0234015f0dc70057c03b4015f009b0057c0134015f06830057c188c015f04cd0057c07e4015f01f50057c07bc015f01eb0057c02bc02630cd70098c34c4026304b70098c04c4029b01fd00a6c1074029b035900a6c1324029b017d00a6c07dc029b01f300a6c07b4029b02db00a6c0e5c029b07a300a6c0634029b057d0398404c6015e01318698804c61b8e01318266804c603f2013180fa804c603de013180f5804c619ae0131825b804c60a660131800c804c6003e01318046804c601da0131804d804c6009a01318341804c60c4201318098805360796014d80a68056603da015980f48056605b20159816f8056602b602e080a6c371c029b001900a6c007c029b008d00a6c03b4029b009b00a6c0134029b068300a6c02bc029b0cd700a6c34c4029b062100a6c04c4029b03cb00a6c1334029b01f900a6c07d4029b01ef00a6c07ac029b04b700a6c079c029b01f300a6c25a4029b01f700a6c1324029b014f00a6c053402b3021500acc07a402b302d900acc0e5402b302df00acc076c05c1014d86e38053603e6014d80fb805360992014d8266805360efe014d81e5805360c42014d80fc8053603ea014d80f78053603d6014d825b80536009a014d834180536195a014d8525805360b4a014d86b08053613a2014d84a18053615ce014d816880536117a014d802781c72026304cd0098c07e4026301f50098c07bc026301eb0098c12dc026305330098c188c026300f90098c03fc026304850098c144c026302df0098c16d407f500af86e3802be0a6600af8294802be003200af800f802be011a00af8076802be013600af8026802be0d0600af813f802be0c4600af807c802be0a7200af80a1802be192200af864b802be029a00af82ed802be015e013180fe804c61a2601318652804c60992013180fb804c60eca013180f9804c603da0131816d804c605b201318621804c602fe013185ed804c6194e0131839d804c6010a01318246804c6011e01d48057c0064015f001f0057c0234015f0dc70057c03b4015f009b0057c0134015f014d0057c176c015f01430057c1334015f01f90057c07d4015f01ef0057c1a0c015f027f0057c03e4015f05390057c128c015f01310057c3754015f02c10057c0f2c015f06090057c2a04015f0ca70057c0ef4015f00af00acc07b406c10131800c804c6003e01318046804c61b8e01318076804c6013601318026804c6029a013182ed804c619220131864b804c6054a013180a1804c604fe01318311804c601f20131829c804c60946013182f6804c6194e01318057804c603da0131816d804c605b2013185db804c60e76013185ea804c608fe013186ec804c604020131853681cc2015f06210057c325c015f0c910057c050c015f0dc70057c1334015f01f90057c07d4015f004d0057c1a0c015f01f30057c0104015f0bbb0057c2f34015f01f70057c0854015f00ff0057c1324015f02d90057c1cec015f098b00ff401361b8e004d818f801360786004d853d8013613ae004d80fc8013603ea004d80f780136009a00af8648802be192e00af8056802be0b7600af8211802be03ca00af80f4802be043e00af83e8807b2009b0cd70026c34c40099) (ReplayFast.packedGroup 3 0x1af0204402360032008d86e380236099a008d80fc8023603ea008d80f780236043a008d800f80236077e008d8337802360bce008d8209802360d06008d816b8023603da008d81ae802360ba2008d807c802360232008d803c8023605e6008d830e802360006008d866b802361a62008d85fe802360c1e008d821080236086a008d8170802360b32008d80ff80236182e008d84a880236121a008d804480e8a00070c550001c006400070dc70001c1334000701f90001c07d4000701ef0001c08740007001f0001c0efc0007066f0001c0b5c000701ed0001c07cc000701f70001c104c000706830001c0d74000705d10001c03e4000701430001c324400070c970001c09ac000701ff0001c0d7c0007))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3bf0001c078c000700190001c104c000706830001c0b5c000701ed0001c0d74000705d10001c03e4000701430001c324400070c970001c000c01370bcd004dc07fc013702f3004dc069c0137009f004dc06140137098b004dc092c013702a3004dc1314013703c9004dc1cec01370121004dc06d401370b7b004dc1af4013707f3004dc0c3c0137) (ReplayFast.packedGroup 0 0x1c023400070dc70001c1334000701f90001c07d4000701ef0001c007c0007))))
def a5 : List (Nat × Nat) := [(1,0x2e804041fc0e407003501760ae0420178040011), (12,0xfe07203801a80ae02f00bc040011), (38,0x7f03901c00d405d02d810806001f00bc03e011), (70,0x2e803f81c80e006a02ec15c08402f00fc040011)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2790050c0cdc0143051b0050c22d40143063303f34026e020e009b832d8026e0c12009b86538026e1b8e009b855c8026e07aa009b86488026e192e009b85ba8026e083e009b81ec8026e16da0b768026c0794009b01e90026c07b4009b01f30026c07dc009b022d0026c32b4009b06230026c041c009b00f90026c371c009b031f0026c0f0c009b0a790026c0f44009b09d70026c110c009b02110026c35fc009b01f90026c1dec009b077d0026c28cc009b03530026c0134013701f5004dc07bc013701eb004dc026c01430cd70050c34c401430d4b0050c0f3c014304110050c22cc014300b90050c0144014300530050c35f413b5009b86bf8026e1b8e009b853d8026e0c46009b807c8026e1922009b86bb8026e16ea009b805c8026e0822009b802b8026e008a07e48046c0794011b01e90046c07b4011b01f30046c07dc011b01070046c371c011b05e70046c3154011b008d004dc00cc0137003b004dc00e4013703d5004dc2b6401370367004dc0f3401370609004dc026c01430cd70050c34c4014305d90050c111c014303d90050c2e340143071d0050c03cc0143005101b94026e18aa009b86e38026e15b2009b803b8026e0286009b86488026e192e009b86bc8026e083e009b82238026e00b2009b80c18026e007a009b838e8026e0172009b80288026e0fde009b83858026e0e12009b83a58026e03fe009b805080c2a011b01070046c3154011b05e70046c0794011b01e90046c07b4011b01f30046c07dc011b022d0046c32b4011b06230046c03e4011b0dc70046c0c7c011b03c30046c29e4011b03d10046c275c011b02110046c07e4011b007b0046c28cc011b02ff0046c07d4011b06090046c07bc011b01eb0046c087c011b008d004dc335c01370d31004dc352c013705d9004dc0f3c01370411004dc2e340137092f004dc03cc0137005101b9402361b8e008d81e8802361ae2008d86bc802360172008d838e80f3a00330cad000cc188c00330107000cc03e400330dc7000cc0efc0033042b000cc10a400330507000cc00bc003303c3000cc29e4003309d7000cc142400330a9f000cc196c003301f7000cc07cc003301ed000cc0064011b0a7b0046c02b4011b004d0046c335c011b0d310046c3524011b03cf0046c1044011b03b10046c11ac011b018d0046c02e4011b00670046c03d4011b00090046c1444011b04ef0046c0b8c011b013d0046c338c15c5001980f6800660cb60019830480066195a0019807c800661b8e001983668006618aa00198515800660032008d866b802361a62008d86a4802360bb2008d820880236171a008d80798273a00330dc7000cc050c00330c91000cc35e4003305bb000cc10dc0033032904bf4000e1b8e0003800c8000e05ae000380f68000e0006008d83c8802360ef2008d80f780236099a008d810e8079200070dc70001c0064000704130001c1a0c000702eb0001c079c0007035d0001c17440007001f0001c328c00070cad0001c000c011b008d004dc07940137021d004dc07bc013702e9004dc07d40137078f004dc1ed4013707cd004dc07e401370239004dc0cb40137032f004dc21540137020b004dc102c013701e1004dc0edc0137066f004dc318c01370be9004dc074c01370b9f004dc04fc0137065d004dc3484013701d1004dc04ec01370655004dc340401370113004dc215c0137021b004dc1084013703f7004dc06340137009b0057c0bd4015f0b1f0057c25f4015f02170057c008c015f02130057c1c8c015f072701c54026e192e009b86568026e1946009b85d18026e1a46009b86a78026e19aa009b867f812c2011b00030046c371c011b00190046c104c011b06830046c0b5c011b01ed0046c0d74011b05d10046c007c011b00f90046c1334011b05310046c14cc011b03bf0046c07e4011b01f50046c07bc011b02150046c0874011b00730046c023401370cd7004dc34c401370421004dc31a4013702e1004dc026c015f009f0057c292c015f05a50057c0744015f09d10057c3324015f05b70057c00140405009f83378027e01f2009f81e58027e0a26009f85768027e0e7a009f80118027e0e2208d4804dc0efc0137066f004dc1a0c01370599004dc07fc01370a4b004dc25440137090d004dc02240745008d81ae80236077e008d816b80236099a008d80fc8023603ea008d810a8023600e6008d80f68023603e6008d80fb802360826008d82e8802360286008d864880236192e008d80ff8023606be008d80c8802360156008d82a1802360fbe008d804b8241a00070cad0001c0064000702eb0001c079c00070dc70001c104c0007001f0001c328c000700030046c0794011b021d0046c07bc011b01f50046c07e4011b032d0046c0cbc011b040b0046c0784011b03b70046c023401370be9004dc074c01370ba5004dc340401370c0d004dc358c01370113004dc1084013703c9004dc0bd4013700010405402360cde008d80f280236043a008d80f780236195a008d8341802361b8e008d81ae802360ba2008d8175802360232008d803c8023618ba008d80468026e19ae009b86988026e17fa009b85898026e1556009b810d8026e0b32009b80ff8026e0236009b84aa8026e0eae009b804480e8a011b02eb0046c079c011b01f50046c07e4011b032f0046c0ee4011b06830046c371c011b05d10046c050c011b0c930046c3244011b0c970046c07fc011b035f0046c2554011b0b570046c029c011b00b10046c0f24011b0be70046c21240989000386e38000e0032000382098000e0d060003816b8000e03da000382e88000e003e0003807c8000e099a000381df8000e03f2000380fa8000e03de0003810e8000e011a000380018026e19ae009b86988026e086a009b81708026e0136009f81798027e12b2009f860c8027e14a6009f81de8027e116e009f85478053a01370d31004dc03e401370cd7004dc10d4013705e7004dc32b40137061d004dc17a4013708d9004dc183c01370bfb004dc305c013700fd004dc144c0e79) (ReplayFast.packedGroup 3 0x1982dd80066018600198001800660b86001986d4800660bee0de08001c371c0007001f0001c000c0033004d000cc0064011b02eb0046c104c011b01e70046c00cc011b01530046c0514011b03b70046c07840815004d8386801360e1e004d846f8013600660afa800cc188c00330003000cc041c0033001f000cc03e400330dc7000cc328c00330cad000cc0064009b01e50026c07a4009b01ed0026c07cc009b01f70026c0234009b004d004dc00cc0137003b004dc00e4013703d5004dc2ae401370921004dc0d9c013703cd004dc2aec01370609004dc2274013701b5004dc196c01370ca7004dc09fc0137009b0050c335c01430d310050c111c014303d90050c11ac014300f50050c00240143))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1f5000cc2ea400330baf000cc295c003301ef000cc16ec00330423000cc07ac003300c3000cc079c0033057b000cc0064003f03d1000fc01ec003f0671000fc1f3c003f0489000fc2f0c003f0585000fc29ec003f01ed000fc02dc003f05e7000fc0b64003f06c5000fc1874003f05e9000fc2364003f01010608400661b8e00198211800660786) (ReplayFast.packedGroup 1 0x330cad000cc000c00330dc7000cc0c7c003303c3000cc275c003305c3000cc07e400330c95000cc1b2c00330b4d000cc278c0033))))
def a6 : List (Nat × Nat) := [(1,0x3f81c80e006a02b80bc011), (12,0x1fc0e4070035015c084030017805e020), (38,0xaaa0e004f0214042011), (79,0x3581974bf05d005402600c203e01d80c005a02000f8044014004)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x957004dc123c013708e301dc4006e1b8e001b826e8006e03fa001b803d8006e0c42001b83388006e1922001b86b88006e03a6001b805b8006e0172001b80f78006e09c6001b80ee8006e03d6001b82478006e03ce03b88007c007c001f01050007c0064001f0cad0007c000c001f0dc70007c328c001f00a10007c03b4001f009b0007c335c001f0d310007c003c00370c95000dc2d3400370cf9000dc2ea400370baf000dc04cc003701d3000dc006c015b03c50056c2bdc015b04170056c174c015b06210056c2b8c015b005505744006e0d96001b80828006e0a72001b800d802b603fa00ad81ed802b6089600ad81b7802b6176a00ad817f802b601920ac2800dc07bc003701eb000dc19c400370539000dc128c00370621000dc2ef40037001b0056c0074015b02190056c086c015b03f70056c0114015b018d0056c0154015b03fd0056c014c0525001d836580076020a001d81de800761766001d805680bfa00370539000dc128c00370bbd000dc0854003700af000dc07a403c9000f83388003e09ba000f81eb8003e14ee000f829a8003e0b7e000f82ea8003e03fa000f80f28003e02fa000f80228003e031a000f802a8003e0c42000f80f48003e0da2000f81fe8003e15c2000f81bf8003e03da000f80ba8003e0036000f800e8003e009e000f80298003e0c9a000f81458003e0df6000f81238003e001e00db83fe8036e053200db81a98088a013700a1004dc19c401370dc7004dc050c01370c91004dc325c0137009b006dc2d3401b700db008dc046c025b03c50096c2bdc025b05c50096c18841361011b85a68046e0ce2011b86e38046e0a72011b808d804b61a26012d81ed804b602ee012d80428135a02370b4d008dc1b2c02370c97008dc324402370c93008dc050c02370105008dc32b402370621008dc3734023701ed008dc2b0c023701e9008dc0bfc023701e5008dc02b40779009b826e8026e013605348050c371c014305390050c1b34014300a1008dc325402370b4d008dc2ea402370baf008dc036c02370cd7008dc34c402370ab1008dc051c023701d3008dc07bc0237011b0096c07f4025b0b670096c0f6c025b03c50096c112c025b036f0096c1074025b04c90096c1b74025b079d03984046e0a72011b82518046e177a011b808d804b615ee012d820b804b60ba6012d856b804b603fe012d802a804b6007a097e808dc14e4023704a3008dc2ef402370621008dc07ac02370671008dc02bc023701e5008dc08640237021b008dc087c0237005502434036e1b8e00db829c8036e028600db806d8046e1a26011b81ed8046e078a011b82258046e02ee011b803f8046e0dba011b80d38046e068e011b82228046e0e8e011b835880f0201b70143006dc371c01b70621006dc01ec01b701d3006dc07bc01b701eb006dc079c01b700db008dc0f2c02370af7008dc14dc023705c5008dc079402370ae3008dc07fc023701e9008dc02f4023701ed008dc247c121100db803d8036e0c4200db80a18036e16be00db80578036e03ca00db80f48036e03da00db83be8036e0efe00db84b28036e017a0b788057c01ec015f06210057c19c4015f0bb90057c0ef4015f00ad0057c1324015f00af006dc023c01b703e30553402be0d7600af848f81cc2015b0ae30056c07fc015b01fb0056c02f4015b007f01a3402861b8e00a1826e802860a6a00a1804d8028619ae00a18698802860b7e00a185c38028600aa05d4804dc07f401370621004dc041401370143004dc324401370c97004dc35c401370b5f004dc02f4150d001f800c8007e195a001f80018007e1b8e001f829c8007e0946001f800f8026e077e009b81ea8026e0b82009b80f28026e192a009b85a68026e13c6009b80f48026e1752009b85d78026e079a009b81b38026e03da009b820f8026e177a009b80208026e03f2009b84bc8026e03ea009b80ff8026e03de009b85178026e03d601e68020c08e400830b610020c11240499001f800c8007e0006001f86e38007e0d5e001f83798007e003e004180468010609ba004181eb8010614ee004180fe8010603ca004180f48010603da004180208026e19ae009b86988026e0b7e009b82ea8026e00aa009b804d802860d5a00a18594802860ad20b1c804dc023401370dc7004dc29dc013704dd004dc07f4013703d7004dc0794013701e9004dc07b401370041004dc335c013705bf004dc34c4013705d5004dc015401370045004dc05f401370621004dc01c401370535004dc061c0137009b0050c091401430b290050c1e840143003d0050c08dc014307570050c01440589009b86e38026e011a009b829a8026e09ba009b80fe8026e07ae009b80f28026e03d2009b80f68026e0082009b866b8026e0b7e009b86988026e0baa009b802a8026e008a009b80388026e0de6009b82fd8026e0dea009b82a38026e0ac6009b804d80286014200ad825a802b603ce00ad80f5802b603de00ad83da802b617d200ad817b802b6140200ad81368353a014301f90050c1e240143081f0050c07ec01430a270050c2ec4014302030050c022c08ad009b80be8026e07ae009b80f28026e03d2009b80f68026e1b8e009b826e8026e03fe009b82cc8026e03a6009b85528026e08ce009b80f78026e0e5a009b80f58026e03ce04b48046c1bcc011b06af0046c32b4011b0ca30046c3254011b0b4d0046c278c011b05f70046c213c011b084d0046c356c011b07ad0046c2694011b06530046c18fc1595001f83798007e0d5e001f800c8007e0006001f86e38007e0bce001f85308007e1b02001f84528007e105e001f826e8007e07ae001f829a8007e0a8e001f80f28007e03d2001f80f68007e003e008d866b802361a62008d845d802360b7e008d82ea80236048a008d82cd802361706008d80f78023603d6008d80f380236096a008d80fc802360f12008d8396802360406008d853480e6a003f01e9000fc07b4003f0143000fc324c003f0c91000fc325c003f0b63000fc07fc003f01fb000fc260c12c9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x747046b4003e0006000f86e38003e003e000f83388003e001e001986048006609ba001980fe800660c420019803d8006600360019866b800661a62001982df800660baa0019802a800660032009b853b8026e08d6009b80228026e15c2009b807a8026e0da2009b82a38026e020206d8800cc003c00330c09000cc371c00330003000cc007c0033001b000cc335c003305bf000cc34c4003305d5000cc0154003303d7000cc0794003301e9000cc07b4003304dd000cc07f40033007b000cc1884003300ff000cc19c400330105000cc006401370c19004dc2e44013700e9004dc079c01370245004dc12d401370183004dc00f401370343004dc1e2401370433004dc013c01370095004dc01840137) (ReplayFast.packedGroup 2 0x1b86748006e0e0a001b86178006e03da001b80f48006e05b2001b81ca8006e03ca001b81a78006e0992001b803f807fa00330705000cc050c00330c91000cc325c00330c2f000cc07b4003301e9000cc0794003303cb000cc0ef4003304c9000cc05dc003301ff000cc07ec0033007f000cc1b74003301a7000cc0d1c0033))))
def a7 : List (Nat × Nat) := [(7,0xfe07203801a80ae042017805e020), (12,0x15542020fe06a0270130085030817807c020), (13,0xaaa0fe07c035016c0ae04281840bc03e010007c03200e), (14,0x2e803f81f80f8070034017409c04c024410808003701840bc03e017808003e019), (32,0x6b107c027810808003f81f40c205e010007803a019), (70,0xe406a027c122084)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd390057c1cb4015f00f501c6402b61b8e00ad8266802b603f200ad80fa802b603de00ad80f5802b603ce00ad8299802b60c4600ad80f4802b6043e00ad80f6802b6030600ad801e802b6086600ad8205802b603c200ad81dd802b6093e00ad8027802b6068a0a308050c371c014304cd0050c07e4014301f50050c07bc014301eb0050c12dc014301e70050c14cc014305310050c14a4014306230050c173c014302df0050c16b40143018d0050c0114014301e90050c087c014301030050c07b401430a310050c1df40143004f0050c0194014303af036f4026e099a009b80fc8026e03ea009b80f78026e03d6009b825b8026e0a66009b82988026e0796009b804d80286000200a1840580286154600a1810f80286013e02e0804dc07e4013701f5004dc07bc013701eb004dc12dc01370623004dc173c013702df004dc07a40137021f004dc07b4013703e3004dc008c15d9008380fc8020e03ea008380f78020e03d60083825b8020e0d06008383118020e05b60083810a8020e03e6008383be8020e03d20083816c8020e072a008380fb8020e05c20083816f8020e12b20083807f8020e02b6008383498020e0d22008382578020e02f6008382b38020e085e0083824b8020e077a0083839d8020e000a0083800481562003f0c7d000fc216c003f083f000fc0464003f04f5000fc01d4003f006f000fc1b4c003f0a97000fc0b64003f015d000fc059c003f015f000fc05a4003f0215000fc25bc13f9001b83118006e1b8e001b81df8006e07b2001b82238006e1572001b856c8006e16a6001b86c98006e02fa001b80c68006e008a001b80348006e047a001b80c18006e007a001b82be8006e00a2001b816281d5a001f0dc70007c0c7c001f05c30007c1044001f03cf0007c0f44001f09d90007c29ec001f06230007c015c001f017d0007c0634001f00450007c2c74001f05090007c07dc001f07690007c07cc001f057d0007c07b4001f07a303984000e1b8e000380018003e001e001b80838006e0036001f861c828ea0037000f000dc041c00370003000dc371c0037001b000fc0bac003f0403000fc104c003f01e7000fc3254003f0d75000fc21a4003f008d01f84006e001e001b80838006e1b8e001b800d8007e192a001f84638007e1aea001f868b8007e10d2001f80468007e178a001f85d48007e175e001f80f28007e03d2001f80f68007e003e008381f88020e03ce008380f58020e03de008380fa8020e03f20083811c8020e065e008382d08020e05fe008380fe8020e03fe008380fd8020e16de008385b280ba2003f01f3000fc07dc003f022d000fc0c7c003f03c3000fc275c003f0443000fc1044003f03cf000fc0f44003f05bb000fc108c003f0211000fc1dec003f077d000fc19c4003f007b000fc030c003f0585000fc0d4c003f00b902ba4006e195a001b80078006e020e001b80018006e1b8e001b86518006e0b86001b826e8006e03fa001b83108006e0036001f82e08007e0062001f80168007e0ce2001f803d8007e0a6a001f82a38007e0c12001f80da8007e113a001f800f8020e19ae008386988020e0f2a008382df8020e0baa008380418026e14ee009b82358026e01ea009b84168026e0db2009b82538026e0456009b80d981f9a010701130041c19c401070b8d0041c3154010700f30041c0914010703730041c01440685001f80078007e020e001f86e38007e0006001f82e18007e09ba001f80fe8007e0036001f82e08007e005a001f82a38007e0cb6001f80188007e0a6a001f83048007e194e001f803d8007e0ce2001f83108007e07ae001f80a18007e1926001f86488007e192e001f86b88007e03fe001f80fd8007e017e001f80608007e003e0083853b8020e16de0b76800fc000c003f0dc7000fc1374003f0c97000fc07ec003f0c91000fc07fc003f01a7000fc324c003f0143000fc003c003f05c3000fc1704003f002d000fc151c003f0031000fc14d4003f01fd000fc0f5c003f0107000fc204c003f0d79000fc0914003f05bf000fc2df4003f033d000fc0dc4003f044d000fc07bc003f07d5000fc1d5c003f045f03db4006e0c42001b81eb8006e03ca001b86e38006e09ba001b84178006e1ab2001b84238006e14ee001b808c8006e048a001b800d8007e19ae001f86988007e0b7e001f82ea8007e16a6001f802a8007e0f42001f801e8007e0eae001f83948007e00a2045a800dc07a4003701ed000dc2e6c1b0d000f80018003e1b8e000f80078006e05ae001b82018006e0826001b80f68006e0036001f83c88007e0ef2001f80f78007e099a001f810e8079200370c8d000dc3254003702d7000dc07b400370dc7000dc0d74003705d1000dc2d34003709e3000dc2ea400370baf000dc0f24003701ff000dc16640037035f000dc2d5c003701ef000dc0874003701e5000dc13340037097901de4003e0006000f86e38003e001e001b83868006e0e1e001b851d8006e192a001b84f38006e0036001f820d8007e0c860518800dc000c00370dc7000dc003c00370a3b000dc325400370c8d000dc328c0037070d000dc1c3c003708df000dc219c00370673000dc279c00370885000dc17bc0037084d000dc2bec0037007b000dc006400370c81000dc1d54003700f7000dc006c003f07dd000fc007c01070d010041c342c01070c2b0041c07b4010702db0041c07a4010701e50041c0b84010702df0041c0ef40107005505704007e0e1a001f83878007e110a001f803d8007e0e0a001f86178007e03da001f816d8007e03d2001f80f28007e077a001f82648007e02ee001f81a28007e09ae001f82cc8007e011e001f80418007e0d7608d6800dc1c340037070f000dc237c00370c95000dc219c00370673000dc279c00370885000dc3234003705ef000dc213400370afb000dc01ec00370019000dc1d54003700f7000dc188400370ab1000dc33a40037001b000fc32fc003f0cf3000fc30ac003f01ed000fc07a4003f02d9000fc0b7c003f02e1000fc0154090d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xa18311802860ba600a184cb80d5a0137040b004dc0784013705cf004dc105c01370355004dc11040137004f01f14020e00060083863e8020e10b6008386368020e107e008385928020e0f4e008382568020e1b62008380078020e0d060083800d8020e003e008383118020e1b8e008382668020e0a52008382708020e0a62008382998020e03f2008380fa8020e03de008380f58020e096e008380418026e013600a1830480286014200ad8056802be05c200af82d6802be031a00af8022802be02fa00af832d802be0cea00af80da802be0afa00af80de802be1af600af80578036e007a00db82c38036e092e00db8080821f2015f01f90057c07d4015f01ef0057c0b64015f040f0057c07b4015f) (ReplayFast.packedGroup 2 0x286065a00a182058028603c200a1819880286047200a183dd80286076600a182e780286043200a181aa80286088200a180f580286009e00a183fa80ba20137040b004dc07840137078f004dc1eec013701f1004dc07dc013707cd004dc188c0137009b0050c0284015b08b30056c012c015b07450056c1fdc0ead))))
def a8 : List (Nat × Nat) := [(1,0x1fc0e4070035015c05e), (7,0x10007203801a80ba05b02b015009e048018005e020), (13,0x10007203501740b605602a013c050017808003c011), (15,0x7f83901a80ac05402780c205e01f80bc04001f), (65,0x17401c80e006a02b812008402f00bc040011), (77,0xeac70332f955416c0ac05402600e405e01f00c005e022010007c024011), (80,0x6b12e895541740b605602a00c805401f00c005e028010007c01c004)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x865002bc144c00af0187002bc05dc00af03fb002bc0cac00af0043002bc067c00af0319017d400f6024e003d8346800f60d2e003d80f6800f6001a003d816d800f603d2003d80f2800f6077e003d8046800f607ae003d8379800f6195a003d86e3800f60a62003d8270800f60d2a003d8651800f618f6003d86e5800f61ba2003d8170800f613c2003d81cb800f60ca6003d80c6800f6007a005786258015e05b2005781448015e02fe005780338015e0916005781d78015e02020057821d8015e10c2005781bf8015e10fa04fe801ec0efc007b06f3001ec1a5c007b068d001ec17ec007b0db9001ec218c007b06f505754003603d2000d80f280036077e000d80468003607ae000d86e3800360a62000d86c0800360be2000d861b800360796000d8006800f605be003d821c800f61472003d8289800f6030e003d8698800f607f6003d86d2800f6002a003d8021800f60af202d88006c31ec001b0cd70006c36941b91000386e38000e0006000d863e80036107e000d842d80036001a003d83c8800f603de003d800d800f605ae003d810e800f603da003d80f2800f6099a0778800dc1c3c0037070d000dc1e4400370b25000dc31b400370dc7000dc2d4c003704cd000dc1de4003701ed000dc312c00370397000dc0b6c003701e9000dc0b64003702e1000dc0b7c00370183000dc01540037018d000dc230400370051000dc014c0037052f000dc0b1c040d000d80018003618fa000d841f80036164a000d842d8003618da000d83d380036095a000d86e380036195a000d86d880036001a001b807c8006e192a001b86618006e169a001b84f18006e1aca001b85d78006e0266001b85668006e0036003d82e8800f60826003d820a800f60842003d8007800f60792003d81af800f603fe003d8018800f613fa003d806482c4200370c7d000dc1e9c0037085b000dc20fc003704ad000dc36c400370acd000dc07cc003701f7000dc32d40037012f000dc2c6c00370119000dc371c0037001b001ec007c007b003d002bc00c400af002d02e2400f618fa003d841f800f610b6003d83d3800f6095a003d86d8800f6159a003d80f9800f603ee003d800f800f61b8e003d858d800f60232003d865a800f6025e003d800d800f6175e003d86b2800f6007a0057802b8020e00aa008380348020e16a60083858e8020e164e0b108034c07cc00d301f70034c133400d30b6902644015e0ba6005782de8015e07a6005780c38015e15aa005780d38015e00fe005780648015e0fc2034a801ec105c007b05cb001ec1734007b0425001ec0214007b0197001ec069c007b007f001ec03240941001f86e38007e063e001f82088007e079e001f82848007e00aa0b1c800dc0f6400370447000dc2ae400370ad9000dc015400370375000dc01140037003d000dc01440dc1000d80018003618fa000d841f80036164a000d842d8003618da000d83d380036095a000d86d8800361b8e000d80068006e0806001b82098006e001e001b80198006e1b8e001b863e8006e107e001b85928006e10b6001b86368006e0f4e001b82568006e1b62001b80078006e0cde001b82108006e082a001b80be8006e00b6001b83418006e0ba2001b81758006e0036001f80f28007e043a001f85958007e05ea001f80f78007e05d2001f80358007e02fe001f83c78007e0f6a001f83fa8007e165a001f82d48007e03fe001f832a82cba00370dc7000dc31f40037083f000dc2c940037085b000dc31b4003707a7000dc12b400370db1000dc003c00370421000dc10540037017d000dc016c00370683000dc0b5c003701ed000dc0bac003701e7000dc1744003704cd000dc14a400370531000dc14cc003701f9000dc2cac003709ff000dc2a24003701f5000dc04640037018d000dc07bc0037009f000dc0bcc0037001b000fc0eec003f01e1000fc102c003f0949000fc05d4003f0199000fc066c003f0049000fc0194003f05a9000fc1c1c003f0527043b4006e031a001b83378006e02fa001b802d8006e02f6001b82b38006e0afa001b85188006e0e5a001b801181d12001f02eb0007c079c001f01530007c0514001f03b70007c07840815000d80018003618fa000d841f80036164a000d842d8003618da000d83d380036095a000d86d8800361b8e000d800780036001a001b81eb8006e048a001b853b8006e0baa001b82df8006e0b82001b85a98006e00d6001b80c18006e007a001b83b78006e031a001b80228006e00aa001b83388006e0e52001b823b8006e0cf6001b80298006e058e07568006c31f4001b083f0006c2c94001b085b0006c31b4001b07a70006c12b4001b0db10006c371c001b06230006c006c001b042b0006c00cc001b0b530006c364c001b03d90006c111c001b0ab90006c2b64001b078f0006c2c74001b00690006c118c001b05610006c0034003f075b02354006e18fa001b841f8006e164a001b842d8006e18da001b83d38006e095a001b86d88006e1b8e001b818f8006e0822001b81e78006e07a2001b84ec8006e14f6001b802b8006e163a001b85288006e03ee001b80f98006e1546001b84608006e001a001b802980aea001f00030007c31f4001f083f0007c2c94001f085b0007c31b4001f07a70007c12b4001f0db10007c371c001f000f000dc0f5c00370245000dc29dc003705d5000dc16fc003705c1000dc2d4c0037006b000dc00f400370055000dc19c4003707b5000dc1ca400370b1d000dc013c0fe9000f80018003e18fa000f841f8003e10b6000f86368003e164a000f83d38003e095a000f86d88003e001e001b86e38006e0c46001b83418006e0036001f800f8020e010600a185a9802861b2600a180f8802860f1e00a183da802860f9a00a1858e8028603ee00a1811c80286065a00a1819780286066200a181d9802860f7600a182058028603c200a18050802b6015a00af8459802be009600af83a2802be0fee07568056c188c015b021b0056c0d5c015b01eb0056c0d0c015b02e90056c013c12f9) (ReplayFast.packedGroup 3 0x705001ec369c007b0a03038b4003603da000d80f48003603ca000d81df800361b8e000d8299800360a62000d8270800360d2e000d834a800360d1a000d8093800360a72000d8651800360de6000d80468003607ae000d8006800f605b6003d801e8015e05be0057821c8015e00ae006186258018605b2006181ca801860306006180bf801860e32006182498018600c2006780338020e09f6008381848020e01fa008382058020e10c2008380f08020e0202008381dd8020e0916008380bd8020e07ce008386908020e0b22008380c88020e0166036e802bc0b7c00af01e5002bc0f5c00af03bf002bc1bcc00af0697002bc1a3400af0127002bc1b6c00af05fb002bc36e400af06ad002bc218c00af))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd2d000fc31b4003f0b25000fc36dc003f003d000fc19b4003f08bf000fc1044003f03cf000fc2764003f0a7b000fc007c00af01ed002bc05f400af0055002bc1dcc00af039502b7400f61b8e003d8223800f6077e003d81ec800f600aa0dac8006c000c001b0dc70006c2864001b0da30006c07b4001b01e90006c0794001b04cd0006c0034007b) (ReplayFast.packedGroup 1 0x1b00030006c1a54001b068d0006c049c001b0dc70006c0034003f0c7d000fc20fc003f))))
def a9 : List (Nat × Nat) := [(1,0xe4070035015c05e), (6,0xe4070035015c02f), (7,0x555057027805c01e), (13,0x8003901a80ba05b02b810a02f), (52,0xcba5d02aa83f01f006102f00b4052020)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x57002dc091400b70a77002dc137400b701fd002dc07fc00b701fb002dc2e6c00b706e9002dc232400b7007d03964015e0006005780068015e003e0057866b8015e007a005780f28015e0082005780f48015e03da005783a98015e0232005786458015e175e005786808015e0032005786dd8015e0222005784578015e0066005785f48015e03de0057810a8015e03d60057810f8015e1792005785cd82e62008301e90020c07b4008301f30020c07dc0083022d0020c371c0083031f0020c0f0c008304430020c08440083077d0020c12ac008302ff0020c1b5c1b0d003d866b800f60006003d83a9800f60d16003d8556800f60286003d808c800f61916003d85d7800f6001a003d800f800f6095a003d8680800f60032003d86dd800f60222003d86e3800f607ae003d8337800f6007a004185f1801060d06004180208015e03da0057816d8015e03d2005783af8015e05c2005780bf8015e17b6005785ec8015e002e005781a28015e1bb20057823f8015e03b2005780118015e0e620057830a80de2008300030020c322c0083001f0020c371c008301110020c340400830baf0020c1d4c00830cd70020c050c0083003d0020c2f8c008304cd0020c07e4008301f50020c1a2c00830aad0020c0f5c008301190020c1ad40083000d0020c12b40083010b0020c0064008301050020c36ec008301f30020c1dfc008301f70020c1324008301fd0020c07ec00830041002bc285c00af0215002bc376400af00ab002bc064400af0bd105ec4010600060041864580106175e004186e38010603e6004180fb801060992004180fd801061a02004180ff8010603fa0041800f801060222004183a98010619ae004180a180106007a004185f1801060d16004185568010607ae0041808c80106001a0041825680106003200418082801061b76004185f08010613160bd8801ec0464007b03c3001ec1044007b0a7b001ec16ec007b0509001ec108c007b018d001ec07dc007b00ab001ec1444007b01f3001ec02ec007b01ed001ec1ee40ebd001f80018007e001a001f86808007e0bda001f800c8007e1b76001f86458007e0222001f86e38007e1946001f83668007e0bce001f86958007e0bd6001f83548007e1a5e001f852d8007e0e0a001f83868007e0e1e001f82f78007e0bbe001f844c8007e11a2001f86838007e1932001f86878007e020e001f846f8007e110a001f866f8007e18ea001f84628007e094a001f86178007e1476001f818d8007e022a001f806f8007e03da001f81198007e03d2001f816c8007e0c5e001f80f28007e17b6001f81398007e0992001f839d8007e027a001f80ff8007e03f6001f80428007e032606ea800cc000c00330dbb000cc322c00330dc7000cc328c0033001f000cc0064007b003d0020c06a4008301ab0020c1c140083070d0020c1c3c008306630020c17bc008305df0020c226400830ba70020c237c00830afb0020c337c008301e50020c17e4008305ff0020c28ec008304cd0020c08cc008301d70020c1a0c008307790020c0b6c00830041002bc0abc00af01cd002bc094400af0d33002bc37641451004182fc8010603ca00418645801061b8e00418651801060c3a00418693801061b720041848580106141600418380801060a2605b6801ec0064007b001f001ec000c007b0dbb001ec322c007b0dc7001ec14e4007b04a3001ec2f4c007b0827001ec2ea4007b0baf001ec0f54007b03bf001ec0f44007b0ad9001ec2ae4007b0447001ec107c007b0bbd001ec0794007b006d001ec02ac007b0191001ec07a4007b01ed001ec00f4008305c10020c297400830b4d0020c0d9c008303cd0020c00dc008300850020c2f5c00830041002bc0d4400af0d31002bc258c0b79003d8001800f61916003d85e9800f6077e003d80f2800f603d2003d80f6800f61b8e003d81ea800f60032003d855c800f6104e003d856c800f600da003d85d7800f6083e003d800f800f6088e003d81e8800f61752003d86dd800f60222003d801e8015e07b2005786aa8015e1a62005783458015e1736005785eb8015e03f20057801d8015e0072005780fa8015e06ce005781e68015e03de005780da8015e1a2a005780f58015e0a36005785ce8015e0dd20154801ec0efc007b01e5001ec07a4007b01ed001ec07cc007b01f7001ec08b4007b0ab9001ec05fc007b006d001ec05f4007b005b001ec0ce4007b05a7001ec146c007b06b1001ec1064007b0649001ec0014007b039f001ec1cd4007b0449011d40066003e00198001800661b7600198645800661b8e00198651800660d9a001982f3800661a56001982f58006610f60019865c80066035200198386800660e1e00198331800660bde001982ef8006611320019860d8006611be0019857d8006619be00198357800660bfe001986c080066114a0019851d8006603ae001981cc800660d06001986ef8006608020019826780066093600198617800660032003d807e800f603da003d8307800f603d2003d8435800f6022e003d80f2800f6086a003d8289813ca003f0003000fc36ec003f0c8b000fc371c003f05ed000fc007c007b003d002bc1c1400af070d002bc1c3c00af05ef002bc177c00af0899002bc2e9c00af0afb002bc337c00af01e5002bc17e400af0a3b002bc133400af0701002bc341c00af0d25002bc0ef400af0dd9016d400f60006003d8006800f6003e003d8256800f61a02003d86dd800f61916003d86e3800f617a6003d85d7800f60ea6003d866b800f607aa003d81df800f607a2003d856c800f61572003d8152800f60232003d8345800f60cfe003d80f2800f6155a003d80f4800f60b82003d80f6800f617ae003d801d800f60072003d81b3800f6079a003d86c283622003f0dc7000fc34ac003f0d41000fc1c34003f070f057d400361916000d830f823fa00070dc70001c000c001b01270006c0034003f02d7000fc104c003f01ed000fc19b4003f0ab5000fc003c003f0c7d000fc20fc003f0d2d000fc2c941b6d) (ReplayFast.packedGroup 3 0x70d002bc1c3c00af06a1002bc17bc00af05df002bc226400af0ba7002bc1f1400af08df002bc221400af0cdf002bc079400af0109002bc10ac00af0a3b002bc133400af04c9002bc30bc00af0927002bc30a400af01ff002bc0b6c00af02d9002bc154c00af024b002bc017c00af07d304ee400f60006003d8006800f6003e003d8256800f61a02003d82f6800f61916003d85d7800f6054a003d801e8015e1b0a005783cd8015e054e005782d78015e1942005782048015e0c7a005780678326a007b0cd7001ec000c007b0753001ec1a2c007b0aad001ec050c007b0119001ec322c007b0baf001ec007c007b000d001ec3404007b0dc7001ec00f400af01e5002bc07a400af01ed002bc010400af))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3d80fc800f603ea003d81e1800f60822003d853d800f60a0e003d85f2800f60b76003d8284800f60846003d80c6800f60b56003d80fb800f60156003d80f9800f60a22003d80f6800f60176003d83dc80b62003f0019000fc0414003f0003000fc36ec003f0c8b000fc371c003f05ed000fc3404003f000d000fc007c007b003d002bc1c1400af) (ReplayFast.packedGroup 0 0x3d86e3800f6099a))))
def a10 : List (Nat × Nat) := [(1,0x7203801a80ae), (6,0x2dc15e0a9), (12,0xfe07203801a801e), (15,0xfe07203801a80a9), (30,0xba00fe07e03e01c80e005d02d81600ac04f02100c002e), (32,0x2fc84041fc0e407002e816c060)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcdf001ec28ec007b0683001ec0414007b004d001ec23a4007b0885001ec2264007b06a1001ec198c007b0705001ec322c007b04cd001ec1324007b0779001ec2814007b01ed001ec07a4007b02df001ec10d4007b02e1001ec05f4007b003d0020c0b6c0083018d0020c010400b70057002dc0b6400b70959002dc03fc00b70a23002dc277400b7059f002dc11fc00b70005046b4015e19160057830e8015e0c3e0d068020c1334008307790020c0b6c0083018d0020c1c14008304c90020c1c340083070f0020c2214008308df0020c177c008305ef0020c1a84008301fb0020c3764008305430020c0ce4008309dd0020c018c00830725046b400f60bde003d82ef800f619be003d8266800f60ef2003d80f6800f603d2003d821a800f605be003d8382800f60992003d8386800f60e1e003d846f800f61476003d8341800f6020a003d8026800f61132003d8645800f60bce003d82f5800f61836003d865c800f605b2003d80ff800f612b2003d8506800f60c12003d8511800f61a0e003d8133828fa004300190010c0414004300030010c36ec00430c8b0010c371c00430d2b0010c209c00430ba90010c2ebc00430021001ec26dc007b0d55001ec34c4007b068b001ec23cc007b003d0020c0794008301e90020c010400af01ed002bc07cc00af0057002dc016c00bf005f0030c00cc00c300310030c00b400c304dd0030c14d400c305470030c07f400c301ff0030c07ec00c301b50030c2e6c00c306e90030c3454040d005f80f28017e03d2005f80f68017e17ae005f866782e5200b7021f002dc091400b701ef002dc00cc17d1005784db8015e1b8e005786518015e12560057853b8015e00660be8801ec0084007b0003001ec34c4007b0d55001ec1a2c007b08f3001ec050c007b09b7001ec322c007b0baf001ec2ea4007b0827001ec34ac007b001f001ec0064007b0105001ec36ec007b0dc7001ec14e4007b04a3001ec0f5c007b066f001ec00f400af0be3002bc1a0c00af0057002dc016c00bf017f002fc2f6c00bf03cb002fc017c00c301ed0030c07a400c302df0030c2f7400c303bd0030c005c00c303450030c376400c3047f0030c076400c3008f0030c1cc400c301d50030c01f400c3008501004017e1b8e005f82668017e03e6005f85cb8017e03ee005f80fe8132200b70057002dc000c00b70c8b002dc34ac00b70dc7002dc209c00b70ba9002dc2ebc00b70021002dc26dc00b70d31002dc050c00b7003d002dc2f8c00b704cd002dc07e400b701f5002dc07bc00b70d55002dc1a2c00b708f3002dc0f5c00b7001f002dc006400b70105002dc36ec00b702d9002dc087c00b701ed002dc0b7c00b701f3002dc1dfc00b701f7002dc132400b70dd9002dc07f400b701fb002dc0ef400b700ab002dc064400b70bdd002dc2f440795005780018015e1916005786958015e1b8e005784138015e1752005785d78015e0042005784db8015e1a62005780a18015e007a005785f18015e099a005780fc8015e03ea005786aa8015e0d16005784798015e07ae0057800f8015e0032005780828015e1b76005786518015e05b6005784958015e17be005780f98015e03d20057816c8015e03ee0057816f8015e17c2005782648015e0796005780fe8015e03fe005785ee8015e131603bc801ec0f0c007b0a7b001ec16ec007b0509001ec108c007b01f7001ec02ac007b0191001ec07cc007b0511001ec07b4007b00bb001ec1ee405b100218001800861916002185d780086175200218413800861a560021865680086003e0021800c80086020a002186dd800861b8e0021829c8008609460021801e8008603ca0021802b8008600b60021802f8008600c200218033800860066002180348008603ce002181778008603d6002180c18008603de002180fa800860f1e002180fc8008604720021817f8008603fa0021811c8008605fe002180bf80086177a0021842a800860976002180108206200d301070034c000c00d30c8b0034c2ea400d30baf0034c0a9400d308270034c34ac00d304ad0034c27dc00d3042d0034c12cc00d3065b06c44019e00c20067800c8019e0006006786958019e1916006784138019e007a006780f28019e00b60067802f8019e195a006785d48019e175e0067802b8019e1b76006780888019e17d2006780f78019e03d6006785cf8019e065e0b988030c006400c300030030c34ac00c30c8b0030c209c00c3003d0030c079400c3005b0030c017c00c30cad0030c2ea400c30baf0030c015c00c30dbb0030c044400c302ed0030c087c00c30b9f0030c07bc00c301a30030c06940fa9005f80358017e18c2021e802dc000c00b70cad002dc322c00b70ba9002dc2ebc00b7003d002dc079400b70057002dc07a400b70827002dc34ac00b70019002dc36ec00b70111002dc0ba400b70215002dc07ac00b7021f002dc07d400b701f9002dc08e400b7032f002dc0bfc00b70b9f002dc01e403f9005780f48015e03da005780f98015e03ee005786458015e104e005786958015e0222005786e38015e063e005781e18015e08220057853d8015e0b76005782118015e0082005785c98015e0efa005783bf8015e031a005780618015e11fa005780d38015e0156005786828015e01820057809980a72007b0003001ec322c007b0827001ec34ac007b04ad001ec2ebc007b0ba9001ec007c007b0019001ec0414007b0dbb001ec0444007b0dc7001ec00f400af0be3002bc015c00b701ed002dc2f3c00b702db002dc13d400b701e9002dc0b6400b703d7002dc0b7c00b70435002dc0b8400b7066f002dc256400b700ff002dc2f6400b70345002dc376400b7047f002dc001c00b70023002dc131c0e61005786e38015e099a005780fc8015e03ea005780f78015e0a52005782558015e03e6005783be8015e0efe005783c48015e03ee005782648015e03fa005782cc8015e03fe005780fd8015e00ae005b80f48016e043e005b810a8016e0fa2005b836b8282200af02df002bc01a405c1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x21001ec1c14007b070d001ec1c3c007b0663001ec1a84007b05ef001ec177c007b0899001ec237c007b0885001ec337c007b0a3b001ec0134007b0683001ec0104007b01e5001ec1334007b0529001ec1324007b003d002dc1de400b7078d002dc12ac00b70a05002dc10c400b70d33002dc0b6c00b701fb002dc376400b700ab002dc064400b709dd002dc144400b700bb002dc025c00b7071303a7401061b8e0041801080106003200418082801060006004182f7801060bbe0041866f80106147600418026801060e1a004183878010611be0041844c801061b76004180f480106174e004180f6801060bce004182f58010619720c2e801ec1c34007b070f001ec237c007b05ef001ec177c007b) (ReplayFast.packedGroup 2 0x1f82668007e03f2001f80fa8007e03de001f80f58007e03d2001f810e8007e03da001f825b8007e00f6001f83c58007e15d6041c800cc17cc105d00038001800660032001f83608007e1a5a0dbc800cc000c00330c8b000cc371c00330dbb000cc0064003f0105000fc007c0043))))
def a11 : List (Nat × Nat) := [(1,0x3901c00d4), (12,0xe106a02ec13e084), (15,0xbf25d02aa83f815c0ac054027007e02000f806402200e), (43,0x3f416e0af)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1eb0026c079c009b070f0026c1c34009b004d0031c079400c702190031c363c00c701e90031c35b400c7092f0031c07b400c7004b0031c1de400c706cf0031c14dc00c7053f046b401361476004d801e801360c46004d807880136099a004d83bc80136124e004d80f68013603d2004d821c8013605be004d82da8013607f6004d836780136050a004d82898013611ae004d8004835aa009300030024c321c00930c7b0024c2b7c1649004186e38010600220041801e801060f22004180f78010603d600418386801060e1e00418442801060006004185a2801061476004180d4801060bce0041837680106190e0041864280106194600418662801060be6004186c080106114a004182f8801060fda004184df8010604f6004181318010619ba0041830b8010605620041825e8010609d200418137801060376004180898010618e6004183168010603860041813480106193e004182528010604ee00418097801060082004981da801261b560049810c8012609aa0049856b8012600a2071c8020c000c00830c870020c17c4008305f30020c185c00830c730020c044c008300110020c1fb400830d810020c3314008300350020c371c0083003d0020c1c340083070f0020c221400830b450020c28ec008306ed0020c018c00830c710020c1dc4008304cd0493400d61b8e00358008800d6007a00358386800d60e1e00358442800d60006003585a2800d61476003582f3800d60d9a00358376800d6190e0035808c800d60d560035803d800d600ee0035857d800d6138a00358452800d6006a004180f280ed2007b0791001ec07bc007b02d7001ec0874007b01ed001ec0794007b04cd03bc400d6000600358643800d6023200358355800d60022003583c8800d603de003580f5800d603ce003586e3800d60e1a00358387800d6110a003585a2800d6147600358376800d6198a003583f6800d6183a003580f6800d60ef200358266800d618e205368008c000c002306ed0008c2d1400230c870008c371c00230d2b0008c335c00230d310008c274c00230a3d0008c00640023003d0008c0794002301e90008c07b4002301f30008c07dc002300350008c0134002300110020c041c0083099f0020c319c00830cfd0020c079c008302f10020c0bbc008301130020c07ac008302eb0020c07bc008301f50020c1e3c00830d570020c07e4008308f90020c08e4008307f10020c0bfc0083096d00ff40046009a001186e3800460006001185a2800461a56001186438004619ae001184e980046147a0011801e8004603ca001180f48004603da0011801a8004611ee00118153800461a62001183d3800460d9a0011837680046190a0011809480046002200418201801060b7e0041826e801060baa004182a38010615a60041833880106030e004180fe8010602fa0041802a8010602ee004180c9801060c420041824380106048a0041830e801060d66004182f4801060372004185fd80106026e0041807e801060516004181c780106074e004180248010604420041801f801060cf2004182af811820023004d0008c371c002300030008c2d1400230d2b0008c321c00230cd70008c274c00230a3d0008c00f4002301e50008c07a4002301ed0008c00d4002308f70008c34c4002300410008c017c002300110033c0f2400c701710031c189c00c705e30031c106c00c7064f028c4004600be001183378004603ca001180318004605d6001182108004605ea001180f380046030e00118000800460022006781d38019e08e6006780bb8019e077204c48031c365400c701ef0031c07d400c701f90031c08e400c7032d0031c0cbc00c703310031c0ecc0135005f86c98017e05d60b128020c00d40083066f0020c013400830dc70020c000c00830b450020c34ac00830c870020c335c008309d30020c28f40083003d0020c0794008301e90020c07b4008308f70020c07cc008301f70020c1bb400830c850020c1b6c0083061d0020c2b7c008305e90020c2aac00830bfb0020c044c008306b10020c03f40083028b0020c013c0083005f0020c01040791005f830e8017e137a005f83108017e11f2005f832080f02009b00350026c371c009b00030026c2d14009b0d2b0026c321c009b0cd70026c274c009b0a3d0026c00f4009b01e50026c016c009b005f0026c0184009b0dab00264018608060061826e8018600f601fc802fc051c00bf0c5d01ae401361b8e004d8695801360006004d864380136147a004d801a8013600b6004d808c80136168a004d866b8013613a6004d801e8013603ca004d837680136190a004d836d801360c3a004d856f8013617fa004d85558013617f6004d8089801360d62004d807e8013200b703c9002dc01ec0789004d8337801360a72004d80208013600f6004d82258013606b2004d81ed801360782004d80c4801360002004d80bb801360bc6032a8020c0bac008304210020c08740083035b0020c079c008301870020c0004008301ef0020c178c008301f50020c0cac008301f90020c05dc0a01003586e3800d60006003585a2800d61a5600358643800d619ae003584e9800d6147a0035801e800d6003200358698800d60dda00358642800d60b82003581e6800d606ce00358007800d6088e0035801a8010602ee004186c980106014600418579801060c3a004182f480106002a004185fd8010601fa0c6e801ec0064007b0c87001ec34c4007b0529001ec14cc007b0c37001ec0f5c007b03bd001ec0f2c007b0945001ec05dc007b03bf001ec007c007b0021001ec0b7c007b0435001ec0b84007b0513001ec061c007b017d001ec064c007b0007001ec2bac007b0741001ec1c7c007b046d001ec0fbc007b02f9001ec21cc007b05e3001ec192c007b019d001ec1a64007b04d3039540086099a002180fc8008603ea002180f78008603d6002180f480086043a002180f680086096e0021847b800860f160021857582bba003f03cb000fc0f5c003f001f0010c0b7c004304350010c061c18b5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x41823a801060c2e0041815b80106025e0041812b801060a5a004180dd80106022e00418474801060cd60041812a80106020e004180e7801060596004182538010604fa00418090801060082004980f2801260432004985898012607ee0049810f801261106004981c08106a008304cd0020c0f2c008307790020c07b4008308ab0020c07a400830381016f400d61b8e00358008800d60e1a00358387800d6110a00358001800d6168a0035851d800d6007a00358310800d6006a004180208012615f600498335801260092004d8083801361b56004d862a801361136004d828c801360c86041a8024c0124009b00030026c2d14009b0dc70026c28ec009b003d0026c188c009b07910026c07bc009b) (ReplayFast.packedGroup 2 0x118001800460dda001185a280046190e00118642800461b8e00118651800460d9a001182f3800460022003580d4800d60f2200358386800d60e1e0035851d800d603de00358442800d603d60035801a801061916004186b7801061a060041862f801061a0a004182f5801060d520041843d8010615be0041864080106138e0041860f8010615f6))))
def a12 : List (Nat × Nat) := [(8,0x7f03901a80bb), (15,0x5d02aa83f815c0ac054027013009001f808003e00e), (16,0xbf25d02aa83f815c0ac054027007c02000f806402200e), (30,0x2aa82b810a02e), (45,0x15541fc0ae04c00fc03e018), (47,0xba20ae05602a0062011), (48,0x15541fc0ae04800fc03e010)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8890004c34ac00130dc70004c1334001307770004c07b4001302d70004c07a4001306370004c191c001308df0004c1d9c001308850004c047c001307170004c1efc001306350004c18c4001305f10004c370c001307810004c2b6c00130a6b0004c040c001306830004c188c00130aeb0004c2a6c001302e10004c33c40b49000786e38001e00060007855f8001e0ece000784448001e1a56000782668001e0eee000780f68001e05ae0007847c8001e0c6e000783238001e11be000784428001e023e0007838b8001e0f7e000780e08001e037e000780a18001e19220007864b8001e03fe000780fd8001e034e000782658001e000e000983c08002615f6000986b8800260f9e0009805f8002605b20009862782052000f01a70003c000c000f0dc70003c05dc000f03470003c1b74000f0747049a4000e1b8e000380018001e190e000783768001e000e000984dd800261372000986de800260012000b800d800f2001300030004c001c001309bb0004c321c001306ed0004c36f400130c6d0004c26e400130b250004c1e9c001304ad0004c2d1400130dc70004c36c4001309d30004c28f400130b470004c1334001303cb0004c07e400130a4f0004c07d41691000780018001e168a000786438001e190a000786e38001e1946000780088001e000e00098645800261ade000986818002618be0009864080026169600098097800260012000b83c88002e0e1a000b83878002e1476000b80f78002e15f6000b80f58002e03ce000b81f98002e0016000f80078007e03ca001f810c8007e03d2001f86c88007e03da001f83bc8007e0a6e001f82808007e030e001f80008365a001f070d0007c1c3c001f0afb0007c2214001f07050007c1334001f03bd0007c1de4001f0a670007c0b6c001f00570007c063c001f07d30007c01940a85000b80018002e000e000b86818002e190e000b80088002e1696000b85a28002e1ade000b80048002e0f22000b80f78002e03d6000b80f38002e07e6000b86e38002e0e1a000b83878002e110a000b857d8002e0cd6000b862f8002e001a000b85338002e0ef2000b82668002e0a6e000b86cc80792001300030004c321c001300110004c001c00130d030004c2d2c00130d6f0004c322c001306ed0004c321400130ca30004c33bc001308270004c34c400130bcb0004c34f400130d370004c319c001302a70004c1e9c001304ad0004c199c001306890004c0a940379000780088001e0006000785a28001e190e000786e38001e18da000780078001e0356000783868001e0e1e0007851d8001e007a000784428001e000e000985a58002605560009857d800261576000980048002e1ad6000b86c68002e1ada000b80f28002e099a000b81de8002e10fa000b83bc8002e005604ec8004c371c0013000f0004c00f4001300110004c1c340013070f0004c2214001300070004c2aec00130afb0004c000c00130c870004c2d2c001307910004c07bc001301eb0004c079c00130b450004c28ec00130c6d0004c1bb400130db30004c0084001303f3001a4001e0f22000780f78001e03d6000780f38001e0006000786438001e1b8e0007801e8001e00360007830e8001e0db6000783108001e168a0007851d8001e0c46000786368001e0be6000782fd8001e135a0007830b8001e0ec2000786cd8001e02260007800380026076a000980f28002607ee0009810d8002603d20009857f8002603da00098038800260ef2000981bf80026001605008003c321c000f05fb0003c17cc000f06170003c044c000f061d0003c1d84000f09ad0003c00f4000f06210003c1e44000f01ef0003c07ac000f0a3b0003c188c000f070f0003c1c34000f0c6d0003c007c000f00710003c00a4000f03f70003c086c000f037f0003c0024000f0007028e400a6099a002981e5800a6124e029a800fc17ec003f06db000fc0854003f023f000fc2bfc003f01e506354003e0022000f80018003e190e000f86368003e168a000f80948003e1b8e000f866b8003e13a6000f851e8003e1b6a000f80078007e003e00298201800a614ee002982df800a609ba002982ea800a60a8e00298569800a6008a0029800b800a603fa0029802a800a6005206d0800fc371c003f0003000fc2d14003f0011000fc321c003f0c6d000fc335c003f09d3000fc28f4003f0db5000fc003c003f001f0020c0084008300350020c00bc0083002b02e2400d600be003586e3800d6006a004181e480106078a004182e9801060b8a004183108010615c20041857c8010605d2004180f58079a006b01e5001ac07a4006b01ed001ac23dc006b005f001ac371c006b0ca3001ac0124006b0041001ac00d4009b02390026c07f405fd004983378012605d60049810e8012603ce004980f78012605d2004980fa801260f6a004980fc801260a020049849e8012600460af0801ac19bc006b0dc7001ac328c006b0621001ac0104006b00350024c1914009306490024c189c009307490024c0b4c009300150024c008c0093004b0024c1174009307ab0024c24f40093056d00a8400d6076600358197800d60c4200358337800d6006a0049802480136009a005b80f58016e03de005b83da8016e0eae005b849e8016e0046053e8026c079c009b021b0026c2b840a01004980f28012603d2004980f68012603e6004980fb8012605d20049810a8012603d6004983c7801260f9a004983ab801260436004982ba80126009607f68020c0794008301e90020c07b400830c870020c3214008301f90020c1e2c008301f5023d400d6043200358516800d605d201ea8010c003c0043066f0010c007c004304cd0010c10a4004303cb0010c0ef400430021001ac144c006b0435001ac0b84006b05b7001ac001c006b078b02764007e18c6001f80308007e00b6001f80f28007e0cde001f80178007a001f05c10007c0f54001f03bf0007c003c006b0ab9001ac0f34006b0447001ac0f64006b0d93001ac2aec006b0623001ac1884006b0007001ac05f406fd) (ReplayFast.packedGroup 3 0x7838b8001e1112000786958001e157e000783df8001e099a000785598001e0796000783bb8001e03da000780f48001e05ae0007847c8001e000e000980048002e15f6000b803d8002e00160011816f80046001e001180c38004615620011861f80046072a0011816c800460b320011824c825ea001f00030007c371c001f04cd0007c1ddc001f01ed0007c07a4001f02df0007c0b5c001f06710007c14cc001f0adb0007c1a0c001f04390007c144c001f05b501fd4002e0006000b84448002e1a56000b816b8002e0c8e000b86e38002e0c6e000b84428002e0bce000b83df8002e0bda000b863d8002e19a2000b83078002e03fe000b82cc8002e0bd2000b83e780b62001300070004c000c0013))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7670005c22140017011f0005c1c5c001707bf0005c050c00170c910005c325c001701ff0005c07ec0017000b0008c002400230afb0008c00c416bd000b801b82d82001301050004c1e0c001301ef0004c07ac001301e70004c0ee40013020f0004c21140f3d000780018001e0c6e000786e38001e0c8e0007846f8001e0ece000784428001e023e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1ed0005c1ddc0017032d0005c102c001707830005c07bc001701eb0005c079c001705370005c0cbc001708890005c34ac0017021d0005c18dc001706470005c237c0017) (ReplayFast.packedGroup 0 0x5c371c001700030005c001c001701e50005c07a40017))))))
def a13 : List (Nat × Nat) := [(1,0x1c80d4), (3,0xba00fe0720380176098), (4,0xafe0d505d827c04401c), (5,0x2020fe0720380176098), (7,0x2e8039015c0a804c02400dc06102f00f804001f)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x30004c18dc00130dc70004c191c001300070004c32cc001308df0004c180c00130c7d0004c1e0c001301ef0004c07ac001301e70004c0024001701070005c185c00170c730005c325400170adb0005c1e94152900098001800260c6e000986e3800260c8e000980038002619660009846f800260c060009831a800260c62000983ba8002618fa00098444800261a56000982f3800260f06000980f78002603d6000980f3800260ece0009808f800260016000980f28002603d20009810e8002603da000983bb80026124a00098372800260a6e000980048004615f6001183388004600220015856d80056192a0015855880056183e0015810f800560b420c408008c000c002307830008c07bc002308890008c34ac002301e50008c0874002306470008c18dc00230dc70008c001c00230cb30008c237c00230c7d0008c002400230afb0008c19c40023011f0008c07a4002301ed0008c1ddc002306e50008c0cc4002302390008c2494002301eb0008c3704002302190008c2afc002300590008c0004002309970008c0fec0023021f0008c022400230b3104d14002e0006000b831b8002e1b8e000b83238002e000e000b86598002e11be000b83018002e1b82000b863e8002e1112000b86958002e0bce000b83df8002e0ece000b82668002e0796000b83bb8002e03da000b816b8002e0016001184078004615f6001183388004600220015864a8005615620015860f80056072a0015816c8005603fe001582c9800560996034e8008c000c002308890008c34ac00230dc70008c1334002307770008c07b4002302d70008c191c002306370008c002c00230afb0008c19c4002303cb0008c001c00230dc10008c07a4002302df0008c061c00230cb30008c237c00230adb0008c10e4002305130008c1a0c002303fb0008c0054002300430008c1544002303190008c102c002303bb00f04002e0796000b80038002e1b82000b80018002e1b8e000b82668002e0eee000b80f68002e03d2000b816f8002e030e000b84448002e1a56000b816b8002e0c6e000b83238002e1966000b846f8002e0c06000b863e8002e0f7e000b83b38002e1946000b83008002e1b86000b83c08002e0a7a000b856d8002e0872000b82898002e02ee000b80ff8002e0d06000b83118002e099603fe8003c000c000f08890003c34ac000f07830003c07bc000f01eb0003c079c000f0dc70003c2afc000f07bf0003c191c000f06370003c18ec000f06310003c2214000f00070005c321c001707990005c237400170cc70005c371400170da10005c2bec001701070005c184c001706110005c2b6c001701270005c30fc001708e90005c07fc0017000b0008c0794002301e90008c08740023021f0008c07b4002307770008c08e4002303310008c14dc002309970008c1f3c00230add0008c0864002305ab0008c044c1aa1000b86e38002e0006000b83df8002e000e000b86d08002e187e000b80ff8002e037e000b815a8002e0f32000b86438002e11ba000b83098002e1b8a000b82738002e024e000b83088002e020e000b83238002e0c6e000b857d8002e0c76000b83188002e198e000b84428002e1112000b86958002e0d9a000b82668002e0796000b83bb8002e0316000b80f68002e1156000b84108002e03d2000b816b8002e0a26000b83e78002e18f6000b86a8816aa000f00030003c191c000f0dc70003c18dc000f08850003c2224000f0d2b0003c1e0c000f01ef0003c07ac000f01e70003c1d9c000f011f0003c1c5c000f08df0003c001c00170d810005c315c00170afb0005c041c001706750005c002c002301e50008c07a40023021d0008c07b40023007b0008c1ddc00230c3d0008c14040023091b0008c3134187d000b8005800460006001186e380046000e0011862b800460c160011856d800460c6e00118323800461b020011857d8004611d200118083800460f7e0011846f8004611120011860c8004601fe001183b380046110a0011808f800460e2e0011869580046157e00118266800460a660011839d800460eee001180f68004603d20011816b8004611f20011803d800460022001b821c8006e05be001b82da8006e0d9e001b8268824d2002300030008c222400230d2b0008c0b5c002305e70008c371c002307bf0008c334400230011000dc07fc003705e9000dc0b64003707ef000dc29b4003700bd000dc247c1269000b80018002e1b8e000b80038002e18ae000b83058002e15b6000b80838002e0c8e000b831b8002e1b02000b857d8002e01fe000b846f8002e0ece000b84428002e023e000b838b8002e1112000b86958002e0f06000b80f78002e1922000b80058006e03ca001b80f48006e043a001b80f68006e00f60c3c8005c325c00170dc70005c000c00170abf0005c1efc001708890005c1d9c001704cd0005c1cec0017090f0005c1ddc001700bd0005c07b4001702d70005c23e41ae1000780018001e0c6e000786e38001e0c8e0007846f8001e0f06000780f78001e03d6000780f38001e000e000b80f28002e03d2000b80f68002e0eee000b829b8002e0016001b80838006e0062001b82928006e0f3e0afa8005c002c00370003000dc1e0c003701ef000dc07ac003701e7000dc371c00370007000dc0794003701e9000dc07b400370777000dc14dc00370647000dc18dc003708df000dc249400370889000dc34ac0037021d000dc1d9c00370885000dc047c00370717000dc002400370afb000dc01ec00370c49000dc246c187900098001800260f06000980f78002603d6000980f38002603ca000980f48002603da000983bb80026065e000981dc800261b8e0009819680026081600098323800260c6e000984928002611d600098444800261a560009810e800260bce000983df800260be2000986e1800260012001b856d8006e106a001b80bb8006e0022001b810c8006e030e001b802c8006e0002001b82618006e07fe001b849a8006e00fe001b823482a62002305ed0008c31ec0c1d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1130002c31cc000b0c510002c2b6c000b08e90002c2704000b00050005c0794001702190005c086c001701e90005c08740017021f0005c25ac001701ed0005c2a24001703270005c060c001700750005c24d40017051d0005c23ac00170b190005c19ec08f100058001800160c6e000586e3800160c8e000580038001619660005846f8001618fa00058004800160c12000585678001615b600058341800161b020005857d8001611d2000585908001618e6000580898001618ae0005833a80016020e0005807f800160c620005831a800160f7e000580a0800161122000586e080016099a0005839d800160eee000580f68001603d20005816f8001605c2000582db800160f2e00058002824d20013) (ReplayFast.packedGroup 2 0x2c000c000b07830002c07bc000b01eb0002c371c000b0abf0002c1efc000b06350002c191c000b06370002c18c4000b08890002c1b34000b0d2b0002c001c000b01410002c31f4000b0cb30002c3704000b08910002c237c000b00090002c1824000b0d810002c315c000b0b210002c2b3c000b080f0002c2bec000b01070002c19d4000b))))
def a14 : List (Nat × Nat) := [(2,0x1c80bb)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1784448005e00220017800a8005e15f60017800b8006e031e001b80f68006e11be001b83df8006e0c6a001b83b38006e023e001b80888006e1506001b845e8006e004e001b80328006e07ce001b81dd8006e03c2001b82058006e02e6001b81d78006e08ca001b81928006e19e201fa800ac31f4002b0605000ac003c002b05fd000ac27e4002b0c7b030b4004600060011831b800461b8e001183238004611be0011800580046000a0011855f800460f7e001183b380046023e0011844280046188e001186df8004603f6001182d280046000e001180f28004603d2001186298004603da001183bb80046124a0011842a80046080e0011805e800460e7e0011823e824d2000f0dc70003c000c000f07bf0003c0014000f0c470003c07ec000f06470003c18dc000f08850003c03fc000f063b0003c18c4000f08890003c1334000f00070008c1ddc002301ed0008c0b6c00230a1d0008c0b5c002305450008c322c002308270008c362c00230a35057d4002e000a000b80018002e0f06000b80f78002e03d6000b80f38002e1b8e000b83df8002e0c8e000b831b8002e0c76000b83188002e023e000b800580046190e00118659800460f320011846e80046198e001186e280046110a001186238004615f6001183088004615b6001180938004603f600118474800460022001580f28005603d2001586298005603da0015810a8005603e6001583bb800560a6e0015828080056127a001580bb80056074a0015801280056010e0015822a8005608ba09348008c371c002300030008c1efc002300050008c32cc00230c470008c07ec0023063b0008c18c400230cc70008c2b6c00230c870008c2374002306110008c191c002306370008c1e6400230afb0008c2214002307670008c1334002303bd0008c1ddc002301970008c0b6c002300730008c1f4c0023006502a14002e0006000b83c18002e03de000b80f58002e03ce000b84448002e1b8e000b80058004603ca001180f48004603da001183bb800460a6e0011800a800460022001b810e8006e1916001b84138006e16760b3c8008c002c002301e50008c000c002307830008c07bc002301eb0008c079c00230dc70008c07a4002301ed0008c1ddc002305370008c00540023032f0008c0ee40023032d0008c102c002306470008c18dc002308df0008c2494002300050008c085400230011000dc32540037000f000dc2bec003708b9000dc01bc00370671000dc083c00370a8d000dc2c5c141d00118088800460016001180f2800460006001183c18004603de001180f58004603ce001186e38004603d2001180f6800460eee0011829b80046002a00118197800460772001181d980046065a0011811c800460c8e0011831b8004611d60011800280046042a0011855f800460c6a0011831c80046023e0011856d80046106a0011800f8004618f60011800d8004615f6001180088008600de0021825680086043e0021849e800860f36002180278261a003f0003000fc191c003f0637000fc0794003f01e9000fc07b4003f08eb000fc1ddc003f032d000fc1e0c003f01ef000fc07ac003f01e7000fc0cbc003f03b9000fc20d4003f0dc7000fc2b6c003f0015000fc047c003f08df000fc1b94003f0925000fc0864003f0059000fc0004003f03fb000fc0224003f09a3000fc2ccc003f0b31000fc31cc06f9001b83028006e0c02001b863e8006e0006001b808f8006e0c6e001b86e38006e0c8e001b846f8006e03ca001b80f48006e03da001b83bb8006e0dca001b80df8006e0bda001b863d8006e19a2001b83ac8006e1a0e001b82d08006e162a0cec800ac000c002b011f000ac18dc002b0dc7000ac191c002b08df000ac07a4002b01ed000ac1ddc002b06e5000ac2494002b0005000ac2214002b0c47000ac314c1891000b80018002e1112000b86e38002e099a000b81e58002e0eee000b80f68002e0012000b80058005605ae0015864580056104e0015859d82cf2001703cb0005c0024001700050005c000c00170dc70005c1334001707770005c0b6c001706370005c191c001708df0005c1efc0017000b000ac3254002b000f000ac203c002b0afb000ac2a0c002b08b9000ac19c4002b0a1b000ac0ef4002b06fd000ac05dc002b03a5000ac021403f5000f863e8003e0c0a0dc28005c0444001703cb0005c0024001700030005c371c001704cd0005c1ddc001701ed0005c07a4001705330005c14c4001704e10005c14a4001706370005c191c001708df0005c001400170abf0005c1d9c00170adb0005c1a0c001706230005c002c001f080f0007c2bec001f0a830007c0054001f000f000dc0b7c00370513000dc10e400370693000dc1a44003703fb000dc12bc0037004b024f40056000600158323800560c6e001586e38005615f60015846f80056101e001581e580056001200158266800560eee001580f6800560f7e001583b38005618f6001586688005603fe0015826580056031600158287800560816001580f0800560776001580bc800560022001581a780b6200230c7d0008c181c002307af0008c185c0023065b012f4002e0006000b86e38002e15b6000b83118002e18fa000b82668002e0eee000b80f68002e03d2000b81e58002e000a000b831a8002e0c6e000b83188002e1112000b80e08002e1946000b80828002e0c02000b83028002e04b6000b85358002e00160011851c8004618e60b408005c17b400170c7b0005c1d64001707010005c2bac05c100098002800260006000986e380026099a000983bb8002605b6000980f6800260c6e000983238002611be000983df800261112000983b380026110a000986238002603f6000982d280026000e0009816b8002619160009841380026187e0009827b8002605b2000980ff80026099608c88003c0014000f00030003c371c000f04cd0003c1ddc000f02db0003c1efc000f0c470003c07ec000f01910003c191c000f06370003c2214000f07670003c01c4000f07330003c02ec0a85) (ReplayFast.packedGroup 3 0x40b000fc2afc003f0011000fc006c003f021d000fc0cc4003f0239000fc1eec003f0647000fc18dc003f08df000fc2494003f0005000fc0854003f0889000fc002c003f0015000fc2bec003f006f000fc19c4003f0c7d000fc18d4003f0639000fc1d9c003f011f000fc1e54003f020f000fc2a34003f08bd000fc120c003f0b17000fc013c003f021b000fc12b4003f021f000fc1e6c003f0993010c4005e00220017800d8005e0006001786e38005e099a0017800b8007e0eee001f80f680b5a00370003000dc222400370c8b000dc209c00370b3b059e4005e00160017807f8005e00060017831d8005e0c62001786e38005e099a001783bb8005e143a001780028005e05b6001783238005e0c6e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1f83238007e0c6e001f846f8007e124a001f80028007e042a001f84448007e0016001f800a8007e15f6001f80378007e0ce2001f800f8008618e6002184e5800860436002182418083a003f0003000fc1e0c003f01ef000fc07ac003f01e7000fc005c003f01e5000fc07a4003f01ed000fc1ddc003f032f000fc0ee4003f0dc7000fc0cb4003f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1b80f28006e03d2001b80f68006e0eee001b81978006e0772001b86e38006e065a001b82058006e157e001b80088006e0036001f810e8007e0662001f811c8007e0f76) (ReplayFast.packedGroup 0 0x1780018005e0f06001780f78005e03d6001780f38005e002e))))))
def a15 : List (Nat × Nat) := [(3,0x5d007f0390132061), (4,0x5d007f03901c0019), (5,0x390130020), (7,0x3fc13e091), (8,0x7f03901c0020), (10,0x7f827c132084), (11,0x720380040011)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc93002dc21e400b70059002dc016c00bf01ed002fc36bc00bf0397002fc07a400bf05fb002fc0b7c00bf0991002fc0b8400bf08a3002fc011c00bf017d04fd4016e002e005b80078016e0012005b800f8016e0036005b80018016e0d06005b81e58016e161a005b83e38016e100e005b811c8016e05fe005b85838016e03fa005b80ff8016e14ea005b82bb8016e10aa005b837a8016e017a005b808c8206a00b3000f002cc005c00b3001b002cc007c00b30027002cc008400b30003002cc21e400b306f3002cc041400b30d3b002cc0f5c00b303cb002cc179c00b308a7002cc22a400b3083b002cc0a9c00b3092d002cc1acc00b30089002cc302c00b30b0b002cc1f1c03d9004d800a80136001e004d800180136003e004d800d8013607ae004d8024801360d06004d869d801360796004d858680136196e004d80a1801361922004d864b801361806004d81cc801360112004d805880136009a0059802b8016603d2005984c88016613ca00598419826d200af000b002bc000c00af0c97002bc324400af0143002bc07b400af0215002bc1f1c00af0239002bc333c00af02ff002bc109c00af01ff002bc07ec00af018b002bc257400af009d043a40136001e004d800f801360006004d8013801360042004d801b801360052004d8002801360036004d865b801361922004d8379801360d5e004d8082801361a76004d81eb801360796004d82f880136114e004d845480136054e004d84da80136125a004d8359801361322004d825b801360566004d810e80136191e004d80ef80136099e004d8157801360362049a8024c000c0093000f0024c005c0093001f0024c34ec009303d70024c0f2c00930b0d0024c0c7c0093088f0024c1f1c009308250024c239c009301ed0024c1c54009301e90024c0b7c009300490026c0efc009b004d002bc31cc00af0c8b002bc0b8400af02d7002bc275c12e1004d801a801360006004d800780136002e004d800a801360012004d81df80136063e004d83e38013603da004d81088013605fe004d8221801360956004d8412801361162004d81e580136196e004d80a1801361922004d864b8013603fe004d83718013600ae004d8026801660482005980398016614260059805b81c4a00af04f9002bc283405b1004d801a80136002e004d8013801360042004d800180136001e004d82f380136196e004d864b801360dc6004d81088013605fe004d86488013603fe004d80a1801360c3a004d86b9801360d66004d80dc8013611a6004d807d8013601b2004d82cb80136100a004d84988013612d601608024c005c009300030024c003c0093001f0024c34ec0093031f0024c1f1c009301ed0024c07a4009305130024c0f5c009308250024c1c54009308e70024c0f2c0093004d0024c012400af0c73002bc322c00af0149016b40126006a0049800180126001e0049800b8012600120049800a8012604820049818f801260f8e004980f68012603d20049816f8012604220049817f8012607ae0049847380126196e004980a18012619220049864b8012603fe004983718012600920057827b8015e05b20057847a8015e13da0057805a80a1a009300030024c007c0093001b0024c32dc009301050024c0f5c009305fb0024c211c009306f50024c228c0093067d0024401360006004d800780136002e004d800d80136003e004d8013801360042004d837980136020a004d81eb80136063e004d8412801360e2a004d83e38013603da004d8473801361a76004d81e5801360bce004d82f880136114e004d845480136054e004d8359801360092004d80898013618e6004d86458302a009300350024c006c009300170024c003c009300030024c33d4009306e30024c05dc0093031f0024c1f1c009301ed0024c07a4009302df0024c0844009302ff0024c239c00930cb70024c307c009309b50024c050c009301ff0024c10d4009305970024c0e2412610041801b8079a007b0311001a400de005201ea801ac08b4002900298005807ba004f06650001400960bba00028010c1a740005001f834d8000a0037069f00014005e0d720002800ac1d8c0005001182f28000a001f06b700014002e0f0a00028004c04ac0005000780e58000a000b01c90001c000c000b000b0002c041c000b00050003c321c000f0cb3046e40016001600058083800160006000583c18001603de000580f58001603ce00058323800160c6e0005831c800160c760005844480016037e000586e38001611be00058004800160c1200058130800161186000580d780016000a0007863e8001e002a000783ed8001e19b60007830b8001e13960007864a812ca000b00030002c0024000b06090002c002c000b01070002c230c000b06370002c371c000b06470002c237c000b00050003c1efc000f07830003c1d9c000f011f0003c2214000f0c470003c36fc000f00070007c1694001f01e50007c07a4001f0c530007c07b4001f02150007c3164001f0c910007c3344001f0c3f0007c1524001f091d0007c0384001f0c95030b4002600060009831b800261b8e000983238002611be00098005800260f06000980f78002603d6000980f3800260012000f80088003e03ca000f80f48003e03da000f83bb8003e0a6e000f801d8003e0062000f856d8003e001e0afa8008c16c40023000f028f4002600060009831b800261b8e000983238002611be0009800580026020e00098002800260f06000980f78002603d6000980f3800260f7e000983b380026023e0009844280026188e000986df800260b4a000980048004603ca001180f48004618a6001180f680046042a0011862c800460eee0011864880046187e0011829b800460a4a00118018800460cb6001186ce82bea0013000901e54002e0006000b8005800460022001786438005e196600178309823720023000b0008c000c002308890008c371c00230011000bc31f4002f0015000bc005c00370adb000dc3254003706cb000dc182c003709f5000dc181c0c2d) (ReplayFast.packedGroup 3 0xc91002dc325c00b70c03002dc022400b7005b002fc07a400bf0513002fc264400bf028f002fc176c00bf00f504024016e002a005b80018016e0012005b800b8016e001e005b800f8016e0052005b80058016e07ae005b83418016e11d2005b86488016e0286005b864b8016e1806005b80448016e1336005b80588016e011e005b80458016e03da005b802b8016e0f8e005b84038016e0d9a005b811c8016e199e005b84ce8016e05fe005b842a8016e144a005b80ff8016e03f6005b808c8016e17d6005b85f78016e043e005b86478016e125609908026c000c009b000f0026c007c009b001b0026c0f5c009b00490026c1a0c009b0d3b0026c0414009b004d002dc044c00b70c73002dc322c00b7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5f80268017e077e005f802d8017e1926005f843c8017e1916005f86398017e07ae005f83418017e1a76005f83e38017e0472005f817f8017e160e005f80ff8017e121a005f84af8017e0112005f810e8264200b7001f002dc005c00b7000f002dc005400b70003002dc23a400b703d7002dc1a0c00b70d3b002dc0f2c00b70cb7002dc050c00b7) (ReplayFast.packedGroup 0 0x5f800f8017e0006005f800d8017e002e005f80078017e0052005f85868017e0092))))
def a16 : List (Nat × Nat) := [(1,0xe4), (2,0xe7), (3,0xeb), (4,0x65), (5,0x65f), (7,0xc9), (8,0xe9), (10,0x6ae), (11,0xcd), (13,0xd5), (15,0x85), (16,0xf5), (18,0xed), (19,0xa5), (20,0x637), (26,0x6ec), (27,0x5fb), (30,0x73e), (32,0x5d3), (36,0x2e815501fc0e004c02400c0020), (38,0x2e815501fc0e004f8260120020), (43,0x31a85f02020ba0308140040019), (44,0x5d02aa04001c00bb05702b013e0980480140060020), (45,0xba055407f02c0130090030817804001f), (47,0x32e9740aa80fe0700260120020)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4cd000ec0f2c003b04c9000ec1f1c003b088d000ec07b4003b01e9000ec017c003b0c95000ec33ac003b0d09000ec007400cb0cb70032c0b5c00cb01350032c0b7c00cb0c910032c325c00cb03990032c016c00cb0afb0032c19c400cb0d710032c01ec00cb00670032c02e400cb03fd0032c019400d309e501cb4017e002e005f800f8017e0036005f80078017e002a005f80018017e0092005f82668017e0f8e005f80f68017e03d2005f846f8017e0992005f85838017e0796005f84428017e161a005f81eb8017e1a76005f82898017e05be005f802f801a6196e0069843c801a6022600698645801a603fe00698275801a605ae00698265801a6126600698311801a6129e00698044814fa00bf0017002fc003c00bf0015002fc000c00bf001f002fc061c00bf08df002fc1a0c00bf04c9002fc324400bf0c97002fc07fc00bf0c03002fc07ec00bf04cb002fc0e1400bf008b002fc029c00bf01a7002fc0a0c00bf029f002fc24cc00bf0181002fc153c07210049800880126004a004980148012600060049801b80126001600498586801260092005f80f28017e03d2005f80f68017e0f8e005f811c8017e063e005f817f8017e160e005f80fe8017e00be0069864a801a619d60069865b801a6043a00698026801a60432006982f6801a6148e00698030801a60436006985b68085200bf001f002fc000c00bf0037002fc00a400bf001b002fc005c00bf000f002fc002c00bf0041002fc012400bf01e5002fc07a400bf01ed002fc1f1c00bf0239002fc0bfc00bf01fd002fc0c7c00bf0b07002fc2c3400bf0d3b002fc086400bf004d002fc32dc00bf0d31002fc21e400bf0113002fc322c00bf021b002fc07fc00bf021d002fc018c00bf095f002fc085400bf005f0034c0d9400d3036b0034c01fc16b9006380018018e0036006380048018e0f8e0063842a8018e100e006380388018e127e0063805c8101200bf0003002fc006c00bf001f002fc009c00bf0021002fc003c00bf0017002fc005400bf0029002fc1abc00bf0cb7002fc322c00bf021d002fc044c00bf0d31002fc07a400bf01ed002fc1f1c00bf0239002fc0bfc00bf01fd002fc0c7c00bf0b07002fc0cc400bf08eb002fc179c00bf08a5002fc20ec00bf02a7002fc07ec00bf06b3002fc367c00bf0077010f401360006004d800780136002e004d8492801360f8e004d811c8013605fe004d819880136100e004d864880136192e004d80ff80136115a004d80fd80136034e004d8421801360a56004d810180136014e004d80588013605ca004d82c7801360102004d818680136119a004d8054809c2009300110024c00940093000f0024c000c0093001f0024c2c34009303cb0024c0124009b0c950026c33ac009b0d090026c32dc009b01350026c3244009b0c970026c0e64009b004d002fc016c00bf03bf002fc007400bf005f0031c07a400c702d70031c0b7c00c700630034c1f1c00d3088d0034c019c00d300650034c279400d30aa90034c015405c10067800a8019e00120067801e8019e05ae006783388019e072a0067816c8019e07c60067803a8019e016e006781a78019e00fe04fc8032c009c00cb00210032c006c00cb001f0032c325400cb06b30032c29cc00cb067301534018e003e0063864b8018e1922006380a18018e16be0cce802fc009400bf0011002fc000c00bf0017002fc003c00bf001f002fc00a400bf0049002fc325400bf0cb7002fc324400bf0399002fc016c00bf03bf002fc013400bf0c97002fc050c00bf0d09002fc04d400bf0ceb002fc0f2c00bf0b0d002fc07b400bf07c7002fc201c00bf08eb002fc249400bf090d002fc08e400bf07cb002fc333c00bf008f002fc02c400bf02ff002fc289400bf0b5f002fc267400bf0057002fc07fc00bf01fb002fc165400bf02f3002fc19cc14e5001d8012800760022001d8007800760006001d800f80076192a001d865b800761922001d81cc8007600b6001d81df80076192e001d80a1800761a12001d809a8007619d6001d8646800760796001d8586800760bda001d840b800760196001d802f8007603da001d816b8007600c2001d854180076003a0063833981fe200c300030030c009400c300110030c009c00c300210030c006c00c3001f0030c325400c30ceb0030c17b400c309030030c1acc00c30d730030c19cc054d005f80128017e0022005f80018017e003e005f800b8017e001e005f80058017e192a005f86758017e0bda005f84818017e0db6005f81df8017e196e005f864b8017e1922005f80a18017e1a12005f809a8017e0796005f83e38017e11d6005f84928017e0472005f83e58017e199e005f85af8017e05fe005f85128017e14c6005f83e08017e03fe005f80fd8017e0daa0594802dc009400b70011002dc000c00b70005002dc003c00b7001b002dc007c00b70017002dc325400b70cb7002dc324400b70d09002dc18a400b7061b002dc33ac00b706cb002dc323400b70a61002dc212c00b7084f002dc213400b705f7002dc279400b702b3002dc130400b70243002dc1eb400b70259002dc09f400b701ad002dc129c00b700d7012940136004a004d800880136002a004d800f801360036004d800780136002e004d800180136192a004d868480136026a004d865b8013619d6004d864680136063e004d8458801360f8e004d84128013603da004d80f48013605ae004d85ad801360ea2004d81df8013614c2004d842580136109e004d8426801360482004d84f28013605b2004d816f8013601e6004d823180b82009300170024c000c0093001b0024c003c009300090024c00540093001f0024c0014009303cb0024c2c34009303d70024c34ec009300490026c1a0c009b004d002dc0efc00b708e9002dc016c00bf0113002fc31cc00bf0c8b002fc324c00bf0879002fc017c00c301ed0030c07a400c302d70030c302c00c302df0030c2fc400c308f90030c121c00c3061d0030c2aa400c301090030c17a400c308ed0030c297c0451) (ReplayFast.packedGroup 3 0xb0d000ec0124003b08df000ec2214003b001d0026c0794009b01e90026c07b4009b07c70026c201c009b09250026c08e4009b05370026c0bfc009b0b070026c15dc009b00b10026c017c009b0c950026c32dc009b004d002bc015c00c30061010c4017e0082005f800b8017e003e005f80078017e006e005f80018017e0052005f80f28017e03d2005f80f68017e0f8e005f829b8017e100e005f84928017e0aee005f80448017e065e005f81dc8017e065a005f82478017e1a76005f810c8017e009a005f80008017e196e005f80898017e1916005f81438017e0c46021c800ec0054003b0011000ec0094003b0017000ec003c003b001f000ec000c003b0049000ec2214003b08df000ec2c34003b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x49864480126023a0049869d801261a6200498360801261a520049818f80126088600498108801261a3e00498412801260956004980f6801260e2a004980f48012605ae004986058012605c20049816f801261322004983dd801260aba004980be80126008e004980258012617560306800ec0104003b0017000ec003c003b0003000ec00dc003b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x49801280126002a0049801a80126002e004980078012600120049800d80126003e0049800e801261986004981eb8012607960049863e80126196e004980898012618fe) (ReplayFast.packedGroup 0 0x498008801260006))))))
def a17 : List (Nat × Nat) := [(14,0x7f0380130020), (36,0xba055407002600c0020), (45,0xfe06c027c130091), (49,0x65d2aa02000fe07902f00ec06002f)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5980da8277200af0003002bc007c00af0009002bc1f1c00af0239002bc0bfc00af01fd002bc215400af0807002bc050c00af0c91002bc325c00af0b79002bc07ec00af00bd029540126001e0049800b801260012004980018012600360049800f801260052004983e38012604720049817f8012603fa00498475801260e2a004984038012613d2004983418012602160049863d80126102e0049868080126196e00498079801260b32004980ff80126192e004980fd801260a560049804780126017a004980448012611f6004981bc8012602320049854f8012614aa0049842e80126043a004984ce80126001a021e800ec0054003b0029000ec0104003b0003000ec00dc003b0017000ec003c003b001f000ec006c003b0011000ec0094003b001d0024c31fc00930c7d0024c34a4009306c10024c330c00930a650024c322400930cb70024c34c400930d3b0024c0474009301130024c012400af08df002bc015c00b301e5002cc086400b301e9002cc087400b301ed002cc1f1c00b30b09002cc14dc00b304b5002cc0df400b30001002cc188c00b30607002cc0a1c00b30919002cc022400b305a106014015e0036005780078015e003e005780088015e004a0057800a8015e0006005780048015e00920057800e8015e18fa0057865b8015e02260057863f8015e19120057808e8015e19860057869d8015e1a62005785328015e1a52005782668015e0a52005782708015e0a62005782998015e0796005782648015e07ae005783e38015e03fe005780f68015e0996005780c58015e03d20057816b8015e05c2005782898015e05be005783118015e02fa005781438015e07fe005782408015e0ad6005780218015e008e005780c08015e02e6005784998015e01320057818c8015e07c202268024c006c0093001f0024c0044009300250024c00dc009300290024c000c0093000b0024c01040093000f0024c005c0093001d0024c31f400930cb70024c044c00930c7f0024c32240093011d0024c330c00930d3b0024c34c400930a650024c34a400930049002bc079400af03f7002bc086c00af0219002bc07a400af021d002bc07b400af07c7002bc23ac00af0239002bc1d4400af02ff002bc07fc00af004d002bc085400af0045002bc063400af0057002cc0da400b30721002cc160400b3057d002cc010c00b3031d002cc0cfc0295005780088015e002e005780148015e004a005780078015e00160057801b8015e0006005780108015e00360057800f8015e00820057800e8015e18fa005786988015e00920057810d8015e03ca005780f48015e14ca005786618015e1a76005786948015e043a005780f68015e11d6005783a88015e009a0057810a8015e031a005780228015e0f8e0057811c8015e05fe005780ff8015e100e005781048015e18fe005786448015e1a3e0057810c8015e07ee0057826f8015e0c560057802b801660646005980f08016600b2005f82d08017e0cba005f84458017e1006005f822c8017e10be005f809e8017e05ba005f81db8017e00de059c802cc000c00b30011002cc009400b30c7d002cc31fc00b30c89002cc347c00b3007f002cc201c00b307c7002cc1b9400b30cb7002cc044c00b3011d002cc155400b30297002cc351400b3009301234015e0022005780128015e00060057863e8015e196e005780898015e18fe005786448015e023a005782408015e0afa0d448026c006c009b001f0026c00dc009b00090026c000c009b00290026c003c009b00170026c0794009b01e90026c07b4009b07c70026c08e4009b02ff0026c07fc009b0d290026c0874009b03310026c1eec009b02190026c31f4009b0d310026c086c009b03f70026c32dc009b01130026c1b04009b0c7f0026c232c009b08390026c087c009b05a10026c07ec009b03270026c0d24009b0b23046640126001e0049800880126004a0049800180126000e0049800d80126003e0049800e8012618fa0049865b8012602260049863f8012619120049808e8012619860049869d801261a6200498360801261a52004981e58012607ae0049802480136009a005780f48015e05ae005786058015e05c20057816f8015e1322005783038015e0aba0057849b8015e1232005780be8015e008e005780448015e0552005780918015e00ae005985d5830b200af0011002bc009400af0003002bc007400af0c7d002bc31fc00af0c89002bc047400af0a65002bc1f1c00af0b09002bc168407d9004d800d80136003e004d800880136004a004d8001801360052004d800780136002e004d802480136003a004d86618013607ae004d81e58013618fa004d865b801360226004d863f801361912004d808e801361a76004d86988013614ca004d86948013603da004d83e38013611d6004d811c801360e2a004d817f8013603fe004d803f801360316004d80268015e19c20057810e8015e0002005782408015e0ad6005781708015e131e005781ff8015e02ca0057804c8015e02fa005780238015e0302005781f082332009b00110026c000c009b000f0026c005c009b00250026c007c009b001b0026c0024009b000b0026c0074009b00490026c07b4009b00570026c1ffc009b0cc30026c0f5c009b08eb0026c1c54009b07c70026c0cc4009b02390026c31f4009b0cb70026c044c009b0c7f0026c3224009b011d0026c013400b30975010a4015e0022005780128015e002e005780018015e0036005785848015e0f8e0057800e8015e1986005781eb8015e18fa0057865b8015e02260057863f8015e19120057808e8015e14ca0057867a8015e0b420a748026c006c009b00110026c0094009b00030026c003c009b00290026c007c009b00170026c1f1c009b02390026c0bfc009b001d0026c330c009b03d70026c23ac009b07150026c0124009b0b090026c201c009b0c7d0026c32dc009b01130026c31fc009b0c890026c0474009b0d3b0026c34c4009b06c10026c34a4009b08cb0026c20e4009b00590026c2ce403f5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x618044801861322006182ed80186136a0061833a8175a00bf0003002fc002c00bf0029002fc007c00bf07c7002fc08e400bf02ff002fc07f400bf03d7002fc1a0c00bf01e9002fc087400bf0c8b002fc323c00bf06b5002fc28d400bf0cb7002fc0efc00bf0057002fc01cc00bf0079002fc085400bf055b010f4016600060059800f8016600120059801b80166001e0059800d80166002e0059800e8016601fe0059830480166161a00598024801660f8e0059811c8016605fe005980fe8016610aa00598475801660e2a005981988016613d20059834180166153e0059802b80166196e005986988016602260059825f801660096005984a580166050a0059849c8016601e60059807a80166077a) (ReplayFast.packedGroup 2 0xcb00170032c003c00cb02390032c0bfc00cb01fd0032c1a0c00cb05990032c07fc00cb05410032c10f402c900618001801860f8e0061811c8018605fe0061807f8018613d200618341801860c12006180a18018619260061864880186192e0061802b8018603f60061808c801860a56))))
def a18 : List (Nat × Nat) := [(14,0x380130020), (36,0xcba5d02aa03f81700a902f0080030011), (38,0x17441fe0f807002ec15000e), (43,0x32e84041fc06102f014007c020), (44,0x32e9740aa80fe07000bc040011), (47,0xcba5f92e803f8132090030817805c020), (48,0x1974bf055408083f81500990480178040011), (50,0xd6216009403f81f00ae030817806002e0148090040011)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x110021c006c008700250021c007c008700090021c002c008700030021c003c008700170021c00f400870cc30021c007400870a4d0021c0efc008708e90021c03fc008709e90021c19b400870c7d0021c32dc00870c7b0021c044c00870c7f0021c32240087011d0021c0f5c00870d310021c1b04008707c70021c201c008708eb0021c08e4008703310021c2cdc008702ff0021c1eec008709750021c0124008702df0021c0b84008709910021c05f400870b850021c010c00a300890028c046400a30051002cc2cd400b30b03002cc246400b301ff002cc168400b3043d026d40146004a00518001801460036005180078014600520051800f80146002e005183e38014604720051817f80146100e0051866180146077e00518474801460cda0051863e80146196e0051863d801460226005181eb801461a62005183608014618fe005180a08014611960051859c82282009300290024c002c0093001b0024c1b0400930c7d0024c31fc009301e90024c087c0093055d010a400f60022003d8012800f6001e003d8014800f60006003d800f800f60036003d800b800f6003a003d807f800f613d2003d8304800f6161a003d8024800f6192a003d8646800f60d96003d8305800f61a3a003d8282800f619d6003d865b800f619ea003d81de800f61922003d801e8014612460051810e8014605ae005181708014603da005183e380146100e0051802b801460472005186678014602320051817f8014610ba005182eb8014603fe005180fd801460a8a005182f3801460dce0162801ec0094007b0011001ec000c007b0017001ec003c007b001f001ec006c007b06cb001ec3234007b0c95001ec182c007b0265001ec03cc007b07ad001ec03d4007b0d09001ec04d4007b0cb7001ec33ac007b0d1d001ec233c007b00ff001ec27a4007b0059001ec07b4007b01e9001ec0b7c007b02e1001ec0154007b003d0028c210400a306870028c1a1400a30aa10028c05b400a30da90028c315400a30a9f0028c273c077d003d8001800f6003e003d800d800f6192a003d8365800f6191a003d8282800f6077a003d8305800f61a3a003d807f800f613d2003d865b800f600b2003d80f6800f603d2003d8170800f60326003d8467800f605be003d83d6800f601ea003d80a1800f61a12003d809a800f60c12003d83c3800f600a2003d83a8800f6007a005d8550801760232005d82f38175a00a3000f0028c005c00a307c90028c194400a306770028c0a8402d5003d800f800f60006003d800a800f60012003d801e80146001e0051800b8014602fa0051802a80146192a0051865b801461922005180a1801461a120051809a801460d9600518646801460c16005181328014601fe005184f4801460a2e005184898014601720051802880176012a005d827e80176073a04da802cc000c00b30017002cc003c00b3001f002cc006c00b307c7002cc249400b30057002cc2a7c199d0049800f80126004a004980088012600060049800a80126001e0049800b80126161a0049800e8012601fe004984f4801260c12004981eb801260d06004980248016603da005980f48016600b2005d816b801761916005d8647801760d6a005d851a80176199a005d865b80176143e005d81df801760286005d864b80176021e005d84748017600ba005f84c88017e0112005f84068017e11c2005f826d8017e0242005f80928017e0bc2005f82c18017e143a005f8042805ba00bb001f002ec004400bb0025002ec000c00bb0015002ec003c00bb0017002ec00f400bb0c8b002ec32dc00bb0c97002ec050c00bb0c8f002ec333400bb06b5002ec07b400bb09e9002ec1a0c00bb010b002ec205c00bb0a17002ec03cc00bb0379002ec008c00bb0089002ec203400bb08e1002ec136c00bb0121002ec049400bb0651002ec160c00bb0a1d002ec291408950059800480166002a0059800f801660036005980018016600220059800280166004e00598010801660092005980f68016603d20059800e8016601fe005984f48016607ae005983418016609be005981dd8016603c2005983048016611f20059802c80176196e005d8698801760226005d863d8017605c2005d84c88017605be005d80be801760086005d8023801760096005d802e8017e00ca005f808c8017e153e005f85d58017e10ba005f802f8019e14de0067835f8019e07d60067806981aca00cb001b0032c007c00cb01110032c07b400cb09f105604017e007a005f800a8017e0012005f800b8017e001e005f80be8017e0c46005f847c8017e0896005f82c58017e087a016c802cc000c00b3000f002cc005c00b30111002cc012400b301ed002cc07a400b3001d002cc03fc00b309e9002cc0f5c00b30683002cc2c3400b30143002cc324c00b30c91002cc325c00b30059002fc10dc00bf0061002fc264400bf005f0032c022400cb0651026d40186000600618304801860bb6006183d880186136a006184f28018614b20061833a8018601c605d6802fc005400bf0009002fc007c00bf001b002fc0b7c00bf0c97002fc324400bf0623002fc23e400bf09e9002fc1a0c00bf02e1002fc264400bf004b002fc0e0c00bf0a9f002fc2ffc00bf0bf705d640166002a005980048016600060059800f8016600360059864b801661922005986498016607ae005983118016611f200598088801660092005980f68016603d20059800e8016601fe005984f4801660d0600598586801660c12005985238016611020059840b801661206005984f08016602120059807980166066a0059808c8016617ee005986e782a0a0093001f0024c006c009300030024c003c009300170024c0074009300ff0024c27a4009303d70024c1a0c00930b0d0024c1824009307c70024c08e4009302ff0024c07f400930049002cc016400bf005f0030c0b7c00c300610032c32dc00cb0d310032c044c00cb0c8b0032c0b8400cb09910032c05f400cb00430032c022400cb00650033c04ec00cf09f30033c03141491) (ReplayFast.packedGroup 3 0xb3f0009c0d040027054d0009c0bcc002702310009c03ac00270013016a401660022005980128016600060059800d8016618fe0059863e801660ff60059811c8016605fe0059864480166023a005983608016602820059841c801661142005980778016614420059825380166199605a08021c006c0087001f0021c0044008700250021c000c0087003d0021c31f400870cb70021c31ec008701130021c31fc00870c890021c047400870cc30021c0f5c0087001d0021c2934008703bf0021c34c4008706c10021c34a400870043002cc07b400b30051002cc30b400b308cb06074014600060051800d8014603da00518360801461a520051863e8014618fe005182c98014615060051846580b620087))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2d70009c07b4002708eb0009c201c002707c70009c31f400270d310009c330c002703d70009c31fc00270c890009c047400270cb70009c31ec0027021d0009c2644002700890009c011c002700230009c0b84002706f70009c007400270a4d0009c0efc002708e90009c03fc002709e90009c19b4002706c10009c0974002700590009c08540027) (ReplayFast.packedGroup 1 0x2700110009c00940027001f0009c000c0027000f0009c005c0027000b0009c00a40027001b0009c00f400270d290009c010c0027))))
def a19 : List (Nat × Nat) := [(9,0x5d02aa038017c020), (30,0x5d02aa03f81c0020), (33,0x5d02aa038005e020), (36,0x2fc83fc074036), (40,0x65c07f827807e02f), (48,0xb005702b4132090)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x885001ec3244007b0057001ec0464007b007b001ec373c15f5000d800780036002e000d800a80036003e000d8012800360022000d800180036110a000d807f80036099a000d8264800360f8e000d80f680036001a003d816b800f61916003d8647800f60d6a003d8675800f6199a003d865b800f6143e003d81eb800f60b32003d80ff800f6192e003d80fd800f60f52003d8499800f60b06003d803e800f6073e003d8053800f6089e0a168006c003c001b00170006c000c001b001f0006c006c001b00150006c0024001b04cd0006c1f1c001b01ed0006c07a4001b04c90006c14cc001b05290006c2214001b08f90006c2a7c001b000d001ec32dc007b0d31001ec044c007b0c7b001ec3254007b02e1001ec0b7c007b03d7001ec188c007b0013001ec012c007b090502ba4004e0006001383678004e074609328006c007c001b00030006c050c001b0c910006c325c001b01ff0006c07ec001b05850006c02f4001b073f0006c24cc001b007d03634001e004a000780018001e00120007801b8001e0082000780078001e002e0007800d8001e003e000780058001e00520007800e8001e01fe0007826f8001e13d2000781dc8001e0026000780f28001e03d2000780f68001e0f8e000784038001e11d6000785848001e0472000781988001e001a0007863e8001e1a52000785268001e19860007865b8001e1a620007810e8001e112e000780898001e18f60007810d8001e0f760007810c8001e000e003d848b800f6170a003d8027800f60646003d81b5800f61202003d83ec800f60b1a003d8107800f6043e003d832d81e4a000f001f0003c003c000f00170003c00a4000f00110003c0094000f00030003c006c000f000b0003c001c007b0041001ec0034007b0c7d001ec32dc007b0c7b001ec044c007b0c7f001ec3224007b0681001ec18ac007b0013001ec0794007b01e9001ec07b4007b08eb001ec34a4007b001d001ec2934007b0897001ec0874007b0d31001ec330c007b06c1001ec03fc007b09e9001ec2494007b0119001ec1fec007b003d001fc0854007f0b0f001fc2464007f02b9001fc00fc0087006f01b5400fe001e003f800b800fe0052003f801b800fe000e003f8005800fe003e003f80f2800fe03d2003f810a800fe055a003f810c800fe07ee003f810d800fe043a003f80f6800fe11d6003f8390800fe008e003f82b2800fe0b02003f807a800fe04ea0204801ec000c007b0c7d001ec32dc007b0c7b001ec1824007b004d001ec03bc007b04b1035f400360012000d801480036004a000d8008800360006000d800f80036006e000d800780036002e000d80098003603ca000d80f48003603da000d83e3800360472000d817f80036003a000d807f8003613d2000d858480036124a000d84038003603fa000d842a80036007a000d810e800361916000d864780036199a000d866080036196e000d82cc8003603fe000d864b8003600ae000d80fd800360232000d829580036034e000d866980036014e000d808680036001a003f810c800fe0312003f8421800fe0b1e003f86a2800fe119a003f8199800fe0152003f835180b0a001b00250006c0044001b00030006c007c001b00170006c003c001b01190006c334c001b0ceb0006c28d4001b0c8b0006c1824001b08170006c0334001b000d001fc1024007f00dd0437400f6001e003d800f800f6006e003d800b800f60006003d800d800f60026003d80f2800f603d2003d80f6800f60f8e003d811c800f605fe003d800e800f601fe003d84f4800f61612003d8492800f611d6003d801e800fe192a003f8646800fe0d96003f8467800fe0c16003f868e800fe0a0a003f865b800fe0432003f81fb800fe04ca003f810d800fe19ea003f80a1800fe1922003f802a800fe01e6003f828b800fe03f6003f80ff800fe007e004382958010e03120043804880a42007b0009001ec003c007b0017001ec007c007b001b001ec00dc007b000b001ec000c007b0013001ec0794007b01e9001ec07b4007b08eb001ec1d44007b07c7001ec08e4007b02ff001ec07f4007b0855001ec0074007b00ff001ec27a4007b003d0021c32dc00870d310021c044c00870c7b0021c086c008702190021c010c00b30917002cc2e1400b3004f002cc02e400b30323002cc016400bb0215002ec1ccc00bb09f3002ec031c10350059802080166003e0059800780166002e0059800d80166001600598014801660006005980f08016601fe005984f48016603d2005980f68016616120059847580166100e005983e38016609be005981dc801660d9a005986c080166076e005984ce801661202005984a68083a0087000f0021c00dc0087001f0021c002c008700290021c0104008700170021c000c0087001b0021c004c0087003d0021c32dc00870c7b0021c0864008701130021c0794008701e90021c07b4008708eb0021c1d44008707c70021c08e4008702ff0021c07f40087001d0021c03fc008709e90021c2c24008709250021c137c008701190021c01c40087007b0021c01dc008709f90021c2534008703b70021c0dac00870cf50021c08d4008705a30520400f6001e003d800b800f60006003d801b800f60036003d8005800f60082003d800f800f60222003d8009800f603ca003d80f4800f603da003d83e3800f60472003d817f800f603fa003d800e800f601fe003d84f4800f61612003d8492800f60c12003d80a1800f61926003d8648800f6192e003d802b800f600c2003d80fd800f60232003d8038800f60436003d8295800f61b9e003d810a800f60bce0b708009c0094002700110009c006c002700030009c005c0027000f0009c007c002700290009c00740027003d0009c31fc00270c7d0009c34a400270a4d0009c330c00270c890009c32dc00270d310009c0efc002703d70009c047400270c7b0009c010c0027021d0009c0b5c002709910009c07b4002700230009c1f1c002708070009c23ac00270013002cc046400b30607002cc1f6405e5) (ReplayFast.packedGroup 4 0x3d800d800f6003e003d8012800f6002e003d8007800f60006003d8004800f61986003d857d800f611d2003d8336800f618fa003d865b800f618f6003d8089800f61a62003d8266800f60a52003d8270800f60a62003d8299800f607ae003d83e3800f603da003d8028800f603d2003d8170800f605be003d8009800f60046003d8025800f60b6a003d8271800f6120a003d83eb800f60d2202268006c00a4001b00110006c0094001b00030006c005c001b000f0006c007c001b000b0006c001c001b08df0006c0074001b0b0d0006c2214001b000d001ec0794007b01e9001ec07b4007b0925001ec00f4007f021d001fc322c007f0c8f001fc33ac007f0cb7001fc28d4007f0057001fc2bec007f0119001fc01e4007f0073001fc1fa4007f08010669400f60006003d800d800f6006e003d8020800f6002a003d8004800f6003e003d800b800f6001e003d800e800f6000e003d846f800f6161a003d8006800f603ca003d80f4800f603da003d83e3800f6065e003d81dc800f6110a003d842a800f60766003d8196800f611d6003d801e800fe196e003f8698800fe0226003f863d800fe192a003f810d800fe0432003f825a800fe106a003f8009800fe0096003f82ba800fe0232003f803d800fe13f20afa801ec000c007b001b001ec005c007b000f001ec001c007b08df001ec0074007b0b0d001ec0034007b01e5001ec07a4007b01ed001ec2494007b))
def a20 : List (Nat × Nat) := [(3,0x15501c0020), (6,0x3f81c0020), (9,0x555088018406002d014808002200e), (30,0x1740aaa0ff04f018405e020)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc7f000ec3224003b062b000ec330c003b03e9000ec00f4003b085f000ec2a5406d9000d801480036004a000d8008800360006000d800f800360036000d802080036000e000d808380036001a001d801f800760026001d80f280076043a001d864580076191e001d8675800761982001d830c800761062001d825980076007a001d852c800760c12001d85218007614b6001d830f812b2002700030009c001c002700430009c004c003b001d0023c3254196d004380018010e001e004380038010e0b620043828f8010e192a0043802d8010e196e0043864880e62007f0003001fc0094007f0011001fc007c007f0007001fc041c007f031f001fc27a4007f07c7001fc03fc007f01ed001fc07a4007f02d7001fc0794007f0c8b001fc323c007f0ceb001fc3304007f0429001fc18641061000d800f80036006e000d8001800360036000d800780036002e000d800a800360016000d858680036000e000d808380036001a003f80f2800fe03d2003f80f6800fe0f8e003f8475800fe0472003f8198800fe063e003f817f800fe03fa003f801f8010e0c12004380218011e192a004786468011e0d96004784678011e118e004782828011e196e0047810c8011e04360047867a8011e0286004786488011e00aa004780fd8011e03fe004786cf8011e00c60047808c8011e042a004782f38175a008700150021c0024008700030021c00dc008700410021c00a4008700170021c003c0087001f0021c006c008701e50021c07a4008701ed0021c1f1c008702390021c0bfc008701fd0021c2494008708eb0021c1d44008708f90021c0444008701070021c010c008f0cb70023c34c4008f0c7b0023c086c008f02190023c011c009304b30024c196c009301b50024c2e040093033b0024c2a14009308db0024c0494009301210024c0254009302950024c1664009309d102d24011e00060047800f8011e0036004780058011e0022004780108011e000a004780148011e196e0047863d8011e0c12004780f28011e03d2004780f68011e0f8e0047811c8011e05fe004786c08011e108e0047810a8011e043e004781f58011e064e04b88021c007c008700410021c00240087001b0021c003c008700170021c00dc008700030021c1824008701e50021c07a4008701ed0021c1f1c008702390021c0bfc008708eb0021c1d44008708070021c0444008701430021c324c00870c910021c325c00870a430021c0184008701ff0021c07ec008701190021c086c0087098d0021c2614008701090021c339c0431003f800a800fe0012003f8001800fe0082003f801b800fe003e003f8007800fe002e003f8005800fe0052003f8006800fe03ca003f80f4800fe03da003f83e3800fe0472003f817f800fe03fa003f818f800fe11d6003f847c800fe161a003f8003800fe020e003f8583800fe007e0043864a8010e191a004383658010e118e004381328010e196e0043810d8010e19220043864b8010e006a004380ff8010e03f6004381f88010e1a360043810c8010e0982004382488010e00aa004384c28010e00c60043803b8010e11260214801fc0054007f0009001fc007c007f000b001fc000c007f001b001fc003c007f0029001fc0794007f01e9001fc07b4007f07c7001fc08e4007f02ff001fc07f4007f031f001fc23e4007f0111001fc2c34007f0007001fc041c007f0d3b001fc00f4007f082f001fc211c007f0035001fc0854007f021f001fc21e4007f0327025c400f60082003d8216800f60066003d801d80d92006b0003001ac007c006b001b001ac002c006b0029001ac07a4006b01ed001ac1f1c006b082f001ac211c006b0215001ac270c006b0b9b010f40036004a000d800880036000e000d8006800d601fe003584f4800d6002600358646800d6003a0035864a8320a003b0003000ec005c003b001f000ec006c003b0027000ec0084003b0007000ec004c003b08c7000ec1b2c003b0c8d000ec1824003b0107000ec324c003b0c91000ec1414003b0d09000ec1eb4003b0265000ec148c003b0253000ec186c003b0a61000ec373c003b084b000ec0afc003b067f000ec12b4003b0861000ec034403790013800d8004e0006001381eb8004e0856001382d98004e1b72001386c08004e095a0a588006c000c001b000f0006c001c001b000d0009c16c40027051f0009c32540027005b0009c32dc00270c9101cc400360006000d800f800360036000d808880036000e000d808380036063e000d83e380036001a0013865b8004e1a62001380898004e18f60013864a8004e08520013861b8004e07ae00138423827ba001b00150006c0024001b00350006c000c001b000f0006c005c001b001f0006c001c001b01070006c223c001b031f0006c1f1c001b000d0009c2094002707510009c07b4002702110009c0bfc002708f90009c044400270b0d0009c050c00270c930009c324400270c970009c0e64002701ff0009c1b8c002705850009c02e400270013000ec231c003b005b000ec2254003b0d1902904004e006a0013800b8004e002a0013800f8004e001e001380018004e00120013818f8004e0f8e001380f68004e0886001382558004e104a001381088004e0222001380038004e1a76001381eb8004e18760013821b82732001b01ed0006c0444001b00710006c0ea4001b02db0006c18741ae5000780018001e00520007800d8001e003e0007800b8001e001e0007800e8001e000e000d846f80036001a001386948004e149a00138009800f6043a003d816b800f603ca003d80f6800f6099a07c68009c006c0027001f0009c0094002700370009c000c002700170009c003c002700410009c0054002700090009c330c00270afb0009c23a400270c7d0009c32dc00270c7b0009c044c00270d310009c00f4002701e50009c086c002702190009c07a4002701ed0009c1f1c002708eb0009c08e40027032f0009c0cc4002703b30009c12d4002707bb0009c004c007f004b001fc15d4007f0343001fc01bc0091) (ReplayFast.packedGroup 3 0x110018c00940063001f0018c006c006300030018c00dc006300290018c002c0063001d0018c0034006308df0018c004c006301e50018c07a4006301ed0018c1f1c00630b0d0018c001c0063003b0018c00c4007b04b5001ec2bec007b0c95001ec231c007b0ceb001ec2984007b0cb7001ec086c007b021d001ec2db40429001d8012800760022001d800a80076003e001d800d800760082001d800180076000e001d80838007618fe001d863e800761986001d86448007614a2001d80f28007603d2001d80f6800761a3e001d800e800f60c12003d8526800f60966003d832d800f614b2003d83c9800f6194e003d8301812b2003b0011000ec0094003b001b000ec007c003b0041000ec31f4003b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x338007800ce00820033800f800ce003600338001800ce003a00338006800ce11be00338009800ce03ca003380f4800ce03da003383e3800ce065e003381dc800ce065a00338205800ce006200338106800ce000e00338083800ce00660039801c800ee15f6003b8280800ee1b02003b8423800ee095a0a588018c0104006300170018c003c0063) (ReplayFast.packedGroup 0 0xce002e))))
def a21 : List (Nat × Nat) := [(3,0x1c0020), (6,0x15501fc0e0), (9,0x2e803f81c0061), (14,0x1fe0e0), (24,0x1c0019), (25,0x1c0011), (26,0x17e42020a004f81fc0c202f)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x690002c030c000b00570002c004c000b00610002c071c000b00670002c22d4000b003b0002c0244000b01210002c005c000b00ff0002c0094000b00970002c1334000b00b50002c0104000b03bd0002c21f4000b06230002c029c000b00c50002c07fc000b00cf0002c0234000b005d0002c0014002300bb0008c02940179000980408002600da000980f28002603da000982668027a000700010001c00640007000f0001c031c000700030004c00940013007b0004c0024002301e50008c01fc0023007d0008c07a4002301ed0008c029c002300b10008c02cc002300cb0008c02b4002300290008c013c0023001f0008c24f400150009800080026004a0009800c80026001e0009803d80026012e0009826680026014e000980628002603da000980198002603d20009800f8002600ea000980608036a0003000d0000c03fc000300190000c0044000301e50000c01fc000301e90000c0204000301ed0000c029c000300b10000c0324000302390000c0cc4000307510000c0bfc000300890000c00040013001f0004c002c001300710004c01140013018d0004c0024002b004f000ac012c002b0053000ac24f4002b00af000ac0254002b0099002a400060022000180f28000603d2000180f680006014e0001811c8000605fe0001804480006010200018064800060ea2000180588000600fa0001803f80006001a0001807f8000600320001800a800060106000180008006e00ee002c8008c0034002300ff0008c0064002300970008c0efc0023001b0008c01b40023008f0008c07b4002300a70008c02c4002300c90008c08e4002302ff0008c0224002300110011c007c0047000b0011c01cc004700d30011c008c004f009b0013c024c0091001180368004603da001180538004604720011817f80046011200118047800460022002780458009e03fe0027803c828320037000d000dc03fc00370019000dc0efc003700c7000dc000c00370097000dc006c004f01ed0013c07a4004f006f0013c028c004f02d90013c007c004f0a83006c4007e0c3a001f82f38007e1ae6001f80dc8007e00b200be800dc0034003700ff000dc0064003703bf000dc000c00370097000dc029c003700c9000dc08e4003702ff000dc0224003700d7000dc189c003705e3000dc021c01090019802680066006e001980038006600d20019802b800660022001982568006600c60019805b80066038a0019801a8006600ca0019802880066004e0019805f8006601aa03aa8003c007c000f0007000cc006c00310033801e800ce008601488014c00f4005300290019c010c1b29000380198000e160a0002801dc001c0077003304e44005e000e0017801d835aa001f000f000bc005c15f5003f801d800fe007a003f8023800fe007e0af48004c002401bb003f05804010600360041800f82a7a001b000d04f4400760052001d800e82e02005b002d0020c010401bb003f05c74036e008e00db801f8036e007600db80218273a01b3003f006cc010c01b3003d006cc007c01b30047006cc006c178d00d7801f8035e008e0a9c801bc006c006f001f001bc2b94000d0015802180056002a00378023800de005a0037801f800de00660037801b82bf201a7001f04c440346008e00d1800b80346001e09848067c00cc0b550031801f800c6003600318004800c61aba00068009c004c006300070018c00740063003102c440336126600028065c01040a6d00c9800780326002e08ea8063c00b4018f00170063c003c11d100c5800b80316001e08e68061c001c018700130061c007411c900c1802180306005a0512805fc234c000500bd8019814520177001f044f402e6008205008012c003c004b00330012c005c11090021801280086004200b98003802e6003a050c8002c00141a190039801c8218a002300210008c004401730007005cc00cc017300050429402de007200b7800d802de006204bc805ac1324002900b38020802ce005a04b48058c201c000500af801e802be008600af801f802be006e049c8056c011c015b000903f8402ae005a04288054c00dc0153003d0054c010c07ed00a783e38000a0147003f0051c011c090d00a18023811c2013f000f004fc005c0ed9009d801680276008203f2804dc00fc0e890099801f81d0a012f002d01eb4025600820095801680daa0127003f038d40246000a0091801980b22011f000f0047c00ec011f00170047c010c0ded008d80238120a0117003b0045c00a405e500898019807f2010f001701724002e001602148042c003c0405008380148087a0103003b0040c00a40439007f801e801fe006e021a803ec010c00fb0037010c401d6007a02e08037c010c05bd006d801d80b5a00d704a90003401a6006200698009801a6003a0069813d8001a00cf00e50003400d60cb200348032c195c0069006380078018e0036026e8013c0084004f002700de4018600360061800b809a200bf00e7000340176007e0284802dc184c000d005983088001a00af0013002bc007400af0031002bc098c000d0055800b80156001e01568028c00c400a30039012c401360be600068024c00ec0093000f0024c005c02c900398312800e2008f0135001c4010e18f60034801fc044c0069003d800e800f60036003d800f834c200770013001dc0074007700250682400e6002600398001800e6003a0cfa801ac001c006b0011001ac0094006b00130655400ce000e00338012800ce00220cae8018c001c0063001b0376400b6000e002d800b800b6001e0ce4800ec321c000d001386428001a001b01290003c007c000f00110003c0094000f00030003c0104000f00290003c005c000f000f0003c001c001b01070006c0074001b000d0009c237c002708850009c004c005b01e50016c07a4005b01ed0016c1f1c005b032d0016c0cbc005b040b0016c0ee4005b00310016c0834005b00330016c12d4005b0c950016c3234005b06cb0016c1414005b0ceb0016c32dc005b05010016c0874005b002d001ac00d415f5) (ReplayFast.packedGroup 3 0x50001c0044000700030006c0034002f00ff000bc0064002f00ab000bc0274002f01e5000bc01fc002f007d000bc196c002f0021000bc017c002f01e9000bc0204002f006b000bc07b4002f00a7000bc0324002f0239000bc0bfc002f0089000bc07fc002f01fb000bc007401a1001580928001200230003002b4001600d200038083800060002000380128000e0012000380018001600760005802d8001601860005800b8001600ae0005800980016000a001180f28004601520011803e8004603d2001180f680046014e00118058800460472001180598004601720011817f800460c46001180c98004603fe001180fd800460062001184b580332000b00010002c0024000b00030002c016c000b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb50008c0104002303bd0008c188c002300a70008c07ec0023002b0008c003c002300390008c001c007d000d80068004600260010800dc030c00190019801d80032002f00ff0006c000c001b00010006c0064001b000f0006c02ac001b01e50006c07a4001b01ed0006c029c001b00b30006c00bc0195000980048000a000b00250001c00040007) (ReplayFast.packedGroup 1 0xbc029c002701ed0008c07a4002301e50008c006c002300090008c0034002300010008c000c002300170008c0014002300970008c13340023))))
def a22 : List (Nat × Nat) := [(0,0x20), (1,0x554), (2,0x7e), (3,0x17609f), (4,0x2e), (5,0x18d417403a), (6,0xfd), (7,0x155413c01e), (8,0x634), (9,0x65c), (10,0x5d), (11,0x6b0), (12,0xf9), (13,0x9d), (80,0x1fc0fa07902f017007602f), (88,0xcba055), (89,0x1ac4aaa010), (92,0x358955413801c)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8001c0064000700130001c0024000700150001c0034000700a10002400060002000380078000a001b00170006c003403f50019800b80066003201fe8000c006c0003001f0000c00ac00010017817f80072002700170009c001400270013040e4006e002e001b80018006e003600b8800fc005c003f00b3000140076047200168009c02c40025) (ReplayFast.packedGroup 0 0x300030000c0004000b000b000840006000e))
def a23 : List (Nat × Nat) := [(0,0x0)]
def s24 := carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits4 (runProg 6 (evenMask 34) (s23,get4 s23 0) p23).1 a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step23 {f : Nat → Bool} (h : Good4 f s23) : Good4 f s24 := splice4 h ok23

theorem allReplay {f : Nat → Bool} (h : Good4 f s0) : Good4 f s24 := by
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
  exact h24

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg0 : ∀ i : Fin 1, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1782 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<1) : outRef i%2≠0 → outRef i/2<1782 ∧ newAt (outRef i/2)=i := by
  have h := routePg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<1 → wantedMask (newAt (0+i.val))=get4 s24 (0+i.val) := by
  unfold wantedMask
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<1 → wantedMask (newAt (64+i.val))=get4 s24 (64+i.val) := by
  unfold wantedMask
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<1 → wantedMask (newAt (128+i.val))=get4 s24 (128+i.val) := by
  unfold wantedMask
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<1 → wantedMask (newAt (192+i.val))=get4 s24 (192+i.val) := by
  unfold wantedMask
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<1 → wantedMask (newAt (256+i.val))=get4 s24 (256+i.val) := by
  unfold wantedMask
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<1 → wantedMask (newAt (320+i.val))=get4 s24 (320+i.val) := by
  unfold wantedMask
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<1 → wantedMask (newAt (384+i.val))=get4 s24 (384+i.val) := by
  unfold wantedMask
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<1 → wantedMask (newAt (448+i.val))=get4 s24 (448+i.val) := by
  unfold wantedMask
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<1 → wantedMask (newAt (512+i.val))=get4 s24 (512+i.val) := by
  unfold wantedMask
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<1 → wantedMask (newAt (576+i.val))=get4 s24 (576+i.val) := by
  unfold wantedMask
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<1 → wantedMask (newAt (640+i.val))=get4 s24 (640+i.val) := by
  unfold wantedMask
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<1 → wantedMask (newAt (704+i.val))=get4 s24 (704+i.val) := by
  unfold wantedMask
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<1 → wantedMask (newAt (768+i.val))=get4 s24 (768+i.val) := by
  unfold wantedMask
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<1 → wantedMask (newAt (832+i.val))=get4 s24 (832+i.val) := by
  unfold wantedMask
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<1 → wantedMask (newAt (896+i.val))=get4 s24 (896+i.val) := by
  unfold wantedMask
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<1 → wantedMask (newAt (960+i.val))=get4 s24 (960+i.val) := by
  unfold wantedMask
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<1 → wantedMask (newAt (1024+i.val))=get4 s24 (1024+i.val) := by
  unfold wantedMask
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<1 → wantedMask (newAt (1088+i.val))=get4 s24 (1088+i.val) := by
  unfold wantedMask
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<1 → wantedMask (newAt (1152+i.val))=get4 s24 (1152+i.val) := by
  unfold wantedMask
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<1 → wantedMask (newAt (1216+i.val))=get4 s24 (1216+i.val) := by
  unfold wantedMask
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<1 → wantedMask (newAt (1280+i.val))=get4 s24 (1280+i.val) := by
  unfold wantedMask
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<1 → wantedMask (newAt (1344+i.val))=get4 s24 (1344+i.val) := by
  unfold wantedMask
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<1 → wantedMask (newAt (1408+i.val))=get4 s24 (1408+i.val) := by
  unfold wantedMask
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<1 → wantedMask (newAt (1472+i.val))=get4 s24 (1472+i.val) := by
  unfold wantedMask
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<1 → wantedMask (newAt (1536+i.val))=get4 s24 (1536+i.val) := by
  unfold wantedMask
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<1 → wantedMask (newAt (1600+i.val))=get4 s24 (1600+i.val) := by
  unfold wantedMask
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<1 → wantedMask (newAt (1664+i.val))=get4 s24 (1664+i.val) := by
  unfold wantedMask
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 54, newAt (1728+i.val)<1 → wantedMask (newAt (1728+i.val))=get4 s24 (1728+i.val) := by
  unfold wantedMask
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1782) : newAt i<1 → wantedMask (newAt i)=get4 s24 i := by
  by_cases he0_14 : i<896
  · by_cases he0_7 : i<448
    · by_cases he0_3 : i<192
      · by_cases he0_1 : i<64
        · have h := newPg0 ⟨i-0,by omega⟩
          rw [show 0+(i-0)=i by omega] at h
          exact h
        · by_cases he1_2 : i<128
          · have h := newPg1 ⟨i-64,by omega⟩
            rw [show 64+(i-64)=i by omega] at h
            exact h
          · have h := newPg2 ⟨i-128,by omega⟩
            rw [show 128+(i-128)=i by omega] at h
            exact h
      · by_cases he3_5 : i<320
        · by_cases he3_4 : i<256
          · have h := newPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · have h := newPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
        · by_cases he5_6 : i<384
          · have h := newPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
          · have h := newPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
    · by_cases he7_10 : i<640
      · by_cases he7_8 : i<512
        · have h := newPg7 ⟨i-448,by omega⟩
          rw [show 448+(i-448)=i by omega] at h
          exact h
        · by_cases he8_9 : i<576
          · have h := newPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
          · have h := newPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
      · by_cases he10_12 : i<768
        · by_cases he10_11 : i<704
          · have h := newPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
          · have h := newPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
        · by_cases he12_13 : i<832
          · have h := newPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · have h := newPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
  · by_cases he14_21 : i<1344
    · by_cases he14_17 : i<1088
      · by_cases he14_15 : i<960
        · have h := newPg14 ⟨i-896,by omega⟩
          rw [show 896+(i-896)=i by omega] at h
          exact h
        · by_cases he15_16 : i<1024
          · have h := newPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · have h := newPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
      · by_cases he17_19 : i<1216
        · by_cases he17_18 : i<1152
          · have h := newPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
          · have h := newPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
        · by_cases he19_20 : i<1280
          · have h := newPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
          · have h := newPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
    · by_cases he21_24 : i<1536
      · by_cases he21_22 : i<1408
        · have h := newPg21 ⟨i-1344,by omega⟩
          rw [show 1344+(i-1344)=i by omega] at h
          exact h
        · by_cases he22_23 : i<1472
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
      · by_cases he24_26 : i<1664
        · by_cases he24_25 : i<1600
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
        · by_cases he26_27 : i<1728
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · have h := newPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro f h
  have good := allReplay (seedInit f h)
  have rr := routeNew 0 (by decide) (by decide)
  have ne := newEq _ rr.1 (by rw [rr.2];exact Nat.zero_lt_succ 0)
  rw [rr.2] at ne
  have hv : Replay.Sat f (wantedMask 0) := by
    rw [ne]
    exact good _
  change Replay.Sat f 0 at hv
  obtain ⟨k,hk,_⟩ := hv
  simp at hk
