import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 22 then (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x11549c6270589a0f903e60fa896c2d0442f25a43ac0eb4b3b6218aec0bec2fc24ec2fe0c5c3072ac09bc256c95a06889c4090c9bb26e023f08f89b325a013204bc12e04b4963258812c258012b257c7230b6c35f146c58c1624227088c58f162c21d14704ac14c80ff03f451f03e40f7 else 0x326cf621fd0cb23aa0ea61fc0c9c3c6ccaa3a78bf82fdc7bb37ccdf11ef4bec2fd0efe1b58eff2bacde81c48ae13a6d8b762745552674567155c55e165c5a527445952728d79167c9c962ad89c13bc4fb13c44f314ccdf514c497414b4d7314b097012d4d7835c8d70626c44a112c466) else (if page < 3 then 0x62e58a1424c47611dc48711f84a542c04a345790a948698d8628040a102c41210dd07f45698a90ec515c455d156627c3530dcd12f447907742950ad06fc1c00a2c28942bc28842b8285428417905e017463298c362e18ad6278857216085f21688d9235cd513d98cb61fbc7ed32ace9f else (if page < 4 then 0x1fe1220487935d48b122b4be121f48911c11f152b346e51c04ac18e118ec74e1d9d12d1d851274ab876444a92f14aa18f4639d8ce628d2f2426c57b15dc57342d45ab4bbd0b442c9266628988d4abd06d142450742145384ab453c14ed26212ed26a49a1267497d25e63ad8d963358c5 else 0x631d8bd62cd8a534c8d4734f0d3735893ea4fad3e948ecccd3328cdb48ccccb48d8ce048e8ccc50b8cde48dccda48c93d748d54063038c0b3034c19472cc16471cb074fd8b1e44e0b1b4f24b1c4f558fb63d58dc62f18a4623d24822b88c2239524d2385315238d3164c5122e4bf1222))) else (if page < 8 then (if page < 6 then 0x641590263e18e063498a84d30f523d40f4f3d38f313cc949f6304f0f3c7d906641190163dd8f063a98de63458be6298ef73b90eec3c1131c3c0531b4c7d3193c2931e4fed3214c68f094c74ec13ae14ae3b013044f6cebd5240d963938e444ae0e4939212b9640d90063d98ef63758d0 else (if page < 7 then 0x279d5d057395cd2554953261571e56889845c695a02619718567d7171f9c7b057bc6811a086851a4868b1df167f5a5567b59e858016f05bb5a5c5b957115c35a516935709681143454615156821511590563d67e59f558e10881d1020d04140c10384ec903d4edd03f4ee14796431908 else 0x36acda736a4e523958e595a296865a24d6c35b4d8c362178a5e20c663214c6731f0c7331a4cee5974cec597165b2f18bc1590d64230796455d316445c756415c70b352cd8b615d2cb5e5d257482990a6529c4a6b2cc4b302cbd73f2cb0b2b5c6cb2e5cb8b2a5c589a826a49e357489e2)) else (if page < 9 then 0x569d7d45f4d6e73fd5048410d04441190474124f5b3d64f573df96d25b50f7b5dad6d03df176d5da4f845b5976e5b44f805b4d76c5e78f283ce16c33ce575c3ced6c65d78f3a5e597ac3be56b23c356b95ac56b65abd6b85ac16b75ad0e813a08e853a10ec83b1d7343b297363b2578b else (if page < 10 then 0x4b7d2e15a853084c256a05fb16a25a7d7ea4a8129a4a612bd5a3568c5a3d68b5f7168e5f6d821608181e480d205482924048f96655f9d19f468164845d917557e5101440910a44151445f5d7d5451d7e65f917d25f457d042fd5d943055d85f950c0575d7e142315a9423d5a85f5908e else 0x5de181c5dd185b5dd98655d85762507d765603d8565d918634f914005d157445fe17425fd57435fdd7f65bb539f4e853a04ef934f4d413664da936d5b7181360c96de4da56d94db16db60cd8126051831610533a4d296ca602134b5b3180b60ad80a60a98394c916bc5ae96bb5a452de)))) else (if page < 16 then (if page < 13 then (if page < 12 then 0x61357b65429508541d506541150561097bb5efd7bd532d4cd5ed183f61dd7a852f54c352f94a752994b35e894b452d57a452d97a35e998365e9d4a15e6182d5e6d82f5e6982e522577a51a946f51b946c51fd48452094836185485617d424508d43350d57735dd57715ddd4345dc9439 else 0x4d5d8404cf18374c4d83060a52a66075810601d1b15fed15444517e0427d7cf41c17ca40017c13d757a93bece8f5e50db65e1576632357582f617472ce573c5ca09ad5c4c9591a89692144590d644d55b5f2d7cc613d7cd61418715f3985161c987b5f0154455097c25f0d7c5612d7c9) else (if page < 14 then 0x2c94b0e2c24afd2bf0afb2bc8ae42b8cad12a7ca9e2a74a9c2a58a832a047761dc47701db07661d947521d4073f1cf473c1cec7391cdc7301cb872d1cb071e1c606ec1ba06e21b6c6d81b546bb1ad054314d5880556587f552150c61f187a61e54a961e149a61c147761b53e861393ad else (if page < 15 then 0x133cfd613304c913204c613144c40f243c74e203c64b543c54a343c448003c30efc3bc36843bb0ee83b94ed1165459113f44d1132449504240f903c40ed03a40e503740cd03140b502b40a10274035009400d0013ad8e3538d0d833604d8035f8ce43314cc432eccb93000b492ca0b26 else 0x366cd9a3664d973654d943648d91363cc4f3128c433100c3c30e8c3130bcc2c308cc212e90b9e2e50b902e3cb8b2e20b802ddcb6e2d98a472904a3728cca3028a4a262858a0e27e49f327b493724d09304ba492f4a7c92e24b492a24a092724949242485529135c4d54e244d44b584d2))) else (if page < 19 then (if page < 17 then 0x828208081813303ec0e803980db0358292060416e04880ef0374086651993464b5928511d37a4dd12cb4b1d2c54a0d28049f127847c11ed47951e04761191461918145f517c45e5067418d05f417905d416cfc33eccfa63e84f993e58f8939d0e6d39b0e6a399ce653990e623984d9e else (if page < 18 then 0x2f98a883264a992f7492624808d81ab86ab00007b51fb07eb12447c0148051e4cdcf2220007c91fcc7c71ef84d0131d25735988eb23748d10de036d0d8443a10b035912a049d125035a12ac49b1248214084443d10c842a03ac0e9039c3c10ee035c03680d808242490884213084020f else 0x560163458c962c57ed5d357195c556f95bc56e95a45649591560d57f57315c056d959e563157c55a4d8649ccd85361148f2d50b5b45c5170501d16f42f13d926089814f2d49450313dc4f393da45ad26d458d16849ad251448912046dd1b6486d21946c905c2d34f1a35e8d572ac4aaf)) else (if page < 20 then 0x60e17f45fcd7f05fc57525d3d7ae5d4577c5d057405d6d75a5cf57685d9d73e5d657095c197055ab56ac5a956a95b5d69a5a656555a1568458f16115ebd6dd5b556305b2d6c558bd6c159c966e59b55e25df56f05bbd64c591d64059a9662596963b598565656fd5bd56ed63d5611582 else (if page < 21 then 0x158d32229ed70c1a3468451ac1ae51b41414b8c3911a58689299c2521a6c69c4ca00245ab8b9634b0d452ef4b2229e4f441d7579060a1792609d87660997535d5975561997545ced85c5ce57ed61658585c917265c957dd61518535c4170f617585a5c39857615582560f18026091823 else 0x20bcbd02959509136c1d64a111945348481367cf3d0dd94d347704f40fa044753855ec3f10ba7287c88a5874a7358795e00f501c6442495411c488c30dd33e29c129c23fc686346cf4d11c110b4a8d2a22188c7537992f034d8ff8576c3d61a4ce834100a4a39dc6943e48d3a39d8698))))) else (if page < 33 then (if page < 27 then (if page < 24 then (if page < 23 then 0x53f157034c08865228c4100308d00e1cecd5b856e03d4476825d8b2048486913bc002a32fc316157055d0c549920c65624138c9894e28e983fe4ea72c7cda65c1d3422bb889a4c343fc3fb84015fe445410408e81e6c29b0a8161a0b892cc314944947d537e29d92e0461d757267c36c else 0x64c992f64b005032e13a238f42a5397946932b883729f022657c8dac53dc94150a4cd62094ecc3b2cfdd1488daa3690c7b24fca7521656ee237032a518891034851ae2b943ce40880cf153c5783f7899a20ac8f554f082c00b030a444c32c001961722155e307604434fc44ea430cbc0) else (if page < 25 then 0x24189010e4c3920e4018b00c803000b4025359cd6a02202aa0aa42a40aac1e707741e1026409b024c0900268097027008f02740950ea44bd017019451d93c24f453c8396ce8d323091c24689191fa47b31ec8f1636d0db32f592c14cb53ab4eb15476521942650593f64f993964e1933 else (if page < 26 then 0x31106de2b60ec24a4139d56a90d51abc5e8199025d2eb0922004c19751f4134086867656b4c381c84da0246c1d71e6928a5af80a2440cff24f84653487537119d05522594fed1a695c129a110855b471a31fc9a021550953a216230e0cc010cb551226c09e016e149e50094202430907 else 0x10cc03300e4faf2a849434e14ae61b40fe94e6c91855e559d0928cc1344919618b49d819e95e955b0ca4328cc2443ecdb14a2d571567005a56202e94338cc2586cbb756253653294c3b327ca9834a444c11e50cf37053e5179d34e0fe11de3130caf3b8819039153950648e4656acdc0))) else (if page < 30 then (if page < 28 then 0xebd6142b7cbcc5150c48086cbc213f15023f9545a3b3856046c03090ce008c02845615310cd13d188cf274ccce1540d1334b4aab120909d29b510652711af4824ae04688313589d1ab4e44fce56dc3571af43180d5947410e4c5f5b3c3f11ef15e6076491415900093d0023045f95b2 else (if page < 29 then 0x50b4b7b35048a2143044d00dc9e85160d642ac91fe1a38d5c55012d4297d373593553755f8bbe15a93de5824c6836e14483550c6e23a48e71f3c95708494fd47590972ec438b3220b23515831a43f947556345824f3c99157f893e114d2bf340889d57c450e2148aea1090b210af0d09 else 0x35015d40ec804a0a7929532013254c5cdbc5c351932158d06324c47b588848521752341a74df64e511122f2c2d52a88556266d6bd07e83100c456cd0b502c807c9467431127a4fd0c844e2c32e0b1c3810cbd296429cb150dad1104df4a6231405492ee8c874e3d5e73b44d3f2ba0728)) else (if page < 31 then 0x9581c843895760ac40d243342c243290cb5c9c3124bad0e543903461e195fc093d20e4320c7131d847c0894c783ac4dae4ab164f09a53930e246a157e09eb58701a55b8c8a3300800e2de03ca067987361f90ff04015ed50ad39802e8c4e0510bce651c3cb43c12943f9d5ae0654371 else (if page < 32 then 0x54056c01f294f00ab11b455943f553c553e2c3480d23014bc19b4420510867b0f7d3b601ec7d1324011c4b3cb8922082f101f545346a128e58dc11b3708169038d7040add2db1e3d6f4016d7034aa94405bd57025c0491341550533e1cf88589960b4545152496d25a5c0155e42790c5 else 0x6c53395464c6d56696a719a952e32986675490669358c2283208d3907389991a282c954756fd50501ca5618fdc3c8555f577c4d80530f7553516215360350011d6fa19e4cc80fc15ca02043e9539067d0c9c6770ae0633059143e0b1434f2a6865b05a094c5bd867f57556a3103d050)))) else (if page < 39 then (if page < 36 then (if page < 34 then 0x45fd41a350c150053849c3aacdd00dd4fc748a02702a48a9000e945d0a1c37b100020e2e4938e03405cd4e489ee173c4ad12b841701e80a5019c4de01f0fbd01f938c20841cf11b004d593891602080800dc14711138a53525d28812a557d1140c3409402530d255952e28b7608a5651 else (if page < 35 then 0x19695b02954d2443bcc95045048b48e5218051502505c50f413d80a902cc0b20fbc6424ffc07f01e0e1d37510f517981630378fbe26f464853b80a8027c49e379c05903b50f62ca441e425910f5170a2005a816c43e007346941585e0c946105547331a82054e9446d1eb4bad19ac2f2 else 0x562944f2b1141c2bd89ba548caa7548057e07b4ff45470e97518c61c437d567037cd5637c1607102488119ccc6c3108ea433f894925205dc0c3864e2b880cc43cd100100814f56e108b18a4aad5848e504ff4e4d2950118022d44a13993ed4f053bf3930bd424e120d048c142434840e)) else (if page < 37 then 0x1a0c8532e8cdd10b8c2813b58f672e04bc407d41f44dc087c07f02ce252c652192c64d5ba82464fc0b915a98c8f1e903a35bac5592e650e938b957709f8804490538d0a445de1e54828434114b18c9289579464c434c22c2ad4be50a310910c6ccd7073551b29794445114ade19a0265 else (if page < 38 then 0x66f99d665dda596829a366705a0b69599b365f595568ad9c5695da5f6a19a0868eda746835a0f67a9a226901539222d0e8564ca3e09b0a362d30a2d5140ac328b8baa2ea16f23e814e55178bc842f4eb351f87920c9527d49fd3f549f86621940643015d19951485cc4a1863f1914640 else 0x6d59bb96bc1bb56ac9bac6e89b8b6dfdba66e11b096f6db936f99bb76cf9b0a6c2dbbf6b51c126a9db716f8dbde7075b76701dc186dedbc36b41c066d89c0e6a89be56cadade6be9b4a6eedbd56be59f968f5a9769f5a7568999fb6709a9066dda0e67119f1686998c6551a7a68b1a79))) else (if page < 42 then (if page < 40 then 0x720dd5274f5c8d759dd5370f5ca17555d6b715dc6671d1ccc73edcf67411d387579cf475a5cee7419c5371add6474a9d2b7209c5a7375c8b70fdcef7461c6571a1c427131c4b72c9cdb6cb9b2c6c21afc70d5aae6bf5ac76ba5ab16b15ac07041c0f6d39b916ac1b696f71ad86a91bc9 else (if page < 41 then 0x7949e5678a1eeb7be1ea9798deb37bcde517a5defd7c01e4b79addb178edf117685ef47bb5df67a3de1f7ba5e217b31eca7b25eef78bdec07a59ec277b9ebd7ae9cc47475c977471d2c7575ca2746dd197231d5b745dd4b737dc457119d547559d5c7221c54734dc8574a5d3271c1ce1 else 0x81f9f3c7c8df42823a05880e20077db1ff08285fcb80b9f357cc1f3b7ce9f377c85fed7f19ff280d60b37de1f417de609a77d5d9479dde1177d1eee7b95e64783de3178b5ed47821e6776a5dcf777de0a763df177b49d7a7611dc97861d8576a1e7076f5e5f79fdea7778ddd77985e79)) else (if page < 43 then 0x852a18d866a0bc8546165866615e84ea0bf833e18a83420c184861b586da19d858611e84f60e2821dfbf7f09f2980de0767d4a0857e29fb97e1df4b7d420818109f367e2dff97d6a0087cb1f547f25fb582920058036046819e0197d85f8e7d920a581a20607e2203d7eadfd17ffe003 else (if page < 44 then 0x83d61a5853e16383ca0fa862e0c3857e14983e619083820c283660cd832617c85d211d846a0c085e210585ce1c0847e181845a18786b618885d617783e21a684961a785b20f78542194865e1968406148846217b86861a0845616a865614186a618587161b9867e134867211b855a1c7 else 0x21c8839a0d783c211983aa170860e16285ae122858216f86120ba8512189))))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 4 then (if page < 2 then (if page < 1 then 0x3a1870083442452e423e2131bf1f823b1090a40e410f03602b27710c0c31f300232e2bb2bc20c14420117912a23511b0e20fb07711018c11e1032cb0930a70960a921b04815f0230031370aa0ca1021013880091fd1fc25f2612b51d306e0e6 else 0xbb0fd13b00b14808a0371f707e03b26c0c61a016a10e17e20909519a2bd36c26f0c007400f0cd0460070433560351d002c05f01e0be10d00433401107305631e0f70762163910e00f10631550ad2442063a43a203934908b0141562c928432b) else (if page < 3 then 0x1a0780131bb2260d02381e637e0970160cb09002d11c04e11a10a03829f05c0650200b90a30060502d404d02406700e1c41fb0b000a04008c0700520472d00a80cc1051620ae0d711525c2763413922e505801705512305307d1eb0ac20a0bc else 0x22836b1c129c37a3242333831630640b529004c2d322b35536d0df05d0da1d63702d12820de08308d09f07b0861f41222e30f62e91201452120b408918d3391072322233691c60721e10341ae0752d837d21a0bf1851b71d81982ba1e41cb18b)) else (if page < 6 then (if page < 5 then 0x31a1ed02f35925e12622f29d2811121112f32e61ef06c28c03c0871f12791ea3220e70292a535c16603012401c0c82552521140c21a524615d0d234c3d939a05913f32035e06d3871f91ba20e1731dc0f432817815333204106616f25b0f517f else 0x3790332223042fa2d92cc09a0180450690b61500db0420e52370d91332a92070512e806a0ff02506f00c13a27d11d1e312904922711314c09808e36e09b0d80c92ca08022d34d3672d20c10320cf1e90210c70a50600c416d1690610af0dc350) else (if page < 7 then 0x8f0b231809901001b0912e13a30440192780d622c00100526002807f22e0b12361da01d1b33e40ab0680790f824804f03128e0880ce0ba36a1c81462ce21137111903f0fc14e1380bd35b1b018310b1342591ff01f0f319515b04a2a012e1c0 else (if page < 8 then 0xa11e71ad12d02e0542250d405e3780850001a125601207c3b82833742b815429a29e1a30622213772392eb26a32a1ac25312f00d22435a07105b28802a12c20813136809c05a3862b227e0b82b41b119b2680e30572b00f90150fa03e29b136 else 0xa00e109409e09216724f12b1700d50dd35733b18f13021e0f2081b1114908409d1c31b506b2e025d2040b31821d91713131593463582f60b708204b0a60d103d02223c0262671c53300c53721be11613533d0270a2))))
  (v >>> (12*(i%64))) &&& 4095
def newAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 22 then (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x64dc28392f1d83f11cad1e430184ce5f94d67d244f5fb2c85f0bdd74a1ae8060b598a20420d528a961c5d6a1226e8bf6d577220b5710442f5f1161bb19ca0775641f09c0203d190a66c05a03c2a6c5f4 else 0x6b477211f038e3968cbe074533306815cd0768995940144531881685d5a4285042a8f6139e750d47179f73b4ab765d14548971c5621dfa214985a8a5680b028cf3845835781225c655d9b618d714149b) else (if page < 3 then 0x3205c63c801fd9b2a1cd84d743d4d9871be6ac9d50891130826940d0509505a105203329e007fe383923588dd255d786f15a2d8151ba3605e346e4b36fd593949a1147a3619d4b8e27d62439a1289d53 else (if page < 4 then 0x59e391f992079c3715a2150de4050a61a2813e398e6398e6398e6398e6394a4005c0327201f8dc503b8e78b9415c8ec5b956241b38bdf88e51983cba5319c198942d00c555215247481d460b11d53869 else 0x452398e6391f5638e590039c080d8a5b6397522a779817f1d68c42257e398e53a8e523218e08e4dc8e41a584b1080af652398e60423d1e571364d41c0c47116c2d62cae0d2393563924e390640b02a39))) else (if page < 8 then (if page < 6 then 0x400708e6398e63908d088e6398e639432398663040e39516398e472512398cd258e6393dc928e6390463946a396123985e398e443135eb41e398e5738e5918e55b8e6398947b8e59836c258e6398e639 else (if page < 7 then 0xde058e6392f10e8e63931a398863969e3972d8d8e4cd7f5e08e6398e6398e639472397a2397cc738e6398e6397286d8e4c48e639616398e6398e6398ae3935c1b302398e6390fa3931e396321b8e639 else 0x6223901c0627a3943c361e2398e4e10ae394b6394ca394fa3920d2b52e397f8b88e4c25823933e398e6398e50b8e5a9868c58e4eb8e63900a398e4608e6398e639306398e5998e4d18249f88a393f580)) else (if page < 9 then 0x8e4398e60c0d639790b95bdaa086393e4d48e6394e5ac549b23c6398e4ff574bb7e5dc34d7d79a398e6298e63904cc98e6398e4528e6390e0da65a398e50d8e4268e4811bdd55ac4a8e61d8e63909239 else (if page < 10 then 0x8e5ce58a398e6394b1b40b88d8e6398e6398e6391aa398e4758e5e28e5c982a398e6398e639011af0153b8788e40a39626398e5f24823977d1f8e6398ca398e6398e6398e5a18e51b0ec4b8e6398e639 else 0x8e6391b0270a0c38e5ec8e63900dcc8e5cf8e5c68e6398e6398e6395b2398e63949e398e6398e5822b1e94e0fc705ea8e6398e6398e6398e6398e4f48e59e8e5308e6398e5d88e6398e4417b8e84de39)))) else (if page < 16 then (if page < 13 then (if page < 12 then 0x8e6398e6398e57b8e6398e6148e6394d2398e6398e6398e63978e39375698e5332283a37e396e21f8e6398e6398e6395e8cb8e6398e4a43c94f3a4968e5978e5790615410a398e6398e6398e6398e639 else 0x8e63980a398b23935a398e6398e4598e5068e6088e4298e639101e18e5098e6398e4fa8e52a8e5138e4558e6398e53f8e5bd8e6398e639862398e6398e6398e6398e6398e6398e6398e57c8e6398e639) else (if page < 14 then 0x8e4b732a398e4fb5fdf6796398e5ed8e606654ea8e5583bc6b3f99a349d3542398e6398e6398e6398e5128e526639db4f2158b4623c2398e6398e5408e639545188e63911a398e6168e43c8e63923239 else (if page < 15 then 0x8e6398e6398e6398e5ef8e6398e6398e6398e6398e6398e6398e6398e6398e6398e4496dc488e6398e6398e6398e5168e6398e6398e6398e48b146398e6398e6398e6398e409441d08e6393e2398e639 else 0x8e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e5a68e6398e6398e6398e6398e63945e398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e639))) else (if page < 19 then (if page < 17 then 0x8e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e639 else (if page < 18 then 0x8e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e639 else 0x8e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e639)) else (if page < 20 then 0x8e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e639 else (if page < 21 then 0x8e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e639 else 0x8e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e639))))) else (if page < 33 then (if page < 27 then (if page < 24 then (if page < 23 then 0x8e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e639 else 0x8e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e639) else (if page < 25 then 0x8e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e639 else (if page < 26 then 0x8e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e639 else 0x8e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e639))) else (if page < 30 then (if page < 28 then 0x8e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e639 else (if page < 29 then 0x8e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e639 else 0x8e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e639)) else (if page < 31 then 0x8e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e639 else (if page < 32 then 0x8e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e639 else 0x8e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e639)))) else (if page < 39 then (if page < 36 then (if page < 34 then 0x8e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e639 else (if page < 35 then 0x8e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e639 else 0x8e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e639)) else (if page < 37 then 0x8e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e639 else (if page < 38 then 0x8e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e639 else 0x8e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e639))) else (if page < 42 then (if page < 40 then 0x8e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e639 else (if page < 41 then 0x8e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e639 else 0x8e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e639)) else (if page < 43 then 0x8e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e639 else (if page < 44 then 0x8e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e6398e639 else 0x89a398e6398e6398e6398e6398e6398e6398e6398e639))))))
  (v >>> (10*(i%64))) &&& 1023
def seedCode (i : Nat) : Nat := let page := i/64
  let pair : Nat × Nat := (if page < 22 then (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then (0x25c0ae03700f806002f013003abc0de02f013ef01780ac04f2d094cb015803c01800b40540240064b015806c01800b40540240064b015806c01e00c005a0240066d01e80b404bb407a02d015fa02d0158037d01680ac04b2a05501a807402c01580880152a05501a807402e0158088015ac05e02d015ca4233e40d2039014ca00d003801800a404c0240044a015003801800a404c0240044a015006801c00c00520260124a015006801800a404c0240044a015006801c00c00520260044a015006801c00c00520240045481a4062029a901c80a404fa4052027012f202901380964c0a603300b8050027011001a9c06e02f013ee02f013801e9c06e029013e701b80a404fb80a404e007bc052027003ee02f014809ea414a029012d280d404a005d405a025002d280a404a005ca02901280169406a029012e501a80a404ba80a404a005ca02d0148096d014809400ba80b4052025f205901c80663005801c008003201600a0022640b2019004cc81640320159902c806402f3202100c805e5c0ae017003cb80dc02e0079701b807c02f5c06e01900bee01900b801e6412a01900ac5012805401a00700300150094a815406a0159502a805400b2a03500a8016540aa01d00aea01d00a8016a806402a005,0xe820e1e0def0dc10dab0d470ce30c7f0c510c230bf60bc90b650b010ad30abd0a8f0a2b09c7096308ff089b0837080807d907ab077e071a06eb06be068f06610634060705da05ab057c054f052004f204c304950468043a040d03e003b2034e031f02f002c1029202630234020501d701aa017b011700e800b9008a005b002e0000) else (0x3f01d80dc05f7e07f02080fff810407e01ffe04101f80befc08203f01bff02080fc06f0407e03700fc101f80dc05ffc08203f01dc101f80ec05f0407e03b01bde810407a02dfa04101e80b6080f405a01dbd02080f406bf408203d01ac101e80d403b0407a035016c101e80ec05b0207902080e7c80e4052019b903c8104073e4082039014f902080e406be407203700cf901c80dc053e408203901bcdc25f37094cd816c03e01c00dc06402600b4d816c07601f00e006e0320134d816c07601f00e006e03200b4d816c07601c00dc06402600b4d816c07601f00e006e02600b5b80dc04e017b701f80dc02f6e03f01b809ff01b809c02fdc06e033013f701f80dc067f80dc066017fc06e033013cd425b35094cd016803c01c00d406402400a4d016807401e00e006a03200a4d016807401c00d406402400a4d016807401e00e006a02400a5a81d406a015b503a80f406b6a03d01a8057a80f406a025ea0350198057a80f406a033f406a03300afa0350198096640b203900e8068033011004acc076037019d980ec06a033e603701a80ce5e1299702b807c03001780a804c00e9702b80dc03001780a804c00e9702b80dc03e01800bc05400e,0xdce0da10d720d440d160ce70cb90c8b0c5d0c2f0c010bd30ba40b760b480b190aeb0abd0a8f0a610a320a0409d509a70979094b091d08ef08d908c3085f07fb0797073306cf06a006710642061505e705b9058c055f0549053304cf046b040703a303740345031602e802ba028c025f023201ce019f01700142012c00c800640000)) else (if page < 3 then (0xa784be9e129a703380dc05e028013c094046a703380bc050027812808c00ea703380dc050027812808c00ea703380dc05e028013c09400ea703380dc05e028013c08c00ede05f027803f7817c09e047de04f025803f7817c09e04bde04f025811f3c0de051027d342834d094d3019805c028013409404400653019806c028013409404400653019806c02e014009a0440066d02e813401bb40ba04d022ed02e81340974b095d2819406a02d01300960420056b02d813c097ac09e04d025db027813409749094d200d0058028012408c044004648164092009c90348164093920590288127240b2049022e48164092047be057027811e8c0c60330138090047021001a8c0c60330158090047021001b1c0ae047003e3813c08e007c702b813c08f5c09e047003e702b813c08f3c092047003d7027812408f9409a045002d5026811400b34092045002d0426f4109ad0425f41096d0425340040010407c03c01c00c004140060010407c03c01c00c004140060020008203e01c00c004140060020008203c01c00c00418208102080870408203f010c101f80f4063820bf02080fefc0fe03f017ff01f80bc03ff80dc05e01ffe03f01d80bff80fc076037,0xde40dce0db80d540cf00c8c0c280bc40b960b680b3a0b0c0ade0aaf0a990a830a1f09bb0957092908fb08cd08b70853082507f707c907b3074f072006f106c206930664063605d2056e053f051004e104b304850457042903fb03cd039f03890373035d0347033102cd0269020501a101720143011500e600b70089005c002e0000) else (if page < 4 then (0x2f815c09e01ffe05f02b813ef816c0ae04fdf03f81840bfbe06102f813ff81840be04ffe06102f815f0817c0ae04fc205f02d813fe81840ba04dc205d02a8077e81840ba055c205d02a8137081740b604dc205d02d8156b2147ac03600c005902b0150090018f20590248067c81840b2019f206102c8127c81640aa019f205902a8127c81840b2055f205902b8067c81640ae049f206102c815fc81640ae055ab853eae149ab84deae129f207702c815eac0d603b01780b0057029011aac0d603b01780b0057029005aac0d603b01780b0057023005aac0d603b01780ae052023005b5c0b2057023d902b811c02fae05f02c815ef81640ae047b2057029811ef81640ae053aa84a6aa119f207502c8156a80d403a01700b00550290112a80d403a01700b00550290052a80d403a01700b00550220053540b2055022d902a811402baa05d02c8157a81540a6015ba0550298057a81740aa053a903480e405a02a014c084012d3039815c0a7a605b02b814f9816c0ae053e605702a814ed815c0aa053a785369e141a784de9e135,0xc660c380c0a0bdc0bad0b7e0b500b220af40ac60a980a6a0a3c0a0e09e009b2099c0938090a08dc08ae08800852082407f607c8079a076c07560740072a071406e60682061e05ba0556052704f904ca049c046e0440042a041403e60382031e02ba028b025d022e020001d201a40140011100e200b4008600580042002c00160000) else (0x5c426b71097dc425b71094dc010007103701b00d00500185c01e008003881b80d80500185c01e008003881b80d00500185c01e008003881b00d00500187881c40d2031f103881b40d3e207103781a7881bc0da069ef03f81bc09ffc0de04f017ef033813c05ffc0de067017ff037819c09fbc0d604f017ff03781ac09fde07103780bfbc0e206f027f1037813c05fde07f03881bff81c40de02ffe071037813f881bc0ce02fe206f033813ff81c40de067e206f035813ff81c40de06bfa06d02680b76819409a02de206d02680b7e81c40da02dfa0710368137881b40ca02de206d0328137c81a4092029e903c81c40d3e40e2069014f903881a4093e40d2065014f903881a40cbe40d2067014f903881a40cf610aad8429f610a0d8425f61094d842336007002000c205e02e01600a16007001840bc05c02c01400416007002000c205e02e0140041c20810308087840c2059028c081840ba021e103081740b30206102f8087840c205f02ce102f81740b3be07f02f813f7c0fe05f02bef817c0ae04f,0xc1b0c050bef0bd90bc30b5f0afb0a970a330a0409d509a609780949091b08ed08bf089108630835080607d707a9077a074c071e06f006c2069406660638060a05dc05ae05800552052404f604c80499046b043d040f03e103b30385036f03590343032d03170301029d023901d501a601770148011900ea00bb008d005e002f0000)))) else (if page < 8 then (if page < 6 then (0x2fe161bf855efe14fbf8506fe137bf84a6fc0fe04001fc0f4076037017afc0fe04001fc0f407603700fafc0fe04001fc0f407602f00fafc0fe04001fc0f406e02f00fafc0fe04001fc0ec06e02f00fbf40fa07501efe81f40f603dfd03e81ec0eb7b099de81f407c03d81c80d405a01d7f03d81cc077790b8de42c3790abde429f790a6de4293790a0de426f79097de42537807c02000f207603a01a00717807c01e40ec07403401600717807c02000f20760340160071f207902c80e7e40f206902cf90348164073020790348167e40f207502cf903a81a40b30207903a80e6040f207502cc081e40ea069f903c81dc0b3e40ee06902cf903b81d4073e40ee07502cfb81e40ee037f207702b80dfdc0fe07903bff03c81dc06ffc0f207702bff03c81dc0cfe40ee07301bff03c81dc0e77407a01f00ea0720320150069ea07903a80d7c81d40ca035f20750328157e81e40ea035f207503980d7c81d40e6055b88586e2157b8853ee214db88506e2137,0xb820b6c0b560b400b2a0b140afe0a9a0a3609d2096e090a08db08ac087d0867080307d507bf07a90793077d07670751073b0725070f06f90695063105cd059e056f0541051204e304b504860457042803f903cb039d036f0340031202e302b502870259022b01fd0199016a013c010e00e000b20084006e00580042002c00160000) else (if page < 7 then (0xb7057829c04f6e0af053821edc1520a7043d782a414e087e405a02b01500a50510093901680ac0528288108024b5052821404bca0b50568296d415a0a5042d4829410a025e505a82a414b6a0a90528216b41520a5012f282b41520a5ad054829410b6a0ad05482977817c0a004f825811c01edc05e028013a0940460073601700a004c8258128088b8050026412c09404400636014009904b0250110018d805c026412c0940440063601700a004c8258110018d805c02801320940440062e413209500cdc8284132095b9050826412f7209904b82568413209704aeb02d813c097049021802dae09904b805edc13209700beb82dc1320979904b821c02fae09904b821edc132097043eb827c132097b704f826412f3e09904b821ee416a09904aea02d01380950490210029aa09904a8056d413209500aea82d41320959904a821402baa09904a8216d4132095042ea8274132095b504e826412b3a09904a82173015809c046822810800cc6053025811c088043801b10148094046022010a0048082040f20418103c8184083020790388106040f2071030c081f40f20418103e81e40c30207f03c8106040fe079030c081fc0f2071bf85e6fe171,0xdd80da90d7a0d4b0d1c0cc60c700c410c120be30bb40b850b560b270af80ac90a9a0a4409ee0998094208ec0896084007ea07bb078c075d072e06ff06a9067a064b061c05ed05be058f05600531050204d3047d044e041f03f003c1039203630334030502d60280022a01d401a401750146011700e800b9008a005b002c00160000) else (0x7a02f01700b50590250069e80bc05a82c814809401a7a02f01700b505202500696a0a504a80d6e416a0a501ade82e416a035f505a82cc12b6a0b30528256f416a0b304af902e81680b30510248065e40ba05b02cc1440920197982ec166033bb05a82cc067e60bb05a82cfcc16e0b5059df02c015e0aa053023805ddc0be05802bc1540a60177702c015e0aa053023805ddc0be05802bc15408e0177702f81600af053023805ddc0be05782a814c08e0177782fc15e02fef057829c11f7e0af05380befc15e0a7047d782ac14e08fec05e02c015a0aa04600b3b01780b0056829011802ced056829411b7a0ad0528236b415608d016f682b415608ded05e82b41577a0ad0558237b415a0ab052d682ac14a08dbd05682ac14bd40ba05602ac14408a0157502e815c0ab0510228055760af05580afac1760ad055d782b415602beb05782b4157760af05682aee01600a90530290110028e805802a414c0a404400a3a01700b00548298110028e805c02c01520a404400a3a41720a9014f482c4152029b905882a4053d20b905882a7a41520a5014dc82a414a029e905c82a414bd20a905380a7a41720a9053d4829c14a029e9054829c14bcc0b6054029c1440860137302d815c0a7051021804d6e0a7043809f9c16e0a7043d7829c10e027,0xef30e9d0e470df10dc20d930d640d350d060cd70c810c2b0bfc0bcd0b9e0b6f0b190ac30a6d0a1709c1096b093c090d08de08af0880082a07d407a507760747071806e906ba068b065c062d05d705810552052304f404c50496044003ea0394033e030f02e002b102820253022401f501c601970168013900e3008d005e002f0000))) else (if page < 9 then (0xcd064831410bca0cd06483175419a0c9062c001820be05e02e01600a080030417c0bc05802800810106082e4083820b905881070417a0b1020e082f4172041c105f82e4083820bf05e8107f81800bf05d02d813c03efe06002fc1740ae04f00fbf817e0ba05b02b813c03eff05f82bc07ffe0bf057827ffc17e0b704fdf82dc15e03fff05f82dc15f7e0b7057827efc1760af01fff82fc1760afbf05d82dc15ffe0c105f80fffc1820bf04fff830417e0afc105f82bc13f820bf05b80ff0417e0b704fe082fc1760afc105f82ec16f800bd05d02d015809c01e7e82f415a03dfd05e82b413bfa0bd05a80f7f417a0b5056fe830417a03dfd06082f413bfa0c105e82b7f417a0bb01efe82f41760b5fd06082f4177f00c005c82d81680a801c7c82e4152099c105c8264073f20c105c8267041720a904cfc82e416a099b905a82a4133f20b905b8266e416e0a904ce082e416e099b905b82d41337c0b805b82c814c09601b7b02e016e0b2053025806dec0be05c02dc14c09601b7b02f816e0b2053025806dee0b705380defc16e0a701bfb82dc1660a7f705c82dc06fee0b905b829efc1720b701bdf82e416e0b3,0xd700d410d120ce30c8c0c350c050bd60ba70b780b490b1a0ac40a6e0a1809e909ba098b095c092d08fe08cf08a008710842081307e407b507860757072806f906a306740645061605e705b80589055a052b04fc04cd04770448041903ea03bb038c035d032e02ff02d002a1024b01f5019f0149011a00eb00bc008d005e002f0000) else (if page < 10 then (0x1ec0d806b834818c09602b7b03781b00d706302580adee0d7063825f7c1ae09702bef835c18e057df06b831c12fee0df06b831fdc1ae0d304beb834c18e097df06b834c18fe80dc06c03541a40c402a7a03701b00d506902500a9e80dc06c035418809402a6a831412a055f506a831412bba0d50628257d41aa0d304aea834c18a095f506a834c18bba0d50698257741aa0d3062f9836c1ae0d3f306d83541a7b60d706a834f781a00cf065031811c04eee068033c1940c6047013bb81bc0d0067831811c04eef06f833c09fbe0cf063813f7c19e0c7047ef833c1960c7dc06803341940c40460133b01a00cd065031011804ccd065831411bd60cd065812f6c19a0cb025f403601a00c90630310111b00d006483181880880247403401920c60620220091d00d8068032418c0880247403601a00c90620220091d20c90628127a41b20c9062f483441920c5e9064831c093d20d9064831fa41a20c9063f4832418e0c5d9064831c18ba20c906383172418e087023f3832418e087d7064831c08fae0c9063821f9c1ae0c9063e7832418e047cf064831c10fae0cf064831f2418a085022f2832418a085d5064831408baa0c90628217941aa0c9062e6832418a045,0xe090db30d5d0d2e0cff0cd00ca10c720c430c140be50b8f0b390ae30ab40a850a560a2709f809c9099a096b093c090d08de0888083207dc07ad077e074f072006ca06740645061605e70591053b04e5048f0439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x7f83c41de0afff07883bc19fe20ef07382bffc1e20ef073f883bc1d60afff07883bc1d7fa0ed06682b7f41da0e5056fe83c41da06dfd07883b415bfa0f10768337f41e20ed072fe83b41d60adfd07883b41d7f00f007483981c80a8034748324152069f90748324153e20e906482a7e41e20e9064f483941920a9f10748394193d20e706482a7e41d20e7064f883a41ce0c98003841bc0dc06c0340141c20de06e03601a00a00304001c20de06c03401400608003841b80d806802800c101070837c0c3c00df06d035819c09e02f7f037c1b40d606702780bdfe0df04f817ffc1be0cf02fff837c1ae05fff06f835c13ffe0df06b833ffc1be0db06bff83841be09fe106f833c0bfc20df067827f841be0d702ff0837c1ae09fff070837c1afc20df06b833f841be0db067f0837c1b60d78083f41c20dde006e83681a80cc04e0173f41ba0d502efe83741aa09dfd06e835419bfa0e106e8177f41c20dd04efe83841ba0cdfd07083741abfa0dd06d8337f41ba0db06afe83841ba0dbd906482640b3c20d90648267641aa0c904cec835c192099f606f03601ae0d2063025b781b00d7069031812c056,0xd4b0d1c0ced0cbe0c8f0c600c310c020bd30ba40b750b460b170ae80ab90a630a340a0509d609a709780949091a08eb08bc0865080f07b80761073106db06850656062705f805c9059a056b053c050d04de04af04800451042203f303c40394033e030f02e002b102820253022401f501c6019701680139010a00db00ac00560000))))) else (if page < 16 then (if page < 13 then (if page < 12 then (0x4041fe0f706fc001fa0fa07a03b01b80bc8003f41f40f407603700f90007e83e81e80ec05e01f2000fd07d03d01b80bc03e4001fa0fa076037017807cfd07d03d01d80dc05e01f2000fd07a03b01b80bc03e7e83d41da0dd8083f41ba0bd8083f41ea0bdfd07d83b417bfa0fb06d81eff41f60f303dff83f41f60bbff07e83ec1b7fe0fd07d83ce000f907b03d01d00d805c7c83a41720798083e41d2079f907a82e40f3fc0f807b83c81cc0d603b7f03e01ee0f207302d80edee0d705b81dfdc1ce0d705bff83dc16e077ff07b835c0effe0f706b82dffc1ee0e703bfb83cc1ae0b7ff07b83cc16ffe0f7079835ffc1f20f705bfe83d41aa075fd07a835416bfa0f50728357f41f20f505afe83e41ea0d5fd07a83cc16bfa0f50798357e81ec0f407983481640728003c41dc0ec0740340161e20ee07603a01a00b00384001e20ee07603401600708003c41dc0e806802c00e10007883b01d00d005801c3c41d20b1038c041e20e9038f883b41d2071f107783a40e30107883bc1d3e20ef07681c7c41de0ed074ff03c01de0e606702b80ddfc0ef075039819c0ae03777833c15e06fff07782bc0dffe0ef06782bffc1de0e7057f783ac19e0afff07783ac15fe20ef05781bfc41de0cf057ff83c41de06f,0xe8f0e5f0e080db10d5a0d030cac0c560bff0bd00ba00b700b410b120ae30ab40a850a5609ff09d009a00971091b08c5089608670838080907da07ab077c074d071e06ef06c0069106620633060405d505a6055004f904a3044c03f5039e036f033f031002e102b10282025301fd01a701780149011a00eb00bc008d005e002f0000) else (0x1df02f7741b9dd02e7641b1d902c75c1add506a7540a9d306973c19dcd066734099cb06572c095c902471c18dc7023714189c5022704181c10206fc17dbf01f6e4171b901c6dc06db505a6d4069b30596bc15daf0176b4159ad0166ac155ab0156a4151a705369c04da50526940499900c65c12d9500a4001fe0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e607283901c60e2070037c1bc0dc06d83681b20d706b03541a80d306903301960ca4001fe0fe07e83f01f60fa07c03dc1ec0f407803bc1dc0ec07583a81d20e707303941c80e307103801be0dc06d83681b20d706b03541a80d306903301960ca4041fa0e1040c041fa0e1060c041fa0f1060c041fa0f1070c041fa0f9060c041fa0f9070c041fa0f9078c041fe0fd060c041fe0fd070c041fe0fd078c041fe0fd07cc001fe0fa07b03b81bc0be8003fc1f40f607702f80fd0007f83e81dc0de05f01fbfc1de0df05fff83dc1be0bf8083fc1be0bf8083fc1de0df8083fc1ee0bf,0xba50b8f0b790b630b4d0b370b210b0b0af50adf0ac90ab30a9d0a870a710a5b0a450a2f0a190a0309ed09d709c109ab0995097f09690953093d0927091108fb08e508cf08b908a3088d08770861084b0835081f080907f305fb040303d303a303730343031302e302b302830253022301f3019c014500ee00bf0090006000300000)) else (if page < 14 then (0x7c83c415207903880a7c41960a9038812c053e20c905481c4092029ff06082a40fe041014fe830415207d02080a7e41820a903c8104053e20bf05481c407e029f105b82a40e2037014e482dc15204901b80a73c16a0a902780d4053f20af05481e405e029f105782a40e202f014e082bc15204101780a6dc15e0a901b80bc053820ad054810405a029f105582a40e202b014e082ac15204101580a7fc1e209903f81c4033fe0e104c81fc0c2019fd07082640fa06100cf883841320710308067c41ae099038815c033c20d704c81840ae019f106482640e204900cf083241320610248067f418209903e8104033f20c104c81e4082019f706082640ee04100cf883041320710208067a41820990348104033be0c104c817c082019cd060826409a04100ce4830413204902080671c18209902381040338a0c104c8114082019f105b82640e203700ceb82dc13205701b8066dc15e09901b80bc033e20ab04c81c4056019f105482640e202900ce482a413204901480670415209902080a40336e0a904c80dc052019f105282640e202500ce082941320410128067fc1e209503f81c402b920c104a8124082015804201008203fe0feff81fbfa07cfd83ebf20f8fb83dbee076fa83d3ea074f883c3e2070f783bbd2068f08383c2060,0xedf0e960e4d0e040dbb0d720d290ce00c970c4e0c050bbc0b730b2a0ae10a980a4f0a0609bd0974092b08e208990850080707be0775072c06e3069a0651060805bf0576052d04e4049b0452040903c00377032e02e5029c0253020a01c101780161014a0134011e010800f200dc00c600b0009a0084006e00580042002c00160000) else (if page < 15 then (0xce027004f00126040c0020004ed806c013b401a004eb805c013ac016004ea0050013fe03f002fc00e000be00458183800c000bd6045815b580ac00bd40458153500a800bce045813b3809c00bc0020002ed806c00bb404580d2d006800bae017002eb005800bfd07883840fa071030fe834c19607d029812fec1a60cb03d814c097fa0f106481f40e2049ff07083240fe061024f883841920710308127c41a60c9038814c093fe0fd06081fc0fa041fd07c83040fa079020ff83c418207f0388107f41e20c103e81c4083f60f106081ec0e2041f907883040f2071020fb83c41820770388107f41c20c103e8184083f20e106081e40c2041ef07083040de061020f8837c18207102f8107fc1a60c103f814c083e20d306081c40a6041e106583040c204b020f883241820710248107c418e0c1038811c083c20c5060818408a041d306582dc0a604b01be9833c16a05302780d74c1960b5029812c06bfa0f105981f40e2033fd06982cc0fa053019fd834c16607b02980cf4c1960b3029812c067fe0f105781fc0e202fff06482bc0fe049017f8832415e07102480bfc41820af038810405fa60c1057814c08202ff106082b40e2041016e982cc15605301980aff41f20a903e81e4053fa0f105481f40e2029,0xe980e760e540e320e100dee0dcc0daa0d880d660d440d220d000cde0cbc0c9a0c780c560c340c120bf00bce0bac0b8a0b680b1f0ad60a8d0a4409fb09b20969092008d7088e084507fc07b3076a072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (0x1e00b403800d38016806001a6b02d00ac034d405a01500699c0b402700d33016804c01a5a010c069800b402000d2d816803601a7f02b80fc02ef005701c005dc00ae03000bb5815c0560176a02b80a802ece057013805d980ae02600bab808602ec0057010005d6c0ae01b00bad015c0340177f02b00fc02cf005601c0059c00ac03000b3581580560166a02b00a802cce0560138059980ac02600b3001580400165b02b006c02cb405600d00595c0ac01700b3f815007e0147802a00e0028e00540180051ac0a802b00a3501500540146702a009c028cc0540130051800a802000a2d81500360145a02a0068028ae05400b8051580a801600a3f80fc023f0038008f800c0023d6051815b580ac023d40518153500a8023ce027008f00080023b601b008ed0068023ae017008eb0058023a8014008ff812607efe03f004fc00e0013e00498183800c0013d6049815b580ac013,0xa950a660a370a0809d909aa097b0959092a08fb08cc089d086e083f081007e107b2079007610732070306d406a506760647061805e905ba058b055c052d04fe04cf04a004710442041303e403b503860357032802f902ca02a8028602640242022001fe01dc01ba0198017601540132011000ee00cc00aa00880066004400220000)))) else (if page < 19 then (if page < 17 then (0x8e009003ce009003dc0120078a025002ca015002ca00d002d401a0058a009002d401200587003c28016180163002cc00b6005e005e046efc48611bf45e7b4c593fe07801f80e1fc0e003f0183c01c00700307f03580fc056f006b01c00adc00d6030015bf81a807e02a7803500e0054e006a01800a9ac0d402b0153f819c07e0277803380e004ee0067018009dac0ce02b013b5019c0540277f03300fc04cf006601c0099c00cc0300133581980560266a03300a804cce0660138099fc07e021f801c0087c0060021eb0158087a8054021e70138087fc0c003f0103801800600206b03000ac040d406001500819c0c002701033018004c02060010c081fc0b603f00dbc016c07001b7002d80c0036d605b015806da80b602a00db3816c04e01b6602d8098036b602180db0016c04001b7f02d00fc034,0x9b0098f096f0950092f090f08ef08d008af0890087b08660852083f082d081c080c07f407dc07c407ac077d074e071f06f006c1069206630634060505d605a705780549051a04eb04bc048d045e042f040003d103af038d036b03490327030502d602a702780249021a01eb01c9019a016b013c010d00de00af0080005e002f0000) else (if page < 18 then (0x4101880b7101680a6080c405f880bc053880bc05b9808e7011e102080870808403304042019c202100ec101080770808403f0404201ffc03e00fba03d00edd00e8057d00e80576c0b77603b9f00fce8077b00fdb00ef601da6013cc027a2051b1018d08086880871010d1004e2009840134401b0803740134401f8803e1007f80263c01f3c05e00f9e01f007cf007801ef007801e3401b3405a00d9a01d006cd0068016d0068017a00d002cb005d600ba4032009a4012005c802400b4802400f1c04e0079c02e0078e00f003ce00f003dc01e007,0x69f067e065e063d061d05fd05ea05d705b60595057405530532051104f004d004af048e046e04590444042f041a040703f303e003cc03b903a4038f037a03660353033f032c0319030502f202e102cd02ba02a7029602810260023f021e01fe01e901c801a701860166014701330120010000e000c100a100800060003f001f0000) else (0x13a08d042e5822eac1171a08bc904c82271c14e087c704b821e9c12e087c7047821e9c11e08797047821f1414a085c504a82169412a085c504682165411a085a3043c9821e2c10f4608593042c582161c10bec0e6033f6073029f703980cfa81cc067ec0ea073d604b015fb03580afd81ac097bc0d604bf606f035ed035812fb819c08fdc0de067ea065012ed0328097a81b40cbe6073eb035f3819f940cbcc0cfec0b604bf605b029db029812ee816c097740b6053e2061028f1028812708144093c40a204dc2051026f1028813f0814409f4409e04da6043fc07602bf603d01dfa03b019f102080c7880c405304062029,0x78907670752073d0728070606e406c206a0067e065c063a061805f605d405b20590057b05660551053c0527051204fd04dc04bb049a047904580437041603f503d403b3039203710350032f030e02ed02d802c302ae02990285026402430222020101e001bf019e017d015c013b011a00f900d800c400a400830063004200210000))) else (if page < 20 then (0x37c1ba0dbf10688327841a20c9d106683274419e0c9fb05d82aeec1660abfb05f82eefc1760abf106082c7c41620a9c105882a7c41620adc105882b6c415a0a9f105882bf041620afb105782a6c415e0adab051d3828e94147c20a104ce082841334209d04cd0827c133be0bf04fef827c12f7e09f04bcf825c11fba09d04ade827412b3a095046ed02e813c09c049022b6c177b609fbb04fcf822f6c13b7609d9d045cf8276cc1272e09395049e802c014008e046022344163a20a1b1050e88236c411b4208dd1047d8823e8411f1e08dcf057823ebc13e08fcf047821ebc11e0879f047821eb413a08dcd0468216b411a085,0x796077407520730070e06ec06ca06a8068606640642062005fe05dc05ba0598057605540532051004fb04e604d104af048d046b04490427040503e303c1039f037d035b031202fd02e802d302be02a90294027f026a02550240022b01e201cd01b801a3018e01790164014f013a0125011000ee00cc00aa00880066004400220000) else (if page < 21 then (0x1fc0b604001fc0ec05e02780e006e02f014805a820a304001e40b3e20c905180a3381980cb051ec035c16e0b504c8250110018d805b82d413209604a0220031fe0f107603a01a00b003851818c056024011c0840270037e83c41dc0e806802c00e12805401a007003501800a400bec0de06c035c19e0c904b015a2e05a01d00780380120056c03541700b50500264110018d805b82801320940440063c41920a905302901100289402a00d003801800bc052007d805b82a414009904b0063601aa0b705a828013209600c7f83f41bc0db06b835419405ae406a0330190084022009002800c004e806082c01520a60520266e00fd060828c10007103400b2e00f004001fc0e206802780c2820f004001c40dc06c02800c3f41600ad055029011802c8003c41d80d005801e40d2029c105c028c132028bf03f810007f03c81b80c205701f5801c008003c81840bc05000cf9834c167f60f3069fb83cc167ee0f3069fd83dc1e7ea0f3069f5832c157f60eb055f783ac157f60ef075f683ac157ee0e7053fb83bc1cfd20e7053f4839c18fee0e9073f783a41cfca0c5052f6839414bd20e5052f4839418bea0e9072f683a41cbe60a3e7051f9839fac1cfca0a3f3072f58397ec1b60d3fb06f836f7c1b60cbdf06d834f741b60d3,0xec90e320df50dc60d970d340cd10c7b0c170bc10b5d0afa0aa30a4009ea0994093008da087708140798074206de067a061605c0055c052004af044b0429040703e503c303a1037f035d033b031902f702d502b30291026f024d022b020901e701c501a30181015f013d0128011300fe00e900d400bf00aa00880066004400220000) else (0x780300100071034014009e04101c00dc06002f0107e83341780b00568290059ce0c905c02c015208804380a2000fd07d03d01e20d506681f28013405a020008203c01c00dc06a030012008002e014cf064829812c088043801b5010c08402a66021810804cfd07c03d01e00e006e030015a0ab05282000f94e06701fc0e205e028013c08c00eb404302100697e07f038010007603881800ae04f01f5801c008003c81840ae04f004fe83e01e80f007603801b80c005e02000f9920c7043815809d4105a01d007803801a80900296c09603b015807c038019009803c01800b404800ce006702000dc06102f01600a004f023008001d0007e83d01d80bc055827813809204501f3341920b0056828011c088c004302100815808604200b3a01b00d006482e01600a9044021c090028f807002000fe07903401840b005702800e0041fe0da06082fc1380920457402e016a0ad0548220051f60df05f827012408ad00580280116088a082700b803c010007402800ce806a832418c0a604b022010e0480037403541a00c90630220091fa0f107682d014a0a20420093f819c08003f81d80e205e028013c08c03e0077c038010007903b01a00c205e02c01400700208f043813805dfa0e106c034018206002ef2832415a0a90530220051e80f306e036c1b00d504a01522e07203501980c804201170832413209604a0220031fc0f004001fc0ec07103701a00bc05001f00c2e20fe04001fc0ec06e02f00fbf819c08003f81d80dc05e028013c08c03e0077403601aa0cd0648220091fa0f4079836c1b00d50620153d01e60dc06d83601aa0c402a5c418008002080f80700300107f83b81820b0057829811c02ebc03e010007903b01cc0d003801af003500f206002c815e820f004001c40d806802800c3f41e20c105e02e0140040ff07e83ec1cc0e4043dc413805c01e008003a0140066a83241700b504c8258110018ff05c02dc1640a604b00dbc01c008103c8106a010c0840145b0218108036e106482e01320960440063b01b80d0062030011804c0205041e008003881b80d00500185b028810c08401b6c03541820b50500264110018,0x188f17eb1795173216ce161c15c61597156814d11460143113b3134f12c512891225118010e9105e10080fd90faa0f200e890e330ddd0d940d580cf40c770c210bbe0b270a900a610a0b09b5095208fb08a5080e07aa071306bd065a05f70593053004bf0476041203bc0373030f02ac0256021a01eb01bc01660103009f00630000)))))) else (if page < 33 then (if page < 27 then (if page < 24 then (if page < 23 then (0x10007e83e81d80dc05a81f3341920a404a022010b7007802000e206b03401400614003f81c408203e01e00e0041f40f607a03cc1b60d505901cb8017c0b0055029811c0600175a02100e804401e00e00480140060024b815c07b03580f805e021e406a03301900b404201d008803c01c009002a800c0040010407c03c01c7e83841820be05c02b41410007e830417c0b805802b41417e07883bc1be0af04001fc0ec05e01f7e830414408604201e40b2019a9052828810c08401a8097fc1e20ec074034016007903480a75c1920c7051813b541700a004c8258110018bc03fc1ee0d704001e40d005801c51c084022009002800c004a703380e205e028013c08c02ff805402000f2076034016007003001480980112905b01d807c03801b809802d2f05b01d807c03801b809802df00a804001e40e806802c00e00600290130023c015c08003881b00a004f01f00c005e026b882a00d003801800a404c008fd06d030417a09e049022a3006102c015c06e02900c8052500a803400dc06a03001680a404d0007083781a00c905002640c17807c02000f2068030815c070037ff078830417c0b80500103c414604101f80de000fd078834015a07903480a7f41700b50590290128034f906482e01600a9051fe83740c205da001e40c204101f00f00536003f81e40c205c02c014009e020b0038010006102f01700b12c05601b006a03001680a80190006082ec1700b00500102980cc03581700a004f02680b4019f40de06e036c1a40ca9482b80dc03e01800bc04c00ea603300d806102a814009a0440065be2c98278138061010dbe2c9827813801e00e5401a00a003801800a404802000700300112902800c004000e0060023681820bf05b827012408ab405401d00d003c01c00d40600290120050011ac086042015ab810c084017780218108070ce043021009dc00860420183c41ca0b805a82a4110028ff06c035c1a40c604b015bf41f00f106e03501a00cd06082f016808c03e01d0099e00ed07503901980ac9b02d80ec07501f00f407003701a809bc018008003881a009e04101c00dc05e009,0x181d17c6177d171916b5165215ef1573151c1486142f13d9137512f71294123e11ce1192113c10cb107410100f790f150eb10e1a0d900d2c0cd60c720c010b9d0b2c0ad60a9a0a3609e009970968091108a0084907e5078e071d06d4067005ff05b3056704dd048604300399036a033b030c02dd02ae0258020201510108008a0000) else (0x6202fce102f4df82e8d68043021000c004b803c00fe071034014008202fff07e83841b60d005001835016809c04a82100aa035a081400600200070030011fe0f605c02dc14c09601f80da000ff07883b019e0b00387f033810007f03b01780a004f02300f805f4006002000fe04101c00bc041e20c905c02a414c028b8050026412c094044015c02e007d806b82e016e0a004c8250111fa0f405d82e016e0b504a00d2000ff07e83d01d80bb05681f2580ac036013408203501800b40490007f83c41d80d005801c00df7e07f02000fe07a03b017805f40060020008203801a80b404129060020008203e01e00e3f818008003f81d80dc05e02080f8078038ff078830416e0990205001800b50400104070035018008002bfa0f405c02d415a0a904a00d3f41e80b805a82b414809401a7f83b816e0b005782a411c02e9402a00e204901c00a4049d00b805b82bc15208801478030010007d03881a00a004d02080f00700300104001fe0f107083701b60d805053819c06e02f014009e046010ca015006801c00d405a0290044001fe0f1074034015e070bd81c80d406603201080457007802000e206802f814009e04701876037019a0ca06201339816c0a8053828810c037014d3019806c02f81700a004f026803c0197007802000e206c03401400832805401a007002d014802000bc00d604001d80c205e02c015c0a0046010005af20d603b01780b0057023005a000fd06082f81600a004e81025c0ae038813c07c02f01350018008002080f807002d0107a01f00ea07203501980c805402100d00450007f83b81ba0db06b82f80fd4006002000fa04101c00b404153021008802400a0030012e20a803400e00600290120023a01b00c906303100912805401a007003701780a40112805402100d004401c00a80480140060026d030417e0af04e0248115fc08003f81d80e205e027810407c03c01c0083401820af04f8230111920c6057829812c08700353819c077037015c0a004f00b803b401920c606202200f2071034f003500fa07903081600aa0500220080029de0ec074034019e0cd06483101180880260123b01760b0056829011802c,0x18b7189f1887186f183017cc1776172016c91666160f1585152114d81468140513a2133e12cd1269120511a1114a10c010770ff90f960f330ed00e790e230d7f0d1b0cb70c530bfc0ba50b270ade0a7b09fd09990935089e083a07d6077f071b0691062d05c90572050e04c5046103d7038102ea02a1024b01da017700ed00560000)) else (if page < 25 then (0xa281c80d406603201080452703901a80cc064021008a5605a01d007803801200549c0b403a00f007002400a8a816807401e00e004801515047013805c01e007802800d7b021008802400a0030012ea0420110048014006002564084022009002800c0048b810804401200500180093707901e80ec07403981480657f07901e80ec07403981480650805002200c004802000a0038018008002dc40a00300100038018008b0814006002000700300113702800c004000e0060022f2050018008001c00c0045c410c046013005801c008003ca410c046013005801c008003cdc10c046013005801c008003d5c1080440120050018008002dc41080440120050018008002cd41080440120050018008002ca41080440120050018008002d841080440120050018008002d3c1080440120050018008002de41080440120050018008002c641080440120050018008002dfc1080440120050018008002d041080440120050018008002d7c049022802400ab24569049004ab4022810800a0025680450218014006e860f003870307503981c806a0330193a11c5c1d40e6035019b8b1bb41c8064c9862105d02d8074036c9862305b00db0817ec15c02ebd05bf051008af316f4144022ba05a7051008ade169c13c01eb7859304e0072d315f413801cc9862305d00eb1217ec168034c445f905a00d308179c15802cd8a0da06b01680adb1c1b405ae046ed07001837783800c1dac1fc07eed4743d8c69fd8869dd3c677d38675c98625c94623c445fb,0x1164110d10b6105f10080fb10f4d0ef60e9f0e480df10d8d0d290c9f0c480bf10b9a0b430adf0a7b0a1709b3094f08eb0887082307bf075b06f70693062f05f005be057f0540051b04c20476044403f803c603940362033002fe02cc029a02680236020401d201a00161013c010a00e500c000a80090007800600048003000180000) else (if page < 26 then (0x3f81e00ef073033817c0b0057829811c06e0175e01f008003f81e40d00570148066f00f804001f40f207603400d4053fc0f807b83c81cc0b603f80dfd01be0dc06c035c1aa09704a0153841b60d806b83541a00a00306d03381820bf04e024811e08a0437c03c01c80d806803241880a804401a00916f0afa09e04e0084033b00d605b82801320880428158068018d806082d414009904402140312805401a007003701800a400fd80bc05802b41480850164a015006801c00c0052023a6033010806c02e013808802400a00300129c14606b833819206e03301780ac050027812008400e0037f03c01de0ea07303380fe0719402a00d003001680a404c005b8821808c02f014805800fae0c905c028013208804380635c1920b70530238110087eb068033c18c0b0057829811c04e0175e01f008003f81e40d005701c0067d01780b805a82a412808501a5fa2de8288045ae0c6053027c1100870035bc2be827813801e00e7e83d01b00d5062027410a054b7859304f0272e208402200d4052014006002000bb00d706783241880880247e830417c0b80580280081f00f007483901500a703470030416e08803c81800b205500c7f03d81c00d806b833818c09e04b01fc0ac04fe004682140e206d0306c02e016e0a004c822010e0189b02d80ec07501c00dc06a026012805b8016a0a503000a404b0006082f016e0b00500103601ae0c105b8264110018c906302bc152096043dc02dc1600af0548290110028d806a83341920c60440123541920b50520230110085bc03e010007f03c81a00b003700cf703041760b005782b411c02e9702b810c084038813c07c026a0030010004101e00dc060020a703380dc06d02f01740a004f026811bfc1ec0bb05c02dc16a09601b7e83841ba0ba04f0248115a80cc06402d015c0aa05302100e804401e00e00480154c06601b00b8050026811005b2805401a008203701780a4011fc08604201fa9c108028013d4829c1080279904b821002fea0b503c81d7c41d2069fd07681b6da07203501980c804201151c0e406a0330190084022,0x17da174316d2166115fe158e152b14bb143113e51368130512a1124b11f4116a10ab10480fe40f8d0f2a0ed40e570de60d830d510cfb0caf0c4c0c1a0ba90b530afd0aa70a3709a0095708f40876082d07d60780073706d4067e062805b7055404f0048c040e03ab035502a5024101dd01ae017f0150012100f200d000ae00570000) else (0xe0066018005a00db240920450048014006002568045002800c0048003f41c20d806b83401820b005782481140600207302d815c0a8053828805e0299602b00e204d01e00c005a0248003841b00d706802f41740a004902280c1d20b6054029c14408601b80a6500a803400dc05e02900cc001820b805b82bc1400408003841b00d706782800c1928b260ba0510270045fa0dc06d02e816a0a004f0248114085fd06e02d414009d042d3819c06e02f014009e027003ca419c07f02f014009e046017fc03c010007903a01c40d806802b8140070030fd07603841a00cd0648214099b00d605c0280132088043815806c018a3032410e056024011c084027d805b82a41400990438063841a00b0056827411c088d5064829013208c0440216fc0fe04001fc0f207102f00dc05f7e07f02000fe076038817806e02ffe077030016c0b0057829813c08e03f80dc05dbe0d806b83401920c404b8220091fa0f405d82e016e0b505200d3d01b80d806a832416a08502a6a832415a0a904a022010bb80bc05a828013a085b24092045021002400a0026803241600ad050023810b6c0a803f81d80d003801b80bc0520160044001fa0fa07c03c01b00d006483101780a804401f00d0048a703380fe05e028013c08c02fe106f833c17409c049022bb01780b0056822c059a00cd06482c014008e042f0837c0fe05fbf03f81de08003f81d80bc037017ff03c01d20ce05f02c015e0a604701fc09e02ebf03f810007f03b017809e037017f202b01500a504380b40537007801fc0f2071034013c0612e05701fc06002f015009801d4e06701fc0a004f025011801df00f006c03401920ad05402941100850340122f00f804001fc0fa07903400dc06bf00f007783a41c80a80346082e406c03400c7f037c1b40d6047821c0bd2c05601c40d803c01a80b405200cee06b03401940c6047015809dfc0f0073033817c0b0057829811c07f03880bafc0fe04001fc0ec05e02780f805f7807c02000f2074034015c071c80d406602100b40520250110048014006bc03e017207f03e81e40ec06801afe83841aa0d00648304140060b24092045021802400a0035e01f00b904001f40f207603400d73817e0a7047822810d7807c02000fe07903a01a006e035,0x19c41988192f18f0184b17e8178416f91696163f15e81591154514c8147f141b13b7132012bd124011dc1186113010da10690ff80f610ef10e8e0e2b0dd50d8c0d330cdd0c530b940b300ada0a910a3b0a0c099b09040893083d07d907750711067a060905b30577052104b0044d03b6034502e1025801e70184012b00ba00710000)))) else (if page < 30 then (if page < 28 then (0x2b404a01500a504501a007003701800a4015fe0fd07d82781380920456282d01500a505100d4053e20ef074830417e0b905802bc15a0a40164001e20ec06802fc1600af05381c2000f107702c015e0ad05302340e002e9b02d80ec03e01c00dc052016003fe83c41820b0056829011802c9a02d015a0a905281d00700350190052000fd07d03b01aa0bc03e7e83c41820b80568280081fa0f107403841600ad0385e418008002080f80780389b02d80fe07902080e006e02600b5930660132920a803400e00600290120022500b7057829c0d003801800a4011500840340110070030014809002800c00400165208402200d4052014006002000b2905b01d807c03801b80bc052016fe07d83c81d40da04e81ea520f004001fc0e206802800befc0fe04001fc0ec06e02d80fa9e0fe05701fc0ec06e02f00ec05e021a704200dc04f0007f83c41d00d005801bc09e02fd606701d80dc05e02c015c09e046010805be01e008003c81d80e206e03401600a00380185fc1e008003f81c40d004f0185c01e007f03c81c409e030014d381fe0f107783380bc050027811801dcc0df063825c11e0850237883241700a90520220051f20f106c03241880880246a02d00fa07903afe83b01d60db068033418804cee06d834019e0c6047013b9018a0b40540294144035014f6036c1a00cd06202300992805401a006a0300148098011fe0fd070837c1ba0ba049022bf41c20cd06202b40990007c83841b80d004c8182000da06082f015e0a004e0248114040d0058029c14008c043d6804500a4014009e005402000f206803081780a003801800a404c019b082a00d003801800a404c008ad008a00c80280130007883b81d80e80385801c008003c81840ae04f006ff83b81a20b7057821c05db1cb785a706d027bc015808003e81c40d005002080b404800ca0020008203e01c00d406001dcf06482c015e0a004602232418c0b7057825810e006c9859305d028813805b0117802d810007f03b01c40d005001c00dc05e02900b5581ac07602f01600ae055023010807402200f007002400a0030012fc0fe04001fc0e206702f015c07d2805401a006e030014806400ffa0ec070036c1a00c90428180099ae0c905b82bc110087,0x198a18fd18a7185117c7175616d8166716041586152f14d91483142c13bb1396133212c1122a11b9114810f2108e102a0fac0f7d0f0c0e820deb0d870d230ca50c4f0bf90ba30b670b040aae0a4b09f50991092e08e5088e081007c7078806e40680064105f70593053d04fe0474041003ba0364030b0267018e011d00b900490000) else (if page < 29 then (0xd0054824811408604201fc0e206fec05802a8118086042010407a02cb803fc1de0cf04001c40d00500185801c008003f81840b804f0106e82d012a08402a80525c0ae01d80dc06002f016809801dc80d4066032010806600a0030013a01700b0054828811003401700b0051fe0fd078833c1600ad0385702b0150031ae05600c4053dc0d006783181740a104c824811c08a02770836017009904a0220031e00c90600104063fe0fd07b03b81bc0be03f7b03781b00d706a831817409c04c8248114056b505682a414c09904400a3c01a20c90380183fc1bc0af050027c12c08e8003fc1f40f606f02bc0fdfa0dc056828013a0990460217f41760b005782b414808c0164d816c07603a80f807a03801b80d402df00f007483981aa0ad05482641100850346d02e8142099049022bfc1600af055029811c02ea0030010004101d80e006e035fd07883a01a00cd05802040e1800b7053821c080031ff07882dc1600af053023805d6f0afa0db0308086de15f413c09c03080872615f41b60a202080f405a02200f6282d01580a505100926c0b603b00f8070037007801e000fd07a03b01b80bb03e67032418a08602a013a9c0ce03701ac0bc04f026811bb01780b505802b410a02cbc03e016807a03a01a00b003c01c009002bc419e0be057829805dfa0f1077034016007903480a7f41e20ee06482a40e12807883a419203801800a404c008f106c03241880a904401238183c00e1a20c4052025010bac0b604b824811e016e2e0f003901c00d4066ce05701b80bc050027811807c030017809b3017a0a5046822a5007902480dc05e0290124b815c06b01f00c005e02600767506d03580b4056a001f40c204101f00f0070030b0038010006102c015c09e020e106482e013209604a0223741a80b404a8248108014a003000fe07102080e006e0300105e01f007f03c81d80e205801c00a73017a0ac046822810800c8003c41d60d005801e40d2029a081c409e0300178080018008a003000f206102080f8070030,0x171016a0163015bf155b151214a1143213b5135f133013011277122111e5118f10f810a2106610100fb90f560ef30e750deb0da20d4c0ce80c850c3c0bd90b9a0b4e0adb0a920a2e09d7098e092a08d4084a0801079e075506e4068e0669062d05e40598050e04d2047b041703d80374031002ba026401f30182012c00c800640000) else (0x5c01fa0ed06682000e206802800c3d81dc0e706482a410f5a01920c7045013c08e00ac002000180099c06e02f014009e046018008001c00c0047a03701ae0d506202500a9fe0eb05f02c015e0ad04700bb84146059a30300166800c004001f408203e01b80d77c147d80dc068032811808604201325208002080f80780380180083f818008003f81d80dc05e028810407c0380187f03c010007f03b01c40d005e028010406002fa703380bc05b028013c09a0460077e836817a0ad04f02481154e06701b80bc057027812401dfc0c004001fc0ec06e02f010407c0380180082e00f0060828c100068027ec035416a0a90500264031e20a301e80d7f41e20e106c02740c1f20d8068032418c0a90247602f015a0aa05200b2b815007f034013c07003701800bc05200e0044a01500a303400dc06a030014d0416c03e01c00dc06402600b50415c07102780f805e026ff07e83681820a304f02725208602b813c08c02600c802000f2803400e006a02d01480980112805400e006a02d014809801165414609ece05401b80bc0500278118070030014809804800e00454014009a03801a80c005a029013008001c008ce04301b80bc050027811804c016004001e000fd07883a019a0b00385301d00d806a833019208d03601700a004d0247e83841a00c9060828010c08403001530414607903881a7f81e00be058028c05dfa0e106803341920c104c8183e015007d03c81d80d005801b80bc0520089481840a0030016807401c008e406a033019009e04d025810807402200f007002400a9402a00f206801b80bc052008f406d83601aa0c404a01535819c086042012408f7807c02000f207603a0160053650146029004f4035c19e0c904c8123f81fa0f807083781b00d00600280100060e8058028c110028b1054821810802ea0817806e02f010007c02dfa0b00518230059dc0be05882bc1540a60174001c20de06b8340132060cf064830415e0a00460223f81f008003f81e40ec06e03401780b003e01c5c01e00b0051821810808003f81c40d00500185e01f008003c81d80c204901c00a7f81c008003f81e40ec06e030813c07c019,0x188f181e17d5177c174d16c3166d160a15e815c61562154d14ea148613ef135812e71291122d1196113f10e910ba1071101b0fd20f3b0ed70e730e1c0dc60d550cf10c8d0c680bb70b200a960a3f09a7092a08ee08a5084207b8075406a4064005ea05a1053d050b04c2043803fc03c00369032d02d70280022a019300fb008a0000))) else (if page < 31 then (0x9402a00d003801780a400f980920450218098006e806c03401920950440214091ae0d506082e016e0990440216f205002780bc05202000600229007902c015c0aa0500278124052008002f403801ae0d5068028810e0600245602a00d806801e00e005a0290120030011e20e807003541320850300123a01c00d706803341440850300123d81dc0e8073831814d2805a829410a03801680a404c008c9a0d602b7883a01aa0c904c822010a048e806a834019209904402140914803c81600a00490230110052008b260ac051027005802200f0073401820b0051026412408e046022ba01a00c405402200ae047014001fb81ae0d0067832811c04ec105c02641260540247f83b81760b0057829811c02eff07883041600af053023805d4e06701840b6050027813408c00ea703380dc05e028013c02e007ff07b83b81be0b0057829811c02ebf03f810007f03701780ae04101bfe83d01700b50520274132034bc03e010007f03c81cc0d005802aef02f816e0a004f826411d2805401a0082037014801ffc1e20e106b82640c1bb8afa0da0510278138092045013c09a04b011007803801200570835c16e0a904c8063a01700b705802bc1520a40447e82fc1700b005782b41520a40460220058028ff06f833c17409c049022a4c08403300d8050027011001a000c105e02e016e0af0507c01fc0fa07903401840b005702a81400416106601b00b8050026811005bfc0b404201f80dc04401c009002800c004fd05180fc06e02c86042002e2c0b704c80d803c01800b801bd20f1f683f7c41b00c906302a4110048fe04c82540fc015002f8834019a0ad0500238111fc08f04381f80e206f8003841ae0cf06482800c10805002200bc05a024010005001c008002ff03b81600aa05302380fc02e9402a00f206801a80c0052005f107582f01600af0568290059da8e079c06e02f015c0a004f02480c00400190070033dc1ce0d5064831812c0880438123f41b00d50690310128054ff07e83041780b00578280081ae0d505c0280132094044021eb4031816e0af04c822811000a003600124080009,0x181017b91770170d16aa164615bb154b14c1145e13ee13a51334130f12ac124911d8117211021092103c0ff30f900f2d0ebc0e580de80d770d140ca30c4d0bf60bad0adf0a960a33099c094608e2088b0801079d071406d806b60652063c062605d00587053104e80491040703a4034002dd02c5022e01be0168010500a2002f0000) else (if page < 32 then (0x10007e83e81e60dc06a82f00f9b1cb7859304e6c704f8076000ff07e83e81e20ef076036c1aa0a203e4a419808103601840a004d02200c001c00c0047503381980cb045013c09b980bd05602341140849602b00e204d01e00d406002d0148032000ff07e83c41de0ec07203701aa0a203e4001fe0fa077035c17c07eff07883b01d00c905802a4092029c005602000d804d02080e006a02d0148082c00ff06f835c10006102c0140041f00f707903981ac0b603cea83401700b005002641180880438062000fd07d03d01aa0cc056023411408403e0033fc1fa0fa07883901aa0cd05802880f8070d706a82e0140099043806300158080036010407003501680a404000cf1070835016809c04a8248108071030e6021c098004ddc57d051016808404101e80e806a02200f7c03000f2068030815c08203701800bf001580800360104070035016808000bfe0de06b832416e099043815bf41e20ed02600b3e01c008003c81a00c205802b814009e03801b808300150080034010407003501680a4040008d40438150009fe0fd07903c41d00d005802880e15a419809202656906a02480a9fa0d505e028013a0990466002b01000710268104070035016808000b740b605a02cc10e03701af202d01580a5051021006a005c005602000d804101c00d405a0200060017f41e40f10768398145c008003081600ae05002780c005e0200060023fc1e60d706a831813209602b6ee2be82880b404201d008803c01cfd07a83a81cc0b505156807303601ac0d5068033819208a044015c09e0480050013fc1e40f10778390145b40d606a034c12405702ac001fa0f107603901b80d005e02c014407c0387f83dc1d40e405b828bfc1f20f70750390145fe0fd07d83981c80a2ddc59305101080459d8c9a042ce864b0216763258300084040c9a0c00210103a01700b005482981480a2049022bf41f60e6072032c14409e04e0248115d40da066032c11404aea06d033819608a0257903681ac0d3049014bc81b40d406982480a5e40ea0730390145440920450218109cc0d6067031c10c046e806b034014408702b015009c048,0x185117ed17bb1796170b1673161d15d4155614cb14741404137a130912b31236119e111410be10340fb70f880efb0e7e0e010d9e0d620cbe0c340c050b950b630b310adb0a5109fb0998090e08c5082e07cb0758070f064e060505af051704ce0485043c03fd03d803b30374034202d20255020c01c3017a013100f500b900700000) else (0xa804280a000d0007e83e81d80e006d033017809c03e0172000ff07d03d81dc0cf05b827010a07eee05f02bc15a0a604700bbfc1b40bf05b827010bbc0cf05f02dc14009f04cea832416e0a004c82140310007f83f41ec0e6072037817c0a203f4001fe0fd07b03b81bc0c005b02b813c08503f00dc05fae0d5050026412c08500c4001fe0fd077035c17c09e04e024811407ed706a828013e0990428062b8158071018dc02d81600ae054828013c09904280a0030007b260ba057028813c09c0174a41e008003881b80d00500187802140e0006f005702000e2068028013c07c02f0136b82e014009904a02200315005002680e006a02d014809804000e0044001fe0fd07b03b81bc0c104e02140fdfe0fd07b83c41da0d70514001fa0f10770340160070036ea02140a8006f1066830413208e042fe83c41820b504c8102df164c13c09c01dd1025c114086042708324160099045822218108013ec03e01c80da06a033019009802c002ff82dc15209904381dc07ffe0fd07c03d01e00ec06e030017808003e4001fe0fd07d83841bc0d8068028013c0920457f83f41d80d506082b413c09904381f2500d605602a00d005601c00d40115807203501980c802c0030013f41ea0ea0730354145aa0b7054828013208700c5c01e008003881a00a004f017f802b010007103601a00a003c0168090019fe0d705f028013e087fe04382100fc0049602b00d603c01800b404800c8003fc1fa0f406e02f013c09c04902280f9aa0c105b826410e018f005402000e2068028013407003501680a4011ae0c9050026412808700c7802000e2068028013c06002f0100030011f00d806002d01500a004c825011003800c4a01fc0a803f01e40d004101a8016000ff07e83c41d80d506682c014009c04c823810e07c0385602a00d806802080e006a02d0148030011a80ac05401b00d005402681040700350044b815c071027810406e02f014e802e01600a205002641100860420063901680a80528288108035002cd016807903980f007003701a8093fc1fa0fb07883a41920a2d8050026412608800c7f83f41ba0d506082fc10ffa0d505e02b414009d04cd3019806102d814c0a004d0220033128368174042,0x195019211896181817c21779172316cd164f159d154714bc1466143713a0134712e312b4123711e1115710d91083101f0ff00fa70f5e0f1f0ee30e9a0e780dfb0da50d1b0c830c060b950b320ae90a930a2f09a5095c092008bc083107e8075106fb067105e7057604b7042d03a3033f02c2025f01ee0198014f00f900a300320000))))) else (if page < 39 then (if page < 36 then (if page < 34 then (0x1fa0ec070035419e0850300132000fd07d035417807c036dc01fe0f007782000e206802800c2580ac04302100e204d01e00d40600059602b00e204d01e00d406002d002dc418008002080f8070030007f8038018c0a904b023811008404001a00c0050027810406f2807802a01080700340104070035a80420124013fe0fd07083741820b004c82481140870207f83801be06002f813e6c0e005b01e40c005702080e005e0079602b00e204d02080d405a0299602b00d804d02080d405a029a703380e406e03501980c805e028011801c0060027f83f41e20ee06802b40e1fe0ee070034019e08e030012408e007ab05381ac0ce03b01c80d406402f01600ae050027811808403a017808803c01c0090038015c80ac03a01a00ca04d02200f006a03001680325c0ae037010406e02f007001ff41d80e006082a410a0600164001fa0e106a8340132060fd07883b41c00a8034018008203801a80a4010005fd07883541500600140063f41e20e106a82640c1d00e405802b01520a6051022010803501680a3c41c20c904c822811008604200a00317a0ad209c047821c04401e00e004af415a414409e04e024804401e00e004a980fd07083740d60500268110019980840260013f41e20ed07002100c004402080d4060014006002000b500840140012000e106a034019209904b024811008403000d4030014d404201500090007f83f41de0ec07083041780b0050021c0f8040e005102100c0004fd07883841aa0c104c8183c018008003881a00a004d02080e006a02d0107f028812408a04301f800d9c08003881ac0d0050027813408c0300076b01c80d406603201580840060027f83ec1de0a004f825811d930b260ba0510278138022fe04201f8009e00840380013fc1fa0b00540280092040004fe83c41dc0ec07082c00e12e057010407603001780b404c00ee805a82c015209904280a3e01ea0f206a02d014a074f406e03541920990428152000ff07883b01a8085038015001fb40d005d02c013208e04602170015c079037018408203e01c00c005e0260075b819e0af03f01bc0d406602700bbbc1820b805b02a414808f04402140500079482b80dc03e01800bc0520079403581500a503401580700350180023f41aa0c104e826410bfa0ce06682f01600a402700b3f419a0bc05b02c01480360166082d81600ae0548278132085014006000ffe0d7060827c13208e,0x1b751b121abb1a4a19cc195b18f7183917c81799170f16c6164815e4158014db1485140812e1124a11e61183112c108810320fe90f520ed50e620de20d710d420c910c620bb00b810adc0aa00a4a09b3095d08d30863080d07b40785075606f3069d062c05d60580052a04b9045603bf034e02c4026001e20199013600d300490000) else (if page < 35 then (0x1b00a204c823c11008604200633c1920b70548264110087e805b82c0152099044021c0517007802000e206b028013c09a030e806a832411e0880438122e00f004001c40d605002680c005f4e06701c80dc06603201780a004f026811807401c002d3819c07103581780a004f026803af81600af05302380e206f027dc01fe0f007703041600920430210100068028013ee20a803c81a006a0300148016e00fd07803b410007103401400835607403581a00c9044021c0ec05e02e81600ae055024011400bd00d506783241100870244d01fa0c105e81d00700350120052520d706803341920a004c821c10804801a809003000c00400168812907e83d01aa0cd064826410806402a0130090024006002000b2906a826412a0840220090018008002f802b0100071034014009a03c0168090019ec0e806b83541920a004c821c0ac04800c748324150079034f802a01080790348013a019209904201500980480024a01a80a804201e40d005402080d6500cc054021c0d004c01c00d7fc1fa0fb07883601aa0c9044021c0912806b83241820a804c822811008604201a006a03000c4a01a80a803c81a00a804101a8016f20e8070034019c0c9044021c10808003c81b80c205702a814009e048012005001c00c002ff83f41e20cd06483041780a004381f0081ac0b60570158052027ff07e83c41d80e806a83241600a2050026410e07c0240062000ff07e83c41d80e906a83241780a203e4a41aa0d006482e014009904382100900350120060018008002ca41aa0c90628210048014006002000bfe0fd07883a01a00c005801c008000ff806002f41720b605400e006b740ae0510278138092045021005c01200500133015800d002eb83401920c404c821c091cc0b605702a014e0a204200a6000fd07883b01c80d006602c01580a2046822810807c03800338185841d40e607203380dc066032017809e04d02374035419a0c904c8123fc1fa0f1074034015a070f106482a4148099046021c090028d4060013408a040002f403901a00cc06303001100480200017a01ae0d0064826410e048ba05b028813c09c04902281080360027e83b01aa0cd06482300992807002a00d006002080e006a005fa07b03d01e60db06a82ca580ac03e81340820350168092980fd07883b419805c028013408800c8003fc1fa0f107583a00e1dc0bb05802bc15a0a604700ba9006802c01540a004f0268124010007fd07083541920c10307f83c01de0ce04001c40d005e028013c08c0300077e838417809d04c8214039fa0ec06082c015a0a404280b3841aa0b804c82140317106002a0100075034010407003501800a4040008,0x1e4d1dea1d941d311cc01c6a1bf91b471ad61a7319ce196a18f9182d17d71766169a15c1154314b9142f13f313aa134712d6127211f5114310d20fab0f210ed80e1a0d8f0cc30c450bc80b650ace0a9f0a4909e6091a0873082a07d40764071b069e064805cb0575050404ae044a03cc037503120294024b01a7015100ee00a50000) else (0x19c0ae04f023c10bfe0fd07d83c41920b005101c2500d405b02b015008502a00e006a0298003f41f40dc05e01f00db2806a02d81500850340150082029ff077030415e08e01b80a404f0007f83f41ec0de057827813809204501fa500d606082d81620a8034015806a030014ff83f41ec0d706082f817a09e04281faac0d603b01840b605802b815402d6c08603c815c09e03e01c00dc04c00e004001ffc1fa0c105d82c0140040ff07e83a41ce0de060827010a07eb883e010007903401840ae03801bff83c41d00e105781c2000fd070835019209904382100c004801a8063601a80d0066032418c0880420123901a80cc06282125a05001800a404000e0060017fc1fa0f107403801a006002080c6000fd07d03c41c00d5030010407a035da05782b41560a104c82481154c066016c0aa050026812808800cbc83fc1e00e006002c015208704001a00c005002080e006e020d805c029c140099044021c031dc0eb05802bc15a0a604700bbb81c00b0055029811c0600177002c01540a6047018008203f01bf003001520a704202000e2060027810407803801b80c2580e005601c40c004d01e00c0049e00e005602000dc06002801340780300127f83f41e20e006a826410807903481800a004802080d4052018a204a41fa0f4070026410807103681900c005402400b4048008e806a83401920b8050026410e04800c4b82000ff07883b01c00d005801c00c004101b80a65208402a813406a02400400179c1b00d006482a41100870247283601aa0d006482a4110048f006602000e206b028013c09a0440180032680b403c815408203801a80b400bb40bd055827811a087f00660314108070022fe83841ba0c904c825811008401a8063fc1fa0f1068030015007e03801000620298003fc1fa0f4076037017809e04e0248115a80b404e0254108035f00708324182099049022010c08403c81a6000fd07d03b01b807903a80d7a01600a904c825c12a08804380a3001580a804001c409a03801a80a004000584028013c0880300178090040014006002000bfa0f107403841600ac050025411c08a04402100e1800b404001d008203801a80b405202000a7803a419207903801a78181c80d406603270307201c80d40660324001fa0fa06e02f00f207501af603341780b005682a80590c084011ff83b81ae0cf064823809d2803400e0060029013009000b7105401a007003501800a400bf00f006c035419e0c905402581100870340122980cc03781b00be050027813408800c,0x1cb91c7d1c1a1b9c1b451ad41a7119e6195b18de186d17d617801710169f165615be154e151214ae143e13c0135d12ec122011bd115a10f710870fd60f650edb0e100d440cc70c220bbe0b5b0af80a6e09fd09b4096b08ee086407d90790070606a2063205a80511046d03e3039a035b030f02ab0255023301dd01790115007e0000))) else (if page < 37 then (0x36016e0a904c825812808800c5e418007f03881040700370180083f81fa0f105e029011807e0167f03f41e20da054027813209504281f80e806802080e006b680a803a01a008203801a80c005a02900a0023c41d00d70648304152099042810400f4007f830017e0800388184082038ff05f810407f0007f83f41e20e806803001600af02000b3f41e20bc056829011802c94835c1920c7047821804c016004001e5208f043011804c016004001f7683800e406a03301900c1fa0f007003541920c0054826410a08003401800a003801a8083c0100071034014009e04d01800b4040008003f802000e2068028013406002d0100038011800b404001d008203b01c00dc06a024fd06f835c1aa0c9050026410a05400c6f83601ae0d006482e01400990440214090018e8070837c1ae0c904c82140900188003f41c20db06c035c1a00a0b805802a414808801b809c00f920c105c02a414808803c81c40d3fa0ec070036815209e0428180059fe0d705f02bc14009f04cd00180079030810407003701800bf7615f414404201d0088039c80d406603201840be05a027810807402200e0048015fe0fd07083701b00d706802830016c08002080ec07003701a809802dfa0da05682a413c08503680b3a01ae0cd064822010a048de810406b9e0c905782b4140088042cd81ac0d405b02b80f205402080e000f800ac04001c409a04101c00d406002d0120082c00e004001840b605802b81540a1fe0fd070835c1920990306b02d813c097042801f841920a904c825810a0480148063c010a07002d00e803c01cb8830010004101c00d405a020f807803601aa0d006482a013208c04281a00914c066032418a08503601700a004d0257c03841920c005b02a01320960440214070018fd07a03841aa0c904c82140a99e0c905782b414008c0447403601a00c905b82801320850240063e01e00e906c03401920c405402941100680246803041700b60580294132088042806000f2e09604001fe0fd07883801a00b0038018008203701a80a6e00fd07803801920c105d02bc13808804282000d006002800c005bb00d60680338192095044021810a057027812000fb00d606803381920c404402180900469403f41d80e006082a410a06803000e006a0290130023fc1c00d706482380e206f03000bf8010a0600034001fe0fd07d03d81dc0d7060827010a07ee806082a414809904400a2000ff07e83c41dc0c905f02dc1600a203f01c2000ff07e83e81e20ee06b833c1600a203f01c3a41680ac0540294144035014eb03041740b905b02781380970428062500ce05b02b015004e01c00d4052007,0x1e061da31d321ccf1c111b7a1afd1a8c1a5d19d2197c18fe189a1841177616df165515d8155b14c4145413f0138d131d12ad125711e6118d10dd107a0ffd0f9a0f440f210ecb0e4d0db60d450cef0ca60c360be00b7c0ae50a6709d0096d0917089a0803077906ba05e1053d04c0040e039e036f02e4028e01f6015e00fb007e0000) else (if page < 38 then (0x1fa0e106b035419209904281800ae018fd07403841ac0d5064826410a06002a0066500fd07883581820a804281a00ac03801b80d4052007fd07083581aa0c9060826410a06102a0106e00fd07803841ac0c9050022010a08003f81e40d005602800a6e00f006a033810007103401500a002fe106f835819209904a02140ae018f0068032415009904281e40d2054014dc01fa0f006b035419208d04282000d00560280107f41f00e10648300150099042815007002800c7003601920c404401800ae047003ca410c04601b80a402c00e004001ffc1dc0d606082c014c08e02b00bb541920b8050026410a018b803f41e00d606a832415808504001a00ac050020eb033818e0a7043011a000ff07883b01a00af0384001fe0fd07d03e01e20e006a83241800ad054026410a07c03801a00c005701c00a6800c004001fc08203b01c00d40610007f83e81f00ee07303781ac0d303f01e40afe20d506482a013208503c81a4053fe0fd078834015e07903480a77715f414405f02b813c08404101d00880434006002000fe04101c00d405e02dff07803a01c00d606a83241800b0054826410a07903881a40c005001c00d6000ff07d03b81bc0b703f7c038010007f03c81d00c205802b8140070020e806c034019a0c904402140910006d03041780b70580270132085fd07883381920c105e02a413208503800a3f41e20d7064830415209904281c0052007fd07883801ae0c9060826410a07003000a2fc0fe04001fc0ec05e01f00ec0570007e83841ae0d006482a013208503081500510007e83c81e20e6072034019e0b005101c3c41de0e806b83381920b605602a013208503f81e40d206102a0140070035014fe83c41da0e806b83241500990428150051fa0f106d03381920bb056828013c0850167e83b01b40d006703241760b0056828013c0920450214059e40f107783981c80af0517e83c418009903001500810007e83d01d80e106f83701b40d704e024811407cfd07883a01c20ad0387603ac1780bb05802b411802ce806c035c1a00c904401a408f7e07f02000fe0790370178082037fd078835c1920c1054826410a071cc054027010a04f02580e805001e00e5402000e206e034014009a03801a80c005a02900478832415009904281e40e206902a7e83c01c20d706483041320850380153601920c606201e40e2069e106b832418209904281e40e206902a6c02e014a0a004c822010a018fd078037c1ae0c9050026410a07002a0063f81fa0f807403841ae0c9060026410a08003001200314e06701c80dc06603201780a004f02681180840220090028009fa0f106e03341920850264001fe0fd07903c41cc0e406802c0144070fd074035c1920a8050026410a05402400a0031fa0d706a83241820ba04f026410a054fd06b83541a00c9050026410a0540240062000ff07883a01ae0c9060826410a0700240063f41d00d706a83241400990428150090018,0x216d20f020661fb41f2a1e5e1de01d701cf31c4e1bb71b471ad61a661a10196b192218cb17be174d16b5164515e2155514e413f2139b130412a1123011a6111c109210210f890efe0dff0d750ceb0c2d0bd70b810adc0a930a3009cd095c08ec086f07cb075b06de0688060b05a8051e046d03a1034b02c0022901ac0122008a0000) else (0x7f03c01cc0ce06002b41500a604702000fe07603881780a004602080e0060028fe067030010007f03b01c40bc050027811808203e01c00c3f818008003f81d80dc05e02080f8070030007ff033818007f03c81d80e205e028013c08c04101c00dc06180084040011008203e01c00d405a0140040017f819c08003f81d80bc050027811808202fee05f02bc1520a604380bbf81c20df06002d815208703f01c40de0410177f03841be0cf06002d815e0a905302380de04101b80bbb817c0af054829811c02efe077037c1800b605782a414c08e03f80dc05db00d006482a414e0a004c821c090018fd070834016c09903f01800a8036ee06b02c01540a6047015805d7e07f033815c08003f81d80e205e02b810406ffc0e106f832418e0c004381fc0f207102b014008203801b80c3841be0d6064831c1800ae04382000fe0560280104070020fd07883a01c20c9058029c13208704201c0031fa0f107403841920c7058026410e0840380063f81ac0c9063830016c08703f81e40e206102b0104070030d603c81840b0057027811807003700c8050011fa0f106482a40fe06f027e702100dc05e028013c08c044012005001c00c0040017a01ae0d006482dc15209904380a6fc0fe07783a01c00d5064822010e08003f81800ae04802080dff81f00ef06b02f816e0a9053026410e07f03c80dbd81bc0d7064826410e056bc83fc1e00c005802bc14c08e04001c40d006102801040700300177003541920c50300133f81f00e606f035c1920c605b026412c07602b6482d8152099043815806c02eb803fc1e00e005b82a410e08003401800a004f0187c02000f206802b80e006e02000c8050011e80ec06e03601920a204302100a804ce805c02bc1520a2049022810e028ff06b833c1920af0277203881b40d4066026810804401200500180097e07f03bc10007f02b813c082037f006002000fe071034014008203801780837715f42fe0ce060028810007f03701780a004f026810808203801a80c004401e00e003a8013606002d810007603a810407c03801b80d402d800ae03c81b80c204f02080f8070030017809ae014007f83c01800b0057829811c08003881a00c20500278104070030e406b02c01580a9053022010807903881a40ac035e006b031c10007603081600ae050027808002d6107f83c01d00d606703241800a904c821c10007903881980c806102b01400820350145c4180079030810407c0380187903a81cc0d50648314145fa0e807283541880ad05481935817e0b604b82140afe00cc04001c40d005c028013408802dbc83f41e20c9062830415008503881700a0028e106f83581920c504c82140ae0188003f41b40c105b82c013c09c04c8248114085fd070837c1b40d6064830415209c04c8214050018f106c03401920c404401e40d2029e106f83681920b004f826410a018b7c59306d035814409e04e0158084022fd07883681a80ce06482ec14009e04281500592807e83c41b40d6054027810a06802b00e006a0300148023681760ac04f027010a02c0037f83f41c20d506802640c1ac0b1056815805dfa0f807083781b00d00600280100060,0x23e322e42226218f20d1203a1fb01f5a1ec31e121dbc1d251ca81c381bd51b3d1a7219b4191d188617c8173116db162a15ba14ee144a13f4131b12d2123b11d8113310a9102c0fbc0f730edd0e6c0de20cc60c210b8a0aa40a000969084f07eb0795073206e9066c05d4056404cc042803b8034802c802310172010f00b9007d0000)))) else (if page < 42 then (if page < 40 then (0x4001fa0f106482a013208704201800900350140063f81be0d6067027813a05efe077038019e0c9053026411c08703f818409db00c105b826411008700c6b832414c099047021ff81c00df06b03380bd5c07203501980c804201700880240060024a41fe0f8070035c19209904382000f206803081600a003800cfe83c01aa0c906081c00c19a0c906082b414008e04470035010007403081780b00550280134028005e004001c40c205802b814009e02f0100030011fc0fa078033015008003f81f00ec07203601980c805e028013c08803701800a0019fa0c105802a014808c03881b409a028fe06702000fe07602f014009e04601b80bff81e00c906382f81600af04381fc0e202efd07203581820bd05a029414408402b00d7f81dc0e006b033c1920a604c823810e05e0277e83cc1d80dc06a82f013c09c04381f2c015e0aa05302380fe07103780bbf41f60f304f027010ffa0fa07a03701820b005782b414c08e04681f008202efd07083241820a904c821c10806101af802b0100071034014009a03c01a80b4018005c005402000d004101e00e006002901200800115a41440920430213a019209904302100ac04e02474035c192099043021009c048f106c03401800a80510280132088043021010005001c00d4040018c005602a010005002080e006a02f01680a4040005fd078832413208604201e40d2060014fe83c41da0d5066032414009904382100e204800c5702980cc036017009c04400600277033817c0b0053021c09c02e8003fc1fa0f106a832418009904381f00e004c0204a41c00d806a834019208804382100c005002400c005e02401000500180088003f41f40f107603801aa0cd05a02a00f2068030010406a0290120050011b40bb0560278138087016001252084026812404801400400165208402681100480140040016520f8070032418009904382000fe07903401600a004001c0083f41e20d006001fc0f206f034813c080029a003f41e20e807003581a00c004c822010e08003f81c00c004101c00d406002094830010007f02080e005e020fe07883a01c00d506482b0140099043821010007f03b01800a00480208062020fd07883801aa0c906002dc15a0a804c821c10808003f81e40d2060028010406a0290100063b01780bb05802bc15a0a404667030010808003f81c80dc06603201780a004f026811808804101c00d40600240100050010005f107783801aa0c904c821c10807f03c81a40c005001a80a4042018c9062830008a04000353819c06b02f014009e046017803a820cc056021008803501480500100059604a01ac0ac05401c80d0066032015808203801a80a400d980c002a8114080005be05782b414c08e03881bc09f0007083601a00a002f815c09f4e08701b00a404fc00c905b822010e06002b00ba8812907f03f41f00f407803b81c20d806a834019c0c906002bc1500a6050026411c08404001f80f807903901c40da06a03401980c805702a014009e048023010407003501800b805202400a002000b70078033815c07f03c81c40a004101800a758132097043815806df00f0070833c1920c0054029c13208703f81e40e2056028010406a03001480600119c07f03d81a80cc06402700e804401e00e00180093604c825c10e07601f00e006e032,0x258724e2248c23f5239f2356230d228321b72161210b20741fdd1ed11e541dca1d401cb61c1f1ba21b321ae91a3819bb1924188d184e17eb178816b0160c158f14eb147b141813731280118d112a10c610620f960f0c0e0c0da80cb60b820b1f09ec091408cb085a07dc071d06d40671060d05d1056e02f5026a0221011500710000) else (if page < 41 then (0x1fc0c005b02bc15a0a604f02380fe07103780dc05dfc0ee06002d815e0ad053027811c07f01b80baf20fe054021010007903881a00bc03801b80bc053fe0fd070833c1920990306f034019e0c605782380fe071037ff03c01cc0e006f034019e0c6057023810007603881a00c005701f5c01fe0f006f034019e0c604702000e206802800c005f7e07f03801be0d6067832415209904382000e20600270107601a00c906302a411007903881a6fc0fe066030016c0a904f023810e079038817809804101b80bbb81c00a9043818008203f01bff0300102079038ff035816c07903bdc01e008003881a009a02dfe078037c1980c005b02d015208e04382000f207103401780820340184b01fa0ed05600f006002d0120033f41d80e005a82a41180600167f837c19e0ba04e021fe015008003c81d80d005801c00c00520240047803601a00c906302a0110079034ff83f41c20d8068033c140060ddc57d051016808404101d0088043fa0f8064826410e07902c00d7f41e20d006482a013206002600a2000fd070834019a0c904c8182000fd067032415009903001440510007e83c419c0c9054826410e070028e703300c2051e006703300c0051fe06002040f20618003f41e20d0066032418c0b005402201080790348120053e20d806a03401980c90630220108048ff070033c152087030010407e037d5066832418c09902450010007f02080e006e0350168083e01e00d8068033c1920b705402581100870340123401920a804c821c0f2071034818009c048ff078830415e08701b80a404ffe0fd07883841920c105e826410e040ff07e83c41a80c906082a013208704201e40e006902000a4033fe0fd07883b41cc0d506082f014008703e0103fc1fa0f107403541920c104c821c10807c0380123fc1fa0f107383241600a20387f83f41e20e106a832418209904381c00c204000cc001fe0fd07883401820b005782b013208a04382100e0040ff07e83841a00c906082c01320920450180081d00d506803241600ac050026410e0840240063c41de07f037e082fc16c07f01ffb03601ae0d2064825810e056d5068032418c0a804401e40d20299483541a00c9050026411e0870420120048018006002000b2906a832418a09904a821004800c0040017b81ac0d006302380fe06102ffe83bc1d80e106f83701b00d0066832418808804381f40c30007e83c41d80e106e03241780b005101f00e1fa0d506803301820bd05802641100870420104031fa0f107003541920600068016500fd07883801920c105a02a01440a004201c00d006001c00dc06a0298003f41e20d506482c01500a004c821c10807903480a4031b00d50668324110087024011e000fd07883b01c80d005e02c0144070030817409bc20d0066032418e0c105802b013208704200600190007783b01820bc05c82c015e0ad052028008002c,0x20b520111f7a1ed51e7f1e0f1d371c851bc61b561a8a1a2719eb19af195818731802179f175616bf164f15ec1579151614a6144213d11353132412e812ac11ed1170110010b710460fa20f180eb50e380d6d0cd60c320bcf0b2b0a6c09d5093e090f08d308700800074106b60653059504fd045903f60310025101ee014900a50000) else (0x7e83e019e0c904c821c0f2058fd07883b41980c005401a00b80500220100060026002ca41c00b805a826412c08804202000c205802a814009a024006002000bd00d006483181100550228017fc1fa0fb07883b81cc0c905101c31282e8075844168034bd20ae0176e833015808d0438032000fd07883b81a00c906302a011008403c81c00d2029fd07883b41a80c50427f038015c07f03c81b80c205701f00c005e0268003241820b805a02c01320920300100069fa0f106002f0118040014809400bfa0f807883801800b5054023010808003c81d80d006102f01600aa04402000c004c020002fc038015008404001e40ec06803081780b005502280c0052026002fc038015008404001e40ec06803081780b005502200c005a0290130017e01c00a804202000f207603081780b005502200e006002d014809800b5409484001fa0f106a03001780b504f027010e08403c81700b00550220100052014006002000bb00c0050026411008703c8100072029aa04001fa0f106a03001780b504f027010e07902e01600aa04402000a404be20d8068032418c08803c81a4053e80bc05a82c814809901a7e83ec1cc0e405d828b801a808003e81e40c205e02c0154088014d7068032413208702a811400bf00d404001f40f207603401840b00550220053f41e80ec07303901b80cb05e028813c09c04902280f9fc0e004001fc0ec06e03081780b005001f0082d015807203501980840340148094044012005001ab0150041018cdc1800ae04001fc0dc04101c00bc04dfc0e004001fc0f206e030815c0a003e0107883a01c20d00648318132071030fe83e01c20cf0648300132080030017fa01800b805a82a411004001880befe0c005702000dc04101f00e005e026ff06f035c1920b605702a013208e04381580537807c02000f2068030815c06e029d006482a013208703c81c40d2056f807002a010007f03c81a00c205802b8140070030014809bf81e008003f81d80e206802f014007c02ff805402000f2068030815c06e02f0148022fe0f807003580fe07903b01a00c205802b81540a0016ddc57d05101ec0b4042019808803c01cfe05702000fe07602f013c07c03701800bc04dd00d0064831811006902a811400baa0c905c02d414009904b4001fa0fa06682f016a07903a81565208403a81740aa024006002000b700b5050026412c08802a805400b7f05b01fc0f204101c00dc04c016c6054026411008701b00b80512805e02a00f806802d00f407403801a00c005201e00e001700150079034018408203701800bc0520089483000f206102080f8070030c005701e40dc06102080dc06002f014803bb817c0bb05782b411c02ef005a02a00f206901a7e83e01e80f007603801b80c005a82000f803dddc6212be830014405a0200073841920b504c8258031fc0f004001fc0ec07103401780a003701800bf601500a004c822010e07902080e406c034,0x214b20e820371f511eee1e7e1e591e341e0f1dc61d141ccb1c341ba91b391a13193b18561771163d15c014cd145d140713be133412d1123a118910f2104e101f0fa10f170ea70e2a0dba0d3c0ca50c340bc40b060a7c09f2094008c0082907b9076306f20681061105a0053d047e03f40390030602b0026701d0016a0121008a0000))) else (if page < 43 then (0x1e00e407183801b60d706b03501a60d2065832817807f83f41f40f807903c41cc0e4070037c1b20d606a034019c0cd06202dc16a0a7052028813209203f01e40e006802f01600ae05502600e00690007f83d01e40f107603a01880a405101c00c9fe0fd07903c41920ad05101c2520e006703300c00300100038010005ff07e83c41920b805b82d415209604381c006dfc0f804001fc0f206e03401600ae04f01f00e2000ff07e83c41ba0d006602bc14008804381c2c983681760b60510278138036ff07882dc15e0870177f83f41e20d806a03381980c905a02a011008703801a00bc05802b80e00680300178080010005c004001fc0a004101c00c005e0200070030011fa0f1070832415209904381c00c1bb8afa0ce060028810006e02b814009e046021010407003001780b40440200060023a01a00c905b82a014e08804381a40aa03801800a40480140060017fc1fa0f107703241700b705a82a012c08804381e40e006901b00a7c41a00af0500230110087cc056027011a0878003fc1fa0f1074835c1920be05101f80e3fc0ae03f010407e037ff07883a817e0b005782b01520a6051023811407101700a7fc1e20be057829811c02ee005702a00e2068030013c08203801b8023fc1fa0f1070835c1920b504c821c0c3b00b504c8258110041010dbe2c983681760ae0510278138042017008b601ac0d4068033019209904b821c0f207602f01600ae055028013c052008002d9306d02ec1680a204f027006964c1b40ce05d828813c09c0275401a00a004f01c00dc06002f0148080018008f107403841920b504c821c0e2061d806382d4140099044021c0316007f03801ac080030816009e020e807083601a00c905a826411008702400631814c099047022010e08400b801b580ec05e02c015c0a0046018008002c00e0060023f81be0da067026412e08702f7f83d81b40d805c02dc16a09e04c825812408a04400db80158060014809400bb00d705a82801320880438063b01780ad0520284059e00a804001c40d004f02080dc05e0290047803000f2071034018409e04101b80c005fc008003881840b005702780bc040015002e001e40e2061027810406e0300178030011800ae03c81b80c204f02080e006e030017809a520ff07c03801ae0c904c821c10007903401840b005001c0083f41b40d5056828013c09d04c821ffc1760af056829811c02ef006702000e206802f013c08c02fff05d82dc16a0a604c825806df00f006c03401920c605782581100870340123c01ac0d006603001580a9050027011c08804381e40e206803081580820370185bc06a02d013c09c04a821c0aa0120056c02d414009904b0220031ac0cc03b01780b805b02c015c0aa05002781340880160067f838416e09f04c821fe01e00d8068032416e0a8053822010e0680247f03801ac0ce05702000fe079030014009e046020e7032416e0a904c821c0ac04e00c7f03e01cc0d605f02e016e0a604b01d806dfc0c004001fc0ec05e027810407002f0107f03c01800ae04001d80e005e0278104070026fe078039819c0b6054829811c07f038810407e0360177f03c01cc0ce05f02bc1520a604701fc0e202e,0x243921cd213520d220541fbd1f261e8e1e281ddf1cac1c151ba51a9619be18e61890185417c9178016c2166c15e21565150f14821383131d12b7122011b0114d10dc10520fe20f3e0edb0e2a0de10d7e0d350cab0c210b970b0d0a7609aa093a08e408740811077a067b05fb05a504e7049e0407036302f3026901df014800970000) else (if page < 44 then (0x7f83241800b705a826410e05602000d8031fe0fd07d038416e0b5059827812a08703e7f03e01cc0d605c02dc15e0a604b01e407e036e106482e016e09904b018406fc00d6067032418e08704001d80dc06102c015c0a004f00b7083241700a904c821c0f20710348062000fd07083401920ba05002781320870307c038015008404001e40ec06102f01600ae05502780e00600290130090018005fe07c030417e0b603f81e40e2068030816009e03801bff03e01820bf05b02d00f207103401840b004f01c00dc069d00e406a03401980c905c02d41580a004c823410e04800c6c03401920b805802a411008703c81c40d3e00a804001c40d004f01c00dc05e0290047002000e206102c015c09e02f00c803000bfe0f8070035c1920a804c823810e08003c81a00c205802800e006e0300148080011920c6060025810e08402000dc05c0270037c03001620a804001e40d006102c015c08003801b80c000b0007e83841bc0d806a03401920c60500220108048fd07c032413208703c8160083e20c905b82c015209904380a3c41c00c905c02dc10e0600145c415006801c00c005a0290040017fc1fa0e1064830416e0990438107e01c00d606702d816808003c81a00c205802800e0068020f006b02d815c0a804001c40d00560278106000ff06082f01700af0507802b8100071034014009e03e01b80bc053fe0fd07883a01ae0c9058026410e07002b6082e41320340144001fa0f1070832418209904381e40e00690304001fe0fd076036c1a60b503e70030416e099044021c0f20710348183f81fa0f807083241820b704c821c0f2060020eb83401980c906082d4132087020fe83c41d00e106482c01320870380120031fe0fd078837019a0b504f026410e07cff07e83c81e20c905c02d41660a9053026412c08703880a7fc1fa0f407883b01d00e406802f016008703e7f02fc08203fff06f835c1920b705a826410e03600c7f83f41e20c906302e016e0b5053025811008703800dbfc1fa0f607a03c41d20e606482f81780a203f01f00e1fe0fd07b03c41dc0e606482f814407e0387f83f41ec0f1077032418c0be05302880fc070bd03e80f807b03901a80b401fc6054026411008702080d8063fc0c6054026411008702080fc051fe0fd07883a01a80c906302c01100840380122000ff07e83e81e20ef07483901b80a203e01d6000fd07d03c41cc0dc05e02880f8075f106482dc16809904380d0051c20c904c82580f204101cc001fe0fd07d03c41920bc05a82b414407c03867030010007f030813c08c04101c00be000fd07a03b01b80b505982540f9fc0fd07883a01c20d806b034019c0b0050023410e07002f7a03b01d00e50620293c41d00b80548298148087ff07e83e81e20ee07602e816e0b5059827813209504381c7fc1e20e005b829811c0600177f83f41e80f107483241780a203e01c7c41c00c905c02980c0028fe07c03981ac0be05c02dc14c09603c80dbfc1fa0fa079834816e0b5,0x21ef216520db20441fe11f231ea61e1b1d1c1c6b1bad1aef1a6519db1951184517bb16fd165815f51592152f14be144e1390130612af1225119b115f10c710630fe60f4f0edf0e550dd80d1a0c830c540bd70b260a7509eb095408f0088d081d078606ee0670060d05b7051f04a204310373032a02d4021601b3013600e000560000) else (0x2000ff07e83e01d80e606a033418a0b805a829414009904b023411008704001e40ec06803081600aa04400c0017fc1fa0f1074038019c0c906002e016009904382000dc06802f016009204402000c001c00cce03701a00bc05802b814009e0490220038011d00e006a83401920c005a82c015209904b021c10007902f01400800280077f83f41e20ce064830016a0a904c821c0f206902c01000514f06601b00c2055028013408800cfd07883841920c005a82a41320870207f03f41f00c906002d813208703c8163f81fa0f807003241800a804c825810e079034816006ffc0e006702000fe07603701840bc058028013c08c03efe070030015c079037015c080037014ff03f41f00e106f83681a80cc064830015009c04c821c0f207002e01600aa03801bff03f41e20e106703241800b504c821c0f20690300103f41f00f0064826410e07902c5842500a80340140070030014808001c008002ff038019c08003f81e40dc06102d81600ae055028013c05fe00e006082dc13208804381e40d2060,0xc120aaa098408ed07fb073d06cc064f05d20521047003f302e7023601d3013b007d0000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  let w := (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
  w
def rawSeed (i : Nat) : Nat := mkLits 128 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2833 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue) (i)
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue) (8649+i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val) < 8649 ∧ rawSeed (0+i.val) = rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val) < 8649 ∧ rawSeed (64+i.val) = rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val) < 8649 ∧ rawSeed (128+i.val) = rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val) < 8649 ∧ rawSeed (192+i.val) = rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val) < 8649 ∧ rawSeed (256+i.val) = rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val) < 8649 ∧ rawSeed (320+i.val) = rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val) < 8649 ∧ rawSeed (384+i.val) = rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val) < 8649 ∧ rawSeed (448+i.val) = rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val) < 8649 ∧ rawSeed (512+i.val) = rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val) < 8649 ∧ rawSeed (576+i.val) = rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val) < 8649 ∧ rawSeed (640+i.val) = rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val) < 8649 ∧ rawSeed (704+i.val) = rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val) < 8649 ∧ rawSeed (768+i.val) = rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val) < 8649 ∧ rawSeed (832+i.val) = rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val) < 8649 ∧ rawSeed (896+i.val) = rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val) < 8649 ∧ rawSeed (960+i.val) = rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val) < 8649 ∧ rawSeed (1024+i.val) = rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val) < 8649 ∧ rawSeed (1088+i.val) = rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val) < 8649 ∧ rawSeed (1152+i.val) = rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val) < 8649 ∧ rawSeed (1216+i.val) = rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val) < 8649 ∧ rawSeed (1280+i.val) = rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val) < 8649 ∧ rawSeed (1344+i.val) = rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val) < 8649 ∧ rawSeed (1408+i.val) = rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val) < 8649 ∧ rawSeed (1472+i.val) = rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val) < 8649 ∧ rawSeed (1536+i.val) = rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val) < 8649 ∧ rawSeed (1600+i.val) = rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val) < 8649 ∧ rawSeed (1664+i.val) = rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val) < 8649 ∧ rawSeed (1728+i.val) = rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val) < 8649 ∧ rawSeed (1792+i.val) = rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val) < 8649 ∧ rawSeed (1856+i.val) = rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val) < 8649 ∧ rawSeed (1920+i.val) = rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val) < 8649 ∧ rawSeed (1984+i.val) = rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val) < 8649 ∧ rawSeed (2048+i.val) = rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val) < 8649 ∧ rawSeed (2112+i.val) = rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 64, refAt (2176+i.val) < 8649 ∧ rawSeed (2176+i.val) = rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg35 : ∀ i : Fin 64, refAt (2240+i.val) < 8649 ∧ rawSeed (2240+i.val) = rootMask (refAt (2240+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg36 : ∀ i : Fin 64, refAt (2304+i.val) < 8649 ∧ rawSeed (2304+i.val) = rootMask (refAt (2304+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg37 : ∀ i : Fin 64, refAt (2368+i.val) < 8649 ∧ rawSeed (2368+i.val) = rootMask (refAt (2368+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg38 : ∀ i : Fin 64, refAt (2432+i.val) < 8649 ∧ rawSeed (2432+i.val) = rootMask (refAt (2432+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg39 : ∀ i : Fin 64, refAt (2496+i.val) < 8649 ∧ rawSeed (2496+i.val) = rootMask (refAt (2496+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg40 : ∀ i : Fin 64, refAt (2560+i.val) < 8649 ∧ rawSeed (2560+i.val) = rootMask (refAt (2560+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg41 : ∀ i : Fin 64, refAt (2624+i.val) < 8649 ∧ rawSeed (2624+i.val) = rootMask (refAt (2624+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg42 : ∀ i : Fin 64, refAt (2688+i.val) < 8649 ∧ rawSeed (2688+i.val) = rootMask (refAt (2688+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg43 : ∀ i : Fin 64, refAt (2752+i.val) < 8649 ∧ rawSeed (2752+i.val) = rootMask (refAt (2752+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg44 : ∀ i : Fin 17, refAt (2816+i.val) < 8649 ∧ rawSeed (2816+i.val) = rootMask (refAt (2816+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i < 2833) : refAt (i) < 8649 ∧ rawSeed (i) = rootMask (refAt (i)) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<8649, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2833) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<8649, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2833
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)




set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1613002981ecc0002086d077c8223c019a061304fe806940332030f048180b4c223e081d0153852ac2bbe145b03ee800a424dd02d383d98240c061e0911043683be4111e00cd036880974103a057504628264c2bc5025d84888223c019a02a705a0804ac28b602d3043c83d82033301a50a7f8576c103216070a2981fc410061613002981ecc00020911043683be4111e00cd030981d6c102a077b03cc827f4224e0bbb03e4839b40fba08990014822a4007a0ea30aa380b2c02fa008700e183a9c118a08e70477839d40aea081d0153852ac038e02c7010781b6c132a06fd040d80a4c051a0199024d805cc04ba10dc80ccc070c0c2609fd05dd8223c12a6086d04af825dc096614f90a75831441b3a019902bc806f4225e153c837ec25dc0a0e1543056141b6e10da0ef904fe8254c0b4a0eb50a11853f42246081682bac25dc0a0a153280e3c576c00a607b3043683be4111e080307518052c29fe08190b038514c0fe216130000824440c2602a7009583dd41d520f61040d80494277501a58a7f8576c103216070a2981fc410061613002981ecc00020911043683be4111e00cd030981d6c102a077b03cc827f412ee12d5059d808d40452022d03ee81f241cda111f0454800f411320029040e80174054e017d00438070c16360ea7073a8231411ce08ef00d2825cc0936151500df805cc02f20507049180974192e081a80d2c576c2c0e161303098014c29fe08190a2981fc4100607b300008244410da0ef90447827f4167607c9001484b541cda00cd03ee800f400ba0163044c822a4163608c504778071c132a08e70043839d41d4e01c300be806ac046a111f040e80a9c045a02290118801a40eb6081503bd81e6412a6095f04bb853b4158604b302c0815e41036139d0041805d4225e14dd04a380c640566020f019e8069423da0c9680e3c21b41df207b304fe82cec0f92089901188254c0b4a0eb50a04815bc102e081b00a9c049c164500698aed8581c29fe08190a2981fc410061613002981ecc0002086d077c8223c019a061304a98257412b6095f0aa982074054e006906438402c0db60153018781b5c0e9e090302ce8167c29560b550a4282dfc0fba0dcf04b580ccc1eaa0c9880a9c576c2c0e14ff040c821b41df2080300298514c0fe2161303d9800042aa6081d00348321c0db600cd01538054c0aea01c6836dc24440f66088f00668231c13c209e70aef81f740f920213044c8551a0aeb07b300008554c103a02a7043683be4111e00cd04fe825cc09361485036d8004c26ae11a900dd821dc074301c3002a4071e2c26160704af8576c29fe08190a2981fc41006005303d98000400d2100b06438554c103a02a70284821b41df2088f0309827f412a60977025a80e8423be14eb028a84b7c038e0b7e81d0c576c28a607f104af8581c29fe081904018584c00a607b30000801a40aa2061304fe8155c251605b308058321c2aa6081d0153821b41df2088f00668144c287a0817044d806a40afe059707f78071e1d5207dc80d4c1ecc111e06130870816a40f92056f047e800a41ee2145b021d80c2c0bed01538aa9820741222086d077c81ecc111e09fd03a281b3c0e8e012b0a42846a4067a01bb00e18071c00aa087900a4401a62aa6081d0153814241222086d077c81ecc111e00cd04fe825dc2a8a11e3095581f740f920e6d0454800f411320029002e80b2c16360213047783a0c2a7d0001843683be4111e00cd0309825740eb6095b03bd8310c102a079904fe8254c12be12af040f8433c1e82144f02848274c103a081707698152c0a920bf5015384e44121e089b0093814d41b5e05190aa6810bc290a000100098544c182e0c0d060483e5c18060c01042d830ac19de002300d48535c189100538b098576c28a607f10a7f820642c0e09fd02ae827ac2c2a081f01d08014c03e2081d0ae481bec223d00538aed8200c074200cd0a7f820642c0e145303f885854103e091104f58107c0aba1613043683be413fa095304ad8257c12ee005302ba8447c103a0743040d801a412ea049b04b78563406c207c9044c8054c02aa030f0a5983f2c0dc302d705df40556103209110309816941d6a113902b78205c02e601270b0b4054e13d6055d0309827f40b020dcd0715816b40fba116f02b28556200d3081b0447803341032081f0488827ac0aba061303ad820540f3209fd02598568429d6030f0481816b429660fcb012b815fc059602cd016b80b6c05ba08af03ee805d4246e0219013b800f4127a06fd00f38017c00fe008300a9800a401fe06e100aa801a20e87086d077c8223c103207f10b0a8207c122209eb020f8157413fa0977028380ca40b760ac3055482f3412e6049b089981f24152608fd047781ac41c56113902c083bda0aeb086d077c8223c1032081f0488827ac0aba061304fe81bec1fd60e2b089383ad41776113902b7816040f920e6b040b844cc0fba00290092838641fee161e8029c21b41df2088f040c85854103e091104f58107c0aba061304fe825dc16760a4d01188014c046a0e2d03e4815ac0ad2113902c08226422420973024d825bc1dee08c50477852842bd609a481d0c576c2c0e145303f885854103e09eb020f815742c2606130a7f8206413fa095d04af825dc17ce097104ba80e8403ee01f1040e814142b92111f027e814040da2074902e0841542b860743054983e22074314ff0aed8581c28a607f10b09858640c2609fd04f5815741032095f04ad8107c12ba133b03ee8373411520be704ba825dc16161615040f8244410da0ef901d080c3c1c9208170890804941e02161d0ae482072074314ff0aed8581c28a607f10b098586410da0ef904bb81574083e0acd03e48226412be095b04ae84cec0fba14b90309827f413d6081906e6822a417ce097504b882bec161603a10b0a8207c1222080304a98586c103614f90b0f8447c224204b30ad0820740ad615e50153816b40aea0fad0b1082314139a152b05c2856e42b6a05110b11c10bc1c9d162184b8858841b4d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1a509fb835dc07a2057f038783fb2034b021d043683be413fa099304c8815d411de0b1b010b8226c11320b3507e682a1a025714ff0aed820642c0e145303f88200c2c26005303d9800041222086d077c8223c019a061304fe8071c025607dd096f815ac0ada081703e48049411fa002906f083d82033300690aed8581c29fe08190a2981fc41006) (ReplayFast.packedGroup 1 0x24b0125040d8058c164501a5840181ecc00020911043683be4111e061304af822a41d46))))
def a0 : List (Nat × Nat) := [(0,0x3fc1fa0f1064830016a09904381e40c0058027810006e029), (41,0x1fa0f8064830016c0a904c821c0f2058), (52,0x3f41f00e1064830016c09904381e40bc058), (146,0x9483501980c003601840a004d0248100018005), (149,0xfd07c03241800b604c821c0f207003401600ae049), (169,0x14c06601b00c20550280134018005), (170,0xff07e83c41d00d0067030016007003701840bc0550230100018005), (204,0x3f41f00e8064830016c09904381e40bc058), (210,0x7f83f41f40f107303801ae0c9062030016c0b5054026410e07903401780b004f024810006002f), (212,0x3fc1fa0fa07c03d01e20ee06e03401800b505802a00f207603801a00c205802000e0018005), (302,0x1f00a804001e40d006102c015c09e04901b80c0052005), (464,0xab82a00d003801800a4048008), (698,0x35c1920b5050026410e018), (880,0xbc83380dc05e028013c08c021), (894,0x1d00d5068032416a0a004c821c090018), (2833,0x7e836817a0b5050826412408a)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x28d05ec805d40827094305b74013e10420265047c851141222086d077c8223c009e0fb28084c126c09320beb00848560a009f08f90a228208410da0ef90447825740eb6095b03bd8310c102a0f9503cc8254c12be14a3018c8261c1c820c2b042d8300418060f97060483034182e09bb06108040c149214e900278311a07ab081b03d980184046a0c8704108206404ca08f900fa8511410da0ef904fe8254c12ea038501c18528c096614dd03e48279c08720e2d02c98282c146a118d08ee40816190e0ef90447827f412ee05090a428383c2556131104778003c0f92139d001483c5a003715db0410821b41df2005103d98223c28a607f100298105c067214ff040c8581c13fa097709578207c219e160902848274c0c3e148507698152c0a9214d90a4d8513c040a09ff028c8205c121e089b0093805540fba08f9000d820740a5a15f3021780d8400aa00570a7280e1406d7099109fb40d8610da0ef904478254c035614da800dc0a840035015584368360406fa0b8b02a18126413961582800dc27f412a609770454823e404ca161d0a208126c092a0ef7000d8372a00d315db0410801440f66145303f88014c082e03390a7f82064019a02a30034857e4122214450b08802ec03ea0abd040e8231411de0574805dc2444067204170afc80a8c0f6600cd043683be4111e01fd0a5982b44295602cb016c82314118208ef03ee8015c0aea037d05c5802ec093601ba8034c576c00a207b300668581c13fa12af040f8433c0a1209d3030f83b4c0a9605490a27827fc0a32160a8028c576c28a607f100298105c067216070a7f80dec17ce0051003481bc4152203e30adb401a60c26086d077c8105c0aba037b0ac680d840f920899040c85854103e09fd05f384d44103a01f101b5827ac067209770715855dc1d6a0581035581bbc22420a93024d80554103500518b038576c28a607f100298105c06f60be702ae8563406c207c9047e821b41df208990a7f820642c2a081f04fe84d44103a01f1019c825dc1042144509aa80a8400d20e2b035882a4c1036005103ee82624195a136d024d81bcc017d0051820b80dec17ce06f1037d81ac40542091102ae856340076088f019c827f412a609770374822a41f6608c501ac8526c07e21147020a838240de600508034c207c288a0821020b80dec17ce055d0ac680d840f9208fd04fe84d44103a0339040c80f540fba160d003484d34021215750028c014429d103d58150807c41222037b0656815ec093615f7005f8082e08ba0199805c8560a017f09110b07401a6045a0229011a84d44103a082101508207c288a036103e4823f410da0ef9044c820641222036b001d8223c06f60417019c825740eb6095b03bd8310c0f32095304af825dc11520fb30462823ac11de103301ac8206c0656031f01f88580c228e0c23074e830a4051a0bfb05ff8521c10be11910497801a40826134d051680f540b25006983728583200a715db0a2981fc410da0ef90a7f820642c0e09fd04a98257c12ee08030b098014c0f6600cd04478000400d201f700f8820740a0a0495019d84d2c29aa02a902e084154017e030f048182d54007a15e0805fc24440f66088f00668184c13fa01a50abd84b7c0f9207dd044c800a42a8e020b0a2d401a629fe15db040c8581c28a607f104018584c00a607b300008244410da0ef90447803340c26095f0034806640aa20c870805802fc061e090302d18167c095a081d024a80cec0e1e07dd05c5801140db60e288387c0334007a0ea3036dc368c2a4a08c502ba412b610da0ef903d98223c019a095304af80a9c29560b4105aa8516c0fba02db06e7800a413120b2f072681f24166a03ab021c804961f5a05fc805fc581c03320c8702ab8154400d214ff0aed8206428a607f104018584c00a607b300008244410da0ef90447803340c2609fd04a98257c024a00bf040e8125406761131028384b7c0fba112f025683a8a0a0f0fb507d8853aa095b021d019d812540a0a16070309827f412a6086d04af825dc27ee0ccd04c9826540aea128b047784fc41f62021701858510403530b350adc402fe2bb6160704fe8584c00a607b300d28257c0332100b06438154400d214ff040c8514c0fe2080300008244410da0ef90447803340c2609770153802fc0fba12df04f0815fc0ad6056d02b281f2422660fad0014806a400aa0b350ab98129e043a08c5010b402fe2bb608030153804942c0e09fd0b098014c0f6601a504af8066420160c8702a8853fc1032145303f8800041222086d077c8223c019a061304bb83a8c29560ea9016580b1c191200bf096f827840afe056b02b6844cc2a8e01a90462855ca017f0819043683be4100607b300668000413fa01a5044783a8c00c603d104a98257c225e00bf09fb8264c0ae903d184888223c11de0b4704398551a017f0c8903d9821b41df2088f040183a8c03860087003c805f4018e0163015382064000200cd0309802fc1036028d01498071c11360899040b81f240872149e80e3c1ecc007a08190454827f4034a0911043683be4111e061303ad820540ef6079904a9825dc2a8e08e704758083c05a605f900e3810ec0872099503e4800a41cea1029086e804bc16de049b0a9e847b205a7056b09ca853f2038f003d040c822a4034a061303ad820540ef6079902fc816a40876043902c081f2402e601750014839d42052012f05b78320c029a0ade805fc1ecc1006003d04fe806941222086d077c8223c0c26075b040a81dec0f320977028382be42776089b0aa38231411ce08eb04778083c2a2a033d04b9806ec017a00bf00de812d4025e00ff04a584e7402ba01610801824cc0257093d05b7404962bb6160704fe8584c00a607b300d280664190e00690a2981fc429fe0819009580492034b0613047c823f40fba07c902b684b7a024b081d019d8129c095a095f08058321c0aa2080303d9800041222086d077c8223c019a061304fe806940fba12df05c5815bc0ad6056d07da80114102e113307d8804941c51) (ReplayFast.packedGroup 2 0x107008180bfc0446089705ec805d41292092702094013e2c0e0c8704fe8576c00a207b3011a8447c00c2022d01148208429fe08190132822a40542001b00fa851141222145303f88014c082e033903ad820540ef6086d077c81e6412ee0a93040d8580c07aa0109018c8264c06b2149b018f8013c116e0d9b044b8531c259602ff01118041c0206))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x160704fe8254c12ee0c87011a808a4045a0061088f8081407aa0a930084812cc29d60d8f00274042612ea010881eac0994115202a100fa8244411de0e81052383ecc2596) (ReplayFast.packedGroup 0 0x13e0672075b040a81dec0f32))))
def a1 : List (Nat × Nat) := [(13,0x3f81fa0f8064830013208703c81800b0036), (39,0x7f03f41f00ce06483001700b705a826410e08003f81e40ec07003481840bc05802b814009e04001b00c005e029007002000c005), (40,0xfd07c03241800a904c821c0f2058), (41,0xfd07c03241800b604c821c0f2058), (52,0x3f81fa0f8064830013208703c81c00b0037), (93,0x1f00c906002dc16a0a804c821c10007f03c81a00c205802b813c080037), (95,0xfe070033810007f03b01b80c205e02c013c08c03e), (132,0x3f81f00d6067032418e0b805b825810e08003f81e40ec05e028013c06c02f), (146,0x2000fd07d03b01d40e606e02f016a0a2), (149,0x7203681980c805a025810807402200f007002400a), (170,0x3f81f00df06d03381920b805b82bc12c08804381e40bc036), (204,0x7f03e01cc0d605f02e016e0a604b01e407e017), (210,0xff07e83c41a00c00380100062029), (212,0x3fc1fa0f106682d413c09904381f00c205d), (227,0xab053825c12c07f83f41f40f4078835819c0c906002d415c0a8053026410e08103e01d80e407003401900c205e02c015c0aa04001c00dc05e00c), (261,0x7f03e01cc0d605c02dc15e0a604b01e407e017), (361,0xfd07883b41800a803401700aa05002000c004c005), (432,0x9484001fa0f106a03001780b504f027010e07902e01600aa04402000a402800c), (437,0x1ae0c9053026411a087), (488,0x2300a803401840b005702780e006e03001780a4032005), (521,0x7b03901980c805a025810807402200f007002400a), (595,0x94838014206102f01700b0050), (643,0xff07e83c41da0e606b831818a0a204c8258108056), (903,0xff07c03801ae0c905a82a013208704001e40d006102f01600a003701800bc052008)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e902b58068e20160b7e80d0c184c12be15af054881264093e04a501f180fc407e6111107da8563c1f0d01958309827f40ada1127021c855ec201605b30ac0817f414020fa6805dc01842bb6160700298006c031214ff040c8514c0fe200510000821b41df207b30447852ac061e00ba80c4c55bc0fb900bb81538576c00a207b30066853fc103216070a2981fc400a6001b0000807c400c2041704bb80ce41526081b0027824440c26086d077c8223c12be14ab075183aa4060e02cb010e8052c058e0f75064480a4c051a0189005d8062e13c2057f022d84822031309fd04a9825dc0a0a049502ba85104118a09cd0adc8041e166a0216805dc070c010e0079010e805f40f66003d04fe80694009e081904888184c10da0ef9044781d6c102a077b03cc8254c01760581087081f24113200290a4e80b4c1b3a0551043683be413fa10e103e482264103201f104af853dc038e040b0206856aa017708a900f8824440106017300ba801fc121609470097802e4020a11ed00de82dbc032a08eb010b401862bb6145303f88014c082e0977019c82a4c10361607000d853fc1032005100008013c12220613043683be40f66088f03ad820540ef6079904fe8254c190e12d50118808d4045a0061059d81f74034a111f03e4822a4103a08990014807c400d2156302c0815e4017608c504cf83bdc093615a0805dc184c190e111104af83eb4082e033904fe825dc196e03590a4d855942b5e0a91024f80f8c07e20fb50abe401a603e20029044c822a400c2022d011482444111e095304bb800f4054e005d0af8806ac02fa0087075382c6c05660e7504628239c041e149b00d08068c29f2018900c58126c27360b6e8027c105c067209fd04a98257412b6097702848274c2a2214850707857e4294206d9036780c7c1bfa15fd0548825d42882004d828a856e200030613043683be40f66088f020b80ce413fa097709578207c219e00010a278142413a61511040b83b4c0a9214d90a4d857cc11360127028c810bc2a3a036104ba8391c070a14d5002b4006e10da15db077c801440f66088f002980ce428a607f10a7f820642c0e097704108013c046209130a348240c003601f5003480134103a0d8103ee822a4082a15db002682074092a05050b038514c0fe20053019c8013c003600690410853fc103201f5002881ecc1206146901188105c10da0ef904fe8254c12ee02fe8026c581c2bb6145303f88014c0672004f000d801a4104214ff040c8093c28d20913002881ecc0462041704bb80a8401760107002681f72020f01f50436826241b02037d018c8126c093215fb005f401a60dae1484800dc013c00a603390aed8514c0fe21607040f8006c0d7214848027c576c1042086d077c801440f66088f0a2981fc400a60417019c853fc1032160704fe825dc00d2001b04888511403ea004f040e81414092a0d810a6a81f74115208f9008380f54082b08ef006b8291c275e160481eac581c2bb6145303f88014c0672041700348006c009e081d0083801440f66097706c081f7411f2050504fe8125429aa08210a7f8206403ea1445043683be412a602ff8549832dc103608c504c982664139a14cd09fb832ec070a05d10a714041e092a050504fe8254c12ba095b04af825dc13a6061f0a428383c24ae14a1036c81b3c063e111f08988477c0aa205570a75814540a9e0b7f02968040e29a209bc8027c576c104214ff040c801a4003601f50a228244400a207b30a2981fc400a60417019c8581c13fa095304368256c12ee02a1002781f74131209e106c080df40632049b024c8560c08a6045d008380f54017e1421053781294020614ff0aed820641042049b000d807d4288a02a1005f8096c04be0911002881ecc28a607f100298105c0672081503cc821b412ba095b04bb82a4c196e081b04628393c2a820f3109938236c05fe02db017783a741e8e05e7014982acc177215a7079340f5612b609530a7f8576c2c0e0053019c8514c0fe20417002881ecc00d2001b041080a84009e07dd04c48278412ee086d01be80c6409360d81024c8560c08ba0107022c8114c288a081904fe825740a1209d3030f852141c1e0c990a6c855840db2031f02a7855d41596142105bf837d40213056b0aaf4041e1042081900fa8511413fa0977064384eb4017e09d30707837a42331004f80348006c288a14ff0aed8206412220821002881ecc00a603390a2981fc4115208f9002780f54009b004d0081c23bc01ae0ad08026c576c28a607f1002980ce400a20821000d853fc103209110a22822a40f6608f901ea80a8403ea086d077c8223c082e075b040a81dec0f32097705498206c02060fb30462815d402120d8f0aed8514c0fe2097700298105c0672086d077c801440f66088f000d85114104214ff040c82444115208f901ea81e640ef6081503ad82a4c1036010307d98231406b2031f0a4d815d42c0e09fd020a801320207091101328580c115202a100fa822dc1b3608970a6382b7405fe02db01118041c0206012f05ec83a741e8e017504a180bf605260b6e8026c2064104209110a22807d405420109043680c64130e02650b01823e411520ef90447825740eb6095b03bd8310c102a0f9503cc827f412a6095f07d9839041856085b06008300c1f2e0c0906068305c13760c210081837442aea0a490a748119c1dba02fd017f801342b060b2f06238154422cd0415840d81ecc11f2082101508206403ea14450488821b41df2088f019c8254c12da03850a708537c0f92041507d98228429c5041584108206404ca14e900818041c288a0911040d8580c115202a100fa8105c0eb6081503bd83be40f3208c504758526c1e3a0a69040b83c9c03ce13eb0a548372c04320293014682f64025e021f05b7825141a4903d58150821b41df207b30447825dc0a1209d30a428536411de0cd30a2d8081610ea0c5e8027c576c00a207b3047c853fc103208a9041080a8400d2001b00fa851141222086d077c8223c28a607f100298105c009d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1ab8000807c4082e0977019c82a4c1036004f0309821b41df209fd04ae8257c035607c90893810e4032a100b0acb8141414ee14cd01958533a035701f1020b825dc06720a93040d81ecc031208f90027824440c26086d077c8223c13fa095304af8226400520fb30462832dc06b2149b00d0825d4070a0cdd010e853ec18a20b2f040b853e4166a) (ReplayFast.packedGroup 1 0x70e0d0e12cd025f815142afe04bb051c8117c056e0665031e819542b56068d02048191c0c4d))))
def a2 : List (Nat × Nat) := [(0,0x3fc1fa0f1064830016e0b5054026410e079030016009e040), (13,0xfe07e83e01920c004c821c0f2058), (38,0x1fe0fd078838419a0b504f026410e07c), (39,0x1fe0fd07883841920b705a826410e061), (48,0x1fa0f8064830013208703c81a40b0018), (52,0x3e01d00e006a034019c0c905c02d415c0a804c825810e07903481840b005702a813c08403701800bc05a0290110048014005), (93,0x3f41f00c9060026410e07902c015c06e018), (129,0x1fa0fb07303901b40a204f027012408a), (131,0x16007e83801ba06102f01600a0020), (132,0x3f41e20ed056027011a087), (196,0x3fc1e20c005b821c08002e), (197,0x2000ff07e83c41920b705782880fc070), (202,0x1fe0fd07883581a80c905b82d415a0a204901c00ae055), (208,0x3fc1fa0f106c83241700b705a829812c095044021c0e0036), (209,0x4001fe0fd07883b01d20dc06482d414407c), (213,0x7f83f41e20c906002dc16a0a804c821c10007903801a00b0057027810006c018), (225,0x8003fc1fc0fd07e03ec1f00f607a03c01de0ee07603ac1d40e907383981c80e307103801b80db06d035c1ac0d406983481980cb06502f010007f83f41f40f807903c41dc0ec07583981c80e006d03641ac0d4068033819a0c906202dc16a0a7052028813209204602040fc07903801a00bc05802b8154098034), (258,0xbc81400600250100038010005), (382,0xf207503901a80cc05a02a810807402200f007002400a)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x95d04ad8257c12ee005106f582a641982000903e2825c412d60f5d07f9815ac00d207af00668223c11fa002905268516a00d3056b0310827b413fa055d05f383ad4019a0a4d0af74014628a614ff0aed8581c0002001b082682004060e07ef015381fdc0c4209ed04e88108c084e15c7044780144046209030af68516c08ee00290030c10cc0f8900518a29800042b8e088f02138108c29fe15db0b038006c209a0801018381fbc054e07f704888188413da09d104fe8254c12ee00510a5581f642ac20061056882304295e145b06e7800a4006a07c50219815b428020df48030c0004084e14530a7f8576c2c0e001b0183841340fde0b41016d80c0c2b8e088f0211852ac0fb202a703fb807c41222062104f68274413fa050900308230411fa0b3103e282cd40866056d02a7811dc0b52141f05b34018612ee160704fe8000413a215db08268514c29fe001b0ae38223c084614ab03ec85584084e02a703fb8188413da09530a2d82d5404ba0029001a8373c2b7607c506fa810cc00a70df9023b4014628a600010ae38109c084614ff0aed8581c0036104d040080c1c054e07f700f8824440c4209ed04e8827f412a609770643808d416760e2d0a0483ad4223e15bb03e2850840ff211330a21823f40052049b0afb857c4016a00be8004c413413a20a9905ae80d64086a07f9000480cba0037104d03fb81fcc0f2a077703aa8188413da09d104fe8254c10da095d04ad8257c12ee07fd0a12834241686050909c881fe41da605490286854e415620e770002800241af60c410612830ac10b60c1f0800826dc2a9500018b03827f42bb614ff0a29821b412ba095b04af825dc10320ef903f88014c06720417002881ecc00360613000082444009e018904548018400d2081d07e781414092a05c9029d814dc03ee14d50a9b81ecc11f206b9001e8052a00d315db002881ecc00c200d70b03853fc1032145303f88014c003600010477806241152004f0488821b41df2088f020b80ce412ee01f10034802ec0462030f012a83844157a152b010d8088c00470b890011402ee0f6600d704778062411f208190454824440c26086d077c8223c12be00bb00a580e14152203e30abd81f24032b0899001482c72029707b3006b823bc111e09fd06d18015c0616021d058d8085c1142089b044c82cd4102e07c907e682a1c08fa09e7021c83e92017707b300c4823e4103208a90309821b41df2088f04fe82cec2ac607c902c08226400520b1b077b80174093603850ad7401a629fe15db040c8581c28a607f10029801440036000100f881ecc00c200d704778062411f208a904888184c10da0ef90447827f40d6e02a700098018c1676006903e48126c1132153a8031c23e41ade006301e8401a600a600610aed8581c00360189035a801440f6608f90a2981fc429fe081900008013c0c260417019c81d6c102a077b043683be40f3209fd04bb8321c1676141b03e4801a4103500618aed801440f66160700298006c031208f90a2981fc429fe081900008013c12220613043683be4111e0417019c827f412ba095b04af825dc1526081b0030802ec103a0fcf0aff814140aea0a770a66814ec0a6e01f7006682314139e032b05c28393c0e1e154706fe810bc061e08990acb81f22017715db0a2981fc400a6041704bb80ce41526081b0a7f820642c0e001b00c4822a400a200010027824440c26095f00f8802ec0296030f012a8065412ea049b024c82a4416ae0add01f18088c118a0fb5059780d64166a01e901f98564a032b014b005d853fc2bb608190b038514c0fe2005300288006c000201f1020b825dc06720a93040d821b41df2095f00ca80c641522151d04c98261c07c603590a4d806840b3e059902b2815a41f6a0fa307b54068612ba095b018f837f407de03f301878013c0c2609fd04bb8562c0bf2059d0a7c8533a032b15db0b03853fc1032145303f88014c00a2001b00008052c061e01f100308105c12ee0339054981ecc031208f900278244410da0ef904478254c12be096d01c280654034208c509f48384410ea0059810e801620343081b030981ecc111e09fd04bb8526c0342081702b583c740f920029066e80874165e0b3500f482dfc11320c510805853e20343088f00f384fac043202ad06d04065600a603850aed8581c29fe08190a2981fc400a2001b00008052c061e01f100308105c12ee033905498206c0f660189047c8013c10da0ef904a985384032a08c504cc8538a032b15db0a2981fc412a6005103d98581c00a6001b00c4823e410da0ef9020b825dc06720a93040d80e1400c214ff040c80004009e01f100a580c3c29c214df03e4810e413ce056d04b6824440c26088f04fe8257c06b2149b056c8369c063e14cb040b8228403ce13eb010c83224044a0c4f0ac3817e429ae10ab02d64052e017600610aed8581c29fe08190a2981fc400a60051000d800040c260417019c8257412b6095f04bb806ac0616014b0282812540b9205750ad8856bc19360e4f028180e0c09aa0fb50ae14052e017614ff0aed820642c0e145303f88014c00a2001b0000807c4082e0977019c82a4c103601c303d98062411f208a90488821b41df2088f04ae8257c032a07c9044c806842b5e014b01be819120387069102e681a4a03430613020b80ce413fa095f04ba8126c09320a9101f183ed4034208c504cf82f6c1ded01a1820b80ce412ee0cb700d080d62029715db002881ecc10da0ef904af825742c0e145303f88014c0036041704bb80ce41526081b00ca81f2400520631044c819040cea14ff040c8000400c200bb00d580c2c0d320307034d81a240c9a01f1033f819cc0c5e0189047c822a4009e068304888184c0d42088f031c819440c5a09fd07928195c0cda064904a983c8c0d2a06770330856bc070a0383031a833740596014b058d83dd4118a020f0331832dc2936067b0169818ac18a2139d0093853e40cba0669040b8155c20160d29034b82dfc0a220fa703378560425160f8707d48266c0385) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4990895808620177104d03bb825741882001b040080c1c0fde02a703fb807c41222079504af853cc17fa0c2d04f68274412a6086d04bb8108c26aa0a99066082a24086a141f0a5f802fc118208e7047582c84093610c9022580c640fb20dcf0a744014628a614ff0aed8581c0002001b082682004060e07ef015381fdc0c4209ed04e8827f412a6) (ReplayFast.packedGroup 0 0x17f15bb0a10815a40ff207f50a218079c0936))))
def a3 : List (Nat × Nat) := [(0,0x7e83e01920c004c821c0f2058), (4,0xfd078830417009904b024811008402000d0030005), (13,0x7e83c419c0c9060826410e06002b8100068018), (17,0x5382300ce03b81b80b0057028013c07002000c805001c008), (40,0x7f03f41f00c905b026410e07902c015c030005), (41,0x2000f107783a41820bc05c82c015e0ad052028008002c), (44,0xb082a00d00300148098048008), (48,0x1fa0c105e82d006802c), (49,0x5401a00c205802b813c07003701780a4032005), (52,0x1fc0fd07c03c419a0c906082fc1700b605482980fe079030816009e037), (93,0xad20fe07e83c419c0c906082d815209904b021c0f205802b8100068018), (95,0x38184001fa0f107783b41d40e806a034019c0cc06482d01600a804c822010e08404001fc0f207003481980c806102f01600a004f02400d0052018), (202,0x2a00d005001c00c005a0290100038010005), (225,0x7dc1fe0b7)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x95f0a158086423fa07f303ca81ddc12ba086d03aa8256c1af60c4107ce8217c084e11e901538254c0106030b00f581f140426025d045a822ec02fe0435010b83d74063213f7018d8126c0ad60e49080c816a4094a07f902c080d5c1c3a01730197803fc020a01c9000283622042f077704ae8310429e60bfd03ca8257c130e0cc706158216c183e14f504678234c2191017f84548257c13da11fd0a15824440c4209fd023b8451408a207f5010b816a40bea058100bf4085e0c4209ed023b811441152091102b2815a4285e07f900f38085c05b6021f0163801fc1c2e02930131830e204bb003d047c81e5410b20c2905fd830740fe60057004383a9c1cea14f506108307c1f36085b0604830ac181a0c2504d6826cc1b2d02138a298581c2bb60001082681f140616095f04f6847f4285615c702138108c29fe07f704888188413a209fd04a98257412b609770284850cc21da021308a2850442b3a07f50a1780b1c113e0f770a018428c288101eb801e823e4115209110310827b40866056d08708088c08ee05f502c0842e41176045100bfc2cd400fe021f010b4020e2b8e003d047c822a412be09ed0a158109c0846104d03f981e540eee075503108274413fa086d04ae8256c168214ab016580b3405b610a3002d82b9c0a1214330876856ec08ee054f02ab811440c12128b070b801fc21c2093101318531200cb095f0a1581fcc0f2a077704ae821b40eaa095b06bd831041f3a085f03fb827f412a60977064384b54046a0229011682cec16c20e2d0702850241f8a0eb50ad081f641cda07c502b4816041872093103fa8126c1152003d003284a3c02fe008280f4c514c000209770aed8581c00a200b50ae38109c0846104d03f7853fc0fee001b00f8824440c4209ed04e88223c03c601e90187852ac03d607d90a1983c1a03d314530a7f8581c000209d10aed8413413da062103fb8006c122201f103f78014412ee00b502118109c2b8e01e3044780a9c13fa095f0a15807a403d6030b010c8088c0f8a0899047e800a400aa02cb00b1805f400f20087016380a340fb2003d0aa38083c04b9028d8310827b412a6095b0a13409760fee08a903e28226413da11e90488825740eaa095b03bb8310c0f2a062104fe821b412be0e750a7a8307c10b60c2b072180894086e0b4900398261c190a031902d48126c1b85022584af827b423fa142b0310827f408ee11450ace811440fea1007003f81fe40b0201270889816a20447062104f6810cc21c20f07023b816040fb2045104548086e11f2003d059283a8a0433062104f68254c12b6095f08978369c25be0f0702b5815b41fe501eb848882d041f9614ab0165823040fb21435002b407a628a614ff0b038000413a215db0826827b40c4207f7000d8244403e207ef0028825dc016a042302138571c03c6088f01538257412b605090a1982ac421da0f07023b82f040fb20acf047c852ac1d5203210109845142ad901e3844781fdc13fa095304bb8321c25aa0231011a82cec1c5a140903ec839b42b4207c502c0822a4007a049b001483aea017f017d002e402d613a209ed08f4841340f2a095f0a7982ff4185a077703aa8254c10da095d04ad82cfc1532000905ae80d64089e043506bd81fe4065e151706208001418560069858f8216c11a614f5060f401462c0e15db00008413428a607ef0a7f81fdc003601f1048881e5412be14f305fe830b40fe6077703aa8188413da09d104fe821b412ba095b040080c1c00a20d7b062083e7410be00b5019d825c412d6033307ae801a40f5e00bf006682d0405b601010ae882cc40a120b3502a7854e4137609b300dfc331c1856085b060f806ee209614f48080c21640f2a14f305fe830b40fe608e705908309c136209b3005dc30ac20020c1f042d401a628a616070aed80004209a080103f7853fc0fee09ed04e88256c0aba0423052b82a6419820069070d402d62c0e15db00008413428a6079504af81ddc12ba086d03aa8256c00a20d7b06208216418520bfb060e81fcc1f3a085f0a7f8006c1002030703f781fdc03e2062104f682744017607af0066802fc016a024f0af7855d408ee01010216810d4184214f507cd8307c1812085b0606830ac1ff901ab87fd83092016b09770b03827f4000209d10aed8413428a614ff000d82004060e07f700f881fbc054e086d03aa8256c00a20d7b005d81ebc019a09ed03108257c0fe6079503bb8257418820f9d042f802fc16820303069581f642ac20989016d80b6405ae02cb04888254c03c60ad1057382cbc115e08c10473823ac00aa005706e78010c063213f700d58126c0f8a01bb00df805cc005600b5048f8096c05de0b73016f8296203c709770b03827f4000209d10aed8413428a614ff000d82004060e07f700f881fbc054e086d03aa8256c00a20d7b005d81ebc019a09ed03108257c0fe6079503bb8257418820f9d042f802fc16820303069581f642ac20989016d8244412a60ab104df8078c26ba01a102ab8230411fa0b3100a581f1203c7050904bb8581c13fa000104e88576c209a14530a7f8006c1002030703fb807c40fde02a7043681d5412b6005106bd802ec0f5e00cd04f68188412be07f303ca81ddc12ba0c4107ce8217c017e0b410181834ac0fb2156104508262405b202d706398244412a6031909fb8126c0932135b00df8155c094201ab0a01815ac0a2a05a902a7850840aee141305b380bcc02f60f8700808253c1286092700e3c179405c101ab8310827b408660df5023b85084283e157480d0c142412ee160704fe8000413a2156104508262428a614ff0aed8413413da062104af81fcc0f2a077704ae821b40eaa095b06bd831041f3a085f005f81ebc019a030703fb8244412a6097506e784d7416aa0557045d843bc16620b3502a78052c0636056b0654816a40ff20b6700f58078c1e59014b8310827b413fa043302b684fb4280a07f4805fc1ebc060e07f70488827f412a609770643808c4046a02290116838b4149a0e050a0483ad4017d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1f104888188413da09fd04ae8256c12be025505ab852ac04ee049b057383214297a1433087681d3c020b100b02fa4001600a216070aed80004209a09fd0a29803fc000a07d8807fc188425be056d01464001628a6000104bb8576c2c0e0051005a8571c209a07ef001e823e429fe07f704548274413da0621000d8244403e2042300f48019413fa) (ReplayFast.packedGroup 1 0x7a6168202d7016d80b74039207d904c4815fc1e0e11f50a1982b9c16a901c981878240c0462))))
def a4 : List (Nat × Nat) := [(2,0x7e83e01920b604c825810e07903801600ae018), (40,0x3f81fa0f806482d813208703c81600ae018), (50,0x2000ff07e83c419c0c905a02c01500a004c821c0f207003481780a003701a00a4030004), (52,0x5e72df164c1740b404f027006801c), (65,0x1fe0fd07c03c41920c105c82b813208704001e40e0068030815c09e04001b80d005e018), (90,0x7f83f41e20c105c026412c0880438100068018), (93,0x2de83681740b40510108068022), (95,0xa782a00700300148098048008), (127,0x1fe0fd07883401820af04c821c0e0040), (128,0x164c1680a204f0184068021), (130,0x4001fe0fd07883b01d20dc06482f014407c), (165,0x3f41e20e406483041680ad051028011c08803801840ba034), (191,0x70307f83f41f00f107003241820bc05a02b814008703e01e40ec07003401840bc058027810007003401800bc04c020), (208,0x5f82c00fd07c03841920af054029c13809904381fc0f207603801840bc05801b80c0030004), (213,0x6c72de164c13e09c), (221,0xc4a5be2c982e813c09c), (223,0x5be2c982e81680a204f0270068022), (227,0x17a07e83cc0f807b03901a80b403a), (228,0x2e01600a703fc1fa0f807883381920c1054026410e07903881840ae04f02000dc05e029), (241,0x2000ff07e83c419c0c905a02c01500a004c821c0f206902f014007003701a00a4030005), (244,0x7f83f41f00f106703241820b405802a014009904382000f207603881a00c205802b813c08003801b80d0060029), (245,0xff07e83e81e20d006082d015c0ad054028010e07c03c81c00d006102f016009e04001b80d005e029), (265,0x1fe0fd07c03841920b9056026410e08103c81d80e0068030816005e018), (267,0x15a41740b404e023c10e034), (268,0x1fe0fd07883981a00c105b02a014e0a004381c0080029), (269,0x2b815007903701a007c03701780a401c008), (273,0x1fe0fd07883401820b405682a014007903801a009e04001b80d0052008), (274,0x14c09703fc1fa0f106483041780b4057028010e07c03a81c00b805002000d006002f0130038018005), (302,0x59305d02d015c0a805101a00c205001c00dc06802f01680a401c008)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x630226815fc0e1a071107f68402c223d0063800d8514c29fe16070aed80004209a07f7012a825dc000a07fb04e8833642b8e07ef001e822a41206095b04ae827f413da0013001d80c3c0a0a04950a6a8109c084611e9019d81d540c420063027e852d40b960b5b05aa80b341b4a007f010b81144174d0063801e824440a6e053b05a4811dc08a20ba5010f8021c1fce08bb05ca4006e12ee16070aed80004209a1453000281fec0a0a049504fe8274419b215c70a6a8109c08461021019d8004c1612095b04ae827b4007611e903f78188412a6086d04af850ac23fa00ff0ae4808640fb205570666823e4007a128b07d88135414760b4904de8270c0bfa05f702b580c2c1b7611df085182d3a002716070aed80004209a145303f7800140ff6033b024a8141429fe07f704fe8254c12ba095b04bb820040546006300678006c122606d101828447c1e420551064381ebc268a001300fb823bc0dae0abc800dc581c2bb6000108268514c0fde00630067820040546000503fd80cec092a05050a7f81fdc13a209fd04a9821b412ba095b04af825dc003607af044885354002609110477807d4060e0abd065281b3c060602db088f834ac1662055703ec826241716014b06e781f1411fa0b548031c581c2bb6000108268514c0fde08010151800140ff6033b024a8141429fe07f70310827b413a209fd04a9821b412ba095b04bb833642042042302138571c29aa00130488807d4060e02c5018180b2c1a5607d90ab082e2c137e0dcf00318240c2bda0057023b822ec21de043307f982af419520fd88031c254c2c0e15db00008413428a6000503fd812540676086d05c58373c13a2102104bb827f42ac209bf066c8109c0a0a15c70a6a80a8c12b6095d0a7f81fdc08460013018380b1405b602cb0181807d41222005103e2823f419ba005700d0822ec157900518310827b40866056d06fb811da002705050310827b4209a09d104fe825dc0ffa0d090a27835e4288207d908778003e11520009847c83b32000b14530a7f8581c2bb60001082681fdc0c4209ed04e8827f412ba09770002800242b360bd1020c8035c10020cc10a73835b403fa02a1018381124122207d905f58099409360e810aba8142429a9000980028514c29fe16070aed80004209a07f704f68274413fa095304ae8256c12be097703f780a9c019e00130004800ec122201f104778003c061e06d7036a82af4264e0c87011882e1c2b8e07af09058288c1bd606a901ba4003e209a07f704ad8257413fa09ed001d8244413a211e900098033c054e077703aa821b412be00ff03ec822a4001e07af04488014400c6022306bd81f1404ba0c408028c23bc122209fd04a9825dc190e02350a188447c2852141b0a1680c2c264d003b8a1281ff2001f104d03fb827f401fe07d904548188413da09d104a98257412b6095f04bb815740846144b089383ad41b9a0a990a7381f140fea0ff300f8823bc113e08f707ae83c3412de11770ad040026000a16070aed80004209a145303f78004c019e02a70a7f81fdc0c4209ed04e88254c12b6095f0400807f40012030501278003c0f5e0891053f808c4120607d90aba82d541312141f06e7811dc07c203d90219810b4146a06b301da4003e209a080103f7827b413a2095304ae8256c12be055d021181ac41bd60cc1099d82f9c191e10670a0f852940fb100098a29853fc2c0e15db0000841340fee080100fe800140fde0013006780a9c0fe6079503bb81d540c4209ed04e8827f410da095f04bb80024122208ef01838006c0f5e0891053f81f6413121561001d82b44267e0cfd028481b4c001e02cb016c80b6c2b2201bd05988155c032e08df00a582e4c175a07c4801dc244413fa095304bb8321c046a0eb50a218447c264e05090ac84006e0c4209ed04e8827f412a6095d04ad8257c12ee055d021183ad41bd60a99066082cac1fe6141f0ab083d74130e04648004c41340fde00cf0310827b413a209fd04ae8256c12ee07fd0a738513c2b8a156902848571c1da605490448814341a7a07d90ab0836a40866155e8002c514c29fe16070aed80004209a07f703bb81d540c4209ed04e88254c10da095d04ad8257c12ee001b04888001406720bd1020c8200419820d6d000482a24060e0449022381f641af60265062080404297d00058a29853fc2bb6160700008006c209a07f704f68257c0fde00510002825cc12e2096b003280c3c007607af0066808c4168202d7016d80b7403920f5303ec400ee13da104d04e8827f412ee055d021182f9c14ae06fb0259837ac00760e3c8032c25740002160704f68256c13fa095f0002825ac1eba08a10199825c413a215db0028847a4209a145303f780a9c29fe07f7000d807c4122207f303ca81ddc0eaa062104a9821b423fa00ff03ec822a4016a07af0066823e4007a006500f1835ec18820f9d00808217c03d207c5004180c2c02fe043505a483fcc198e051102b583924185605a902ab8216c2b3e0c1f0163853d4059a0e7480bfc0c2c2c0e15db00008413428a609fd007f81f6429fe07f704e882a640426017e8041c257c28a616070aed80004209a14ff000d800140666077704ae821b40eaa095b04e881fdc0fde02a70028827b413fa096b07ae8228401fe0971005a81884122201f100328078c1af60c41008081ebc019a07d9019d8020c2ba21433054c407a628a614ff0b038000413a215db0826827b40c4207f7000d8244403e207ef00288256c000a097104ae827f412be096b07ae802d400ca07af007f81f6423fa0deb00f580c2c010501e383ec81ebc007a08f90066822a413da11e90488825740eaa095b03bb8310c0f2a09fd04af8223c16aa0057011183aa42a8e02cb00b18021c0f8a020f0163839d4044a14f5021a8307c199e0e408032c1ebc019a01e30032402d60c4209ed04e88157408460a57075a8386c1531000580288581c2bb6000108268514c0fde02a70a7f8006c0fee09ed04e8825dc016a042302138571c000a0231048180c3c03d1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x86d04af803fc2b9207d902ae8321c115207af0448823e40446154703e28226404ba0d7c800dc581c2bb6000108268514c000a07fb028280cec092a001305848188413da09d104a98257412b61021000d8018c0fb2044d02bf83c1c249e043505a4837f409a20fed035280cba00c7001b00098581c2bb6000108268514c000a07fb0310827f412be) (ReplayFast.packedGroup 0 0x6380678244413a211e903fd81ddc0eaa))))
def a5 : List (Nat × Nat) := [(2,0x7e83e019209904381e40b0057), (4,0x2b815007f034013c07003701780a401c008), (7,0x15c0a803f81a009e03801b80bc052008), (9,0xfe07e83e01920b604c821c0f2058), (13,0xfd07c032416c09904381e40b0018), (29,0xff07e83401920c105a02c01320920450180080034), (40,0x1fa0f1068030415e0ad05382800e0040), (49,0x1fe0fd07883401920c105a02c0132092045021c0f2070030815809e04001b80d0040019)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaf108ee808fc113e048708c0809d20cf7067d059a819ea0d63061504e9814ac23e606af82308493a0d5700d3001e803c42922005a8354c0c4c0d4a07e103f38479428c906a5818983f4c01e20833070081a8605061464834dc1e4c12b214f1061681f7c12ae09550aa7826f20d33105f040881fac0d27088b0a4941a360a5604fb072c41a2601e20047076483802002300170008852120a730e5503d5405a606120be880b3c27840aba0304808bc20d4118608b70452823fc105207a5060981fa4213e10d90a2a805a423a5006d80438046c0afa08ff030981fa4114600f1086c80454022e0085018880c2400da0b1b00b384624132a11fd090341416018e120f03328203c008205390282815f4111600d30309827f412ee08c50457855440686033700f18316c0d06098f01498437c12c60cc28341c203c0fd2106f00788172e0b9600bc833bc25dc0a0a0be28339c0c34173900c983f4800fc1146088b0069823fc101e10e900788048c018e00c90334c045c010a006b8035801720ccb065103de40f8e0fa6036f01f1419860aba09eb075a4197612ae095507be8243c0aed050981918274c0a1209770a428195e14ca1232832ac20f4121e08328328c157403d10649895a81eaa0c8b12b501ea41906117e090104b280c9c12c20409093b80f52096f055d04fe8259c12ca04b709708298a0c7b0ce9002b8015400860d0c831ac227c121e0b288318c2c3c13fa0e9f009985102024f089f0447800a4024e0ddc8313c27ac083e02e28072c23a401ca0c9e8304c214c04e602710a32817d4190a07d303f4810e4242209950719417b612ae095504de837f41cb205ed0593417d610a602710a32832140fa605e7821c8173613b60e3282e4c336c2061037f844580dfc18b60dde82e0c255c12aa09bd083b841d20b670853013885194190a0cb90a2f4166610a602710a328321424a1059380988222c00820ec306c2415ee0f420f6706028217417fa0c2d041384c320af3095704aa821ac12b2077903ac855c41af9057784ab8255410d6095902b5c1dfc0eba154906be40a861226024f0150837220ad3097702828330a0acb094104a180bca0a9707c9029dc15b413ce0222829bc15ac13fa055d05c1838aa0a3307d702b68140e13ce0e32827ec1b3c02fd02a783e081574054d04d5848c825dc24820e990a244130e1bbe0411020d8015c097f0d630671412ee12ee0323020b8383a0967095704aa8256412c2031d04d28263406c104ad8294829aa095709e10252c38b4093f057b09584079e08fe048503fa8079c0ff1047d84428220417550477843d821fc1755046783d580dbc08bd0465883f827f41eb6087f0442825a408fe0963063181ed4113e07ab022fc10e424d9026b8643809ac28420a6e8228c25dc05fe07af01918383a089f14210128838aa089701f500fc82c3c0893048d02674111e022a0113007d838fa086b097703578389a043302cb016b80862084f0f7f01328105602fa01748206c24040fb2040b807c83dfc04ca108c8204c255c12aa09fd02b68279c1a7e0edf09d1847fa07e70977020d836fa07e3088b062d83da207df0b7d06bf80f8a07cf08a30ab540f8e0fa603df82b68279c08720ce681eac1f2c121e07cc81acc20ec121e0830818bc21ac12ee035501ac812ac1332031681e8c20cc107a047f04c181454098204c3025a40e0e05fe032304b280dd40fb1037d81198465206eb09dd065540d862a9609bc81a0c30f41b4a032f86b18015a065709fb06ae81fd2063f097704d3826a41c1d030f81a082f92061709770282829da03e701f500f984f2a060f041707a4835241a6d02c585d480b12060b0369079d40bfe0836041703d740bc6151a02e7820d82f1205c70977082384124056502df84bb81ef40f6a05090964404ce02660497058a40b6e13c2053102c180b4e131e0d4c811ac2b5c064609d30284821ac1df2080303be825dc290a035104e48005c083e034503d9808d424b102cd895a81f1a058f0e95054682bac083e0e70815bc1fdc1d3207fa8159c25dc208e0e0f04d383e12055b001106f94083e0ffa00f501848083c255602f905d181f12054f01e903e040a4e13c20d908146c201c04c7051509464097611fe090104638530c0f5e022582b68088e08720e32810fc2024114a0807048781ec4120207970402822dc11ca08e906118309c1856085b0600830c41f360c0906068305c029a016100c3c058c030e0219802b8222402f102138487844320293012d00a44023e054600f500658255c12aa09590184827f412ee107f0a2881e3c0ee207bd071d8142413a6061f0913801940a96054904e48005c1ad60d31064c803041bca07b7095280bbc11b214d104a880f9c1112025b01738023c02f202e300a680b82041f030904fe81ff40f5e050904e98187c1c56054b0a10807c61a6212a480f5c1ec403d309eb084e4078e01960041000b83792039308a508f5406f611d208e5007a85304296e00c306e98529c05e101a184fe825dc161a13c304e98432c151a09eb05644065e12ee050907bd805fa0027097700098211c0a1209d30948812bc262e130080bfc25dc0a120e6680a5c1fb4212208428080c3a3407bd00d784ab82554137a0c9906a14033e25e6080c8066c1eec108a036900f3802d616fa08328041c267c13a6109d03de4019606460977028484c0406a212f3020f81eea00c703110127800ee03ea12a48009c211c252208448002c1e342161000184bb8256c12ba14530a7f8576c2c0e09fd000082744209a09ed031081fdc000a07fb028281254067600130acd82f4408320cb109fc8360401ae14d504008330429ce043503ec807d4060e026502248111c16320e87092b8006e054a0cba8009c581c2bb6000108268514c000a07fb024a8141429fe07f70310827b413fa095d04ad8257c12ee07ef0009800ec1222001b0067823bc00c606dd036880c3c0dae111f07908321c2016059d03d7854941fda0d6f022681f6200c7095b04ae827f4209a09ed001d823bc00c5) (ReplayFast.packedGroup 4 0x339000f800940d9601d101ad81c3c0d5b097704e8827b41592041907ab83e142bae0847085b821340d5a0f730194844c422ae07fd035d81c461bb611188374c1bc41dde014304648142c12ee0913048b81ba40d9601d100eb82d9415c604b5038681c3e2ba615be8386c4d1c108d06f187778050c119209d10285825dc12aa0957037881bcc13da062103868075c03960caf0532832f412ce09610a2782d0c096a0f5d0262819520e1b06f103798188413da095704aa8232413a2050b0377842d4289e0b4307698152406b2050d069b81bee085a12c68377c274412ee084703778074420e506f38285825dc27de084900eb8072c195e084e8378c232413a20977048b81ba403a201d703778188c1a12144f041841bbe0832084d07bc8211a0dd30977028584fe41192091d048b81ba4161a0eab057841ba6122e0913048e8142c12ee0caf00a18232413a2107303748188c289e0b4301e88072c106106e9865e8211a0dcb05510ad641b76019608fb0926405ae11f6016b099641b6e19ca078e8134c0c8c083e0cd080f7c229403de014d07a8805d4026a0269091484a620db3089f044e838c20daf00cb03dc841440dae109d0452803c404aa004704ee8424a0daf07b903f282774213906d5882f80da406de07bf03ea8222c00820f688369c238403ca122e8368c25f412f20ee88367c2a2c07b60e4d02c58373c071106b9879582b541f0a097904bd8293a0d6f09a704d582ce20d6b1339058741ace1622))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x51703a1827b40d8e130f098a41d0e13a206f10377827ec1a12041902858188c0a92051704aa8255c0a1a0b1905b581f3c289e083107e081d8420a20905018881ba40e8608ed06cf80744108a0f19094b8498c1075074384e881bc40dde09fb06848188c289e0831020c8142c0a92051704aa8255c0a1a0b1905b581f3c047e089f018881ba412ee0caf053280d4c19d6084504b380cd40ff201cf025782d2401ba037d023c840bc13d2002703dc41bc613a2050b04bb8076c039a01d3065784fe414ca0845019282c520dd308c9020c827440a160977077781bc40dd206f304f681d0c03ae13f9080841d0e12ee08c904e881ba40de609ed056481bc41dde0143045f822e40832050b07ab83e1427f2) (ReplayFast.packedGroup 0 0x3a1c1bbc13f6062305a1815240a1a))))
def a6 : List (Nat × Nat) := [(0,0x3f41f00c904c821c0f2058), (2,0x1fc0a204502180fc006), (8,0x3841920b504c80dc02e007), (9,0x3f81fa0f807403501a00c9060026410a0800300150090018), (13,0xfe07003601ae0ce063027812c07f03c81dc0ac04f), (29,0x2fc0fe04001fc0f206e030813c082037), (49,0x17e07f01fc0f2071030813c082037), (50,0x3f41f00e106b03401920c005a82801320850400180050018), (53,0x2500a801e80e006002d01580a404c008), (54,0x12907f83f41e20e006b833c1920c005702880f206002080e006e02d0130080010007), (65,0x3a016a0a104c82140c0028), (71,0x2fc14e09b03f81fa0f807883981c80c906002d816a0a804c82140fe079030014008203d01b80d0050018), (90,0x6b032414809404402140ac04c), (100,0xe006002d815c0a803c81800ae04101680a4040007), (102,0x3581a80c905a825011008503081740ac028), (103,0x1c20df06b032416c09904a021406c018), (107,0xfd07083681780ba05a828013c085), (114,0xa0030010004101b80c005a01d), (128,0x1dc0be05782a814c02e), (139,0xafa14c09703801980ae05101800aa04f02381100820370168098042007), (147,0x2a010806802a813407003001680a4028005), (153,0x1920c7043021009e047), (164,0x14803401600a004f0248110010007), (165,0xb703f80fc06f035019809c02e), (179,0xf106482e016e0b505782a4110085), (180,0xa003000fe07902080e005e020), (181,0x6002b80f206102f813c09604101f00e005e026), (191,0x1c20c905c0264128018), (195,0x29a0ce05401a00bc05002781280700300148038010007), (203,0xe807083401920b804c8214090018), (208,0x1fa0f1064826410c08403c81a40c0018), (222,0x1bb8afa0fe06002d815c0a204001fc0ec06e02101040700370178098044021), (228,0x2d810c07902b813c07c03801b8098010007), (241,0x13605b025c0fe07902080dc052007), (243,0x32418a0b404281840ba034), (244,0x3c41d00b5054826410a028), (245,0x7883a016c0b504c821406c028), (247,0x14e0a6036019c0cc06482140f207103481840b805b028013c09a007), (248,0x2fc0fe070837c10007f03c81b8082037), (249,0xe8064826410c08403f81840be048), (263,0x1fc0fd07883a01920c005a02640fe079038018008203801b80d0050020), (265,0x14803401600aa04f0268124010007), (268,0x2f20ce05401a00bc05002781280700300148038010007), (271,0x15f41b40ce06602d81500a204f02700d005e02e011008203801b0084010007), (273,0x3f41d80b505802b410a02c), (274,0x3f41e20b505802b410a02c), (282,0xe8070837c1920c005b02d413208603c81a4080018), (302,0x3f41e20a80428104068031), (305,0x3f41e20e1066832410a04c), (308,0x3d01780b5054826410a034), (309,0x3f41e20d005801fc0de069), (326,0x7e83c41c20c905b0214098036), (329,0x3c419e0c90578280118088), (336,0x7c03c010007f03c81c40d005802b813c070030), (339,0x7f03c41920b504c82140fc028), (342,0x13605b01d807c03801b80a4032007), (345,0xe106482e01600a204c825810c084), (347,0x74032416809902b0138090034), (354,0x7c035810007903b01a00bc05802b8118070016), (355,0x1d00b004c822010c08401a00b8058028), (358,0x7e83c41b40ce06482ec16c0a004f021406c02c), (361,0x7f03b819e0c005b02c015e0a604f01fc06e02e), (365,0x7f03c41c20df067830016c0af05301fc06e02e), (367,0x1d00d006482a01320850300130090028), (369,0x7083241700b0051026410c084), (371,0x3a016e0af0548264110028), (376,0x7402dc15e0990440218108028), (383,0xb905b8264068028), (386,0xe805c02dc16a0b005782a4110085), (387,0x7e83d01c20df06782dc16a0a404c8248114034), (389,0x35c1920b705a8264128018), (391,0xb805b8280132094044015c02e007), (395,0xe906482e014809904b025010a018), (399,0xe106482e0132093), (405,0x7e83b01c20c905a0214098034), (407,0x29c12806702a00dc06802f014009e03801800a4010007), (416,0x2b405382500ce054022810c06e03401780a004f01c00c005200a), (428,0xd406703300a8051), (432,0x59306d02d014409e04e0248114034), (442,0x2e016e0af0548290110028), (446,0xf007483240f2069), (447,0x5b82bc14e0860340118070030014805801c007), (449,0xb7054826412a08804280d005c028), (488,0xfd070837c1b00d6068032411008502b0138098048), (490,0xce06602b00a202c), (495,0x3f41e20b5056829010a02c), (497,0x3f41e20e005a82140c002c), (499,0x6002000fe05002080e006002f0100030010007), (503,0x3f41e20e006482d414809404402140c000d), (504,0x5a829410c08502300e005a029013005801c007), (505,0x3c41920b70548290132028), (516,0x7e83c41b40ce06482ec15a0a40500278118085), (517,0x2b815007f034013c08203801800bc052007), (518,0x2d015c0a803f81a009e04101c00d0052007), (522,0x9483380dc05e028013c09400e), (531,0xce05401fc0d005e028013c09403801780a401c007), (538,0x7883601920c40548264052019), (547,0xc9857d0a0036c1800a204001fc08203801800b4044020), (548,0x6f035c1a00cf065032411c04e), (549,0x1ae0d0065032411c08604201fc0c205f), (551,0x3f41e20c905481fc0de02f), (552,0xe106482dc15009904b0214068028), (559,0x3f41e20b5056829011802c), (562,0x5841fa0f1074032416a0a804402140ae05002380c0050020), (563,0x7e83c416a0a80460214058028), (571,0x70035810007603081780b00570280080012007), (574,0x70035810007603081780b0057028008001e007), (591,0x1e40f1077839015e0a2), (594,0x3f41e40f107203401600af05101e40d2029), (597,0x1fa0f207883901a00af05101e40d2029), (598,0x7b03841b00d7067832412c056), (601,0x2c983681a00b405802bc14009904a822010a034), (603,0x7883601ac0ce06482a412a088043021408c028), (605,0x3841920b705a826412c085), (607,0xa7033814c06e03301780a004f02100d805c0270110048014004), (609,0x29c12807b033817c0b7057826412c06e03401980bc050027810807003601800b80520220090028010004), (618,0x3a01ae0c904c82140c2051), (638,0x3841920b804c82500c2049), (641,0x3c41d80bc05a82b410a02c), (642,0x2520ff07e83c41c00d706783241800b605a826410c08503c8180082021), (644,0xe106b032416a09e04c8214030007), (652,0x7f03f41e20bc05a82140fc02c), (667,0x7e83c419e0cd064831015208c04401c0098048), (668,0xfd05d82c015e0a80520230058028), (669,0x1fa0f105a82b410a02c), (677,0x3f41e20c005a821408002c), (690,0xbf03f810007f03b01ac0bc04b), (692,0x1ae0cf0648310132048), (693,0x36819c0bb0510278138092045013800c004), (699,0x6d033817609e04e021409c006), (700,0x6d02ec16c09e04e021406c006), (701,0x164c1b40d60510278138056), (713,0x150086034015c09e03701800a4032007), (716,0x2e00fd07803801b40a904f0214100068030014009a030), (729,0x17007e83c01c00b50548214100068030014009a030), (736,0x1fe0de06d033c1740b70500270132085), (740,0x780218100071034014009e04601780a402c007), (741,0x26c0ff07b835c16c03e01c00dc04c016), (742,0x3b01780b505782b410a02c), (755,0x3f41d80b505782b410a02c), (758,0xff07e83d81bc0d206502f41740af04f027010a07e), (762,0x17007e83c01c00b50578214100068030014009a030), (772,0x5c01fe0fd07803801ae0c905a8214100068030014009a030), (787,0xf1070832416a0a9051026410c084), (792,0x3c41b00d606a03381980c90440218108047), (794,0x53019806b02e013c09a02d), (798,0x4a015007203501a008403801b80c005a0290110048014008), (800,0xfd078836819c0cc06482ec1680a8050027813209504281d00d005102080e006a029), (802,0x7e83c41b40ce06603241760a004f02140a202c), (804,0x7e83c41b40ce06482ec1500a004f0214058028), (808,0x3c41920b5054826410a028), (810,0xd606703300ac051), (811,0x3601ac0a004f026412e0940440214030007), (814,0x1b40ce06602ec13c09c04302140a2006), (816,0x4001fa0f10668324152070), (818,0x7883801920b504c82140c0028), (820,0x14009704a01800ae054010407c03801800bc05a029013008001c008), (825,0xa003000fa07902080e005a020), (827,0x35c1920b805b8280132094), (829,0x7741fa061), (833,0x4d82000ff07e83b81c00de06b830016c0ae04f02140fc06002080e004c016), (836,0x6002d80f206102080e006e03201800bc02c007), (838,0x10007f83e81c20d706382bc12e07e), (841,0x300150079034018408203701800bc052007), (844,0xf006002d815c0a804281e40e00680308104060029), (845,0x164c1b40ae04f027010a02e), (848,0x5041e008003881a009a02d), (850,0x3e01e00d606603000f2071034018408203801b80c005e02d), (852,0x3e01e00d6066030015c07903881a00c204101c00dc06002d), (853,0x300150079034018408203701800bc052024), (854,0xf107003401920c105b828813209504201e40c005602a012008203800c8050018008), (855,0x1fe0d7057828013e099), (856,0x3fc1fa0f6070835c15e09c04c824811407e), (857,0x5c02980f007203301920c5043021010005f028013c06002d), (858,0x3fc1ae0c9057821810804e), (859,0x1fa0b805a8290126034), (860,0xfd058029012408604200fc06e02c), (871,0x7f82f816c0b005782a81500a2047021810802e), (872,0x3b01b80d0045821810804c), (873,0xf004281c00c205d02680f407401e), (874,0x9403c016a0a504281c0070037), (875,0x3a01a80c005a826410a07903881840a804f02080dc060028), (876,0x2f00f805a02680f407403400f004801a00a), (877,0x2500a803400e0060023), (878,0x500180079030810406e02f), (882,0xff07e83d81e80f1074832417c0bc05101f80f8070), (884,0x1fa0c906082dc13207903001640a2041), (887,0x1c00c906082dc13208503c81800b2054), (888,0x3241820b704c81e40c2059), (889,0x1fa0f0064830416e09903c81c00c0059), (893,0x2000fd06d03041760b70580270132085), (902,0x1c00c906281800a804c), (903,0x3f41f00e1064830416e09904381e40c0041), (904,0x1c00a804201a00c004402080e006a02900a0030010005), (929,0x7e83601920c105b828013209204502140f207103001640a8041)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17027d831641bca03cf873182152079b080f0065825dc13a20ceb03fe8483c120a031104ab8255412b208bb045f8222c10fa087b03de827a40846035101a98487412ce032704b080c74066e03a709058494c096a056907ae84194079e03cd02af813d409f6083f0087802940e92095704aa811e4085a0b49090c8360c050605e90a1d8396410a9010f852781f4a016309050188825dc13a20ceb046482674134609fd04fd827e4101e120f03fe82134106a010f045d8222c0f7a042301a880d4c12ca0327019b8482c24a6106502af8029421ae06f30387402960196090501888519401ba0283016e809fc014a0119005880b22021f09fb0907827dc107e08a504078032c13f2083504bb8274419d607fd04fe8268c133a08c904828254c12b204d104b281ab40f7a042301d38482c0ac2125501a9828ac0abe0017019b80e1c021e0749830b821541a4e0725814083792021f080f090781ef424aa00cb048280c440e1e12610a328043c05ba0281005e83404055208550226847bc2b99070f83de81c1e0fa606f5879c82da20d5b00cb048280c4413a2023102778108c0dea06bd086b81ab40de70c85030b809c410aa06e3816e834020d7b089f011f8519401ba06e3013d8345a0d5b06f50118824140622095504ac81f4c21ae0a4f0219832140ace06df023c809c413de02dd01d9834042b9a08548277c483c120a1023067481f4c04f2116908824134613f6120f04fb820fc114a080f0065827e4106a097704e8833ac0ffa09fd04d18265c1192090501888254c12b2035701a88005c0846046d03de808c4008210230674855540fa60279062d809cc175e013508b78321417661105051580d8e12d20b968096c254c12ae095504ac80cd413a2050b04bb804b406b6036302688188c1a120b4308288212413da04ef042284bcc039e096704b0812bc096a0f5d02a8804dc098a0f828277c255c12aa04d1031180d6c13a2054905a1814341a12084904f684c3c1932080b00658145c289e083104bb833ac0ff2105107a083c640a5e084b098580c24054608ff0356805fc09de0423044581ee20d5b084904e884c2c11fe080b007a8255412ae0b4904f68254c12b2096504b0810241eba0cf308ff811e4084607b908fd8009c05ea007905ee82d9c20a504ef84058274412ee035700bf813d4084607b900208078c29aa00c706d84134612ee09d1067580d6c10a6080f04238483c0ffa09ed03108032c064a12e501ab8108c002e07bd04808010425ae088b06d88031c00f2008706f28486c10a90363809680d6c12ae0955019a827440a160025047680074004201d101b18188c1a12144f05a181524101610510424821141062052b0296814941e32084b064c82d2406b2083b007a80a8c261608a5047f8227c18c202ad096281ee206c7035b0429821340e0e0901096040d6e13fa0e5c8096c0cd413a2050b04bb80c44025a0025000e8008403a206ad04648265c133a09a304fd827dc13f208470426820fc106a04850192842241aa60f09026880d8c0462129903de813bc0846035a81b1c483c114a080f047681afc0d8e090504a98255c12aa0959093081f4c06c607bd0aaa8361400820b91013c8316c04e606bd037941ab60d8e090504e881c1c0c460d0905a18202c0d5a08448383c1afc12a609d104bb8203c108e120f042681214064a0f6302b483c24096a06c5041f81af409de08a501ad8108c0f7a12e906c2404b612a6095704aa82564066a09d10285825dc19d6012d04fe827b40c42072503878342416860549040581fe40a1a00cb0987832640e0e084509798259c12c204b507ae81c8c0e8f04c5090a41c1e13a209fd068481884289e0831082884a8c1e32129703dc84c2c1116070703a1c227c047e10168387c1c940e76062104fe8255c13a2097704238483c090a032507b784b94250a0f0901ab8167c08de12330394837b413720419852183e2a025b090501888254c12b2033504e88142c12ee041904648265c134609fb04fb8203c108e120f041f8032c090a032509728229406ae042302368005c0f7a023106748010411160279062d8555404e60135009681bce22de0d7105cb4106606220953019a827440a160977020c8188c1a12144f05a18202c20a20831048b81ab4108a12f300e08073c12ce0961025a812bc026e0233090a851e40a660e89042581f9401ea14ac8356c188c120a031104e8848d41e32129702978212c107605d186938093c092300f5015182ab20833090501888254c12ae095504ac827440a16097704078211c241e00cb024280c9425ca03570211811cc084a001703de808c419d200410445809e408320271065c848ac1eba013f0934410661166014304898316c096a0491041f40cd613a2050b04bb810640de20eef019a81ba40ba206f304fe8110c27f20339000f800940d96002100e880d6c0e1e06bf04fe8211c216e140d035641ba60a16097700eb8072c195e13f9058a41746066a06f104e88142c12ee05d104fe81b1c27f2044282e8c241406220335037881ba41dde097702e8827ec13ee09f9042382c34216e1601041f820d4204a088d044d823b403a2101f09c641746066a06f10374827440a160977022184fe40d9601d103878106412ee09d1019c80d6c27f206bf048280c442b82084704268125422620d81026e81fa4283a0b090280817440df70855036183b8a08870eb1058640cd60de2041904e88142c12ee095504ab8110c0de609fd04f6818840e8601d7053280d4c197a031d019a815241932050d037d41d0e0c4209ed04fe8255c12aa06f104e88142c0dde0d0905a1815241da6050d0963810b416920d730987807441089044384a98255c12aa06f107778106413a2050b04bb80c440e8601d700e580754195e0a6501a9832f419d6078103b28259c063a033504fd8188c289e054903fd812bc193208330286803440466042d0221815ec1e66047905b5831040fce09ed04f481f44187a146503dd81d1604f20f7e83a1c255c12aa06f104e88142c0e85) (ReplayFast.packedGroup 2 0x31d025a812bc0ad204970514808cc107e09130452810b409a20ce90aaa809e4171a0d2701398215404ae06170226841aa09a3120f00208032c13a20ceb03fe824140622095304f48108c0d5a0353041a8005c18ba0c5b077f8484a085b120f041f82294101e00cb04a98255c12aa095904e881ef413d20423092a80e9c1eba0353068183704211e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x42503de808c419d2027902b0820d4122e14650277834840fa5056184ac811fc1eda04d1890f82df2085b03cd04078032c241e090501888255c12aa097704b38259412c2) (ReplayFast.packedGroup 0 0x1e6c203c0196097704e8833ac0ffa120f048280c44079a042d01a88108c08e6))))
def a7 : List (Nat × Nat) := [(82,0x1f00f005a01e40e8071034013408203701a80b4040014), (88,0x7e83601a20c906082d813208503c81d00e206002b0120082018), (135,0x7e83801600aa05202300c002c), (150,0x1fa0c9060826410a07903001640a8041), (410,0x7e83241820b704c81e40b2041), (429,0x6883240e0060), (433,0x3a01b00c9063029410a048), (486,0x1fa0f007003601ae0d0064830416c09904281e40e80710300120082018), (487,0x7e83d81dc0e006f02f80fc060), (524,0x1f60da06b034c124052), (545,0xfd06803241820a004302100c0054), (584,0x17107f02000fe0790370178082037), (616,0x1f00f007483601a00cd064831015009404402140d0048), (688,0x3e01e00e006c035c1a00cd06482a012808804281a00c0048), (744,0x7f03c010007f03c81c40d005e027810406e030), (862,0x3c01820a904001c40d004d02080d405a029), (881,0x17107c02000fe07903a01a006e035), (884,0x64830416e09904201e40b2055), (890,0x2000fd06082e01600af05682a41480a00460220058028), (893,0x7f03c01c00df060826410007603881a00c005002080c005e019), (899,0x4001fa0e006082e01600af054829014008c0440180058028), (914,0x17105b01fc0f204101c00dc04c016), (929,0x2b0150071034013408203801a80b4052008), (930,0x5c415006801c00bc052007), (931,0x6f83601ac0d0064831c18808f0440218090046)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdc1019b813ec079b0dfd030740676120a03130425804461b8e00628058c2744250a080b0065825dc19d607f9048e82414062608f104ab825540162035701a880cdc0846046d0237811d4084a07b908fb80b2c043a0279011980b24109602a9087d83fb41cc60dfd029e8235412fe0215059a80d720163097704e8833ac250a07f908288202c123a031304a98255c12aa095904b382594064e0961018e812d4095e0569024b820ec0162019d030b817640221019d88288222c101600cb04e8833ac0ff2090504ab82554025a03530211811b4084a11f70af380b2c04f207e50119809cc171a084b012b841aa025b105104458202c008208a504828254c068604f5027d8316418ba01e301398212c04ae10568058c20ec114a0497051481fe41016091d0189823c413a2097703dc827a40846125501d38157c1eba0353068180e1c07a60337027a813ec016206170088c212c00c600c38181808ca0163083b03fc8241408f2043305a481f3c014a08310288836cc09820eff02f4812e4050e060f06918212a00fb033504e88142c025a01d700e58069c03aa00b101ad80f340c460b4302a4814340a2e0737006184964190e050b019a804b403ae01cb00d3807540e6e09d1005880d6c079a062305a1815240a1a05170061849640aba052f078c8255c12aa09ed0987832641572144f04bb833ac12b2007d03bc81d640fde028d0404815e4059a07b1062180344114a090f0445823fc113e00dd001382ef416360b1700ce8087a018709d104bb81dc40f1a0356803ec032c12ae0955031180d6c13a2054905a18143413da130f064c8236416920517055c8513c12ee0ceb04a9825641e820f190297849640aa2055b02ae8155c29a2007d01ab805fc068604f5025a8122c12d20963020483d74298608ab08ff8030c02220309007a80a8c0f6602c9018180b2c05aa0b6707a1816a40cba130702b783252022314c300658254c12aa095903d481e2c105a076f04218200410720005093d8243c1e86004104458227c01ba0027086d841640596016300548316c02c210c508068239411d201110164824ec1d4900c38065823642b8e07b50a2681f040f6e0539011980c2401ea089f006e80b4405aa0161008c8364c11ca12a0803ec032c13da095304ab8255412b2097704b3825840f9204b507ae80c2401ea02a30276813cc23fe0cf3016480c0c059e02eb05b3816a40bde0fb50498816bc07d209f300618030400fa0887008082ecc20fd073784e8802c406b603cd031182d0c12ee0ceb082f82044109e07ff091a8496410ae037d092d81c8e06120423021281efc0913079907a140f360162035b04bb8274419d6085304078483c0ffa084d04f681884258200cb00208222c2586048901a8811b4084a03cd064382cec149a0eb503e9815bc106a06ad875f8190600f210e481e6c214c241e12c1096182404111600410310827b406b6095906d880b2c010e0233042a847f4237603cd09414122610a612c104808483c1116004100658188413da097704e8833ac0ffa035b04a98255c12aa095904b382584096a0dbd025784c441eba04970714822ac05960087062d80d0c06a6046d01198215423fa11bb01e6c165c1fd902338184834020163097704e8833ac12ae0955018882414016203cd03118513c16860ab902a4814340a2e0489039b827b40e5a130f064c82d240c82035700bf81dc409ea0423006a83d041e321259025a808cc12d20963020481ab40e460d1b01468204c1012057901668245c0fe10723848280c440f660723007a80a8c05920303016580bac1e86024f02bb41c8e12a6095504ac82004000a127b044581d0a0d5b042303d88571c289a07c1098c834020c83095704aa80f340c4600b104e8815241686050d0244827b4261e0c99039681cdc0a2e144f048280c4412ee0ceb04ac8259c12ca096103c6812d41c4e04af07ae83d041e320723027a808cc115604090acc82a240d5a07c903ee8346c051a080902bc80b340c8207f181278222c253d07dd848280c440f660917007a80a8c05920abf0165815dc240207f683e4c49e4100107b384a98255c12aa07f507be820e419d207998165834020d5b031103d8851340f8207b7007a80a8c157d048981e68188c016209d102a48145c0a1a0ab905a18513c120a031104a98255c12aa095904bb81ab406ae017f04e481dc4084600d502398109419321235078c814bc24b204f50119812d40916096904b1812241eba056308ff828440f6607c903bc81d64100e08130404855c40f3107c9839a8245c26360e55058281c3a0f6707b50a2684c6c0a7106ad81e68188c016209d102a48145c0a1a0b430a278241412a6095704aa8256412ee0967025a812bc0466078d091a83c640a5e052d027a832642b320a89021181ab40ef2075904038204c1012157103d881e66122e0d27012781e3e1882075b8143809e4068106ad84bb8259c095e0233025a8258412ca062304e8815240a2e050d05a18513c0eb606ac83c6c25dc12ce04b504b08254c12ae095504ac81e040eca07710544811cc261e0f5d02bd81df6098a0c4103bdc20f41df6121483b8c1d940f02095304ab8255412b209c90919815ec1a0d075b8065825dc12ce04af0119812d412c209650311827440a920517028682d0c289e090501888254c12ae095504ac848d41e32052d027a832641512123102398109419e20a19039a81c3c28ca02dd013c80b241e8602a3000241c3e170207d7098381c3c0f990749813c833a20e6b095304ab825541efa0839041781c3e19d206f3813c8349a0d5b06ad098981eea0d5b0623048280c4413a20977091a83c6409ea0a890211811cc084a15c703da8513427ca07c10371809c2079b00b1048280c4412ee09d1067582564101e120f03fe82134019603cd039b81884254607bd0118833a405960d010164821540e6a042d01ab80d4408da155d0257812c409120493027a841c209df095304bb811fc209e126b025a410b60c42095904bb8259c063a04af02ce8402c2419) (ReplayFast.packedGroup 2 0xdfd02f18085412fe10950744822ac1076016f062d404b613a2128504058032c20a2091d01898255c12aa097704b38259412c2031d025a812bc0ad20a29024b820ec033a061701c38222c025a03530211811bc1a7615e706fe80f4e0d5e07e481c3c185c20a2080b04a98255c12aa095904e881ee413d20423092a80e9c1eba0353068180e1c07a6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2bb0155804b406ae035101a180cdc084604730236811bc08ea07b908fb80104111600c7010e809e403c600bd013982ebc109600f10642843ec0fca05f102fc82cd4173e) (ReplayFast.packedGroup 0 0x58c0c4c11e2095304ab82554066a12850405841440ff200cb005880a44052e))))
def a8 : List (Nat × Nat) := [(62,0xfd064830413208503c81800b2041), (88,0x7e83c01c00d806b83401920c105a028013208804281e40e206803081640a80500240104060018), (97,0x17f07c01fc0f2074034010406e035), (136,0x7f03c010007f03c81c40d0061027810406e030), (150,0xfd07c03c01b00d706803241820b604c825410a07c03c81c40d006102a0120082018), (206,0x3f81e00d403c81c40d006102a013c082037), (281,0x17807c01fc0f2074034010406e035), (486,0x4001fe0fd07b03b81bc0be04f027012408a), (489,0x7f835c1a80a004f82640a802e), (534,0x3fc1fa0f607883601ae0d0064830413209504281f80e2048), (580,0x7c02a010007f03c81d00d004101b80d4052007), (631,0x4a41e20d806b834019a0c9060826410a0480130058010007), (800,0x9482b00d804d02080d405a029), (854,0x2b015006c026810407003501680a404c008), (889,0x9483c00fe07903881a009e030), (903,0xfe07803b01b40ce05d82c01500a404f027011808503c81c40d003801b80c0058029), (913,0xf006082e413207f03c81d00e006802080dc06a007), (922,0x1fc0f0067033015008503c81c40d004c01c00dc060029), (932,0xb882a00d003801b80c0052007), (941,0x15a02e20ce054022810c06e03401780a004f01c00c005200a), (952,0x6f83681ac0b604e025c10a056), (957,0xad00d806b034019c0c90638310114088043015809000a), (958,0x59206f83601ac0d0064831c188092047822811008602b012002400a), (967,0x5920b8833815009204502180dc06802f014009e03801800a402400a), (985,0x3f81f00cc05a02a010a08003c81d00d004c01c00dc060029), (996,0x3f81fa0f106d02d015009e04c825410a07e03a01a0082038)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6f9046d8106414b5012d8545803c4007a0b3300968037404f20a54820cc3bac13b209d7058983934131e0e59053c813ec1951012d84ea82414151600cb07608017c14aa06b9014082ccc016300910062402be13a20977080482bcc1f8e080b0424833640aea0495019d8408401960905048e8108c08e6046d0237811d4084a07f9000381ee422a211a507068223c04f209bf013982ebc190a007d04fb827e41076083100ce8349c04ae1023011d83fb40f9e05f102ef80f24052e109a803ec21b41092151b06d381f9415ea12f48020c0cd40a16007d00ed8073403a601d90020802c4042200af097c82112015f0733031181cc413f6031304ab8255413a20977094d84a5c250a012d04828202c20a2035700bf80cdc0846046d095e847dc018e027900f1809cc1096072f0295840f41fd900418285825dc13a2007d00ed833ac03b201d300e680c4c11e2033504fe827b40c420419002080afc190e05a5075a8169c1eca04b102b6820c420a207f9042281234122a042d094184adc2572084a8020c25dc13a20ceb04a98255c12aa09590057821140f42082703c081d940ff60f67024280c94211212e5071380d5c08de0041061e831040982034384db826e40685004183dd820340196062104f6827f412b209d1091984bec002e004104e28031c00f20de50827834fc10a2083303e88439423fa0027088a843f2015f062104f6827f412ee09d1067582564250a080b08288032c085a07b908fb8031c010e04f10236802bc06ae01e30425847f425060fed02bf816040b2e07e5084b84362015f00a9008d84144085a07b9044580104120207f904f6827f412a6095704aa8256412ee096704b280c9c12c204b507ae8125c11560c5b027980374004e0af68053c02bc014d04f384f6813ca09e309fd04e884a1420a2042d03dc8202c0c4209ed04ab8255412b2097701a880d4c12ce0961018e80cdc03c60569025a83d74109611ff027a813ec0afe10568216c157424e90419820c84a8c253a042c820cc1cec0c42095704e8825dc108a0485019284b941eca0f0902378167c0e520ded050481062085b091d0482827b413fa097704e8833ac11e2095704aa82564254612850405841440ec20fc103fc81ee423ee00cb06d28010405ea00c70216811b409e20969023f8258c10620f5d045583ae409e70df103e7413c60c4209fd04bb815a4095e083b027881cf42ab904f180318212a085b12a304fe82744250a07b908288202c12ee035101a98259c03c604b50425813ec085900b1803e8076403a601cd00ed80cd413a200b1082f820441092084f024280c94211212e50942841b424ba12810211810941c46037d050f8158c0f7e0f4300638078c23ce08568058c01f403b201d300e68076c13a2050b005880df404620377094481eea06ef09d104bb8108c252a12528058c01f4123a050b04bb8274403b60ceb00ec8074c039a031304a98255c12aa0959019a802c4101a084503c081d940ff6048501928422425ca0f0901ab8108c08e6046d023a810940f76016f06a9848ac0062099704fb827e4107a08330ae780444076605b902d880ddc02b60c3d062081304137209c907c581c240e560ef307c38162c07b20a2f082b4130612b2120301e6c26ec0af5015b800b8056a076707bb042280c94090a0f6703b281e04104e07a104a98255c12aa0959084c83a84166a02ab061e831040af609b701a1c35a41f320c07060583634183102ab800b8122a0223090501898044410a1016f84828228413060981041984b8c0fa2027b006e83fc2016309050285825dc13a2007d00ed833ac03b201d3019a802c4133a09f700b78202c0fde0809084484b941aa61281092e841a4250e00d1021181094143e09bb02bc81ec40ac6088b00188015404f20d2708f38204a02df00b104fc827dc1346099d04cb8142c12ee09d1003e8076c19d601d900e980c4c12a6095704aa80cd40196016f015580d5c06a20343019b8108c08da0475021280ecc079a00cb048280c4c12a6095504ac81ecc0972083b03fb8210c211212870119803d4054609bb02bb80b3c1be504b9848280c4c0972015b848e8241411e208a504458056c1e8502ab848e82414062608f104e880c9412ca03270828820ec106208a500ce8185c210202ab0445849840f9e043308828321404e20279013e847dc084615cd015dc404c0fc902ab830b81fe420a209d104bb81ee4210604230905857340abe0433005281f3a02df00cb0058827e413ee09a304ce8265c0a16097704e8801f403b60ceb00ec8074c0626095304ab82554066a02bb0155805bc06ae035101a180cdc0846046d023a80ecc098203cd81e6820ec1c6e108906a984a0424ba0f0906fe8287c09e20d1d030740f3613f2091d0482823c412a609d101e684a0420a2083108fb8222c114a015b8245809e41636015b05d740f3613f209a304cb8254c12ae095504e8812a41c460a1f02b1828ac144e0a250279841442112125d01e6413ce123a0905047883d0c111608a50245809e4163615e705d78056c154207e08260c27dc13a204c1094080674107504c18065827dc13460997048e80c4c12a6095504ac812a41c460a1f02b1828940982083b03fb8210c250e12050276c362c194607e28260c24140626019d02de83bd4166a048b025cc04440009048b848e8241411e20f4300208222c114a021d013c8316c07d30bb7010a40ece13a2097701a8811d408da042301ab80cdc12ae095503dc81edc090a108906a984a0424ba0f09050f813c40ac60a2501e680e1e120a0313008881f0202df00cb048e8241413a20ceb0189823c412ae095504ac80c9412ca031d082881fe4107608310452806740c2e108106fe805bc1116126103e78293c0866110505188463c190a0b350290809c41376027908fb8108c0dbe15cd01d9405be0c2e09d1067581fe420a207b908418108c24aa15cd01a9810cc086e034303e785194113e023f0140832d4205d00b1803e82474120a050b04bb8274403b60ceb00ec8074c0161) (ReplayFast.packedGroup 3 0x23c22940c2e0b11048e824141e52104508c5823c405060287013e809ec008e0433021b811ac15aa0119044f808fc24c200f10075803cc165a087f058980f6c221210af07a88081c00ce0a95063d4011e08f215cd008582c4c008e0ca081c6c2c44123a090504f481af415aa0e8f021983e1412f60d35052783214071a02710180809f4091a06e707268018c1921048d880982c4a088b004104e88108c1fba0b11048e8241412ee050b054082bac066a0a8b01a980cdc191603510190827a403b201cd080482b2420220a15050b83bac14fa0b37052583af41d36012d05898123419220ead073f803d405460cf9022282abc1cc201f505af412361dd609e9030b83b141bfa))
def a9 : List (Nat × Nat) := [(32,0x7e832418209904281e40b2041), (35,0x2e20ff07e83c019c0c105c02c01540a004e023810c08404001a00c2059027813408203801b80d4028007), (62,0x5c01f00f006c03501a00c906302c0140096046022010e08003401500a0048), (83,0x2680b401f80f007003701a809002e014), (87,0x1fa0f006c035c1a80c906082d813208404001e40d006102a0120082018), (88,0x26c0b601f00f407003701a809804a016), (136,0x3f81e00d603c81c40d006102b013c082037), (150,0xa003f41820b6058028c12408604202000f2071034018408203501780a402c008), (173,0x3c01c00a804b8218100071034018409e04d02080dc052007), (183,0x3f41e00d606a832411a08504001c40d0056028010406a029), (341,0x3c01c00a804b821810007103401840b804f02080dc052007), (349,0x12e06a02b80e2054027810406e029), (417,0x64c2c9835814409f04e0158084022), (443,0x1b00c906082a413208503c81c40d2018), (451,0x3f81e00a803c81c40d0061027810406e028), (454,0x3f41e00c1054824811c08c0430210100079034018409e04d02080dc06a029), (473,0xfd07a03c01c00d806b032415009c04c825c10a08003881a00c205602a013c082037), (486,0x164c1ac0bb0510278138056), (500,0x2e0160078038010007103401840b8050027811c060020), (524,0x10007f83e81b00d706a832c1920b0051825c11008604201f809002e), (534,0xf106b83241820a904c8214082007), (546,0x7e83c01ae0d506803241820a904c82000f20680308164082018), (581,0x3c01c00a804302000e2068030817009e04101b80a402c007), (582,0x12e0570218108071027810406e029), (604,0xfe07803801500a204502180f2071034018409e04d02080dc052016), (630,0x7803b819c0c105d82d81600ad04702000fe07603881a00a004e01c00dc052016), (633,0x7e83c41a80c105202300a802c)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9509c0407960c2e11a68024c25dc13a2042301a9825cc287a083304f482a040ff6084f048e82034062606bd03e8810cc009209f7041e804440c2e15cd023c8450c0fce010b082e40126109e031304bb827440846035304b9850f410660a8103fd81af40fa20433037b80ccc12d60971019e80d44064209e9048e820340196076703d184024096a11b708da83f8c09c204e300228214428ce0d8b03f384f5429a2011107c8826f4107a0a070267401160c2e1026800ec0104066a050b04bb80114003e002500ed81afc11da001d00108074403ae0eef05b281254067601c70429842dc00920905011884a6406fa07bd035d81c341d32120b06568245c1136083f03538466c0fd101c784bb827ec0c46110b00574012606760495043681b340d9606bf04bb82a3c10a6080f0423842dc120a143d041a8245c1136004903de8460c107e155504c482e2c070200570063809e41bca146505d7821540fa60c850840840ea00930853024a81afc287a0835048b82414067608ed04e8825dc08460cad078281fa401e2101f041f8330c09ba141d0584814040d9208550361852b2008b0041019a827440a16097708048011403a601d507778012406fa005d066c8447c084609fb01ad802a6046207bc802ec25dc23460b0c8024c274412ee100900248017419b20575024a8108c01aa04730237811d4015209fb0057c513c23bd00a98429842dc0ffa07bd0482829b4111e002d0054846e42362083503e9827e415fa0dfb08984017613a20977058682a2c16220f8504fd8188c1d161235078c80c44120a104703af814bc192209df048980a8c29060b128024c274412ee110b05408203c161a10b703fe8032c19b204950211850f4223207bd041a8223c008f002d08dc401160082033504e88142c008e09fb002480514057e02bd016080abc0572037d088f82bcc088601cd002240126008e062304fd827440a160977080480104066a0049057983f1c10920575019d84084062207f90003842f403b200ae8024c27ec13a20d09018980122008f0041019a827440a16097705478011c1dde085304078211c161a10b704828032c15020cd9081081ff40846046d021280cb40f7a02310447800b414da0279002e80504123613b3062882ebc106a01718450804e6190a111a802ec1ef40676049504298241413a209770a1e8460c106a1447041f8408c175e0a5303e983214047608550816840ea008f0a8f002080cd413a2050b04bb8073403b20047015f80b04055e02b9002282bcc10920cd901188108c0f71004581be83a6413a209770540844a4027211550a458218402e20b11040881efc106e0495019d84084158a090100228223c005a089b05cb80cb400ba11ad0628405c612ee09d105408522c22aa037d074c844a4289208f10482808c404560227075782a340f6207b503db83364092a033b08108447c22b2089b023984a64133a0f0b02418121c09ba100f05848140427ca15a303e08174c03ee0b8f0498828f401c213e6809cc25dc13a20a8101be827a40846035101a983f74065a0c8b054582c4415d60b0f05788241404620eaf092980e8c16c60c8d0055804e4192214990031404e60c2e01388055c10cc086e1163056a802ac1ae901398545811e42b9a010b05a883282008f01d900e682a3c13a2050b04bb8402400820335005782a04008e004904648265c133a09a304fb827e402720b11040881ffc0f7e0cd9019d8408427ee00cb06e7811b408de0475021280c8409be10f1042b8046c059600c7007a80a8c04660b030599404e612ee09d10540823c4151e10090482813c401aa046d0237811d4084a0fbf02608257c10da0495019d8408427ee032d026f805c41026077903ac820140f2e07ef0403820240f62138f0693807d4049e0301014380a2c04f202150789836c400b601ed00f2831cc16b208ad0013800c402e6117103e3804e40792056702b8824a4125a029f07c382abc05e600ef00e3405c6120a0dcf01c3805c40fee0801069380c0400c5038781c381eda02e30905047882a3c0a22027305d7832140a42011b01658031c02e20843007a80a8c16f20b030119405c6043a02f50482823c400c610a7041c8223c005a089b058d8314402b3017100ac808520a430f1305a28016c20560031069380f240f990511848280a0c05ba027907898016c205600f505bc8026601320232826fc125412b6102d06fe82c2409be04dd026c817f4172e0a19065f41306120a0a8b057582c3c098204fb854683d0c083104f184828274415020a8f080480d4c1fba0a8b057582a34161e0af100ad81064098302790222c294c00ce0c90820cc2a341e260ecb09e682fe20093004704bb8142c13a20a8100ec80104066a00490588820440ffe10a503df812542042113100658001c111e002d0a1e846b421e2038d8628804b6113608368024c011c12ee050b04e882a0403b201cd080480104120a00490239810941592012d024a80cec2042111f089881374143a141d019bc3c2c0ac5012d84bb82bac1f0a114b05078285404f20563076c84f220093091d04828011c12ee050b04e882a0411e20041019a83f7415160aeb0065804b41592101100248452c192202790742404b6151a09df04f282c4c15aa00f1001e803741dce0b448024c185c0082004704e883f74151a0977028582a0415d60353019b8322c06a20321048e8241403b21009019a82b242022114b06fe83bac14fa0ebd0762809e41d3608db052d83a14025a04188023c25dc0a1609d105408402400820335021180d441fba0321019682a2c16220aeb006582414123a044504cb8267413ee09f9058782bc4071a0a4b00238324401ea02a30127807d4155d004787c2825ec279a0af1058782c44123a090504f4823c40c2e0067014180a1404fa027b002382fe41136046b023c8573402160b130650804640092101f006e803841cfa03a701d1821c415aa0c8505108159c0aaa015d07c383e7c166a0ffe8235c10cc086e10f88033c2c4421f6116c8023c011c161d) (ReplayFast.packedGroup 3 0x52c029413ca047108f881f44008a00790059c009c222900a586fe8185c123a090504e88503c08f205fd00228042c190a00e1054d8384a0093097704e882a040ff6084f048e81d9c101a0b1503d180c4c11e2100904f48108c06a20353019080cb412e609710199850f41066004908cf80e9c0ab2055f01c08185c1bfa043704fb820f427be061704f481fec0196084f0ae6811e40fce010b0803840c420ba118f016e809fc014a02c903e8802cc1bdd043784bb8274406a609730a1e80d44064204b50a0783f8c09c204e302fe80e1e078e155e81c0c25ac12e2084f048e82414101a00cb0189823c410a214670088803d4107a13fb0129809cc050602dd014082de40592))
def a10 : List (Nat × Nat) := [(14,0xfd078035c1920c104c81e40b2041), (34,0x3fc1fa0f406e030417809e04e024811407c), (35,0x9482100aa04d01a80a4010005), (36,0x3f41e00e006c03581aa0c906082d815209904201e40d006102b0120082018), (46,0x1e00c9060826412408604201e40d2060), (51,0x17007f83c01820b00490218108080034014009e030), (76,0x2f00f803f81e40d004101e80dc06a025), (82,0xff07e83d01e00dc06b03541a00cc06082e016c0a804f0270132092045022010e08404001c40d006102b013408203801a80c0052018), (84,0x1c00a803c81c40d2060), (85,0xfd06082f410c08403a01c409a03801a80c0048014), (87,0x10007e83841b00d4068032418c09904402100c0048), (89,0x9602b00fa04d02080d405a029), (150,0xf006601c001a005), (156,0x3f41aa0cd06482300da04c), (172,0xb0038010006f03681840a004f026811404000f), (184,0x3f41aa0cd06481b409800d), (227,0x1fa0e106c032418c0c104c82100c0048), (242,0x3fc1fa0f407603701820bc04f027012408a), (411,0x1f00f707803a41c80d50648318150096044021c0d0048), (448,0x7f03e01e00e006b032416c09904b821c0f20680308158082035), (451,0x1da0cc052827011a087), (454,0x2520f006602100e00440120050010005), (524,0x4a015009204302100f206801b80d4060006), (546,0x17007803041600920430210100071034014009e030), (565,0x4b01fa0c105e821810807102680d4060005), (608,0x7803381820b605a02c0150092043021010007903881a00a0041), (637,0x4a015009204302100f206802080dc06a030), (656,0x17009403f81e00ec06702f01600a8046021c10807903881a007003701a80c0052026)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x535885a850340196097704e882a040ffa062104f6827f406ae035301968108c08da13ff088c8223c005a02f500438506418a210d30243812bc096a09750247820fc0a2211bb02d4821540a3b0309099a4144613da059d0aaa813c60e1603d88267c2134216a03cc823cc00740c4209ed04fe80104066a09d102858073403a601d9058a8211408f20c8708de8508c08460b3b03dd411e612ee09d1042282a040ff6080d006582c540f4608f10804827f413da0ac903108012412e6096b019983c84287a0ac3025a826941066140f02a88155c090e0915023c813c4251605b1026780d44064204e10aaf815b403c904cf84bb827f413a209ed04b58269412e20973023680d24099d04f183dd824041142083304068032c0eca0781058a81e8c062608f104288519c01ea04f1062080d0c130a07d1006e8009c2876011d003984454190a112c8278c240401960c3f06d2829b4005a011b0063831441666009309c04133e0f7609010450821140eca078103d1827f413da0ac903108133c2ae6051d0a7781f9c06860e6f0620820f409bf0da50aa34133e0aae062104f6827f40aa2128b02d8847f40bee05fd027481d040b2e0a3f0ad4411e612ee09fd058a820340092097305618156c13da143d0a07825ac13a20a8103fd8032c062608f1031081cec2782059d06f681ce4229a08510a33803d4282a02ef017c80bdc06060b7909c0802540465004984bb82744150207fb006581d940f020b150804827f413da0ac901ab80d4c0642032d0211811b4068607bb062082404187e0da50536800b405ea00490a1e812d408eb0833024384ec2009307bb04808032c062608f104fe825d412de0ae304d2824441142154703f380f640b0a057f001d82142003b001d00248076c03a201d70239c2134221608448024c0074008209d10285825dc2012004900a280df408e201cd00e580174089a010b0311810da089b037d04e8825dc221613ef0118811340f79047184e882c54109e023103dd8113613d204230052c473c07450049800e8010413a2050b04bb80124014a010b031180f34039601cf0579810de038e11e10219c25cc2a2a07f881e6c042c0c4609d10285825dc162a084500ea8071c23c203a784b9805862a2a07fa8085c2a74109900a5802483bbc13a2050b04bb84024003a0041019a8442c150213ef042682a3c101e0b0d085b82414038201cf00528108c06a2035304b9850f4106a016104fb820fc02160855007a805b2021713ef048b8442c161a033304b880c84084609e9006581ff4216e076b05478274412ee061706fe8042c233e03a702ac8157c1f7204330ae6811e40fd2100708188463c06cf02dd01644042e0c2e09170211827a4120a09d1037b81af40fa60433081d8573408f20c8503f48042c007a0b4c80b0c442c161a097704e88108c06a609730a1e820d4113613ef048b80ccc12d6097101a880cb4064209e9048282a040ffa076b05478213420120ed10a0782694096a155f02438138409c6016101d380f1c06ce03b900f28472410aa03cd013982fdc04a611ca81e6c032c050602dd0140831541a1e1381045d8025416f1016d842a8294c02c70301057440586120a0b0d03b582a3c0dee088f001680114198a0c47042a809cc1a4e0253041f851c4099500a5806584fbc120a097704e882a04221607fd085b82c34151e07bd088c8223c04f200a504648265c133a09a304fb827e404e60baf041f820d4190a15550af38294c04ae1023042a81f4c1542043304ba80f24201e0dfb050f82e5a014b110b085b825dc13a20a8103fe8032c22320279016581ef4005a088f058681dac151e13ef08048029412e603330a1e812d4106a0dfb048b8226c20460baf089e81f4c190a023b0237811d4084a100507678343c0b7a0ada8052c241413a2097701a9811cc08da042508c1820fc122615550139826242a36097508b74012613a2050b04bb84024003a0041019a823c4062601cd00e980764162a080d042781d9c0f02076504228032c120a091d054081fec009209fb010681cc427a607bb0052825cc12d6143d0561812d410660721050e84c6c0ac607d10512827941aaa09a501a18228418820c3f06d2829b402c60279058d8058404e6072700b683452014b09fb0311827440a26054f039981cc40ece084f04bb8402406ae035308c180c8408de083d0088814d4008a0dfd0271834ea0093097704e882a040ff6084f048e82414101a00cb03b281e040ece0b15018984024009207bb0052811cc08da046f021281134086e099704ce827dc13f20fbf041e820cc2b9e03430620830fc043a0a6d0003809e406ae027304b8845ba06870f67041381e840f46034301e640876123a09050478830fc1b4a089b0016829b418a2021d013c82c6c04e6015905d740a2e107a07bb0427824740eca0781041381e840ece0b1503d180a2a089b084f0406825dc0222038108c1820f2086f00a50212811d408de046d0239801240f76097704e882a040ff6084f048e824140eca0781041381e840ece0b1503d180c4c11e21009021b80d5c23060321041e8573c1312151b0145c25d40936116f013980a1c051602790789830fc188203cd04db826e411ae035f02a0835a402f6021507cc824841c2903cd87b381e840f4603cd0854410de0f76080d006581d9c109e09d104bb80cf412e6097104b580ccc287a0ac3025a8269410660a1d04508158c144e0a25021b840141bfa060d01518362c25cd0437842781f4401ba002708ad40296009207bb04bb82744150207fb042782474120a080d058a80c4c06a6097304b8825ac287a083300528268c13ee083d0ae780444089a0617023c845bc0866027303e8809fe04f610e68052c2c5412ee09d101a9825cc287a033304b5825c4067a03510190801240f760a8103fd8213c123a080d006581e8c062610090561812d4143a04e102718029410a21467008880e041b16083d02a9818740e7e07e709fd8277c0b12140f07c384f5c0bed00a5841981eec109e090503b3802941629) (ReplayFast.packedGroup 3 0x8cc557c298601190ab0803d42ab50097800e8025c03b601d100eb82134216a0844804bc25dc003a09fd04e8827b415920621002080cd40a161009023c83bbc1f0a04cf00e08072c039e0097021b8042a012f097704fe8274413da0ac9080483e140c4210b505408203c216e07fd004b8321c237a1423021182cec27fd0097885a850340196097704e882a040ffa062104f6827f40a6a097304b8825ac1e42143d0561812d427fe11190a078156c090e088f001680b2c018e008706288434c227a046d0288846ec10aa00f501198025c2701051184bb827f415860f21085a818840e76059d0288837b4107e04cb08a681cb427b9))
def a11 : List (Nat × Nat) := [(14,0x7e83c01920c104c81e40b2041), (36,0xf106c03581aa0c9060826412c08403c81a00c2056024010406e018), (75,0x7e83581920c104c81e40b2041), (82,0x3a01b00b805802a4140099044021c050018), (133,0x1c00d606a01e40c0059), (140,0x14007f03c41a00cc05602a014009c044021c10004101e00e006e020), (176,0xd806b02801320960440158068018), (177,0x2e20fe07002000ec071030015c09e03e), (182,0x7f03c01c008003b01c40d006002b813c07c030), (270,0xad00f007002a011408404001c40d0061027813408203801a80a402800a), (319,0xb882b00e204d02080d405a029), (325,0xff07803801ac0ce064831c17c0b005782a014009c04b024811c08404001e40d006102b00d4060020), (417,0x2c98358138056), (435,0xb883e010007903b01d00d0038), (467,0x1b00d606382801320880438158068018), (486,0x7e83581a80c9060826410807903001640ac018), (537,0x1b00d406382801320880438150068018), (550,0x7e83c01b00d5064830413208703c81a40c0018), (568,0x7803a01b00d6060826411008403c81a40ac018), (569,0x3f41ac0c906081800ac054), (570,0x9483581aa0cc06483141080560120050010005), (623,0xad00a804501a00a004f01c00dc06002f014808001800a), (632,0x1e20ee06082f81600af05302380e2041), (654,0x17e07f03bc0fe07902b813c082037)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x35103dd820342b9e00d50a96804441c9a046f021b81f4428ca028307008044c01e6043b071f83efc137a057b04f9831041bfe03fc821bc20340f76084503fd816ec0652084f048e81d940f02076703c181e8c0626043d021c85484068609bd0620814f4187e0da506ff8015c00aa14d3001480fac079200ad064282a6c1c01005f80e6808f413f2083304fb820f413f609a304ce8265c12a6084f048e8002c1cca01d3042281d940f02076703c181e8c03b2031304788142c12ee00d10859810940fa2043d01a183104187e04370819820342a5a011103f380de41c9a152109a480eac00be09730199837f4137a050f029a82e5c0692048301a8810a40a7a0f8702c583bf407b205c7030080b24231e03bf81df846820a7b050f02d882ad20693034907c980eec076e04e302f9414d60a1e055902aa812a41f0e05b105524017e1346037904cb8393412a60c3f044d82674087a09f904fb827ec123a0e6504788142c12ee0357065680cb4093604990251812740252005f007180edc022603a5011080a0c1b4a002d013982ebc17e201590622404a61256131e802fc0de41c9a03ab047882474084a0953054b83e1c1262005f0267837b411ae046101af8180c26e5005f8237830fc1136091d0478832140776027101d280a0c050a028706d2800b402260e4b09398331400be0c65006f845bc0252004308b981366040e0bb0821bc034412a6084f018981eec086e035704b882994101a15cf0088811bc1e25043d821e83efa08df091d008d809e42655043783dd8213c0eca078103b381e0c0642032d01a180cd61882021c811ec0734109e091d00058399403a6084500ec80c4c11e2050b04bb808f40ff615150194816ec1dae06fd04b980ce412e2096b019980d440bb604b50a1e8203401aa0a1d0243820cc0ac60a11051280e04066a08510999851f40fcd038184198213c123a08f103e882c1428ca131b014182cd4041a01ed0a448044a066b07bb02dd8213c123a076503c081d9c0f060313021c8401406860c4106d28524c0fce152104ed8393407b209bd04d280f0424e6050f0141840fc04760bae811ec0734109e091d00058399403a6084503b380764062608f10285825dc01a203350819846dc236a13690406808f4096204b50a1e83b44106610b3021281f4413c6043704b580ccc134a038102378136407260e1b01a88138409c6103e81c0c25dc039a080d021b825ac03b2050b076880344109e091d073280c4c11e208510a338044407021333007a820f4041207e7076d84dbc28ed04d984278247401a203130478820cc216607d104c2810940ece078302378136401c60edf01de8044c050610fb0288854b426c9051186db820f209b30a9703e8820cc109e091d03b381e0c0f460313047883b3c1bda0615026781f9c2a5a06dd041e8088405060e7b05d7851cc1b6e04cd029f828e4042a015707c74133e075203ab04de83e1c08f3050f09ed411be109e091d01898321407820271014181b7424e603e103f3410de10da084f0732832b415ea07e70a96820f2047b1033040683b5c01a209530427839940eca078103b381e0c062608f104bb825cc12de0ae301ab80d4c2a5a0111019080cb4085207e7054b80d0c13ba0c4104d283934187e08a1021b8146c15b207d107db82f5c01ba00370642808f4023a0121003b80284076205bd0236c11040be5043783f3827741c9a09a500688213c123a031309a482a5c101a076703c181e8c11e208330a8c85484077a03ab01e083eec1f0e093102d88108c0c2a042505728143c09b209bd02d78235c08c205ff01af4109601c20bc28211c16c4126205f902fe8341409b202a902d740cd601a209530427824741cca076503c081d9c0f0603130478825dc0f76001d0258812d4287a04870419842cc0fa2011902ed8025c14ca03390a1c80c842a36083d01a181f9c18821031016ac45ac187d011983dd8254c0eca078103b381e0c12ee0351019080d0c18820c3f06d283c4c005a089b089e4025e01a2004103dd81d940f02076703c180d240bb61137080e8401406860c41061f836941e26002d044d8046c179e0c508020c545406a605db0215400760f7600d104a98213c123a0e6503b281e040ece07830189823c412ee097504b9825bc15c60357019080d0c18820c3f06d283c4c1f92011b013c81f4404e60d270818821440fce127309c94002e0a16097704e880cd40082001d04fe8025c0016001f001281b1c03b606bf00108075c1dde0443024a8447c22620f2100e381b140d76070d04078211c216e07bd0a0681b042b7a07fd06ed8502a0017009704bb8007413fa09d104f682b240c42004102858402402320eef07c2815d4204202d50005807540d460847070681522001702d504bb8025c13a2001d04fe827b41592050b08048010402320eef07c283364084a046f006a8108c2042049502ba8447c038e144106438211c216e07fd03de84464034e000b08d282404005a088f058b83834137e11b9007082c1a05ab0977004b82744003a09fd04f682b240a1610090020804641dde0f85066c8108c2042049502ba842d4065a10d1085b81ff4281a09010a6a83c4c005a088f06288121c02821130808cc025c003a09fd0020827440a16097700e9807640232079f085d82bcc19b20575024a84084223e042303fc85104190e055703dc84524234a100f00168223c137e04f3044c84582023301d900e680c4c13a2050b04bb84024012e001d04fe827b415920041019a82a0402320a8b07c282bac03f30a7d076a829ec167a0b32808cc25dc13a20a810189823c40c4209fd066c8125406761021088f844c4084600d5023781094287a03210271813740aa20c87024381384283a0b090280804640fde07f504008245403f20cf9051e817f40bee056f02b681ccc03da07c507978085202330313008c8201c1026091501528174c147a118f02fe817dc0592056f02b6807b405aa0c9503e340466062608f101548174c147a118f02fe817dc0592056d007080b440231) (ReplayFast.packedGroup 2 0x3430620830fc047a01ed054b810de26b20850811ec3ef40fa101ed848e823c413c609a501d280f1c1c3605f30070808ec03da011300b283aca00bf095300e68213c00160e6503b381e040f06076506218074c108a0f6703d081e8c062608f10285825dc047a099704ce8268c13ee09f9041e820cc00be07fb0a8a80ca40b760ed7019c825c40666))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5fc82b8c16c4154d055383dd83b5c0ff610330894820cc12ee117704a98213c1cca076503c081d9c0f0603130478812c4095e11b708da84da412e6035701908138409c6) (ReplayFast.packedGroup 0 0x1f7823080d7c26e601f7030180854166a))))
def a12 : List (Nat × Nat) := [(5,0x3f41920c104c81e40b2041), (14,0x1e00d806b03541920c706002a014009904381e40d006102b010406a018), (32,0x7483601800b6054028013209604401e4070018), (47,0xfd07803581920a004c821c0f20680308164082018), (75,0xfd07483601ac0d506002e416c0ad054028013208804202000f206802b013408804101a80c0040018), (140,0x1b00d606a83401920b8054028013208703c81a00ac04d02400d4060018), (148,0x3f41d00e506a831015a0a9), (246,0x7e83e81e80e806e03601aa0d006603241800ad054829814008e0450220100071030813409004101c00d4060028), (251,0x5801fe0fd07d03d01d80e005e02bc1520a6050027c12c08e04382000c205002780b804001e), (252,0x1e20c905182000f206102c810406e035), (286,0x6b0300158080038815809a04101c00d4040005), (362,0x15a02e20a804502100f206801a80c005200a), (410,0x2c903c01c00a8049022810808003881a00c204f0268104070035014805002400a), (420,0x1fa0fa07403701aa0c505802b41560a9053028813209704a824811407c), (448,0x7e83e01e80f007503901ac0cc06002d415808003401840b20560220104070030), (479,0x2000fd07d037017a0ad05581e40ea035), (529,0x17808003f41f40f807983b01aa0bc05c82c812a08003c81a006e035), (530,0xf006002000fa071034014009a04101c00d4060020), (539,0x1fc0d6064831c1800b604381e40e206102b0104070030), (542,0x3f41aa0ad050027413208c), (566,0x7e83e81e80ec06e03001740b405602700f803c), (567,0x9483fc1e00c005802bc14c08e04001c40d00610278104070030), (572,0x1fa0f3076036c1aa0bc04f027010e07c), (615,0x7e83b01cc0e406a82f015e0ad055828813c09c049022810e07c), (620,0x53019806c030817c0b2050027813401e00c), (648,0x77036c1ac0d006302380ac04e), (666,0x3f41d40e906d83601aa0d106482a4144054), (670,0x3f41e60db06c0354128054), (681,0x7e83c01d00d806b03541a00c9060028013208703c81840ac04802080e0050018), (696,0x3f41e60db06c0354188054)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x53f86a284b8c072b122d03e8405be101a084502428213c123a031304bb81eec02de0d5301fb810ac0bae05db0912833241ec603b3005bc27dc1079005f80e68213c00160e6500e9821140eca0781041381e840ece078303d1807640a16097704a98017c133e09a104e780d0c18820c3f010a802dc0572037d0118808ac044e14b108948459409620f810569845ec236e11b50419825d40936041f01a682034074a07fb001c83ee4057e038b82cb810da057f089b0a94821bc0af5021584bb8034401aa00cb03fd84e1c152500b780e681e040f06005f04e780d0c188209cd04cf8264c10da084f048e8002c1cca076503b38076403a6031304788142c12ee02bf005b82144266607e701bc808541e06080d06a68382c0703025305424085611e2091d018984ccc1cca0ae309f08349c01fa1322805bc017c1342097700ec8073403a6084502858002c057e11b504c98213c1cca0313005b81fec065205bb020f80e5c06aa0bcd0406825cc12e207d1025a850f41da20487041981a94070206a90a328161c26da01578141849ca016f076504a981d9c0f02078304e780d0c18820c3f04cc8213c108a03130478802dc0fa2023d02a983f42016f09a104bb82114057e11b508db8274c139e09cd04cf826641326084f048e839940ece07830189823c408ea10b3005b80e5c101a039502d380e2c12e609710a1e8165c2a5a06dd041e8088405060baf087d851cc190a05110266814fc1dbe021501e58055c14720f8e82cbc267c132607e702cb839320b4f084f0732821140ece078303d1825dc225211650258812bc1f0209750a968169c0749039584bb80afc016e039704068213c123a031304788211413320475085981d9412a6076703c081e0c139e03430620830fc005a039481cbc0ce424fd039584bb82684057e034b0422846d4236e076504a981d9c0f02078304e780d0c18820c3f04cf826641cca039504b9812c4072e0a4f02cb81b74007a011b08c34165e1326084503b381e0c0f46059681cac267c1332099304368213c1cca084503b381e0c0f46097701aa82bd4072a083d0527854b40b2f07e70a9080eac07f70e4f01a3c14f41f0d00b7842782474062608f104228266408ea10b304d0825dc057e11b508db8267c1cca078303d180ca4069a0347005b82b4c0abe038b040680dec22fa150b054880fec20620283016e838040226104105f78038c0acf02c907d18170c012a0567095480fb2071709cf04d08267c133209930427824741cca031302f1825d406f2038b02cb81f9c107a06dd014182ebc28e60c8505c0851720bc7099f04c9821b4109e0e65042281d9c0f0607a304bb82bd40632083d0250854b40fce152107268393c075602a982b883e1a016f034701a681d9412a6076703c081e0c139e03430620830fc108a0999023a8226c1342097708da846dc133e099304368213c123a0e650189823c41b4a002d01a582bd40552083d005b8407c07f504758419810460ae6111a81fdc267c132607a303f38393408b603ab01c8c3e8c082100b78427824740626152d03f3811bc17921187087d802dc2645034b84ba80e44096102a9840680d1c069a084501948273c0f0609cd03b3837f413a6099f04c9821b4109e091d073281e8c06260977057a80c64107a152d03f384d242a420e4d072783eec0756050f07c3824c40b62057105bb812841f4202a907c9833ec15dd02bf83b28254c0ece078103c18273c06860c41061f827341342099f04cc8213c123a0e65042280c4c11e207bb06d280afc0ff6032902dd816940fa20439023a821440b52033901a58203407f60e0b008d837fa0b5308f104278247406260851099981f9c1cca097705498105c084213590a8d416960f76084f00148015404f20baf0a328154e190a111b0419411d6108a08f101898213c123a099904cf82684139a09cf015f81fec0b76032903b381d940f02078301a1831040f760da504a9830fc1326086d0732825dc0872047504b980ce412e2034b025a850f4101a03fb0243820cc29260dff001a8226c0fce011b058d8314408de0e0100898238c18ea08dd0006411d6108a05bb019481d9c0eca078103c18273c06860c4103dd836941342099f04c9839940f46097705498105c0842080d0a4981f9c2a360975024c854841c9a0e4f01d5814f426420ea0815fc1d9c0eca078103c180d0c188207bb06d28254c187e084f073281e8c12ee0f13001683f240236027903e88044c175e00e3007083214079201f701fc816ec013603f701b880d540672080d015f8382c10a102bf83b381d940f02078301a1831040f760da5061f837f41bda061102f9833c40a36047480fbc403c1bf60a1f02574017e12a601cd04278002c1cca01d3042280764062608f10285825dc00be02bf015780ae406fa023101158089c2252117708b281eec1066083d081983b5c101a07fb02a9826741346059701d2807dc067a097301998467c2532048302d4810f40b4a085102e9c03d4049e05c780fa83b6a0b530231099481eea0b4b084502438213c107a080d02cb81fec10660953048e839940eca0781041381e840ece078303d180c4c11e203430620830fc1136023d001c846cc0b4a05a781db81f9a0b4b089b073281b742a5200f100908048c10de00a3005e815ec01120c8106ac40ede1bfa04830a9083934137a03ab01dd80edc0a1e053d07fa83e1c0b160efd01ec8181c0c020b27026d817f203ef084f03dd820f4108a103304068165c1dae086d0732825dc06ae0321019680c64086e084f03dd820f40b2e07fb048e80c4c12ee132500fb4165e12a60379064681f9c0dba00f10763407de11e20313042781fec0eca095303b381e040f0603430620830fc047a09fb04d1820f40f76086d048e83994108a082703d081e8c074a0319055b800e409360499024e815ec0fce0e4d01db807da0af70313092f824740dba08a900908061405060f5100508028c16ae1179006f80224249101f7854b854841c9a03ab01dd83e1c0b62057104de8235c03ed) (ReplayFast.packedGroup 2 0x76703d181eec24560da502da817641f92108b075081f4404f20e4f023a83b7c175e14d10212843f202df084503b381e0c0f460f85019281214109e091d03b281e0406260977083984b9406ae080d00b781fec0b760ed7021084894199207bb01a180ecc1882083d061e827dc1e86122b013c84bba02df084501928213c123a03130478825dc02de))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x36901b780dcc0f7612e306d282e62076708450192825dc0a7e078103c18273c06860c4104bb82114090a09a1025a83d8c1452099906a98287c139a03250427839940eca) (ReplayFast.packedGroup 0 0xb7c21140eca07810189823c412ee016f04cc8273c1aa60343062080ecc0ff6))))
def a13 : List (Nat × Nat) := [(47,0x3f41e00d6064826410e0790308164082018), (91,0xd606883240ac04e), (171,0x17107f830017e0800388184082038), (183,0x1fa0f006c03581920c004c824811408604281e40d006102b01500a004802080e0060018), (251,0xd806803241680a8052828811008402400d4052005), (266,0x1ac0d5064826410e07902b0104072018), (340,0x1fa0ea07303901b60d806a8310144054), (351,0xf0067030016807903a01c40cc064030813c09a046021010407003701a80c005e0240110048014005), (419,0x1fa0ea07303901b60d806a8288128054), (421,0xd806803241520a7044021c090029), (448,0x14107803bc10007f03881a00a0030), (453,0x7e83981c80d806b032418e0c005b02b414c0a104c825010e07903881840ac05402080e006002e), (456,0x1fe0ea07202f81700b7053028812c036), (458,0x2e20d606002b010005602080e006a020), (459,0x6c02dc15209904a022010e018), (475,0x1fe0fd06c035419c0cc06483141600af05682a414c0a50510278138094049023811408702a013c09a02e), (509,0x1fa0ea07303901b00d505d028814209904a0248114054), (520,0x3f41aa0cd06482b411804c), (691,0x5e01fe0fd07c03dc1c80bc05b82d01660b0056828812408c04001e40ec06801e80e006a02c), (701,0xf0067030016807903a01c40cc064030813c09a046021010407003701a80c005e024011005002400a), (715,0x1fe0fd07303901b00d6056829814209904a01580a802e), (722,0xfd07803581aa0c9054023010006802b014008203801800b4010005), (724,0x7f03c01b00d606a83401920c005a826412c08703c81a00c20560240104070018), (739,0xfe06002000fe076037018409e04101f00e0060020), (745,0xfe06002000fe076038818409e04101c00dc060020)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x99f04228085413fa03130478825dc0f7614b10480838b4012e0075007b81fec0792080d00868214404d602408086c2034120212d502c08450c2a4e07e6807bc1f440f760e2d044d8321c062608f107ed84f1417ae0c8503f38061404420b6102c28214403ea0c9d073c401d60652032d003a4025e1202099f0643821140ece078303d180c4c11e211270428809ac2b2a01f503f383b6c095615b3007a80f84101a150901d480d340189005b84bb827f4190e04af02438120c0962049b04b9825d4225211650a24820cc042a095303b281e040ece0783018981bf406ae07fb019080cb409c204e301a183104187e089b003a827ac2066011f04068016c14c60097001c822f41162026f047d8314c01420e2b089381f9c021a085102c2809da00eb076504a981d9c187e089b03fd8321c13fa07a30189823c40f7614b1048083694005a022901168465c18ce07d10454815b413ce112703f3816ac10a204ab02c2807d4126213a08015c073403a60845010a8017c13fa078103c181e8c03b2000b0285825dc0056099f04e780d0c1882007502ae8389c1e4211b5089483e04090e097504b9803dc023e03f783fd80ec6083e0a92808fc1f4411fe083302ae81d9412a60767061f827f40f4603130478825dc047a0bd7086683fa41b4a139906428001c14e6039704288519c023e080c807bc07340eca095303b381e040f06050b00058074c03b2005f00158273c06860c41061f8211400ea055d0894820cc1136097708b2851241e42097507138121c0f4609fd07c0846d4236e02150189823c401ee0329005e81fea01ef01d900e68074c108a005f02858002c00ea055d0894825dc22ca144907908126c0f4609fd07c0800ac042a031301cb8203401ee08b10482823ec1c56112703f38161410a21467007a809de03ea0aaa807bc0734101a01d904bb8142c1e42049b04ba81e8c13fa01d302ae83e04108a11b508db80c4c11e2000b007b8214428ce011f807a84d540b8d00f782b680764039a01d30422844a412ee11650a24820cc0f4609fd07c08274c139e09cd04cf81d9c0f06031300058142c0c26114d02cb829cc0b5a06dd06e6822a41f5201850141805cc0a7a0277010383b7c0476107c805ec15b40eca095303b381e040f0609cf01a183104187e09cd04cf826640f46032d01a682f9c12020da500168319c188a08a905eb8044c0fce00e30070801e6099e03ca803ac1d9412a6076703c081e0c005609cf01a183104187e099f04c982114042a0c4307b381e840f4603130478825dc0f76090106d2802f40ff6032901e482034292607e7008f81f4411320029002a8046c00f20e010089819cc01ea00f70079810ec10a20e3f0309845340afe0e4f06f680f6c0ade03b1003a4047e108a0329021c8047a07930339053a4047e0ada076703b281e040f0609cf01a1831040f760da504808254c187e099904fe82034292607e7008f80e2c10a200f507008046c1bfe00550014849b207170613096f4047e101a090104a9827f4108a0977008f812c4095e0975024c8120c0715011f83f381d9c0eca078103c18273c06860c4106d282404139a099f04c9821140f4608f102a88155c0b3a004306e7838a402360e010705803dc10a20ef30a4680fea018b053d0727402f60ece076503c081e0c139e0343062081eec1b4a090104a9830fc139a099f04cc8085413fa07a304bb83c4c1f92011b016581f440226056d0071803842a6203cb00fb80fe40b7603f7004e82b6c06aa0613030c80ce4007714670164400ae108a02150436827f4104e076703c181e8c12ee003b03fd854541dae06fd019e825cc0672097104b580ccc0f76055102ab850f4101a0901041980f240fa20d29044f810dc0aa609e108a181f9c0dba1493007881aac023e012304568223c018a002b005e8523c1c2e093904a6842b20aa7083303e88227c101a084503fd816ec0652095304fe81d9c0f0607a30189825dc134a155f0a778381c136209b302748534c148a03eb07da83e1c1f16071702f9847f41466071504288519c01ea141507008117605f202ee821bc16ec0652095302d08167c0b4609a50aaf853bc1c0e09b10274817c40bfa14d3052181c6407d503c983dd82404101a0845019481d940f02076703c181e8c062608f104f3810e4200a0343062083694292607e70021815fc0b0a058304288519c0482083c8021c0f6407ba09ef01d580d1c1379003b84228085412a609fd03b281e040ece078303d180c4c12ee004302ae827ac20660e27079084da42252117707c08508c134a080d0243825cc1142098501ab80d0c065a04e1027183104187e005b0531800e4012e08bd04828311c224e0e2b0428850840075009784068157413fa031304788025c224e0e2b04288519c2842024180fa807b601ea0eda804bc20cc0aba11770790827f40ece031300f684534086d005b83b28254c0ece078103c1827f42846097708bb82694130a03430620830fc1142056d010a81e8c062608f1048083694005a0c4507008044c01ea00e108a0821420087021504a9821b413fa03130478825dc0f76090101e480d5c14ca035104b982034096204b50a1e8156c090e0833004b81f4417ae002707f48046c023a02d101208016c00861397014ec0a74153d03c983dd82404042a095304fe81d940f02076703c181e8c062608f104bb80ca40642032d01a183104187e0da50789800b403ee0fc9008d81f441c02011302b68279c01c600e1057e80f241d9e0833045082644122a0119058d83144090e0dbd0257812d40856055102ab825d4091e0ae3045481f9c1c8a045d026783c4410a203d907a283e1c03ea059b02d884fd402df051302f84017e039a01d3042281d9c0f0607a300ec80c4c11e2000b0285825dc1cca084f002f83e14090a0325029f805bc06fa023107b1844a40f7609a10711820cc1dae0d4501b681fec247207d0829fc0c9412ee00d10069803540ff607bb023ac0d4406d203b384cc8329a02df076703c181e8c1f0a084f048e8399402dd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x39701aa82034083e07fb008f802f410a2026b00fa8043601ea00f7876d822c4155500bd82b68267c289201cd04198321c03a60597053981b7404da016500c280574040e0b56804bc20cc0eca095303b381e040f0609cf01a183104187e089b04cf80854062608f1019481fec017a011e803ac1d9412a6076703c081e0c139e03430620830fc13a6) (ReplayFast.packedGroup 1 0x15c254c042a002b016080abc05720c870894845dc22ca04b1025783e041066144904ba825cc0936049902418121c00b6099f04e780d0c18820c3f044d801d4012e))))
def a14 : List (Nat × Nat) := [(21,0x1fa0f106c03581aa0d00648300144099049022811008704001e40c205902b0150090041010006002400a), (29,0x2f00fe07c035816c08003c81d00d0038), (33,0x3f41dc0e607203601aa0b005782b414c0a204f027012809204702280a802e), (47,0x1fa0f006b03241320790308164082018), (60,0x1fa0ec07303901aa0bc05802bc15a0a204f027012408c045021c0f802c), (98,0x3f41e60d806a82e814209904a0248114054), (123,0x3f819c0c004001fc0ec06e02f014009e04602080f8070020), (134,0x3f819c0c004001fc0ec06e02f014009e04602080e006e020), (183,0x8003f41e80ec070835417807c), (246,0x7f030010007f03b01b80bc04101c00dc060020), (288,0xfe06002000fe076037018409e04101c00dc060020), (315,0x7f033810007f03b01b80c2050027811807c00e), (334,0x17807c02000f207303400e006e035), (453,0x3fc1fa0f1076034015e070), (472,0x6a832416a0a904c8258110018), (473,0x3541920b50520284110085), (484,0x6c02dc16a09904a022010e018), (507,0x1ac0d506482a41320960440158068018), (558,0xa083f810007f03d01d80bc03e), (570,0x3601aa0c905c02d415209904a022010a018), (671,0x3601ac0d5064826410a07902b0104072018)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3db82898257412b6050b04bb80f6c097a15150194816ec0dfa097304b580ccc09ce04e90a1e8120c14060563050982844144a0f8b00d680ffc0a8504bd8732825dc203a042b019680d4c237a097304b8825ac066604b50a1e8120c090e056305128165c097a07b102a98201a0b2f07bf041b8154e11360436825ec3994097a114f03da820e402360437045b8382a097b0e6504a98226c086e07c1048b834c401ea0ee303d6851f4233a07ab022bc22ec26ed043784a98223c14da002d089e40f6e0a26095304ae8256c12ee102b069880f6c2a2a032902dd81bf412e6096b01998139c09d2143d02418280c0ac60543050982844144a0f8b01ffc1c74099a071b07c740f6e1cca095304ae8256c12ee101d021580c8406a611bd04b980ccc096a143d024183f5c0ac6092d051280f6c07f7077903ac84474187e09bb0ab88310207b709530815834c4214a0917077180ccc12d60971085f8257412b600f5055780914049e03db045d8239411d2102301fc851f40f9a0d37029384ed207f3095304ae8256c0f26075303ba853c4218e0c3e81edc254c205600f508528245c0666096b04b8821b41c1610b3008d8048c050606db09c082ebc11960089011b840dc28fa03a783ef84fca045f0e6504a9825dc151e08530407842dc0f7a08550447803d402da083f02478262c22ca04b500208120c0e1a033d04b880ccc04420d3d03e981fa413b60d4d05128158c045e05db053381ff2011b130505478254c12ee10b700468081c071307fd01b7c0ca40663042101a84081e0f7a088f04a9825dc2232002d01378176c225204b10257820d412e60487044d8457406ad008d83de8254c216e088f04078214c1cca095d04ad825dc013a07fd0a8a81bf4067a097304b8825ac066604b5024181c340ac602210509828940fa6008d001ec03c4007a0b530649402360ffa04390802837f410a6091702dd81e140ed20c430407820a40f4a0c1303f48276c2a4203dd04d2826f4077203c1046d8143c29a605f301f5808ec011a027106af85154050602e900894027e040e07e8804ec1ef4111e095304bb84464005a011b016580b2404de042b0a8a80274013e09730089812d4116e113a8137c254c12ee0353089e825cc1136026d8a1e820d2045f07bd04478214c1cca095304bb84464005a011b013c8382c1a4e08b7041f844f40bb611648110c223c2baa14648103c16ec12ba095b04ed810e42a42100501ee82694137a0dfd01e0805060a1e05fc802dc00ac0a16097704268274c00e2005b030f8433c0282017180ea8211200e300d500658356a00b7084f01888002c1cca002b04268274c13f6050b04bb8016c108a01a700ea805040c2a061b074b821441a62007106ab84da4101a01710a3782b8c1226136080b8c519c101a0851042780c44017a02c90461849f200e3084f04a9825dc29620071065b82994067203310a1c81fec234a09ad09fe401c60f760851042780c441cca095304068519c01ea02c9016880c0c059602dd0a3d8382c16da12a5069381f9c117608c3012982b8c107a0abb002a82ebc099a04b508ef801c4097a122303e840506109a09d304fd8254c12ee144f08f080e9c23bd005b842780c4400160e6500158213413a609fb0285843540a260615030d8153410a20d31002d80504045e091b00ea8051c02e2103304068519c290600bd00cfc0de40fcd017184278246c045e031107328274c0eca078104a98257412b6097703dd8067c14ca0339052e80c84065a07fb01a183104187e0a6d0016809e427660c5105d7805c41065019f83dd821441a620513042780c441cca09d303b281e04104e07a104bb8203428ce00f50a4182abc0fce024501278094c1312083d02988067c0ff615150194816ec12e204e706a6811ec13b6083303e885194060202dd013c80bbc05920949031e4067e0fce098904288203401ea07bb042780c441cca138500cdc353413b607d1081c8017e01ba0bd4802dc00ac109a09fb086a8185410a2050b04e98144c0a9a061b03b281e0412a6095d04ad8002c12ee0207002f8067c03360221053280ce414ba032103fd80d0c00b60d408110c213c13f602070a58807d410a20d3101888399413a6097704068519c01ea13610a4182abc0962143d03f38094c00820833098d8262412e203330a3e81f4200bf050b0005800ac109a09fb086a8185413a6051302a68081c0c36076503c08209c0f42086d00ef8017c18dd02078427807d410a20d3101888399413a609fb04bb840cc26d2080d0a3384d8428de00bc80fac244c122e016585718047e287a0832805ec2144101a00f5042783b8c155e07e701298262426d5005f84288213c06220e6504bb81eec2962088f002d81fec2a2a032902dd81bf40792033d04b9825c412d60333027382874101a14670a1e8158c1a7a0833051281f9c122e0d4d04ed8266c0b4a07d0802dc1eec111e084f0a588399412a609770536800b405960279069382b8c107a04b50a1e8460c090e0833019c804641136080d021583144013e02328015c002c0a160977047880c4c039a01d300ec81e8c0f06076703c081d94108a005f001583e14090a032507b2814fc1c4e0551064381eec1202005b04c982664133e09cf06a980d0c18820c3d06d2802f40ff605bb06a380dbc06e60ea1028d81f4400aa0e4f04198227c0236042f048a82c6c1c0208a304528220c0fce083d022b8160c1c5e03db01c4827cc082e03fe805ec1d9c0eca07bb03c081e0c139e0343062083694133e099904808155c190e0551042281e8c1f92108b03e88046c0ada0113021f8038407960097042882fa40fce03ab07c380ea40ae20e4e804bc184c227d00758215848cc06a9005b84bb821140ece078303d183e14090a0e2703dd824041eca0c8702a8827f4096a0dbd029f80c940eca0781083980d5c203a080d02dd82ecc199203430620830f41b4a12330a498271c0fce0e2f03bd400ae00be09fd00e68074c108a076503c081d9c0f0607a300ec80c4c11e2000b0285825dc0055) (ReplayFast.packedGroup 3 0xb370a11051283e2c119a090d00c780644182e0c0d060483e6c180a085d02cd81d640f2e0c31061f830041882085b042c830ac18520cc7061382fec136208d302cec30cc17fd059b84868233412a6102b085283f5c122e0ee302dd80ca410da095d04ad803d4155e02450127813341f1e074d044a830fc1882055305828166c1c160b6d0472823a4087605f301ae80fe40e960dd681aec257412b60d4d04cd80d74137a09f504f8804020b370917008d80a0c0db6133705d74154e28fa0439080281e4c185e0ccf0663412f612a6102b0698842941cca095d04ad825dc203a07ef021581ddc0eaa0321007a80d4c187e0973019983104287a0de301b08245c0a4e0aaf01ffc093c0fed))
def a15 : List (Nat × Nat) := [(21,0xfd06b03241320790308164082018), (30,0x2d8150076034010407003701780a402c008), (45,0x1fa0d6064826410e07902c8158082018), (47,0x94830010004101f00e006a02d), (56,0x3601ac0a004c822010e07902b0104072018), (58,0x3e01b00d606002d81680a804f026412808804280e0030007), (70,0x7f83f41e00d806a83401920c005b02a01440a004c821c0f207603401800ae0540240104070018), (75,0x1fe0fd07883b01d20d506482f014407c), (78,0x7c03801b00d506803241800b6054028013208704001e40ec068030012008203801a80c0030005), (79,0x2000ff07e83b81c00d506802d415a0a6050027813208e044021c0c002e), (94,0xfe078037c1ac0c005b02a414c08704001d80d005e02b0140082030), (143,0x6b03541920c604c8158098048), (160,0x8003f41f40f4076036c1aa0bc), (178,0xd606a832413208702b0138098048), (184,0x1ac0d403c81640ac049), (205,0xfe07703581800b605782a014c09e04702000fe06802b010407c03801b80d405c008), (207,0x1ac0a9053821c0ac02e), (250,0xd606a832413208703881580a2048), (259,0x3e41c00d806a83401920a8050026410e079034018009004101c00d4030005), (272,0x3c015008003881a009a03801800b4052005), (279,0x7f03c01c00d806a83401920c005b02a01440a004c821c0f207603401800ae0540240104070018), (310,0x7003541920c604c8180098048), (311,0x12907003601aa0d006482e014009904381800900350120060010005), (408,0x7c836016a0a004c8250110018), (430,0x3f81f60ee06e03681800bc05b02bc14c0a004f025011c08703f80dc05c01c), (439,0x7c83601aa0b50500264110018), (452,0x1f20e006c03541400990440180068018), (467,0x15c07203501980c802e011004800c004), (493,0x7f03f41f00f0070837c1ac0d506803241800b6054028814009904382000ec06802c815c0a804802080e006a018), (508,0xae05102781380870170078038004), (509,0xb60510278138092045021006c004), (511,0x19c0b403f81c40de034), (539,0xd506803241700a8050026410e06802400e006a0300148060018005), (555,0x60021010004402080f80700350168084028005), (606,0xfe07c03c01c20df06c03541920c005b02d01500a2050026410e08003b01a009004101c00d0030004), (681,0x1840b260fe07e83b81aa0c005b02d415a0a6051028013c09904701fc06e02e), (715,0x1e00d506803301920b8054028013208703801a009003801a80c0030005), (717,0x7f03f41e40f0074839c1c80dc06d03581aa0d3068033c1980c606002d816a0a8053028814009e04c824811c08a043821010007603401980bc05702080e0060004), (718,0xc985f905d02d8074036)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2310a1b81ed41226024f044d84dfc233a07ab045d822bc006e13528006c002c1cca005b00e78072c03820953001583bbc0a1609770006832dc06720a5d020e850e42a1e008b05478214c0f4a0829085b81ef40ffa083f0447829b4005a09130165809e42062027305d782dec05920d2703f48095c0496093302de80a3c10aa0989022d831fc20f211bf03e94022e12ee0cb7020e8543c06721439053280cb414ba0e6504a98257412b60681086a8144c260a062502a68022c10c608650433821a4031e080103e08406c18220843042b8223c005a02cb013c83c3c12260cfb01648217c2062027305d782dec0b7a0295014783e740fda0257012583c6c18fe0c410a8d83bec2715018f84ad8218c12ba08650621825dc083a150f019c850e41cca0953069880b940936096f024c8063c05fe07ff03fb8223c12260a530a8f84df404f207d90ad98015427c200290124c276c0f89018f8698821a410ce0513020e8399412ee02490712843c40f7e085f008d80b2c111e002d096d80b240b7a018f0243811ec0719018f8732833c409d60a0d05018150c1f1608d700c780fb61f5e145501e1c037c0225024986988144c083a0e6501248245c1dc60917073280f0c0f5a0a6d013c84e2204930249045f8230c1226082f03db811ec1f920dad03e6409261cca024903db84dfc14a6024f03d580a0c050e03db80b980f5e115e0bd68124c21a410ce088f0536800b405960279068580b241a4e027305d782dec0b7a02950147820bc04920c85063f8410c1132115e81e1c3994122e03c303db84dfc14a6024f08ce80a1c177d03c3848b8226c111e0a6d00168088405960279062880b241a4e02730243816f40f9a02530275841e41406045902a140b961cca086d018c8546c045e07ff03fb81f6412260ee28117c254c045e10f1042081fac05ea0299807c83442045f00fb00d6c03e41dc60193812883b9201f70abb03d6803be230a0a528045c144c12ee0cb7020e8543c06721439053280c8414ba0e6504a9821b4214a10bf0815834c40116077703ca81fcc0eaa07f706388244c14a6024f077180c0405ba0287013c806b405e602c9024d825240b7a02e500b980a64115a008d849b8015201170977065b810742a1e03390a1c8297412a6095d04ad80234011610c308a9811ec19520a2902b18283414160a19050d81754176a04eb050283e340a860f8b04db8272c081e071301f64022e12a6102b085f8429412ee0cb7020e8543c06721439053280c841cca095d04ad8245c1dc601ad024d8126401b6008b012982abc0b2a15b3007d84f8413b6022e8045c254c214a10bf006d825dc06720cb7020e829940642150f0732840ac122e0ee300d68126412de049b004681934247e067d0196818ac0d2a0a5d0325850e40c5a0685031c819c410da095d04ad818bc1e46008b0894812bc0cd6048302438138c09ba0db5032d81a3c0cde063300778235c1396022f083c84e240fc6079303ef81d4c0eea0301016e80a1c0512024f063682e6c05e602c900bd83c9c1292092700c9806e2045f0e6503e681e440ee6075107d58294c049e0c41016e80a1c1ebe02c900b9823a4115a11008077c12640936067f04a9840ac214a069f03368193c1cca066303488257412b60675032c819e40a8609bb0503828140d2e06670077808bc0fc6075303ba8418c18820faa8077c1f340f22075107d584df4075a00ef01dac53d410b900db848b8036a075b0773060d8310418560cc68117c1a1c0936065f04b78190c0d3a063703458276c134a13e101ee80f0c080200fd01d6818fc0c8e065300c8c18ec0c51008b848b83b8c0942056305068282c143605d502758280c0a860f8b04db8272c119a090d00c780644081e03ed047a8022c0e2e022f09c481f8c0ea6030101438093c1c6a0c73017981c5405c1022f81eb80f640e0a09db01da406b612a6086d04ae8256c0632151b04c3834640ea6077504dd844d2011b09530815842fc214a0977020e8543c0672143907328257412b6040300468126c093201ad08618454c08f6056305068282c14320a1b05da813ac140a0f8d038f83e2a035b00f5048b83b8c155e1379012984ef40fc609db03e68036e204608bb08594023612a6102b0852825dc287a151b07eb84d8c122e030109c44003600160e65002d8073c039601c104ae8256c00560eef0285825dc011a022f086a8144c0c4a061b02a680f6c097a059b0a8a80ca40b7606fd04b9825c412d603330273813a4287a048302438280c0ac6092d050982844144a0f8b00c780644035a05430006820440f621367040380884122e07c70771810e4200a07db02d0826f2001b0869060b8303418120f9b0602821740666096b04b880cf40652095b04328257410c60c4304a98169c0aa60fc303da820e41b4a00f5069e81f8428fa113303e5800a400aa011b06288382c16da00e500068239401b60c7682d3c21a410ce0e2503df8215c10be088f007a834f40fd6147d03ea800a400aa011b008a82db401b6145482a9c0ccc12d60971019e8257412b6055303e08223c044207d7021c84014137a003d02d2c1fb40b4309db08874154e122e033304b5825c412e605bb04ad803d41dc60aaf01228093c099a0f8f03a68154c0f5a147d03d582c1428ca0283018082db405de043b03a5817ca0aa7095b07c781d3401ea09170199825ac12e205bb0194821a410ce086504318223c04420553058281f0c0b420e0b05b6823a40876035d02f94168602360283016880154175e02c9049a82e820aa700f50199825ac12e205bb04ad825741886147d021c840140aa60c2f06208216c185605a107058168e11ca08e906654168612b6011b0091837fc270207130a694166e12ee07ef0215820040ffe07af01a9846f4111e033d04b9825c412d60333069e812d4287a07d9024181fd40ac602210512851f40f8904bd82898399412a6095d04ad825dc20560d31025e85454065205bb037e825cc12e2096b01998139c09d2143d02418280c0ac6054304968284c0b35) (ReplayFast.packedGroup 3 0x497024b06cc8464c101e0c150725810062496038d847480f0a0117076904368256c12ee085500b6856cc01f200f503f48203c27c20f028006c016c039e01c1001583bbc0016050b04bb80034057a02c1015c80df42252117708b2812bc0dfa0483024384074065a025b09828022a04b700a904294022e045a09770a2c8126409360975004584c02045b07c10114c08c410ad008b84ad8254c22aa086304ae821941886148b04348219c1cca0d310045830ec0f7e0841041b808a4045a088f00168226c121e0c4506238313418a600a309ba84b6c014207eb006f80374249607d5061a8063c05e6095108b94063e13b6025b013384734186d008b84a9845541cca))
def a16 : List (Nat × Nat) := [(6,0x3f41e00d606a83401920a8050026410e07902c8104070018), (69,0x56807f03c01c00c9058026410e08003b01c40d006002b813c082030), (70,0x12805401d40d006501c00c0052008), (109,0x78030015008003881a009a04101c00d405a029), (119,0x7802a010007f03881a009e03801a80c0052005), (125,0x1e00ae054023c10e08003f81c40d003801a80c005c005), (199,0x3a11c5c1cc0af056829811c07f037819809e02e), (200,0x8003fc1fa0fc07d83e81f00f707b03d01e00ef07703b01d60ea074839c1cc0e5072038c1c40e006f83781b80db06d03641ae0d606a034c1a40cc065832802a), (201,0xfe06002000fe07603881780a204101f00e006002f), (214,0xfe078030010007f03b01c40d005e02080e006002f), (276,0x1fc0f003f01e40d2029), (278,0x1fc0f005401f80f2069), (279,0x1fc0f0067030015c0a8047821c10007f03b01a00bc04101c00d4060005), (292,0xb405882bc06802c), (293,0x57d0a003fc1dc0e0068830015e0a204382000e407103781a80c8060027810808203801a80c005c022), (301,0x1e00e005401e40d2060), (332,0x17e07f02000fe07602f013c08202f), (370,0x7f03e01e00d806803381920c606002d01500a604b022010e08003f81d80d005e0240104070005), (454,0xa0030010004101c00d406001d), (470,0x6102b482b014409e04e0248058022), (474,0x184417403a), (481,0x140060020008203801a80c004001d), (491,0xa0030010004101c00d405a00f), (493,0x29c140067030010006e02f014009e04602080e006a02d), (502,0x1bb8afa140060028810005a021010407403801a80c004401e), (512,0x6ec2be85001800a2040010808203a01c00d4060022), (721,0xb7857d04f0270082021), (722,0x7f03b81760ad05302380fc02e)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x152303ea80374006e0b6d003bc047400ed02d9807a8389410be076d03c48310c105607a70298814cc1a6e0f91046c80b6405920d1f014a80a3c17720e1f0170830d411a2124a816cc0b4405b205d480e2c03d4248a0de50091807140bab011500dc8249428a903b7840884dbc0fd501af817c80bdc060603b6804ac02540591013d8015827ec21aa061b002d8073c12ee000d0285846dc26d2051302a684c1401460ed708198002c1cca01cb00e08254c1dde013d00d7825bc12d604b50a1e80d5c090e032d0231816540baa05d784898245c105d05d58078806c4214e08430400820e41136103105808089c05060281062a806d416da009100604165626ce08090489806c208c70989055d81fb40fb60201052980c0426c501af80e0806bc118609130421820241a6200f5076d8116404a2059480d7c0704035e01b104218204c100210310113803c4050602dd0140806d4076f0b6d0115c394c059101b1869883b8a035f01cb00e0808ac035e01b1022c8118c01ea05950125c093c155d022b89b381f6c1a6209dd022c8344a044f02010a8f406be035e084302ca834c408b101af810084de408b20462809ec25dc102207ff042b821041a620459009e8060c2a0e08c300c64060e0fd6098900c1406361c4a085f04ad81db412ba078906218210410ae082b03d3839942a0e08a906958099411ca08e9099884dd4280e083680c1c210410ae07eb04ee834b2027b09fb0732825dc2252117702588126c049500a38285800341dae103300058399400b601cf00e08254c12ba095b001583bbc12ee02bd016080ae406fa112908b280634119209fb01ad81e140ed2083f041a8203c0ffa0c4301e38028c12e2097501bc83234238e0357094c81fa401c600e102718138401e2103f064282d320147000b0777807041cca02bd04bb8073c06fa11650464827ec06b61129041a840cc101e050b076b81ff412b6076904ae81e14188603c704a9842dc113602270115808c4107e082903d28304c1346099d08bb80ae40396086d01d2800e424be00a3094c82b1409060487071e80cf40666119f08d9810f4029e02550078822a40baa013d00d780edc0006086f09258305423220931004484e0403060c610635805d4124e145481dbc22a401e2089b02eb80534076e017482ebc03c424be1455008a804841d220fd5005041756107e08a90078809540ffa125f04ad81da412ba078506218254c216e082903d28304c0776000304378492c182a1191004484e0403060c61096982d5a077703bb00b980ede030a0c4d00c0c22ec0229014f841a820fc12ba095b01db81fa20147103304fd8203c1dae07fd04a9842dc0072125f04ad81da412ba07850621820fc105207a5060980d6c134608c90732825dc12e6049b024c8127406ae032101968053c04aa00f1045480eec02e6018500c080a1c1b2600a308bc816c62496054180448499a077701fb00ff851541f5e01150123c037c15c1014f83fe8254c216e0039092f8256c0ed2095d03c28310c107e082903d281fa41c9a05b1006f8038c01ba00e1092581f4c182a03ab01dd804a4187204cf08bc8091c029e08d7023080d7c0a8205c38143805ea0b6307fd092f8256c0ed2095d03c28310c107e082903d28304c0142012100c082db40226146b0457851540b1e017780a6805da0b4f07d3022bc0374238503c7841f820a40f4a0c13042a807f4049e00f5095283b6c115e08e5047484cc2031b097701be8459422ee1129076b840cc1cca095309b4846dc236a04b10257825cc0936048701ab80cb409c604e100c68214c216e083f041a8511c101e07fd01188166c0b4202550078808ec078e09e303e98115c1f7903c784bb845dc2252095304ad82694284603a501e38386c207d023b811d829441dd905a184bb845dc12a607e904ee83934134a142301dcc0ee40749059b841f8215404eb01fd09bc40636260a13010125808c40456022702a98245c031a080103fb81fbc1a62137880c6c092c0aa6091704a9821b404ea102b06988116404ce080903ae8208c0efe079b007a8165404a20d4f076d80be405f6030104578239411d212db08ba8438c27060b73049880224031a0c6882cac54040fc5026789ba8099a0aa708390403820bc1a6200f50207c244c26f9027584ad8218c12ba08650621821a410ce024b04a98226c122e040f06088210c10260c0f0100846cc08b20463012a82d5c01e20185014383bb41c960d93008a82db404ea124b045d8038c01ba0c85061a831340fae05f3061b800e4097b0a3707674118e0fda137109b98277419fd045b851a80f8208b315b304e58150c137604688207c245c11360d310207803e404a21375017583b6c11761377062381f340072041d84f180e92081f0917044d8099c101207e3007a8277426d603a50129800e405d60edb045d8311a04cf137d09bc8540a04970811042b82104106e00f506988243c17d607eb09b584cd404ce02fb09bd805ca001b000b07328016c039e01cb00e08254c12ba002b07778142c12ee000d04648265c133a09a304fd827dc13f2035b05478304c0f4a07850414842dc0f7a083f041a8096c1f3a089b0110831040fa6043d00458092c0b6a06110201809e42062027305d7843ec0fd20c85011d836640712011b04478254c12ee002d0207825c412ea004101ab8505c172d040f84ae8256c1c9a116f02318118416da00e3056d4100e0b6a07bd04478446400aa07fd0659809c60652042105e54092e1cca09a304fd80d6c151e09f7041f8096c0f0a095d03d2820a418260f9d06208022c133a07bd04a9842dc13f20835011081f4c087a088f04cb8232412b60977012581ff42a2a032902dd80f240872097304b880ccc101e0dfd0af3855541c9a152101d5826f40a1e053d0750812a409060f8702c5841e41ed604630300817dc0476027106af80a0c05d20b6c8125c256c0ed2095d03c28310c04b607bd04a9842dc105207a505478232414da011b0165809e4059211790818809cc21f6029501478092c0fd1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xc57046c80b84124a01b88044c245c1a1e0d5f016880b3c046e01150060822dc0112009107394024e0a4e053102998262c21aa061b09828144c26ce0807048b806c40fb609dd04d28024c19aa103507c380b6401fa04690557827bc27b102d981ec80f8404a611af013980c0405ba02f3016481794052205f30130c0f0416090093812781324155e15b309b9401ee0a66098b04a9821b40f4e082b040881ffc214a0857041b8226c01ea01af017580bbc127e03b70695834bc04c204cd003d804ec012202c9014a80a3c19010091816880b3c16da01150060822ec012600910625401ee04c2093f0408803d41c4a085f04ad81db412ba078906218254c214a082b03d38149c0a62053300e2801ec05b2) (ReplayFast.packedGroup 1 0x25c1dd418860089014a80a44051e0c7d05dc8464c14b20c81042f8226c027605310299807140096039f0447800b406a203210196834dc1f22))))
def a17 : List (Nat × Nat) := [(6,0x1fa0f006b03541920a8050026410e07902c8104070018), (37,0xfd07c03c01d20e607203841be0d806b035419e0cb063030016c0ae05482981440a004c824811408804202000fe07b03c81d80e206a03401980ae04e026812008804202080f807003701a80c005c02200c0058014006), (59,0xa082b007803001680a804800c), (61,0x3f81fa0f807803981c80e106f83581aa0d0067833018c0c005b02d01520a6051028013208704001e40ec070034015c09004402080e0060016), (72,0xbc830016c08404001d808804101f00e006e0350180058018005), (73,0x7e83c01cc0e4070837c1aa0d0067833018c0c005b02a414c0a2050026411008704001e40ec07103401800a804101c00d806a030), (74,0x2f00f804001e40ec06801e80e006a033), (81,0x1fa0f006b03541920a004c821c0f206902c8104070018), (158,0x7e83c01c20d606a83381920a004c821c10007902c8104070018), (167,0x3fc1fa0e006c035419c0cc06483141600ad054829814a0a204f027012808e04381800a802e), (187,0x14e06701b80b6050027813408c00e), (192,0xa0030010004101f00e0060009), (193,0x1fc0f0074833817c0a9053021c0e002e), (198,0xfe07803601aa0ce064830014408804382000ec07002f014009004101c00dc06a02f), (215,0x2fe0f806002d810007903b01a008203e01c00dc06a016), (216,0xfe07803841be08003f81d80e2068028010406002f), (275,0x1e00df06702000e206802b813c08c02f), (277,0x2f013607c02d810007903b01a007c03d01c00dc06a016), (285,0xf006002000fa071037014009a04101f00dc06a030), (291,0x14105a01d008203801a809003a014), (293,0x7f03c010007f03b01c40d005e028013c07c030), (304,0x3c01da0ea072033015608d), (307,0xfe078039819c0c005b02a414c08e04001fc0f207603881780a004f0230104070030), (312,0xfd07c83d01aa0b50568290132034), (314,0x3f819c0c003f81e40ec07102b814009e04602080e006e030), (476,0xe805802b41560a90530234110028), (477,0x37715f419c0c005a028810808003a01b80ae050027811808804202080f807403801a80c004802200a0038018005), (483,0x15f41fc0e0067030014408003c81d80e206002b814009a04101c00dc06a030), (513,0x2500fd07c83801aa0ad05402640d006002080e0060005), (519,0x1fc0ce06002000fe076038817809e04602080f8070030), (526,0x3a015a0a90530290110028), (555,0xf007002b010006e030014009a04101a80c005a024), (556,0xfe06f835819c0c005f82d80bc041), (557,0x7783ac17c0b0057829811c02e), (561,0x3f81e00df06702d811e08704001d80e206802b810406002e), (606,0x3ec1d80eb05e02b414802c), (672,0x6ed07001a80cc06403000dc06a033), (681,0x3f81c20df06703301800b604001d80e204c0230104070030), (714,0x3f81fa0f0070837c1a00ce05b026410007603881a00c005402080d806002f), (717,0x3f81c00ce06001e40ec071030015c0a004602080e006e030), (720,0x7f83a01c00d506803241520a6050026410e06002400b8050018), (723,0x78038015808003701800a004d02080d4060024), (728,0xafa0e005101a80cc064030010807403701a80cc04401c), (737,0xb883380dc05e028013c094046), (747,0x6703300e2051)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2c904618037401ce024504a482ebc0ff20239064482e82006f084903dc808c4062209fb04a9825dc1226003703fc8545412e6033908ef8202c289e0515030a81534109602030025c03d404950037842481ee40462095308a88478404f2061506e28212a001b002b000680c44151e031501ad84352001b00a30285800341dae103300058399400b601cf00e58070412a6086d04ae8256c00560eef04bb8012c10a607a503c281da4105210b7040781ff41886007b001b827dc091e098b0a1f84da4236e11b50097812d406320a97024381c34067a0333048b8226c052e009104f180b24134a05bd014a80a44051e015d04c2809cc175e0b7b073d8321403fe02550a39809341b6e145d08c983b7c11b20c1502f98492c0a3e000304748037c158e0d9280ffc214c122e07e900ff80f72006f000d0819800ac0096080f04298028c12a60977041f8244c006e097104ba825b421e5003780158012c10a6083f04898256c0ed2095d03c28310c0a16000d076b81ff42066080f041481e94182600a300058399400b601cf00e5807041dde0977001b8268c051200f100da8157c085203a303758572a0513099d04a9842dc1dae07fd0429820fc122609f9041a80a5c087a089b04d18265c00f6103304078399410da095d04ad825dc0fd20e4d0a9080eac1fea02f3014480c6c0632033d0199826f41bfa08db0287814d4164e025305cb8136c09a604830243813741f0e009101a88162c1ed602c9068280f640c0203bf02fb40c6e132e095d04ad825cc093204a3024e8396c025202a904de40bce12ba095b02da8157c0852061102ee83e4c05c3036507d040a5e1136085303e98037427a1028983f48268c132e0289024c815540b160f4d07b540a26107e10eb04d18265c0fd20e4d04fc820d410a6091304078399412a6086d04ae8256c12ee0297018c80cf406660545046d8143c0bc20a03012980b84172e0559014440b86216e09f9041a8226c1346080f04298399409520487004880b240b7a029100ae813a4069202d98a3281f4a04a7095b03b4825740f0a0c43041481e94182608530a35803cc01d60253087d40a5e107e10eb04d18265c0fd20e4d04fc820d410a6091307328126c093a0093014b80f6408c2054502878280c051205b9027540a5e122610fb087a844220513085302878280c0ae204eb07c380a5c07560d5f012cc08fc0fa500938429820fc1226095b03b4825740f0a0c43041481e941826146b0079803ac21f6058f088480a0c050e08af00bd8044c029a0fd4801bc012c0056083f04ad81da412ba078506218142c001a0ed703fe840cc101e082903d28304c10a600a300058399400b601cf00e5807041dde012f00da81fa413120093001b406d6122601c10078840c4050602dd0725804540592145500ae807ec036a151e8097c157c085211bc801bc25dc0fd209dd04d28228412a610b7003d83934236a11b70429820fc1226095b03b4825740f0a0c43076b81ff42066080f041481e9418260e650436800dc096a143d018c8121c0e1a033d0199846cc03fe146b0079803ac025e10fb00fd8094e050603ec80ffc2284101e0953085b8214c12ba095b004880b240522015d05d785194190a07d301de82614099d012f8429820fc1226095b03b4825740f0a0c43041481e941826146b0079803ac21f6058f02c380a0c05ba0f870164824c4052a01b900978464c182a040080dcc244c21f60289014380a0c0372110900bd8248c115e03c307d7400de12ee09a503f48393410a6083f04898256c0ed2095d03c28310c0ffa080f041481e9418260e6504b98126c06ae0353072d80c84006e03d9087d80964050601fb00ff8392c07d9003784bb825cc06ae0321045082a5c0ffa080f04a9842dc10a6095d04ad811541f7609bd012981f4c2846031b006e800dc0942102f02b883214047e0db907c34094e0a1e03ab012980b3e206a0f8703008445a04b30853041f8244c12ba095b0884843ec115e0283016e8044c17ae0d05007181f4c078204ce8049c00ac00960853041f8244c0a16000b002d80704039601cf00068028c12a60eef085b801ec1dae07fd08198203c012600f108188089c05ba01b5024d805741da20d0e8049c20fc21d6097708db846d4152e0ed703fe840cc101e07e904ee83934134a025904b98024c08520352812cc2a5c10da09770a1e80c640666054504dd826cc0a1e0fbb0aaf80eac04a6103507c3817fc222d0093845081fa41c9a083f08758214c122607fd04a9842dc1cca097704b98126c06ae035301908024c07b20461022a818140a8a050f012981f4c01ba003706ca840bc088211f88129c0ef4078203ab009ec40d40bf90093841f843ac10a609130884843ec0b0e0603045780a0c05ba103505eb8044c1a0a07d3007180f040bf1007b876b81ff42066080f04298399412a6086d04bb8215401ea016d041f827dc091e098b09b4846dc096a0ed1018c8121c0e1a033d048b8226c035e00910a3880b2428ea147700ae809ca009700a30285800341dae103300058399400b601cf00e58070412a6086d04ae8256c00560eef04bb827ec21aa051309828153426d211b708da8186c027a048f04c5845940a660531029382bd4096a143d019e8121c00f6146300498012c01e201af06a88429c1072089b048b80244059205bd0148805742062027305d78519404b20c8503eb8133413c60d55076f8532202bb0283014084cba0097103302998262c1dae007b0a318149c0a62051304a98257412b6004b03d48429c0f16082d03b78304426e207ed041c8226c18860f0f04ee8245c10be09a5013980a0c05ba0285013d8392c059202910060816241f0e023704c283b7c27b6013b064280f8402ba015f0ad98248428aa0114811bc1f5c038b00dd087b404ee12ba095b069b80ea42abd00c183f6827741e2a137304f7802262b6604688025c40cc0a66098b076b801ec28c6053104a9821b412ba095b007a806bc05d60d870177851b4048a024f012984dbc099a079303ef81d4c0095) (ReplayFast.packedGroup 2 0x15f50a3784c04083e049b010081fe423c2061509bc8212a006f08490188827ec104a079d04a9842ec1cca086d04bb81ee40462088f001b820ec091e098b0a3c812c4096a11df042582874289e0515030d815340ac614bb0298824b414560a25057a80cf40672080b007a834f40fca147d03e7800a400aa011b017a80b2c04f20e0b05b683d2c05de))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x9fb04a9825dc289e11e102198477a03ff084904898212c01bf024f00fe8028e01ea0aae803dc072c1076091302858355c1016031104fd8073c038209530005825dc0582) (ReplayFast.packedGroup 0 0x24d840580c441aa20f4b0122c4dbc0fc9007b84fd8142c12ee146f0247801ea0473))))
def a18 : List (Nat × Nat) := [(6,0xfd07803581aa0c9050026410e07902c8104070018), (27,0x7e83c01c20d806a03241800a8050026410e07903b01800ae0540240104070018), (37,0xfe07802000fe07603881a00bc050027810406e030), (61,0x1fa0e106a03241520a004c821c0f207103481800b205702080e0060018), (68,0x3f81800bf05d02d813c041), (73,0xff078038019c0c005782a414408704001a00c005e026811808203f01c00dc06a030), (81,0xfe07802000fe07603881b80d005e028010406e030), (96,0x7f03b81800b6054829813c08e04381f808202e), (111,0xfe07802000fe07603881a00ae050027810406e030), (151,0x1f20d506803241520a004c821c090018), (157,0xe106f833c1980af055827011a087), (158,0x2000fd07d03b01d40e606e03541780a2), (174,0xb8830016c08003b01d408203e01c00dc06a016), (218,0x1bb8afa0f807803381800b605102000f207103401640ae04f021010407003701a80c005e022), (220,0x1bb8afa0ff07803bc1ac0ce060028810007603881b80d005e02b813c08c04202080e8070035018008803c016), (226,0x12c05601c409a04101a80c005a005), (255,0x7f03c01a808003b01a00ae054027810406e030), (283,0x2580fe05601f80e204d02080d4060005), (284,0x10007e83841b00d406482801320870300150090018), (290,0x3f81c20df06a033c1800b6054829811c06f02a010406e02e), (294,0x2fc0fe070837c1a80cf06002d81520a604701fc0f207102f015c0a8041), (297,0x1fe0f007003001520a204382000d006002d014008203f01c00dc06a030), (300,0x1c00ac03881b40c004d), (331,0x3c01c00ac04001a00c0050026810406a005), (359,0x8083fc1fa0fa07503981c80db06a82fc1640a2), (364,0x170078038015808003881a00c004d), (368,0x7f83e41ee0ea05682a414a0a2)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb04bb8054421a2009d03fe854540dfa033d04b980ce412e2096b01998321c0ab604b50a1e81c34013e0855018480532013f080f02dd8223c281a09fd04a98256c12ee061308a6805d402fa07e90ab0815fc013e07d307f08080e005202430073c039c1ee1017d86ec82e5202eb00f109388555c0fd1014d819c8203c0666096b04b880cf40ffa088f04808215401ea0d3d03f4827841a9a058302c2820fc288e01fd099a83b6c05f202f5017b80bec060608af0472823a416da13810164805d4087602e90483805342929015184bb8157420660f21089484594101e049b0a238054410aa030900764054612ee0e270790825cc06ae04e102718254c0aba09fd04f58508c0ada117704d284da40c26114d0893845040bfa070101e28298a01db083f042a807f426aa00f5095282aac05f208af045880452013b050b00158016c039600cb00068254c1dde01cf0079842dc108e140d04fe8070400160977086882404111e002d01018081c086e10d3004e80ad4062a0309018682154229a11d706f6844dc07ea0a650003c001c162d009d84a9827f4216e10d10447800b4281a11190a0c805f40596011b08698081c1202095b03b4825740f0a0c43041481e9418260977004e833ec05920a65019c82974052a028f000380c8418a204870257812d40aa2055704ba8126c091e083f0142805440c26114d0ac48475c276e08a909dc82db4106a08e50474803b405230faf00fdc07ec1dc10151841f8215403fa01508142c230c288e0fc9078e81f4a02a313f504808254c216e1119008d8215425b6083f00be8223c21a6095b03b4825740f0a0c43069c8543413c2015107e482c6c022a011303e98229c2b6600e301af8133c16e90151841f820a40f4a0c130457823a428aa0d2300b98492c02a2025f812f8499a040709530777842dc21a2088f04808503413fa000b0285825dc057a02c10643808c42622112908b281bf4237a04870a2384074085611c1000382154274e10c104f382cec274a139f02d5403ce13a6061f0867808e201970977006880354019600b904e98211c0ffa080f019c82a4a017300cb006a80344196e1481040583b5c0fdd000d80058399400b601cf00e58070400560eef0285825dc001a08c504d08274c151e085304238080c013611b708da802e4091e117d025a83b44101e070d007981ff4065205bb020f82f340fa614650141804541c16143f042a403ce13a60853048b825dc22fa080f02478254c216e0a8f04e7827341342099f04cc8264c118a0e6504ae8256c216602970212803cc048a0dfd0a1f84744022a02c90141816f4051e10fb05d78132c1b6e0c850a2e83b7c079603af04f982f7c207e0f8702ff8135c0b5d024584078214c10aa1333070581fa40506037900afc51fc04e500f384e9825dc22fa080f024781e1412ba07a504148304c1f3a0c41042982a3c133e099304628399412a6008b018d843cc0522097103768397a017309d305478026c12b6076904ae81e1418860953085b8211c105207a506098214c134208c50732825dc107e0913005c81ff4065205bb020f80e5c06aa0bcd0407825cc0fa604b50a1e82264090e070d0a32808fc0506028500af8045401ca014d0075c03cc01d60fae805cc3994133e09d3042982a3c0f0a095d03d2820a418260f9d0620820fc0116091304d0825dc108e009b08da846dc12a610b704e7827341332099304628256c048a00b9018d81fa40372029101bc804540652041f014180d5421f609730021812d4052e070c818dc244c15fd029184e98267c151e08c508e88273412ba09cf04ad837f410a609930732825dc0fd203790726806e4022a0283087d82ebc07b20c85022a8393c1f76050f01488343c0b6a055f0214818440746070302fd40a460a1e045502de80a44234205f303008038c222e0441012bc0eac1f0d01b984e981fa406f2085304c98231412ba095b0a358094c21f608db01418393c17ae152103e9402e610a6083f04898256c0ed2095d03c28310c105207a506098399412a60977019c84d0421e60283024d804541c96146b00798094c0172025700fd806e2048b0853048982a3c1cca095d04bb8203c0672041b01bd84d0415260a91014180b74022a0bd7008982fbc0fa600e302df8159a013709d303c2825740f4a0829060983e7418820953085b8211c10a609a104c9823141cca095b04bb81ef4048a083f0247812d4090e070d048b80884113607d3017982154013607fd019480f24101e0255008a803c424e207e902c6852341cd1009b83e9842dc0f7a088f042982684118a0e65088c800b40236027906288044c175e009b018cc038c190a01f70a9840bce13a6076904298231410da095b099981fa41e06080f07058046c04aa0289888c81ff2048b095304e9842dc0f7a088f03c2825740f4a0829060983e741882084703b48214c139e09cd04d08267c132608c507328256c12ee09130045837f4048a07fd019480f24101e15550a9780954022a00ad04b8825d406aa04210a8d409560f7a088f03b48214c02360283002a837fc175e0029064281f4c049b04390a98402b6133e09930726816ec065208c5093880f6421f60283013c8044c00ae0dff021d802b429a609f30727814f407d5024584298244c0f7a088f0732844641f92011b013c81f4c022a0113087d840c4175e12710070810fc0fd20c8501ec837b412e2097503088546a0407095b04e981da412ba078506218254c1dde10b700e58211c105207a506098214c151e09cf04e682684133e099304628002c1cca01cf00e08142c12ee02b901be8096c0462146f0af4844a422ca04af08da845ec12ea049b01a68107c106a1447041f8121c101e03a502cd81ff41136003907dc8497c029e00f1012a822a4022a03bb003dc21bc1c05000d80058399400b601cf00e5807040056050b00068042c109209fb0188800dc1aae13690405808e40c2a061b042584c0401ea0203003d807fc1076098b012680be41c1608c30a4180914155d024d84258080c0499) (ReplayFast.packedGroup 2 0x1f701b881264099d0003842a80c2412a610b700168223c1202095b03b4825740f0a0c430423850340f4a0c1304fe825dc190e14d50988808c404d6112908b28126c09060487038684eac107e14470a868061417e20c4500fe812ac02f608a7000180cb40a7a0f3e804ec254c00560eef02858016c039601cf00658003401e610b70423827f40382))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x78504ae81e9410520c1307ce83104108e076904fe821b412b60977042a80c2400061119086983f24023607d3008a8044c17d200f500708038c0fd2080f0a9880f2c1e06) (ReplayFast.packedGroup 0 0x7))))
def a19 : List (Nat × Nat) := [(1,0x3f81fa0f107003601ac0c906002c01500a20508278138099046021c108079030015c0a804802080e006a0300148080010005), (3,0xb405402540e806801e00e006a0300148090010005), (6,0x3f41e00d6064826410e07902c8104070018), (61,0x141038813c06002f0100054018005), (77,0x7e83c01b00c906002a01440a104c821c10007603401800ae0540240104070018), (78,0x1fa0d6064828013208703c8164082018), (86,0x2b403fc1fa0f006c03541800b605a82bc1500a6051028413209204502000e206802a014008203f01c00dc06803001700a4014008), (92,0x1b00a004c822010e07902a0104072018), (101,0x1b00c904c821c0f206002a0104072018), (115,0x5602a00fa06c034010407002d0148090018008), (117,0xddc57d051016808404101f80dc04401c), (118,0x1fc0fd078838019c0c906002a410007903b01800ae0500230104070037), (121,0x3f41e20e106c03241320870300150090018), (175,0x2e00fe078030016c0af056829813c08e04001fc0e206802800dc06002e), (186,0xff078838014c08e030010407e037), (190,0x2d815007603400f807003701780a402c008), (220,0x3fc1e00c0054828814209904382000d0060028010407e03801b80d406002e), (253,0x14e067016c0ae050027813408c00e), (257,0x5602a00fa068026810407002d0148030010005), (290,0x1fc0f0070030016c0ad054827811c08704001a00c005002080e0060020), (294,0x3f41d80b5056829014202c), (298,0xad014107e83c01c00b5054028411408003401800a004101c00dc060005), (299,0x3c81cc0e405782b41560a2), (303,0x6ed07001fc0e406f03501900c004f), (324,0x12807002d01500680300104070005), (328,0x37715f429c0ce051015c0a004f026811808403a011007803800e), (377,0x15a01fa0f006303001500a104c822010e08003f81a00c005002080e0060005), (396,0x3f41b00d006482d015a0a80510284110084036812008203d01a80b0052005), (397,0x780300100071034013c08203801b80c005e020)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x78103b38399412ee09d30804827ec0072005b030d836ac289e0b43028b820cc0a620343048b8310425ee01b1061e8369404f207e7091e8142401d3103903fd4016e109e023104fd84c04059202dd097b8349c122e03d0801cc2144109e09d304fd820f414a602dd01648186c1b560b430286834c4261e0542800cc2c540eca078103b38142c12ee09d30804827ec21aa051301928440c20e6061b02a682ac413921233061e83104068608d506b2825fc220e101d06a9817ac0726109900ea83d8a002709d304fd8000c00560eef00058142c12ee01c100e58073c00720849057980c4420a2009d04258016c01da0013009080064134a09e304ee81f3c0fca00f9009182db401ba00e903fc809a40b6e00648091c212c109207e50128803e420a2031107328274c13f60123014180be424760d270175848841076055f0a5d4006620a20e6504e9827ec12ee001901ab82a2414be096702148202c096a130100ff813141075012184e9827ec12ee096304b0812bc25e6055f074b4004e0582037d0009403b613a609fb04bb848c401c2001904d280e7407360196800cc006412ee09d30804827ec1c420a6509108259c0aaa055f025a84c04026e0dc08070c27ec12ee096304b0812bc073e017e802dc212406220af304fd81ee425e2005a804ec2bcc20a209d304fd825dc0c2a145705a1820ec242e12f2802dc1d8c0ec2097704e9840241f8207b906d282bcc13f6084b002d81fe4064612f300bf810841d2d005b83dc82bcc20a208490732827ec01420073002d81f94013a09db03e782ef401b60279041883bfc1ab900a183dc827ec1186091707e4820c40f9e057306ae4016e0f720af308288212400b6007304c781f92013b07b90424834fc1a6607cf006d820c200e70dd505304016e15e610510424820ec02620a530127807f4050e0f4f002bc358c1d6d003984bb8274c201209fb097f843540a26130507c284f3416220625030d81534192209b50823834c4006a075700068278c13ba0ad505898037401f2025105e9400d62012151501948009e19160a6501a24003616220a8d0118832440a260e6504fd8003417f2088b001383f2415aa09db0589800a627520a608013c2a3419220b11045b8230c03620b1304ed82b5401b600dd001383dc4190a06d08006c2c44151a023107328223c14da02cb013c80b240b7a000d04618245c1f920af1099e815cc15a9000d854682c4417ee0baf05898321413b606d1011082b520007002b07778002c0a16097704a98016c038201cb00e78032c001a09fd00798211c216e009d04628267c0006055d071383c84236e112908b28121c12ea0973024d8511c0052003501d881ff2006b050b0079827f40aba11d904bb8211c229a0613089484594288e083f0790825d4236a099f04628254c1dde10b70a068475c006a0311053982eec224e056f03f481f4c115210cd00138476c00e500358285825dc01e6084708a68184c23ae09fd02ae84764225211650a23820fc1e420975071381c34090e11b508db8273c139a099f04cc8264c118a09530777842dc281a00cb04ae8256c001601130168800d400ae158508928107c08520d05001c83ee415820ded003dc16b41ff20ede802bc04740c2610b704238223c005a0bf10622822a4065a07e902bf82eec008611c4801ac04840a16097700798211c229a061308eb827f40aba11d9089484594288e083f0790825d4236a0e2704e782734133e099904c98231412a60eef085b85034019602b908e085614224a034d020f800e41f7200a10893801ec029d0029841f81574281a09fd04a9825dc10aa030909aa807f401da080f0aec8106c072e09010447856341526032d076d800d40ffa15b306228560c0dfe13aa8001c0274133e09990462800ac0a16005b00e58073c0196000d007981e1412ba0eef03d2820a418260f9d06208254c216e084700e0821b400160977086882404111e000303fe80ca40b7603c90407805340c26114d00a88015c0622030d0a1582be4005207e9089782e5401e2017d064582bd401c2083e8014c267c28560613042381ff40b76032904a9842dc111e140d04fe8257412b6057f05dd84b7c21c2055702b783ed40fa6053d0694800a41ee20e4f021d805ee07ca03fc802bc25dc108e0953085b81e1412ba07a504148304c1f3a0c41046282664133e07fd040780534229a05bb01948223c120209cf04e68264c12b6017b08b2815f40aa2055b02ab8080402360055002b8324c00520dcf012181fa20403057d03098203c0ffa090104a98044c022a043b007a849c402ea00f103068182c225e0fe50a2e82904291a03fd00c2c34a40fa5017b84bb8211c12a610b703c2825740f4a0829060983e74188208c504cc8267c0ffa080f00a6845340c260329044782404139e09cd04c98503412b6083f00bd815440ab6055700c2850f4288e154703f4815fc04020115008d8015400ae002906e78090e008607d28100c03d424e2060d030583f940402053d02a240616108e07fd02dd80ca4111e090104cf82664132608c503b48257412b609750250805d41d42011507278046c085e005506ff80ff4005209f30087405ee107e0953085b8223c120208470a06827f412ba095b04bb844a4096204af0a23825d4093204830aa3805d40fd2011502bf8046c00861535002a405460c2609530777842dc111e090104ad81da412ba078506218072c108e140d041481e94182609fd00e78002c0a160977015e8321c29aa0e2d096a82cec22521165024d816040fd207d30a238559c107d014d8447824040ed2095b042a80c2401ea0115008d80be4029a005506ff800a408be07d280a6c2154061209fd064384d3c1c59009f899a820fa000709530079842dc108e10d1044782404133e08c504fe8032c12ee000303098453423ae009f088c8434c02360113018880c3414e612df05f68155c0fd2083f07ef8038611521578804fc254c12ee0c8708e0844a422ca14468001c254c216e088f04808273c139a099f04cc823140005) (ReplayFast.packedGroup 3 0x73078103b3839940a16097704e98402413f60851001c8016c28ce02b1053284c0412ce0323018e812d40ff603430620830f401da04c701e88245c01b60073098181f4201db04b5041e804d42429005b84288213c0f760231018882c540eca078103b38399412ee09d30804827ec00b6061b06d58513c16860517041980d0c122e0c41097b806c4187a0da5013c81f9c1e8609db0406840e419d9003980098002c00560003000c8211403aa01a7042780c44162a076503c081d9c0a16097704e98402413f600390a3380ac414ca130104b382584063a04b504d280d0c0ef9003984288213c0f760231018882c540eca))
def a20 : List (Nat × Nat) := [(1,0xfd06b032413208703c8164082018), (6,0x2b403f81fa0f807803841be0d806a83241800b1054028811608604202000f207602a0104070035), (9,0x7e83c01c20d606482640f205902b8104070018), (12,0x1fa0e106b03541920c004c82180f206002c8158070018), (19,0x6c035814009e04c825c1280920440218108018), (20,0x6002a010007f034010407003001780a4040007), (26,0x3601ac0d505a828013c0990440218108018), (28,0xfe07e83c01c20d60648300150099043021410007903a01c40d006002c815809004101c00a403000a), (43,0x53819c08603701780a004f0230058010007), (57,0x7802a010007f03881a00a003801800bc052007), (61,0x10007f83f41f40f107603a01aa0d005e82c015a0a204f024811407c), (78,0x1fe0fd07083601ac0d4064826410c06002b8150090018), (79,0x5f81fc0ef070033810007f030015c082037), (80,0x7e83841a80c906002a010a08003881a00a805102080e006a008), (112,0x1c20d806482a413208d0428120052018), (116,0x12806b02d01580a80340158070008), (118,0x3601ac0d006703241880880430158090007), (189,0x7a03cc1780bb05a8290128034), (194,0x7203801580a8052821c0c0029)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4b10a1e82a2406fa000d079e80e64071e0ac907c28546c27ee002500108154c08c609170771400861082083703f582044121e13e28006c25dc13f604f7025a8120c0962037d04e9813e42a2a143d0294840240ac600410515800841f0a13cd057580034208d0021827b812c406fa04f90a8d8335c115600210012c215c0fda02270421400860962037d0a8d8399405ca10a5085f83f5c122e0ee3000fc4e240fc60017814382bb20007000b0285825dc0006002500ed8077411da01d100eb82134108a09fb04e98433c21aa05130982839940c4a061b02a682144002e12fd02428489406fa04b502dd816e4145207fb067883944072a0122800bc000c03b601d10426827ec03ae08450982821440a1609d30289815341a6210d5030d81894219e084f0005839941dde0021047680774004a001f04bb82c5403ea001708db800ac266607e704c48277406f2003108be820f41a260a53007e82a8a00631467005e400ae12ee09fb0285846dc109e084500fa821441a620e6503b381e0c055e037d0118851bc22ee116507c0825d40936135f01338106c26750017842782114162a01f50428834c41cca051304fd823b412ee14b1099981f9c002e04af025a833c412e6048f09b08286c101a04e7027580d3c14060154800bc2c54109e084500fa8214413f614b1099981f9c13120e6502898274c12ee04830243811ec1066001703fd80ca40b7604e90501800ac094205630a8d828ac144a033901998203428fa0e0b035081f420057032900fa821441a6209fb04bb845940962153909b08383c082e080c800bc2c54131207bb042781d940f02076703c18036c0fa209db06aa82694068608a10620830fc00270ddb05364000e0016050b04bb800ac1dde0003000982134161a010b00e08072c039e0325000b8034401a600d503fe811d40f790017858680c94090a0f0904bb82134241e12eb03b581e1c002e08c504cc8267c134209cf06a983d8c096a1215050f828a4010a0dbd07138321c21a20031018880c540612030d095d821540bbe0571051f815f425ba0e4f0ad5841ec0fa604550064400c60ed6076903c281e1c0f4a0829060983e7418820da504808321c12ee099906a98287c139e09a104cf82314064a0485078482134010e085503098402c0afa12d9079b800c40ffa03e302dd80dcc085e0055008d804540ce612710ac381834147e128a8018c2404006211d709e74021e120208c5019281dac0f0e008703fe816ec06e60ea1002a8393c02360115007a8203c082e003e8043c2404133e0999046281dac0f0e003107e4801540fa6011b0165815b402260be901648038c0fd205bd01e583a8423a9008584bb826641aa608c5019283994151e085301be802141a8a036901b681f4c0ffa00dd093282f5c11720917008e8518421fd008581be8214c151e0e6504bb826641aa60a1f04e782734118a078503c381e9410520c1307ce83104064a0485090781da40ed607bd02b1836940b6a05d902ed842641d420355028f8146c1c9e1233041a85344122e003f006d800c4084a07d3002a83b7c04f21169083e400fe17c207fc800bc25dc109a0b0d09078121425d6078503c381e9410520c1307ce83104064a1073097280d5c101e0017001f82324134609fd04fb827e406b60e23073282a3c107e083502cd8229400de0ed706a280e4c06da07fd03e984b3c01ba1465013d835d200df0b0d090781da40ed607bd012d83d0c1b4a12e8801fc25dc161a032501ab8483c20e6123304e2826e4136e084d098e8203c090a12eb07b1812d4242a0a29001f8389c190e10d107a182ecc018e10e90032c38bc0fd1003f8972825dc1ec605db0907841cc101e032501ab8005c1cca0a8f042980df400320ed706a280e64071e07fd03e9842541a660cb9041a8245c28ca0d5f01408057421d200f503f4821540b1a136c800cc214c12ee0f630242812d41452120f03de8158c19d2122b050c809e4130202d9087f4004e0006002b00058142c12ee09fb04e9800640026061f086783b4c168605490286800fc162a084500ea8016c10a203090032815741c4e122104b381dc41561006583b281d9c0f02097704e98402406860c41061e82c540f760da5003781dc400ca035704b3836f200df07bb048082c5413a609fb04bb8299424420967019182584190e04b5007681fec05260531026281f9c261209a5007c8046c13ce0b6d006e81f4200cb097703b88489a007f09d304fd800ac00320013030f82d0c289e10cf0285825dc2012000300058072c039e0763057981d841f82105104188027425e6084b04b380c8c12c203090713812bc096a07f903dc8321c026e090106d284854052604c503f28269401f20a610451800fc13ce011b0043802140f9e1015001cc01bc16d9001984e9827ec0006002b00058142c01a200d9006980b0c2b32130104e480064162a006503fd4006613a609fb0285825dc03960015097f801940ff100158579800d415d500138005839940a16097704e98402413f6000300158004c0ece078103b282c54109e0311000c82114034e01d5002d8214400720015009084c0402460283016e80b2428ce0a6504b380c8c12c2031d025a81fec06860c41061e803b4098a09a504f1827740fa212d103f3404c601f20b6c8091c213c062209fb0693820f407a2052702988245c28ca0baf092181f42024309fb02af810a4032d001580098142c00560003000580064108a01d5002d82144109e0311058a83d9c0eca078103d081d9c1cca097704e98402413f60eef016080abc06fa02310980812bc244200650698811fc12c60967040681fec10660ab1007a8272424660345061e800541882085901a18309c136208d5028b8441c1cae0c2b007181f4410b60b6d044f808fc1802011d017c82cb4257e0c20802dc2c540eca078103b3825dc13a6100904fd8185417ea145705a1815240a2e03430620830f401da09670558829940ee1003980098213c0f7602310005800ac00060019042280754034e0311058a81d940071) (ReplayFast.packedGroup 2 0x378852808bc0ffd002b819d81254223e11310241813740ac6002582e7813fa001b0ef104e9827ec0006000b0285825dc036e01b300e080734039601cf091a8003415e6084b043680cec01e60cd9088f800dc06120e6501be83cf4071e080b057a807fc1075000d891a8274c12ee100904fd8433c21aa05130732818940c36054d027b814a409f2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xd6105364007e0a52052f04bb83604006e0e65000f84fdc070a008500d881eb4010f0b4b09c4402162a0a0840801bc215c0fda151f04214007e1156003700d88007c0f59) (ReplayFast.packedGroup 0 0xc98479821b40fb200fb09df402f60f6e151f0a4b40216214a07bf042081ffc0fd6))))
def a21 : List (Nat × Nat) := [(1,0x3f41ac0c904c81e40b2041), (6,0x3f41c20c904c82100f205902b8104070018), (9,0x5402100d004401c00d406002900a0030010005), (10,0x3601ac0a004f02641100860420150068018), (11,0x17106701fc0e205e028013c08c00e), (12,0x3f41f00f007003601aa0d0067832415009904282000d006002400e006e030), (15,0x1fc0f0070837c1ae0c906002dc1680a804c821c10808003c81d80d00500230104070008), (16,0x7f03c019c0cc05b02b810007f03b01c00bc046), (18,0x7383601ae0d206302dc12c056), (21,0x3e01e00d806b83541a00c905b82a013209504381a00ac048), (24,0xfe078037c1ac0c005b02a414c08704001e40d005e02b0140082030), (27,0xfe078033815c08003f01a00bc046), (28,0x14006002000da04101f00e005a02b), (31,0xfd07a03801760b805b82500c0034), (45,0x7f83f41c20d806b03241320860300158090018), (50,0x3c41c00cf05f02980c002e), (55,0x2b403c01c00a804301e40c004602080dc02c00e), (66,0x1e00ce05a02b815008403f81c00d005e0280118070030), (67,0x3c019c0ae05401fc0f2071034014008203801800a404c008), (94,0x1e00ce06302a013208804382000e206802f011806c028), (100,0xf005a02b81500a6047821c10007f03881a00cc03801b00c005c027), (144,0x7c83841920a904c8214090018), (152,0xa0030010007f02080f007002f)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x33f04b380c9c063a0a89025a826f40bb60493024b833c414160a1900a38337c014201a700d6805cc036e0913048b83574105d01b784aa826f4036e07b703f1801cc0aed01b784a9825542a3e0d27012781a6c0ea6077503c781eb203670c4101a0405ce12aa09bd0229805ca035b095304aa8114406c207f703bb81d541b8a0c41048980636049e075a80b9c2554137a0e6500178244c02e5002f84aa826f40f6e05770445849dc005e07cc80b9c547c1a4e024f014180a1c02e608af04558229417ae148d0983402861cca09550976841440ec20fc103fc820ec1b4a08a500508005c1b8901478001814b40a520525000583994001a09d30285825dc201209fb082f84a4c0ffe07bf04208222c034e127700a38102c0fd5014784aa81f54005f09db0959400b613a609fb04bb841b4090a0d4a8006c274c0a160977080483bc413f60003000580034005e08f101898074c03b2020901088051c0c3e002d07c282bcc208e051304f58153c278e0aeb0a8a80ca40b760cf68016c274c12ee100904fd815d4092a033b081083364223e0f210020800b401f3052b07e7400b612ee04950790827ec223e11570898803e4214e084b040083c7c0f82101b0447800b4287a048700aac3144029f089b041c403e612ee0d8102ab815440bb6115704ad827ec13a6061f092b80c4c11e2011b028980c8409c600f902a781d3c0b3e12ac808dc1fe40fca11510089c046c02d100f984bb836040676049504ad827ec13a6061f092b8144c064204e3026e8153c09fe052d015281714080a040704de83ed419ae15a50a68838e4132a05fd0850810c428420113076d80b4401f20d0503ec4051e005e021100ec8074c13a6050b04bb840241de209fb00018002c028e0f8508bf82bcc12fa104702898053c248e0c9080a7c2c441cca031304788274c13f6097700a784ccc162609db056a8054405060d27013982c3c0b220f5880a8c382c17ae0a8b057580cfc2a29014f858880c4c12ee037d011883a64254e0a8d0587856541d250147801780844041a020900ec8074c001a0ef104e9827ec0006000b0285825dc092a033b0810802f422620147029582c240c2a04dd0aee4051e13f6111f08988287413a61021019d812540aea095b073280c4c11e2097708048051c1096085704008144c0642143d02438138c09ba0839027f814042636042505138151c0a4a052d03eb826f41dbe014d8a68817da028f097704fd81254067609d3066c8447c0bb6151b089882874204205750732804fc287a04dd027f81404144e02a502b18355c0a5201350068404fe1092133303f2400be13a6050b04bb840241de209fb0001848d4028a05290297800bc0c3e10cf07698513c027e0f85064882c3c15e600f105788411c03aa0a8304878278423be02a3007a82c4c092e030905f5404fe13a609fb0285825dc0aea0495081084694288201d503fc400be0006050b04fd805140a5e0529091a83bc4001609770732800cc027e002f079e8324416220b0f05418244c049e02a3007a84df4155e037d09534051613a6054d029183a2a0287052906b58186c1d2d013f8001848d40066002f058882a34046209d30285825dc20120ef107c2826bc192213cd00058399413f60b0f04898294c049e0301016e80a1c04f2008105798069c01e20a83015184a9405920d31030d83a2a01e30af3053280cfc2a2a0bf3057540206161e0a8d06488274c0a26054d029784a9415160a65019482bac14da0bf9044580cba0067031101848215a005f000304fd802f413a60977066c840840676049502ba8002c1cca12350285800bc00660f3d0656810a426020529029780204027e01d500a1800dc1092080b0151804d2010300030297814a40852033b024a832b413f600bd0005839940a160977088f844c423be039301cc81204010210a704258215c0fda0813078f8210c10020bf3007882c0413821377006cc2bf40fad008180408030c01f20251006c8230c12260edb0071c0a8c101100d98061803e4026a0bf7015180a0c0fde0b6d007180374210900c383ed80a8c01b100818424821040ffe07eb04088069c04ca007f806184a920067002f0001827ec017a033b04e9815d400160e65091a800341de2050b04bb800cc03aa084b042481fe422a211ab013c815341a4e00558294820ea006709d304bb833640676049502ba83994246a100904fd8447c226211df02ed80104143a13010a8d850e42a1e05630292814bc19ae0a1302e7850741f12003308538215c10860801078d8406c122610608019c2434119a08ab04ca827ec223e09d304bb833640bb61131050e8158c125a102102ba821b41cca0145007d800cc117e08c30489805a4107607f703db8046c17e60dfb05de82704210d00338128803e4121a08cd013983b8c266602830180809e404fa02a3014d822ec11ca08e905b680bb40db60081003f82dc412120925044982dbc18f20b73079a800cc00a900fb8455821b40f5a07d9007d81e4c0ea607e306e282d641226024f014383382028b09d302ba8399413f610a503df81ffc0fd60a6d0447800b402361161007ec22dc17d1002f8001827ec017a09d304bb833642042033b024a815d412b6000b0732848d4001a050b0804843540a260cf501908186c0a9a05290296814bc137a08d9001783cf4195a00fd009f8050c006e0123009a80a8c268601378a8f82022026b01b1006c4048e108207eb040880476054613e2807ec27ec017a09d3081080cec092a0575043683bc40a1609770898850f409ca04dd00ef813fc03c200f304168215c0fda08130421800dc01e2091305388417201e70e65015280344035a00d983ed81f8c01ab00f50069c244c049500d1842081ffc0fd60811041b8243c031900bd80a280df4223d002f8297814a4092a086d0732827ec0a1609770a2c810ac1b02002b009f8050c028e0037000f80a8c053e0085005e84e24010e0301013c809f411e6138f05e38335c019200f90a8f80944266602ed03fb8239411d20b710789800bc2705) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x789041581db41c4a129303ff8204410820c43042f8069c054600f5011980b44060602d7008a80bbc1186145500bcc249c02f100a180068000c0a1609fb00a28496406fa052f0296814a40a4a123500058399412aa09d304bb840241de200a1019185454061601cb064c8359a039701ad04a982554136201b303db815dc038300c70404406ce1362003304898349c049e03010143809e4254a07b103bc81d642ae201b280d6c417c102207bf0063c078c018e0f428050c00340006050b04fd8051424b209d30005825dc01420041027a812d412ce0173882d8051e0bb6101c8050c142c0006000d04fd80514005a125901be814bc0a5a05290292848d40066000b07328255413a60977080483bc414ca) (ReplayFast.packedGroup 1 0x4560006050b04fd805140a5e0529091a800cc00160e6500068255413a60977080483bc40f4e))))
def a22 : List (Nat × Nat) := [(6,0x1fa0e1064826410807902c8104070018), (22,0x1c20df06c035c1aa0c904c8214090018), (23,0x1fa0ec06d034019c0c905a02bc1500a004f027012408503a01a009c04101c00d4060014), (25,0xfe07802040f2041), (42,0x1c20df06b83500a804e), (63,0x7f03e010007f03c81d00dc06802f010406e035), (64,0x15a02fc14e09403f81fa0e106c035c1aa0d006702a0132088043021010007903701a00c005002080e0060018), (80,0x1fa0f0070832415009903f81e40c00590240104070018), (94,0xf006b834019209904381e40d2059), (97,0x1fc0f006702d815c08003f81e40e206802f010406002e), (99,0x16c0a804b81fc0f206802080dc052007), (104,0xfe07803601aa0ce06603241800b605a02b814408804382000ec07002f0120082038), (105,0x3f81e008003f81d80e206802f013c07c030), (106,0x7f03c010007f03b01c40d005e027810406e030), (108,0x7f03f419a0bc05802900fc02c), (113,0x19c0b603f81e40ee04e), (120,0x3601ae0d405b82801380990440218108018), (121,0x3f81ee0f006c035419c0cc064830016c0b4057028811008704001fc0f206802f0120082038), (124,0x7f83841ae0c905b826410e056), (125,0x3c01ae0ce06482d015c0a8047821c10007f03c81c40d006602f015809004201c00c005c012), (126,0xa0030010007f02080e005e00d), (137,0x9483000fe07902080e005e020), (138,0x7e83e01e00e106482d816809903f81e40e0068030016408c04101d00e003000e), (141,0xd406002d015c0a804201fc0f206802a0104070020), (142,0x3f819c08003f81e40bc050027811806e02f), (145,0x7f03c019c0b605702000fe07903801780a0046), (154,0x7f03c01c20df06702d815c08003f81d80e206802f0140082030), (155,0x1e00ce05b02000e206802f011806c02f), (159,0x7803501800ae04001fc0d00540280104070020), (161,0x3f81fa0e106c035c1a00cf0600280100060), (162,0x7e83841bc0d806b8340132060), (163,0xe906c03001720b4054028013209404401e4070018), (166,0x2000fd07a03981c80dc05e02ec14407c), (167,0xfe06601f801a005), (168,0x2800d806b8300140099044021810808003f81c408203801800b4040018), (170,0x2520fe06602100fc0440120050010005), (185,0xe906c035c1800b4054028013209404401e4070018), (188,0x14e06701ec0bc05b028013c08c00e), (198,0x2b405c419c0a804502180fe07103401780a004f01c00c005200a), (214,0x1e00b6054025c10a07f03c81c00d0041), (217,0xfe078036819c0bb05b02a014409e049022810c07f03c81c40d005e0278104070030), (219,0x3c01b40ce05702a013c09c049021410007f03c81c40d005e0280118070030), (224,0x33816c0a804b81fc0f20680270104052007), (229,0x3f81e00da06702ec16c0a8051027812e09204281fc0f206802f0104070030)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := ReplayFast.packedGroup 1 0x6ec069c002e0809007a8073c0fee0233006e8379a039f0e5503e64005e122600170693407361076080b048980a8c26f1
def a23 : List (Nat × Nat) := [(11,0x3c019c07f03c81c40d005e027811806000e), (110,0xfd07c03c019c0c005d82d81680b0057829011808003f81e40e206802f01640aa04602080e006000e), (230,0x1fc0d4067030016c07f03c81c40bc0540230104070030), (231,0xfd06702ec1600af052023009c02c)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val) < 2834 ∧ newAt (outRef (0+i.val)) = (0+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val) < 2834 ∧ newAt (outRef (64+i.val)) = (64+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val) < 2834 ∧ newAt (outRef (128+i.val)) = (128+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val) < 2834 ∧ newAt (outRef (192+i.val)) = (192+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val) < 2834 ∧ newAt (outRef (256+i.val)) = (256+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val) < 2834 ∧ newAt (outRef (320+i.val)) = (320+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val) < 2834 ∧ newAt (outRef (384+i.val)) = (384+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val) < 2834 ∧ newAt (outRef (448+i.val)) = (448+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 57, outRef (512+i.val) < 2834 ∧ newAt (outRef (512+i.val)) = (512+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeEq (i : Nat) (hi : i < 569) : outRef (i) < 2834 ∧ newAt (outRef (i)) = (i) := by
  by_cases hp0_4 : i < 256
  · by_cases hp0_2 : i < 128
    · by_cases hp0_1 : i < 64
      · have h := routePg0 ⟨i-0,by omega⟩
        rw [show 0+(i-0)=i by omega] at h
        exact h
      · have h := routePg1 ⟨i-64,by omega⟩
        rw [show 64+(i-64)=i by omega] at h
        exact h
    · by_cases hp2_3 : i < 192
      · have h := routePg2 ⟨i-128,by omega⟩
        rw [show 128+(i-128)=i by omega] at h
        exact h
      · have h := routePg3 ⟨i-192,by omega⟩
        rw [show 192+(i-192)=i by omega] at h
        exact h
  · by_cases hp4_6 : i < 384
    · by_cases hp4_5 : i < 320
      · have h := routePg4 ⟨i-256,by omega⟩
        rw [show 256+(i-256)=i by omega] at h
        exact h
      · have h := routePg5 ⟨i-320,by omega⟩
        rw [show 320+(i-320)=i by omega] at h
        exact h
    · by_cases hp6_7 : i < 448
      · have h := routePg6 ⟨i-384,by omega⟩
        rw [show 384+(i-384)=i by omega] at h
        exact h
      · by_cases hp7_8 : i < 512
        · have h := routePg7 ⟨i-448,by omega⟩
          rw [show 448+(i-448)=i by omega] at h
          exact h
        · have h := routePg8 ⟨i-512,by omega⟩
          rw [show 512+(i-512)=i by omega] at h
          exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val) < 569 → wantedMask (newAt (0+i.val)) = get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val) < 569 → wantedMask (newAt (64+i.val)) = get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val) < 569 → wantedMask (newAt (128+i.val)) = get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val) < 569 → wantedMask (newAt (192+i.val)) = get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val) < 569 → wantedMask (newAt (256+i.val)) = get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val) < 569 → wantedMask (newAt (320+i.val)) = get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val) < 569 → wantedMask (newAt (384+i.val)) = get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val) < 569 → wantedMask (newAt (448+i.val)) = get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val) < 569 → wantedMask (newAt (512+i.val)) = get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val) < 569 → wantedMask (newAt (576+i.val)) = get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val) < 569 → wantedMask (newAt (640+i.val)) = get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val) < 569 → wantedMask (newAt (704+i.val)) = get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val) < 569 → wantedMask (newAt (768+i.val)) = get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val) < 569 → wantedMask (newAt (832+i.val)) = get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val) < 569 → wantedMask (newAt (896+i.val)) = get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val) < 569 → wantedMask (newAt (960+i.val)) = get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val) < 569 → wantedMask (newAt (1024+i.val)) = get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val) < 569 → wantedMask (newAt (1088+i.val)) = get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val) < 569 → wantedMask (newAt (1152+i.val)) = get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val) < 569 → wantedMask (newAt (1216+i.val)) = get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val) < 569 → wantedMask (newAt (1280+i.val)) = get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val) < 569 → wantedMask (newAt (1344+i.val)) = get4 s24 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val) < 569 → wantedMask (newAt (1408+i.val)) = get4 s24 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val) < 569 → wantedMask (newAt (1472+i.val)) = get4 s24 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val) < 569 → wantedMask (newAt (1536+i.val)) = get4 s24 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val) < 569 → wantedMask (newAt (1600+i.val)) = get4 s24 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val) < 569 → wantedMask (newAt (1664+i.val)) = get4 s24 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val) < 569 → wantedMask (newAt (1728+i.val)) = get4 s24 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val) < 569 → wantedMask (newAt (1792+i.val)) = get4 s24 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val) < 569 → wantedMask (newAt (1856+i.val)) = get4 s24 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val) < 569 → wantedMask (newAt (1920+i.val)) = get4 s24 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val) < 569 → wantedMask (newAt (1984+i.val)) = get4 s24 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val) < 569 → wantedMask (newAt (2048+i.val)) = get4 s24 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val) < 569 → wantedMask (newAt (2112+i.val)) = get4 s24 (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 64, newAt (2176+i.val) < 569 → wantedMask (newAt (2176+i.val)) = get4 s24 (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg35 : ∀ i : Fin 64, newAt (2240+i.val) < 569 → wantedMask (newAt (2240+i.val)) = get4 s24 (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg36 : ∀ i : Fin 64, newAt (2304+i.val) < 569 → wantedMask (newAt (2304+i.val)) = get4 s24 (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg37 : ∀ i : Fin 64, newAt (2368+i.val) < 569 → wantedMask (newAt (2368+i.val)) = get4 s24 (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg38 : ∀ i : Fin 64, newAt (2432+i.val) < 569 → wantedMask (newAt (2432+i.val)) = get4 s24 (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg39 : ∀ i : Fin 64, newAt (2496+i.val) < 569 → wantedMask (newAt (2496+i.val)) = get4 s24 (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg40 : ∀ i : Fin 64, newAt (2560+i.val) < 569 → wantedMask (newAt (2560+i.val)) = get4 s24 (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg41 : ∀ i : Fin 64, newAt (2624+i.val) < 569 → wantedMask (newAt (2624+i.val)) = get4 s24 (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg42 : ∀ i : Fin 64, newAt (2688+i.val) < 569 → wantedMask (newAt (2688+i.val)) = get4 s24 (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg43 : ∀ i : Fin 64, newAt (2752+i.val) < 569 → wantedMask (newAt (2752+i.val)) = get4 s24 (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg44 : ∀ i : Fin 18, newAt (2816+i.val) < 569 → wantedMask (newAt (2816+i.val)) = get4 s24 (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i < 2834) : newAt (i) < 569 → wantedMask (newAt (i)) = get4 s24 (i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi
  by_cases he : i < 8649
  · exact h i he
  · have good := allReplay (seedInit f h)
    have q : i-8649 < 569 := by omega
    have rr := routeEq (i-8649) q
    have ne := newEq _ rr.1 (by rw [rr.2]; exact q)
    rw [rr.2] at ne
    change Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue) (i))
    rw [show i = 8649+(i-8649) by omega]
    change Replay.Sat f (wantedMask (i-8649))
    rw [ne]
    exact good _
