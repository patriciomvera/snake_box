import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x1f91e607e23f41f81e4a9503571ac0dc06bc39f1cf0e60e9a3971ca9d1d0f14921518a985782ac39b1e303821be0de86ecf147880dd1e1c1b80da06c035c1ac0d539e0350e7625712c09a84ba5b622f91789924c5262131c9901950ca02dc16046323102ac1520a8 else (if page < 2 then 0x46c235d702619474239d4e88d6470ad596aa4f741a160d64c5b241820bcb0459a40c16014cc59940b9691042581569168d040a572caa0554ad4ab56e2b5092e49824f9e849b67a026c1364f3aa1b53b299085c43221b11d54ca4733a8a85942f4a91dd8f387823f7 else 0xa7152ee95b4981730bb85d4c8d645b3183cc1e566907859a21e00eeb3143b8cc3661324c1fc0fc07c83e01ee0f607ab2481e8c91648531a9754aca4b99d4d0c68333d9b6cdbab1e36fac80db26dc58e2620c6eadd4b8a5c130a63656da5bd6b097da702e10c14a77)) else (if page < 5 then (if page < 4 then 0x69f1768b88d382ecb4dcb8aeb22eeb4e8baed36732d2c1d604ab25d92d59bc4e127333719b2e3166db8bdcdcc84225110888aca424039bd946e2e65138b1c52e2aa770f707c83de1feb34c800ccf1fe333999b4eda6452b86f037a1c30df47483a364d5295ad6d6a else 0x702402524cdbb488402d24adba7e736ddff8feea8053e69e34e7a69d2c693a6b73659b10d7c6ec3739ba8dca6e676f3cf1be86436fe18f9bf4eb73203ad5be6f0077fb7e1d66f1730f39e9b46f143119875b56e776d136a9ce8efd6d4b9cca145c72f21785a7e5c6) else (if page < 6 then 0x5adbc12001096a8ad4469e74b3769ac35622b0e597ace9dcf09d59bd3da9c34a75532bd1d86ae975fabc9d7aebaa51a8c1528a85742aa11520e83547ba0aa2150ba8354069f54f2a7453729a94cca6052ca93c9eb4f627c13df02449ba6d9c109a1812a6d5c0afd6 else 0x90aa1ca62086d9094ba65cc87090a4bf65f52e33d84be0ec67619721524a5a53a29997e2495264276c98c912488243c9318b6faf6233155f50c577d5c1e18b2fad83d41faa2f4eb7952eb1754ba85dfbcf978f516a8953f1e0eb765b92dc5712b8a78d2e31e3b00f))) else (if page < 10 then (if page < 8 then 0x5e7cdfe686b7b5c8ae4e65eb945c84cc97253719974e31684b4b9422d164f92819b7ca016952835a4cdf250536b989ab1d582ab955fc9a24d7267981c9a54a2a4651ea9064a5254927cd8e4a73629a348f129694d4ac271d3868af45822dd25f2ea98c9f5d0d2873 else (if page < 9 then 0x72db949cb125a92fc95e4b9419a0c5021bb8ddd6f3b845c274019e64fe646ed8c6c73659b833e56883585ad0d679ee35924353b96b348727953c79da33b59d73c565832bd95d3b5953b00d818c08602cd4d8d4c6d63831c656338a5daaecd79abd09a22f45799345 else 0x98fcf9e63d3e698dcc867d33209563e2df12fc295b3f0656f43d7983cbde8ef497a2d019e8d4077a450b680af0e786bc31e4cf287924fdde533f8a124fd9de2ef79484a267c8ef5946d089ded28fa15ca2e8413dfa0fbaa9d46e9b74fc9be4e527193649c279ee61)) else (if page < 12 then (if page < 11 then 0x9ce4e6688112ba3651fa21711d9c6d0ea71d438a32ce3e8730be861ce1a8630bd85fce0a189387a194e168610ad9ba4dce161378a144dda84f47a841421a11908a845c08a04302881540b26953489a7d03200b00480bccde66b01a99e4ff5fbcfdc7edcc7663931a else 0x8b6451690d117a4142728eb4727f0d121e65433a14d07a82adee9f8cfada56cbf9d9308976f3899bccda667d3289924c325ef2e12b0c926a4117a8c0c6167533aa8c54ebe8993b0a26cec689d4858b5c5aa2d31678b2d11e74b3938a2450e2851418a04e5e73143f) else (if page < 13 then 0xcc862430e0df05a02bc12a093048821c05d53da98c5622670c77acba51bb0d8969031fd7beab451c251d1547ee9179c68a9122b20ab841b66d2d6533135896c4a62030f5878c3b61630a9852c234dfa6a933a98f4c6a62520c8053aa97acbd44e723e11ec8e348a else 0x3d53f5ceb90988013f65fa4f0170cb4d5b40df043fad650fcb5743ead51404811469a5acdc05722b81844c2063531a159c7d460f5ad1908c44e265099bc4dc86d61880c1c75c3a11ca10147f63ee1c58fe47d63e90c506207403901c7025812809218902203881a0)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x458978103c5d41934d9683b41ba3551a28cd3069ead16a8b12f4979cf068a5450a2f516e8a744f9eecfce7b54029edcfca6ad3119964c3668130f994cace4ef276919c8c645d22d9abcad255b21e90bc83c68523291848aa453216907483239d1a384ac24d1047a6 else (if page < 16 then 0x2f2be56324287363440220853958a264cda69695b62c4d47cab078c1564d46ed01a7c3a17ce1ff12d1771d209416e9bd622713261bf9145c8f12d8fb47dd7ba69245ab0123cec1934a3c493b468483db070a7e34b557b3fc68c5350720daca6055b2ae15453c89e1 else 0x5a93be5df753ca9d54e6a71537a99d4caa6001035a263150e2052a11994ab43cb3330c8d358cc43ca9949820a4412e202a1def2c3718b247b2b986cc906d8706a51e49dc9bd665a156b6405a0fa317aba2180cb51756c4f0518f9d4f41a353da4c244c8c915fcebe)) else (if page < 19 then (if page < 18 then 0x5441624ad4e684812d999fa4ad0e8c2041c018e4d3105dd8a04b689301d8025450471510ef0f6f3388e1116cd8d7aeca985948fe1480b489811328ab9e18f564e868f9c14e0670037f0cc865e72f1d8882441014c0a5851408a04001d811008204738798ccc18556 else 0x2a3b661ed8fdf7be2c0cb669058f7ae843960c5210a4817f080960b2fd5234ac82b43b0973488a31706a26470f639195f97f6bf67c10714e3e9762b225fc62cc0b2d839d4af6a404bca4014c09944563e49ef0f431de09fe014919736099421a48c02d83b8e8a10e) else (if page < 20 then 0x641a22601a6c94fa9abe31ad7d2269bed828285504281c164ea98b343662bc7d93ed82e1d5094e376984dc9a2f03be150052a240178b76d7fc6a9337c3793a00b960db0845442d914104f17febf436a4d7d7447a2377a74dee6bf07adc7a416a1ea5b00ad859cb9e else 0x5f1a82c1ca1e975b394d7b8241141a7d148a95b4abc3187c69d652d3e81f2e13809bb610962aac4b083c4ada5582f134951761df6d6167856880b86e9ab06d8dcc14a3c89c2c2c717e0b085acccb179a5952cef9c71e39055b4fa27c53725144e488f80b19fe480c))) else (if page < 25 then (if page < 23 then (if page < 22 then 0x965c64e59ae6a9674b6e5b4bd276431e18ef2d765e321439a07d4a32529306c756cab79a4683593f61fb5840c026004a95830c1760abf69864ae3324074caba55e3392bb0aaa69808eca89f2665c36795dd7f82de985af99eecf0a5c739c9866a5c755d220a7c164 else 0x3c88c86e6a977e33f1042ede506e98bdbf695a8ac8294896c2801313ee3ead940810404a8c2db8afa7d9196be0456b629ed6f9f3fc8605ed022c38437484982f81e51dc4a647f75f42f901e605f96a0d9cff02c85f2888c5f65189688da91526c761a1a88534e5d) else (if page < 24 then 0x5619b885a295f32da66132453708da72a58ca4a412a6045a85575c6b990aa8f6305325a121cdde7c03d8575ad223269b463f2bc949f2f6231e66302e37d5a052d256f22122728fd4cd237a2b6f677aac5883061cf29a1fed60d27e12338563dc7fc0f62c49d78d03 else 0x281226117c3b63522b2d87e5008b7029021011f79e9b2a292f604eaa23179c4fa27f1a7039318e007957c0ee07671214593b69d827c8728a2e9630708d1c1d882371da5c927edd07e1828434e9d2690bcda320cd62a7a5704a2c1f4ba158059f2a44019a2857b36c)) else (if page < 27 then (if page < 26 then 0x7fbc85676d425dec29c66c2e13310b111e6d3b34595fc5ec4475ceb2dd7e30cc29e950cde801f6399d4ce5118b3989dfcf0732798492f67b04be939d059c50e276bd0065bae9456c5bbac45a4a2385a78861eeea45727c4a16f7b0ec9c99edcf7a4620160194f57 else 0x115ae55e76dce6ae332813a2f7095b4f558468959295302f86545f0987cf08c3689ac4edf3019d5f119861be0a0260b1461a43ef367038d33e2a841f3ab197d0d80b435ed92e77374d0e4d83a65803508cd4d42dd065b9546160d910924d060a29b9652cb942abca) else (if page < 28 then 0xb285a3ae17691afdd88ed69652b20d9a6ccb5afb5bdbeeab35ecb6fd56ab4d6d8b34572ecd7568b28d6cad27553aab57f2ac56ebb5e5af6cc35a8b74d98ae13544b2f5aeae335d4b865b42c1d694ae05b22b2f6d7adeda0abab60db2ed77aaf269e353aca4a3250c else 0xb8e57eac5b54fb0ddbb2b9d64fb1cdab2b7d663b5c584ad5b551aa4dbdea8d570afa57d6ae3575b305adad015b0af556a6b915b3ace5b2ed5160c)))))
  (v >>> (13*(i%64))) &&& 8191
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 3 then (if page < 1 then 0x1647042b0223701606a0bb16c60f918985694700611c1480b95c10906c240cc1055c24b4b81961522ccb884303430c3f1ce5b48200101804e480660fb2903c0a8ae524639c0a1031f212c7b96014e07cd384d0b683012028 else (if page < 2 then 0xb81f1712b32665b6522dd1b42485092b22e3642f0f103265023088230138d08d2e4c15041876244190929282e41dc1c0101905f42cc8e44bc90fe2140265a1208b40f60f16da550063042980a02d2e4178dd8600f428108 else 0x4d17cfb8890fa2783919945a39849833336389620eec6b5007f80b56ab067c0b103a468ad95a0e834c4d9f33e47b0880ce1ca6085f2242801888a06810a0e4088bc0d24c8eb83e1fa3f03a96e196070648d71080244a807)) else (if page < 5 then (if page < 4 then 0x26a614070e1046094228910e233c650352c21443780d0416483316311603c2e86012817c6e1063202c04d0320dc2303816917a2284f97c02e28040844a101fd6b98603c7108009918e0b4248e9308168e7a293d20a42107a else 0x31c1a82a830074299549ae25e2740086d34a101588de12c0c4261810561ac2388707e25c5127311eb78c69131da67c8516c2221e51d0b500c61cc78372d462c610ec424770550b718849c241211502702098a8151c0d00c0) else (if page < 6 then 0x1e63462e0ad2fe380c016226e23466a3b3a40540000409e128ea08618a2b20886c0c66201601241cac9038af488360108ef0ca15c6a92c248624e8878dc03c8040db5c63d4c98b80ce200308d00542380d8f45840d01d882 else 0x53ac3e8292c05952f839ae722443ce28dfbaa5acbf0d6)))
  (v >>> (11*(i%64))) &&& 2047
def newAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x93a30844ea0ced245d8a0ade9425a3825d3c228b9956595d1d84000bafdf4017d8f2baef0333d4e86a287cde186b91ee40d29d91225c753f5e0315612105514045f2170258666b71 else (if page < 2 then 0x69075767e27b0235542f19112a3c4ae5eedd78b7e6968954f91e94a5bb6b662b3a5a92e8731c5d27f01b18b23aad0f67a6624e35e441b79a8092d055b99309949b5f2d4103060b32 else 0xc8a65b6901c647234c860de3050110fd50e2b0646f96ac8c34470703ceb222fc8c94ead66caea6d0650b859834934bd02e75a9d9f02a91d1aecde75b69786c945b1268332d01ab4a)) else (if page < 5 then (if page < 4 then 0x56e45168a0a638179104e469d44bfd48e012ae2c23f10c8e459191072d93791c8ac9f97ac24c088e5a81dce55e42602b239511a2fd487b272ea1543bd50a5b65e46d70b0f4449500 else 0xc8e472391c8e472391bbe45ff913da3b23919be444d583a647226085644c3570798e1016c8e472230c8a9b226b39e4722959061e369dc36472391c8c745840c8b9051910664722cd) else (if page < 6 then 0xbde04b4d8c8e472391c8e472391c897c4225c8a20f51cc144db852c8e472391765e1e608c8e47239152a932391c8e472391c8e442391c8e472391c8e472213c8e472391c8e472297 else 0xc8e472391c8e47223bc8e472391c8e472391c8ce32391c8e47239102e466791c8e44d3018f647239159e457029c8893226ea6e4722e38acfe439189412ad668b341fcc71b26a5979))) else (if page < 10 then (if page < 8 then 0xc8e472255c8e4723915ee4723915027f2391c8e47229ec8e458791c8e472391c8e472391c8e47230ec8e47239146e3f236dc8dceab91628732391c8e472391c8e470acec8e447d91 else (if page < 9 then 0xc8e472391ba4672391c8e472391c8e472391c8e456f91c8e458991c8e44ae98c8e472391c8e472391c8e472391c8e472254c8c3f2391c8d8f2202c8e47221ab0e472391c8e472391 else 0xc8e472391c8e472391c8e472391926472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e449991c8e472391c8e472391c8e472391c8e47235fc8e44a391)) else (if page < 12 then (if page < 11 then 0xc8e472391c8e47222dc8e4556333e58a6391c8e472391c8e467391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391 else 0xc8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c46442191a79f44f91c8c88f1912686f239168e472391c8e472391c8e472391c8e2f2391c8e4722b1c8d0d558c) else (if page < 13 then 0xc8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391 else 0xc8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0xc8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391 else (if page < 16 then 0xc8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391 else 0xc8e472391c8e472391c8e472391c8e472243c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e46d391c8e472391c8c0f2391c8e472391c8e472391)) else (if page < 19 then (if page < 18 then 0xc8e472391c8e472391c8e472391c8e472302c8e472391c8e472391c8e472391c8e4723915f647237dc8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391 else 0xc8e2b2391c8e448d91c8e472391c8e472391c8e472391c8e472391c8e472279c8e472391c8e472391c8e472391c8e472391c8e472391c89632391c8e472391c8e472391c8e472391) else (if page < 20 then 0xc8e472391c8e4722a9c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391 else 0xc8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472232c8e472391c8e472391c8e472391c8e472391c8e4722d3c8e472391c8e472391))) else (if page < 25 then (if page < 23 then (if page < 22 then 0xc8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e4722ae else 0xc8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8bbb2391c8e472391c8e472391c8e472391c8e472391) else (if page < 24 then 0xc8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e470791c8e472391c8e472391c8e472391c8e472391c8e472391 else 0xc8e472391c8e472391c8e455f91c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391)) else (if page < 27 then (if page < 26 then 0xc8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391 else 0xc8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391) else (if page < 28 then 0xc8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472353c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391 else 0x19f22561ae472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391c8e472391)))))
  (v >>> (9*(i%64))) &&& 511
def seedCode (i : Nat) : Nat := let page := i/64
  let pair : Nat × Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then (0xde02f013803f780fc05e027fc05e027007fe02f015803ef015809c01ff80bc0560279684a6580ac01e00c005a02a0120032580ac03600c005a02a0120032580ac03600f006002d0150032580ac03600f006002d0120032b407a02d006ed01e80b401bb405a025006d680f405a025f405a025006da02b0128037d01680ac04bac05e02d015ca42332803400e006002901300900112805401a006002901300900112805401a007003001480980112805401a00700300148090011c80a404e025e406e029013e701b809c00fb80bc04e007a7014809c00fb80a404e007a701780a404f9c05e029013de029013801f701780a404f9406a025002d280b404a005d405a025002d280a404a005ca02901280175014809400b9405a029012da0290128017501680a404b1804c00e004001900b00500111804c016004001900b00500111804c016007002000c80580111804c016007002000c80500113205901c8066c8084032015e404201900ad901c806402f6404201900bf202100c805f901b806402f5c06e01900bd700c805c00fb806402e0079502a805400b5406a015002ca80d4032015aa03500c805654032015002d500c805400ba806402a005,0xdcc0d9e0d700d430d160ce90cbc0ca60c420bde0b7a0b160ae70ab90a8b0a5c0a2f0a0209d509a70991092d08c90865080107d407a70779074c071d06f006c1069306660639060b05dc05af05800552052504f704ca049d043903d50371030d02de02b002830255022701fa01cd019f01710144011500e700b8008a005b002d0000) else (if page < 2 then (0x5e80f406a02dfa03d01a80b6f40fa04101efd02080f403b7a04101e80b7e810407a02dfa04101e80d6080f406a02dfa03d01d80b6f408203d01dfd02080f40773805c01e008003901b00d00317207901c80a7c80e4052019b903c8104073e408203900cdc8104072029f204101c80a6080e4052019f203901a8067c80e406a029e406a02900cf902080e406b0407203500cc101c80d4053e407203700cf901c80dc053c80dc052019f204101c80de080e406e0198203901b80a7c80e406e035e406e03500cf203701a80a6080e406e0359b84a7f81dc07e037f207701c80de6c0b601f00e006e032013005a6c0b603b00e006e032013005a6c0b603b00f8070037013005adc0ee037013f701f80dc02f6e03f01b809fb80dc066017ee03901b805fb80e406e027ee03901b80cfe81d407a0358203d01c80d6680b401e00e006a0320120052680b403a00f006a0320120052680b403a00f00700350120053a80f406a015b501e80e406be80e406a015ea0350198097901b80d4067d80dc06a0339784a65c0ae03700c005e02a013003a5c0ae03700f806002f015003a5c0ae03700f806002f013003b780fc05e00f,0xd6f0d400d120ce30cb50c860c580c2a0bfc0bce0b9f0b710b0d0ade0ab00a810a530a2409f609c8099a096c093f091108e308b508870859082c07fe07d007a207740747071a06ec06d606a8067a061605b2054e051f04f104c2049404660438040a03dc03ae034a02e602820254022501f801ca019d0170015a00f60092002e0000) else (0x292141a484b692129a48466900c803401400920460220022900c803401600a00490230022900c803401600a0049022002324092047022d9024811c08b640ae049023e3815c08e007ce057023801f1c0ae04f023d7027811c00f9c0ae04f023e3812408e007ae049023801f1c09e049023cf024811c00f9c09e049023d7027812408f640aa049022e2815408a005ca05502280172813408a005aa04d022801714092045002e5024811400b54092045002e281340920459a049022801728134092045aa04d02481168212fa084b682129a084668008002080f80780380180082800c0040010407c03c0180082800c0040010407c0380180082800c00400104078038018008304082039010e0810407a021c102080f40738204101f80870408203f01cc101f80e40430407e03d010c101f80f40737e07f01f80bff80fc05e01fbf03f80fc06f7e03f01b80bff80fc06e02ffe04101f80be080fc05e01ffe04101f80de080fc06e02ffe04101f80ee080fc07602f9e84e70417a04101ecf017807c02000f407403400e5e81f407a035,0xc6a0c540c3e0c280c120bae0b4a0ae60ab70a890a5b0a2c09fe09cf09a109730944091608e708b9088b085d082f080007d207a407760747071906eb06bc068e06600632061c060605f005da0576051204ae044a041b03ec03bd038e035f0331030302d502a602780249021a01ec01be019001620134010600d800c20093002f0000))) else (if page < 5 then (if page < 4 then (0x790308164093e40b205500cd902a8124033e40b2055024e102c8154033840b2055024d902b8124033b206102c815f081640ae019c205902b8126c815c0aa019b205702a8127081640ae055ab84a70817c0b2057ab03580bc05802b814808c016ab03580ec05e02c015c0a4016ab03580ec05e02c015c08c016d703b815c08fdc0ae04700bf702f815c02fdc0be057023f702b814c08fdc0be057029f702c815c08fdc0b2057029e102e81640ab5406a01d00b805802a81480895406a01d00b805802a81480295406a01d00b805502901100295406a01d00b805802a8110029d40b2055022dd02c815402bd40ba05902af502a814c08bd40ba055029dd02a814c08bd40b2055029d902b81540a76c0ae055029d3c2934e06701b80a004f025011801d4e06701b80bc050027812801d4e06701b80bc050027811801d7c09e047007ef02f813c08fbc09e04b007e7813c0960479e04b023803f7813c096047be04f025811e9a149a684be9a129a601b00b8050026812808800ca603300d8050026812808800ca603300d805c028013409400ca603300d805c028013408800cba04d02280366812c08a00dba04d025811696127d604f026812ed813c09a04b,0xde70db90d8b0d5d0d2f0d010cd30ca50c760c480c1a0bec0bbe0b900b7a0b4c0ae80a840a2009f109c3099509670939090b08dd08af0881081d07b9075506f106c3069506670639060b05dd05af05810553053d04d90475041103e303b503870358032a02fc02ce02b802a2028c022801c4016000fc00ce00a00072005c002e0000) else (0x7103781ac09f0207d03881b7b40e206d016f681c40da04de206d02680b7b40fa071036fd03881b405bf40e206d026fd03881b40cbc40da06b026fd03881b40d7d207903881a6c214fb08536c2149b08506c2135b084a6c2119b002000c205e02e01600a0020b0038010006102f01700a0020b0038010006102f01600a0020b0038010006102e01600a0020e104081840430206102c8087840c205d010e102e8164043840be059010e102f81740b3c20df030817ff817c0ae04ffe06102f807f7c0c205f027e102f813c03ffc0c205f027ef81840be057c205f02b807ff81840be057c205f02b813f7c0c205f02dff030817c0b7840be05b027e102f816c0afc20dd0308177e817409a01ddd03e81740abf40ba055026ee81f40c205dfa06102e80770817409a01dfa06102e8137e81840ba055c205d02a8137e81740b604dfa05d02d8157e81840ba05bc205d02d8137081740b6055ac03600f006002c81580a8018f20590248067640c205900cf90308164033b206102c812708164092019,0xbf70bc90b9a0b6b0b3c0b0e0adf0ab10a830a550a2709f909ca09b4099e09880972095c0946093008cc0868080407a007710742071306e506b70689065a062c05fe05cf05a105730544051604e804ba048b045d042f040103d203a403750347031802ea02bc028e02600232020401d601a8017a014c00e800ba008b005d002e0000)) else (if page < 6 then (0x7f03e81ec077fc0fa07b02dff03e81ec0d7fc0fa07b039de42e3790b0de429379094de01f008003c81d80e806802c5e01f007903b01d00d005801c5e01f008003c81d80d005801c5e01f008003c81d00d005801c7c81e40b2039f903c81dc073f207903b8167e40f207703af903b81d4073770a5ddc27377093dd81ec07803b81c80cc05601b7b81fc0ee037f703f81dc0affc0ee05701bfb81e40ee057fe07903b80dff81e40ee057f2077039815eea125ba03d00f007503901900a8034f503e81d406bf40ea05501afa81e40ea055f207502a80d7e81e40ea035fa07903a8157e81d40e6035fa0750398156e2161b8855ee2155b8853ee214db88526e2141b884dee2135b884bee212db884a6e2119b802000e206e03601a00a0030b803c00e206e03601a00a0030b803c010007103701a00a0030b803c010007103601a00a00308103f81c40df6e07701f80de06a033013805dde07103780bfbc0e206f027f1037813c05fde07f03881bff81c40de02ffe071037813ff81c40de067,0xbe70bb90b8b0b5d0b2f0b190b030aed0ad70a730a0f09ab0947091808e908ba088b085d08470831081b07b707880759072b06fc06ce06a00672065c05f805c9059b056c053e051004e204b404860470045a0444042e0418040203ec03d603c003aa0394037e0368030402a0023c01d801a90145011600e700b9008a005c002e0000) else (0xe905c82a4113d20b105480a7a41720b1054f482a414a029e90548294113d20b90548297a41620a9052f482a414e029e9054829c113d20b9054829fa41620a9053f482a414e0a5b7057829c04f6e0af054829ed415a0a5012d682a414a025b505682a414bb00b8050026412c09400c6c02e013209604a0220031b00b8050026412c08800c6c02e014009904a02200314209904a80668413209704aec835c132097d705b825c02fae0b704c825f5416a09500aea826412a015b504c825402baa0b504c8256020810388106020810388186040e2061020c081e40e20418103c81c40c30207d0388106040fa071030c081f40f20718103f81c40830207f0388186040fe079038c081fc0fa071bf85c6fe141bf03f810007f03d01d80dc05ebf03f810007f03d01d80bc03ebf03f810007f03d01b80bc03ebf03f810007f03b01b80bc03efe06f02f80fff81dc0de05ffe07b03b80fefa171be8586fa14dbe03f010007d03d01d00d805cbe03f010007d03d01d00d803cbe03f010007d03d01b00b803cbe03f010007d03a01b00b803cfa07503680f7e81ec0da03dfa07b0368177e81ec0ea03dfa07b03a8177e81ec0ea06d,0xd800d510d220cf30cc40c950c660c370c080bd90baa0b7b0b4c0b1d0aee0abf0a900a610a0b09b5095f090908da08ab087c084d081e07ef07c0079107620732070206d306a406750646061705e805b9058a055b052c05160500049c043803d403700342031402e602d002ba02a4024001dc0178011400e600b8008a005c002e0000)))) else (if page < 10 then (if page < 8 then (0xc105f82dc07ffe0c105f82df0417e0b7057fe030017a0ba05a0270079fa0bd05680f7f417a0b501efe82f416a0adfd06082f407b820bd05680f7f41820bd056e082f416a03dfd06082f416b820bd05a82b6020f906082e7e417209901cfc8304172039f906082e4133820b905480e7041720a904cfc82e416a099f906082e416b820b905a8267e41720b701cfc82e416e099c105c82dc073f20c105c82df041720b704cfc82e416e0b5b905b82d4153ec0be05c02dc1640a601b7b02f81700b7059025806dec0b805b82c814c09601b7b02f81700b7053025806dee0b7053825fdc17e0b704bdf82dc14e097f705b82cc14f7e0b7059825fd01780b805a82c8148034f405e02e016a0b204a00d3d01700b50590290128034f405e02e016a0a404a00d3d416a0a504afa82d4166095b5059829412bea0bd05a82cef416a0b304af982dc16a0b3ff07782fc15fdc0be05802bc1540a60475f02c015e0aa053023805ddc0b005782a814c08e0177702f81600af055023805dde0bf05780befc15e0a7017de02c015a0aa0520230059d80b005682a814808c0167602f01600ad05502300597a0ad05280b7b41620ad052fc83a41720a9b805802a414c0a404400a3a4152089014f482e4152029,0xe580e290dfa0dcb0d750d460d170ce80cb90c8a0c5b0c2c0bfd0bce0b9e0b6f0b400b110ae20ab30a840a550a2609f709c80999096a093b090c08dd0887083107db07850756072706f806c9069a064405ee05980542051304e404b504860457042803f903a3034d02f702a10272024301ed01970141011200e300b4005e002f0000) else (if page < 9 then (0x3d01b80d806a8348128054f406c03541a40c404a0153d01b80d806a8310128054f506a831412bea0dd06a8257541a60c504aee83541a6095f506e83541a7e60d706a834ffc1de0df067ef034019e0ca063023809ddc0d0067832818c08e0277703781a00cf065023809dbe0cf063813fbc1a20cf027f7837c1a20cfef068833c18ffa0ed06e8337b01b80d0066832818808cdc06803341940c40460133b01a00cd065031011804cec06e034019a0ca04601337419a0c5026fc83a41b20c9d8068032418c0c40440123a4192089024f48364192049e90688324093d20d90688327a41920c5024f4832418a089e906c832418bd20c90638127a41920c7044f483641920c7e9068832418fd20c906383175c19e0c7023e7832418e047d7067832418faa0cd0628117541920c5022e6832418a045d5066832418b0006082f81780b805802830417c0bc05c02c014004080030417c0bc05c02800810006082f81700b00500102000c105e02e01600a00206082f41720b1c105f8284083820bf05881070417e0b9020e082fc17a041c105f82f4143820bf05e82e7f81800bf05d02d813c03efe05f82e816c0ae04f00fbfc17e0af01fff82fc16e03fff05f82dc15ffe0c105f80ff0417e0af01fff830417e0af,0xe820e2c0dd60d800d510d220cf30cc40c950c660c370be10b8b0b350b060ad70aa80a790a4a09f4099e094808f208c30894083e080f07e007b107820753072406f506c6069706680639060a05db05ac057d054e051f04f004c1046a041403bd0366030f02e002b102820253022401f501c60170011a00eb00bc008d005e002f0000) else (0xf90748394153f20e90728327c41d20e5054f883a41ca0c9e90738324153f20e907382a7e41d20e7064f883a41ce0a98003841bc0dc06c03401410007083781b00d00500182000e106e03601a00a00304041c20dd030f0837c1b20a1e106f83740c3c20df06e8286020e106f8377f81c00df06d035813c05efe070037c1b40ce04f017bfc1be0cf02fff837c1ae05fdf06b833c0bffe0df06b833f841be0cf02fff83841be0cfe106f835c0bffe0e106f835f841be0d7067fe03801ba0da06a02700b9f80e006e836819809c02e7e03741b40d406602700b9fa0dd0668177f41ba0d502eee835419a05dfd06e835419bfa0e106e8177f41c20dd066fe83841ba0d5e106e835419bf20d904c8167e41c20d902cfc83841b2099e106c8324133f20e106c8327e41b20d502cfc83641aa099f907083641abf20d906b8167e41b20d704cfc83841b20d7d906b8354133f20d906b8357641ae0d5064f083641ae0d5f606f03601ae0d2063015bd81bc0d806b834812c056f606c035c1a40c604b015bd81bc0d806b831812c056f706b831c12fee0df06b825fdc1ae0d304beb834c18e097df06b834c12fb20d7069831fd01b80d806a8348188054,0xdc00d910d620d330d040cd50ca60c770c480bf10b9a0b430b130ae40ab50a860a560a0009aa097b094c091d08ee08bf089008610832080307ad0757070106d206a306740645061605e705b80589055a052b04fc04cd049e046f0440041103e203b303840355032602f702c80272021c01c601700141011200e300b4008500560000))) else (if page < 12 then (if page < 11 then (0x10107e83b417bfa0fb06e82f7f41f60ed06efe83ec1e607bff07e83ec1d7fe0fd07d83ce000f907b03d01b00b803c7c83a4172079f907483641730107c83a41b3f20f507482e7e41ea0e906cc041f20f5074fc83dc1d20b9f907b83a41b3fe0f705b81dffc1ee0f303bff83dc1e60b7ff07b83cc1aff20f705b81dfe41ee0d703bfc83dc1ae0b7ff07c83dc0effe0f907b82dffc1f20f706bfc83dc1e60b7f907b83cc1affa0f506a81d7f41ea0d505afc83d41aa0b5fd07c83d40ebfa0f907a82d7f41f20f506afc83d41e60b5f907a83cc1abfa0f907a83cfc41d20b1038f883a41a20718083c41d2071f107683a40e3e20ef07481c7f81e00ef075039819c06efe07803bc1d40e605701bbbc19e0af037ff83bc15e06fff077833c0dffe0ef06782bfbc1d60cf057ff83bc1d60afff07783ac19ff80f007683a81c80cc0367e03c01da0ea07202b00d9fa0ed06681b7f41da0cd056f683ac19a0adfd07683ac0dbfa0ed07582b7f41da0eb066fc03c01d20e607203200d1f00f007483981c80a80347803a41cc0e406402a00d1f20e906482a7c41d20c9054f483941920a9,0xcfd0ccd0c9e0c6f0c400c110be20b8b0b5c0b2d0afd0ace0a9f0a6f0a400a1109e209b309840955092608f708c80899086a083b080c07dd07ae077f0750072106f206c3069406650636060705d805a80579054a04f4049e046f0440041103e203b30384035502ff02a9027a024b021c01ed01be018f013900e3008d005e002f0000) else (0x7fc0fdfd03e7ec1f5f903c7dc1edf503a7c41e1ef0777a40d1e107077c0bdd906c75c1add506a74c1a5cf027734199cb065724091c7023714189c10206fc07db905c6dc16db505a6bc15dad0566ac155a905469c14da50526640319504a4001fe0fe07e83f01f60fa07c03dc1ec0f407803bc1dc0ec07583a81d20e707303941c80e307103801be0de06e036c1b40d906b83581aa0d406983481980ca4041fc0fc07803801800808083e41820818083e41c20818083e41c20c18083f41c20c18083f41f20818083f41f20c18083f41f20e18083fc1f20c18083fc1f20e18083fc1fa0c18083fc1fa0e18083fc1fa0f98003fc1f40f607703780fd0007f83e81ec0ee05f01fa000ff07d03d81bc0be03f4001fe0f6077037817c07eff07d03d81dc0de05f01fbfc1f60f706fc041fe0ef05fc001fa0fa07a03b01b80bc8003f41f40f407603700f90007e83e81e80ec05e01f2000fd07d03d01b80bc03e4001fa0fa076037017807c8003f41e80ec06e02f00f9fa0ed06e82f7f41ea0dd05efe83d41da0dd,0xc230c0d0bf70be10bcb0bb50b9f0b890b730b5d0b470b310b1b0b050aef0ad90ac30aad0a970a810a6b0a550a3f0a290a1309fd09e709d109bb09a5098f09790963094d0937073f06e806b806880658062805f805c8059805680538050804d804a8045103fa03a3034c02f602c70297024001e90192013b00e4008d005e002f0000)) else (if page < 13 then (0x9c02e0078e00f003ce00f003c501280162805400b2805400b1401a0059401a005a803400b14012005e005e046efbf45e7fe04581fbf011607cf804581e380116060d6045815b3811604ecc0458133201160488b021e0022c0816c08b01b5a022c0695c08b01756022c0595008b01451822e2c0473008b00c49822e2c027fe0f906781fc0f204ffd07083340fa061026f083341920610268127f41c20c503e818408bfa0e106081f40c2041fb07083040f6061020fc83841820790308107e41ba0c103c8174083fa0d506081f40aa041f906a83040f2055020f0835418206102a8107e419a0c103c8134083c20cd060818409a041df06683040be04d020f083141820610228107fc1f20af03f81e405fda0d305781b40a602fe106782bc0c204f017ef830415e05f02080bf641820af02c810405f8e0c1057811c08202fe106482b40c2049016e082bc15204101780a7841820a5030810404bf20e104c81e40c2019f107082640e206100cfc838412e079030805f84192095030812402b9a0c904a8134092015dd05682540ba02d00ac02100,0xc900c700c4f0c2f0c0e0bed0bcd0bac0b8c0b6d0b4c0b3c0b240b0c0aea0ac80aa60a840a620a400a1e09fc09e709c509a30981095f093d091b090608f108cf08ba08a5085c081307ca0781073806ef06a6065d061405cb0582053904f004a7045e041503cc0383033a02f102a8025f021601cd0184013b00f200a9006000170000) else (0x1bc0ce027ee06f033f50328097cc0e7d606be7033f28197d817c0b7c40c2051e2051024f102881378814409fec07602bf603f01dfe03b015fb01e80efd01d80aff01e80ef88104063c4062029e2031016f101880bf08104043840420198202100ce101080760808403b8404201f8202100fc201f00cfe01f007fa02100edb01ddb00fdb00ee88146c406342021a2021c40434401308026880371006c200da200fc401f0803fc01b3c05e00f9e01f007de01f007cf007801ef007801e680b401b3403a00db403a00d9a00d002da00d002f401a00589004c900480163809c00f1c02e007,0x71506f406d306b2069d06880673065e063d061c05fb05da05b90598057705570536051604f604d504b40493047204510430040f03ee03cd03ac038b036b034b032b0317030302ef02da02c502b0029c028902750262024e023b02280214020101ee01dd01bc019b017b015a013a011900f800d800b7009700780063004200210000))))) else (if page < 21 then (if page < 17 then (if page < 15 then (0x1fa0b005682a814808c0166b027813009704902180ae019bc03e010007d03c81a00b0035014d801c008003c81840bc05000ce501a80b404c025810807401e00e0048015e60d3059fd83cc1a7ea0f3069fd83bc1d7f60ed075f783b41d7d20e7053f4839c18fee0e9073f783a41cfda0e5052f4839414bd20e5062fa83a41cbda0e9072f9839fac1cfd60e5e7072f08344193c20d1066e88334193c20d1067e8833c193a20cf066f88304163820b1054e082c415b620ad054e082c415f620af054d882bc15bc20c1050f08284133820a104ced822eec1173e08b9d045e882c744143620a1d1044d88226841131600bcb045d5822e3c1171a08bc9054822724132089a904c82262c10f16085f6077039fb03a81cfd81ac0579c08e027,0x8d90883082007af074b06c1069f067d065b0639061705f505d305b1058f056d054b0529050704e504c304ae04990484046f044d042b040903e703c503a30381035f033d031b02f902d702b502930271024f023a0225021001fb01e601d101bc01a70192017d01680153013e0129011400f200d000ae009900840063004200210000) else (if page < 16 then (0x3f41820a204302100f205900cfe83841b00d506803040c1c80b4056029410c0848c02600c205501c00d4032008b003fc1be0cf04001840b00500104001fe0fd07c83601ae0d505c01e2000ff07c83d01b00d705c01e3541700a004c8258110018bc03fc1ee0d704001e40d005801c53819c07102f014009e046017cb815c06e01f00c005e026010dc01e00ef04001c40d005001800bef80fc04001f40f206c03081540797807e83d416a08003c81a00b0038fd05c02d41640a404a00d3fc1820bf043021006dfa0dd03081775c1920b70548280132018b0038010007d030816009a020b0038010006102f01700b12c05601d40d803501800b402a00c8003e41ec0d806a830416a0788003e41820be05802640812902800c004000e0060022d013007402c00f007003501200800320140046a027013009504902100aa019d604302100ad5c08604200bb3810c0840277002181080608003f41f40f407803a81c80bc05601f3c01da0ea07203301594c06601f40e205c028013408800cd405a027012a08400a6a0218108054fd07c03d01e00ec07003701800bc04001f34019a0ad054828011c088cd06482c015a0a004702230010c0840207c038010007f03c81a00c205802b8140070020bc05a82c015a0aa0548230059fe0c105e02e01600a00206802c014008b0447e83841820b805a82c0081f00e004001e40ec06803081780b005001c0083f41c20d806803040c005dfe07802000fe07603881b80d005e02800f806171060020008203e01c00c0041c20dc06c034014008103c81c7f41c20c105e02e0160040f907082e01320960440062e209c02e00f004001d00a0032d810c08401b640218108048a603300d805f028013c09a0440078033601ae0b705a826412808800c4a015006801c00d4060029002cb015806c01e00d406002d01480336016e0a004c8250110018d806b82dc1520a004c8063601ae0d505b82d414009900c6c035416e0b5050026412c018b803c010007f03881a009e030b803c010007d03881a009a030,0x174616e3168d164415e0156f14fe149a144413d3136f130b129a122911b81162111910ea109410300fd90f680f040ead0e560dbf0d5c0d2d0cfe0ccf0ca00c220bd90b680b1f0af00a660a1009ba098b08f40891083b07ff07a9071206bc062505c1055e050804b2044e041f03f00372030f02ab023a01e4018e012b00c800640000) else (0x326188c17403addc6c506d016b6383680b5bb8d8fb18d3fb10d3ba78cefa70ceb888bf7880bf37e0ba35a010c0840030012c00e003f81e40c20570280082e00f003f81c40d005002080bf5016809c04a82100aa035a481400600200070030011b00d706a82dc16a0990440062800c004001fc08203801780835c1aa0b705482801320189702b80fe04f02080bc04c00ea0030010007f02080f005e020bf03f810007f03e81d80dc066032017808402200f007002400abf03f810007f03d01d80bc02fd6043021009e049023df02dc1600af055023805c027a0030010004101c00d405a020fd07083041700b50548103f41e80b805a82b415209401a46013006102480e004001900a00239815c0a8053828810c02f014c001fe0f907a03601700b703c7f03801be0da05b826412e05ea703380dc05e028013c08c0219402a00d003801a80b4052008a703380dc05e02c814009e049022803afc0fe04001fc0ec071030813c07dd80dc066832818804cc105a02a413809904b0210030014b803c010007103601a00a0041b003fc1dc0cf065031810006102c014009c0209702b80fe07101b80bc04c00e9702b80e204f01f00bc04ddc0de067832818c04ea0030010007d02080e005a020b882a00d003801800a4048008e106e03341940c40460132500a803400e006e02f0148022000e106f03701b0060a403200d005802a8134092008fc07003741b40d404e01f40abfe0f906082f81700b0050010325188417403af507983781b00d7063015a000fd07d03b01b80b503e46013006102b80e006e0190044001fe0e106e036019e060b803c010007103581a00a0030a001fc0e204101f00f0070020b803c00fe07103601a00a0030f906b82e0140099044006002ff80f007203301780b0056829011806c0167f03e81ec0cc064021008803c01c009002a800c0040010407c03c01c6082fc14408604201e40ee057,0x15d215a0156e154915311519150114e914d114b914a11489144a13e61382132c12d51272120e11b8115410f010240fc00f770f140eb00e5a0df70d860d230cbf0c5c0bf80b940b160aa50a5c09ec098808f0088c083507ec0788072406ce066a062005bc055904f604c4046e041703b3035c02f80294023001cd014300ba00630000))) else (if page < 19 then (if page < 18 then (0xbc03e010007903b01a00b0035bc03e010007f03c81a00ae02900cdc413c07f02780dc03e019bc03e010007f03c81d00d005702ad301ba0cc03e81b00a004d02200b6f80fc06e82000fa0740388134079f00f007203601a00c906202a01100680245581ac07f02c015c0a404600b4a015006801c00dc060029003ff03c01de0ea07303380fe0719402a00d003001680a404c005b8821808c02f014805800f7007802000fe071034014005f1804c016007001900b0053f81c00df06d035813c07f02bdc410804401a80a402800c0040017601ae0cf0648310110048fd06082f81700b00500102000c105e02dc1600a00206c035c1820b704c82200312c05601b007803001680a4018005d7064830416e09904400625c0ae04302100e204f01f009a000ff07083701ae09903050018008002080f006e0300105301fa0e106e81b00a004d0220033f41d80b505802b415208c0167e83841a00cd065031011804c8003841b80d006482801320608003fc1820bc05c02dc1600a09402a00d004101a80b4052008a603300d805c028013408802d8c02600b005702080dc0320089402a00d004101b80bc05200897042006002ff808604201f3f810c08403f538210050027a9053821004f32097042005e64112048b781c80d406603201080455903901a80cc064021008a7207203501980c80420114ac0e406a0330190084022bb816807401e00e00480155902d00e803c01c009002ae20e403a01b00d00650220092e209e02f00f804001f00b003ae2050018008001c00c0045840a00300100038018008b8821808c02600b0038010007b0821808c02600b00380100079b821808c02600b0038010007b8821008802400a0030010005a4821008802400a003001000596821008802400a0030010005b0821008802400a0030010005a6821008802400a0030010005bf821008802400a0030010005bcc5bd051008ade169c13c01eb4c57d04e0072c915f4130018,0x165415f0157f152814b7144613d5134b12e71283122011bc1165110110aa10470fd60f800f2a0ed30e7d0e0c0db60d520cfb0c970c260bc30b600afc0a980a3409d0096c090808d908aa087b084c081d07ee07cc0775071e06c70670061905c2055e04fa04a3044c03e80384032002bc025801f40190012c00c80096006400320000) else (0xa90448063f41c20cd06202b40990007c83841b80d004c8183e01e00eb07483200d10007083601aa0cd0500182000f806082f01680b0054028013004001c5802a414c0a40440104072019a603f41c20dd03e01c40aa04d02480b73c1920b00578280118088bf03f810007f03d01b80ae03e9702b80dc03e01800bc0520079402a00d003501800a4032005b882700fa04d01e008003a014e106c034018208604201c40da060016fe83e41820b805682800818e0ae054029c14408601780a7e41c20c105b82bc0810006082dc16a0ad0500102980e106e83301920c504302100e2050016fb03cc17c0b805b82d414c036b882780bc05701f00bc03e0198003e41e80d805c01fc0ee057bf03f810007f038819c0bc05701f6082f01700b005782b414e0a4050023008002cc445a7051027804401e9402a00d003701800a4032007fa07703b01d60ca0554001fa0f907b03741b00bd05c01e2580ac03881340780300168092500a803400dc05e02900cc001820b805b82bc1400408003041780b805682800810007083601ae0cf05001829c0ce03701780a004f013801e5c12c05702b00dc06c01f00c005e02d0150092fc0fe04001fc0e205e02b80dc05f7103e815405a01d00cdf81fc08003f81f40dc05e01d80bef80fc04001fc0fa06c033017008402d01580a404a02200f007002400a8003f41820be05b82d4140040b883e010007f03c81a00ae03800cdf01f808003f81f40e606c02e0156500a803400d405a02900cfa02f016e0b505202500697e07f02000fe079038817806e02fa603300e205c028013408802dd980dc06b4e06701fc0bc050027811805fd80bc05802b411602cfd07083601a00cd0608182000fd07083601a00cd0500183841be07f02fcb815c07f01800bc0540260077c0260100079034015c06e02000c8023841aa0c9056821810807d03881b6e00f004001f40e206802800b6f00f803e81e40ec07103401600ab1804c01600aa01d00c80580117103e81c80e206a03401980b405502100e805202200f007002400a00346013005802a80d405201900b5c40a0045018008001c008002dc41c807403601a00ca04401a8016d414a08604200a404bc80d406602100b40520250110048014006,0x197c195a191118ba1871181a178f172c16ae165815f41590152c14c8144b13f51392134912f21267120411a0113c10cb10340fe80f840f3b0eca0e660e0f0db80d610d0a0ca60c0e0b9d0b530ae209fc0998092708b6085f080907980734071106ad0664060e05aa057b0517049a042a03c6035502f1020b01a7014300d200890000)) else (if page < 20 then (0x14804c82240d00580280113b01600aa046021810804101e80b3b415a08604201c40db6007f837c19e08604202000b00500105c01fe0ef06782000e206802800c2c00e004001fc0c205c0278082d813c09804b824810c084ec05a028812a0860420154099ba0b404a82100aa014ca03d81c80cc064027012c084022fd07c830417c0b805802b40811804c01840aa03701a8064011c00c804001a00c20550268124063aa0c50248114063b00b8050026411003500a8017fc1e60de06b83541920c602b7f83f41ec0ee06f02f80fd0007c83d81e80d805481e2000ff07d03d81bc0af03f7c82c01520a60520220051f20b705802bc1520a404400a23005801c00d406201900b0017d81e60de06b83541920c602b7f82c015e0aa053023805d6f0afa09e04e01840432c05601f40e2030016809003b9a0c906282180a94806401e40e2058028012408c008ef05f82d814e0a2043009ac915f41b00b80500258110018a403a4190079028012408c0190045840a004d01680a404000e0045201f20e905481600a004902300237819e0cd065031811c04efd07c83041700b505802800816007002000c205802b813c0414006001fc0e204101c00dc0600208003e41ec0d806a82dc16a078a003000f206102080f8070030d105c02d013809904b021006a018002fc83841820bc05c02c00810007e83e41a20c105a81038019008003401840b0057028013c0920200044a016e0af05381a00700300148022500a8034010406002901300640116c08603b011807c03801b809802c00e004001e000c105f02d41600a00206082f816e0b505682800812e05701fc0e203b01780b4043f40f607a03cc1a40b2bf03f810007f03b01b80b603ea704200dc04f7007801f40e206e0340087e01e008003c81d80e206e03401600a00380187f83841b00cf06082800c10007f830416e0a90500103e41c20de068030414009903070833c16009904702301114806401a00b0050024805400b4806401a00b0057028012400f7e0be03f81f808003f81f40e606e03600f80792805401a006a03001480980112805401a006e03501780a40117e07f01fc0fa07303881b80ae03e,0x18b1185a17ea17a1172316b2164e15f81595154c14dc1479141513a51369130612a3124d11f6119f114910e61082101f0fc90f7d0f190edd0e6c0e160db00d3f0cdb0c6a0c140bb10b4d0adc0a780a140997094108ea085307e2077106da0683062d05c90580051c04ed049603ff03a9035202ef0299023501d1013900d500710000) else (0x8003041780b505802640816007002000c205c02c00c6500a803c81a006a0300148016900c8034016009e049003e8033c1940c604701840be057fd06c03541a40c404a0153f01f00f0070030416a0ad0548280100040b8814009a02d014808001c0088c02600c205501a80a4032008b803f41da0cd04001c40d00500187a030416a0ad0548250069fe0eb05f02c015e0ad04700bbfc1d60be05802bc15408e0174001f20f406c035c17008604201f80f14e06701fc0dc057027812401df80f004001f40f407103601a00b805001e00c2800c004001f408203e01b80d7f41f20e106f03601aa060f907083781b00d00608182e2050018009c04000c004001e82050018009c04000c004001fb01b80d0065023010c0840265581ac07602f015c0aa04600b6082fc15e08604200dbf81e008003f81d80e206802f0140082030017d3019806c02e014009a044002d801c0080030817809202000cec035416a0a90500264031ac08604201840b2019f906c03401920c60548123b01780ad0550290059ac086042012408e007d404302100c205d026de01f007f03c81a00aa03500cca00d003801a80b40520260044a415c08604201b809e03e01b80c00530007c83601ae0d505b82d40f16007002000fe06102c013c0412c05601f40d803501680a4019bc0d0065031811c086042013a900c803401840a00490230064011c20dd03e8176c00e003f81f40c205702a8142500a803400dc06a02d0148022900d7067832018e06802c01400920089401a006e03501800bc05a0290044a015007903400dc05e0290046b033810c084024811f8019008003401840bc05802a8134092008b801fc0e206c03401840a0030017dc01e007f03881b00c205001800bffc1fa0e106e036019e060ff07e83841ae0a004302100c0054b504c825410c08402a5f81fc08003f81f40e605e01f00de000ff07083701b00d70307f83e41c20de06c0340140060ff07c83841b00d005002181080600277e82c01540a4046021810802cfd070837410c08402a6783241820af0500230111e00a804001c40dc06802800e006a03001680a4011f20e903881a65c0ae04302100dc04f01f00dc060029,0x18e01889183217ce1777171416be163415d0156c14fb14a5144213df136112fd1266120211ac115610f2108e102b0fc70f7e0ee70e830e1f0dc90d800d2a0ce10c980c4f0beb0b870b090aa50a4109dd097a090908da087608120794072306bf067605ec057b050a04b4044403fb038a033302d0025301f001a7015100ad007e0000)))) else (if page < 25 then (if page < 23 then (if page < 22 then (0x7e83d41d40e605a828b901a80c80628218109f20f707783a81c80b70516d03581a80d3049015c0abfe0f7075039016e0a2ff07c83dc1d40e40517f83f41f60e6072028bf81f00f006081a00c00500240103981ac0ce0638218108057cec64d021674325810bc81d40e6072028b981ac0c8063821808dc80cc06403141080449402a00d003801780a400f48094032015006802c014009203801800a4010005c105b82c015208b0176082dc1600af055029811c02ebf03f810007f03e81ac0bc03e017e2306d02e80fe07d03d810bb01aa0d0066832811804cee06b834019e0ca047013abe022e580ac03e80c005a02a012003264112028d0058028013208b0144001fe0fd06082dc16a040ff07c830416e0b00500103f41f20c105a82c0140040ff07e830416e0b50580282000ff07e830416e0b50580102000fd06082f816e0b50580103f41c20c105c02b40817007802000e206e03601a2c008003081780b80580280106fc0fe04001fc0dc05e02b810406f4006001fc0e204101b80c00520209402a00d004101b80a400fc20d505a82a4132018e106b82dc15209900c50018008003c810407c0370180082f00f804001e40ee074034016006fc20c905c026412c018fe04001fc0ec06e03081780b805802800f804126042019806c028013808800d0006082f01700b70578283f41c20d806683040c1e008003881a00c205e02c01540a004d0168082c00e003f81c40c205802b80826c0b603c815c07c03801b80980330007f83041700af0500102500b805802a414c0a404401a007003701a80bc05a008f807803a41900a8ff07c830417c0b004c8102000ff070835c1920a00305f01f80c105e82000fa07403601730417a07d01efc83640b2055b003800f206102e01600a0041bc03e010007903a01a00b003701aff83e41bc0d806b834818c056f683f6c915f41c20d505c026412c08800c5402600d005801c00dc0600290100064010007,0x163715ee15a5154f14f914b01467141e13ae13581333130e12d21289124011e9114410fb109810270fce0f780f220f0a0ea60e840e3b0de40d8e0d380ce20c7e0c1a0bd10b7a0b160aa50a3409dd0994094b08da086908200789072506ce068505ee058a051904c2041003d4037e032702b60287025801f401830120010a00970000) else (0x129042015409a035012002000bfa0c105e82b015006c03400e005a0290120030011e00cc04001c40d605002781340880300066a02d013809504200d78181c80d406603270307201c80d40660325c40a003f01800bc0560200060023fc1dc0d7067832411c04eb805802a414c08801a809400b44086042016808203d01a807b6383680c205f027ff83b81820b005782a811c02e8003fc1fa0f6072037817c0a705101faa80d403a01840b0055026805000b5406a03341920c503a01600aa05200a5801fa0ec068033419408c03c81840b00500260107201080480027e83e00fc07902c012406a018cf06682b41520a00470223f41d80d5066832411804ca603300fa06c030814009a049002d3019806c02e014009a049002f0835c1820b704c82200312806082d81620a803400e006a0290047f83f41dc0d706782f816e07eb803fc1e00ef04001c40d00500184b01700b005602a414c088036013407803501800b6000ff06082f016e0a004c8103f41d80c1058022c059fa0ec070834011604c8003fc1c20d706802640c10007f83841b80d706a8182580ac036013408203501680a65c0ae037010406e02f007001e000fd07083541a00990305240a004f02080bc04000c00459306d02e814409e04e0108045a20cd043021009d6107802000e2068028013408a03001000380114806403140d005802a8140092008ff077833c15c08003881a00a003e017809801de00ae04001c40d005002780f805e026d705c02801320940440062580ac036013407803501680a7f41e20c105a82640810007e830416a0b004c8103b01b80cd0650130092045002dc410804d0248090028008002fe83d41d40e606a828bc015808003881b00d005001e00b404800c9602b00e204d01e00d405a029f005402000e2068028013407003501680a40110007f830416e0b004c8103c0100071034014009e0300178080018008a4035419a0c503401600a00490046802e01600a205002641100860420063fc1fa0fb07883a41920a29602b00e204d01e00d406002d0148033b01600ad052022c0596007f837c1ae08003081600a0020b003f41ba0cd03c81840b0050020d801fa0dd06a82000c20580280134041800a804001a008203801a80b40520200047e83cc1b80d806b8354128054,0x1a1519b1190d1883183a17fb17af173e16e81685162215e31580150214911413136e133f12dc1286123011bf115b1105108710240fb30f0e0eaa0e610e180dc10d6a0d060ca20c4b0be70b810b450aad0a3c09a5092808d2086e082507ce076b070706be063405d0053904e2045803e7036a03140296024d01dc016b00ed00630000)) else (if page < 24 then (0x3d81e60be05c02dc16a09601b6c02d41320960440104043e00a804001c40d004f02080dc05e0290047803000f2071034018409e04101b80c005f0007803841b00d005002000e206803081600ae055028013c09a02d010780338100071034017809e046017d3419c07102f014009e046017ec02d414009904b02200314c07903a81c80d406602a810806c028013808800df00f004001fc0f207103401600a004f01c00dc061d40e607202dc16a0b30517a02f016a0b205202640697807c02000f2068030815c06e029fe07802000fe07603881a00bc05001f00bfe015008003c81a00c205701b80bc052008d506482d41520a004c8063f41f00f407803b01c00dc06002d410007c01ede01f008003c81cc0d005802b8157841920b504c8258031fe0fd070833c1920990306c02e01400990440154030015002dc01fe0f006f034019e0c604702000e206802800c005f7007802000e206802680b7fc1a00cf065031811c04eff07e83841b00d006782800c10007e83841a00cd06482640c17e07f03bc19e0af04001fc0ec05e01f6a83341920c604c81228008003f810407003701a80b4041798afa0a204f02700c2022010e683241820ad05002381117e0b605701fc07f9e0b005782a814c08e03780bbf41c20c906082a41320920300102b482881240860427f030010007f03d01c40bc04101c00bc04129042013408802400a002000b0007083601a00a002f815c09fb00d406803301920c60548220108048ff07903bc1c80cf0515f81fc0ef04001fc0ae04f02080dffc1fa0d105c82bc15a0aa05480b80590007e83e81e80dc05681f3c019808003881a00b8050026811005be00e004001c40d006102e01600ae05002780bf7a035016c001fe0fa072037819e0be05b82880fdfe0fd07083541a00990307e83e01c20de06c03401800a00400182000ff07d03b81bc0b703f4b815c07f03880dc05e00e003fc02a00fe07903881a00b003801b80c0052007d806b82dc15209904a02200312c07e830417a0ac036013406a02d014d001fe0c005f82000e206102080e3fc1fa0c105b82b4133e008003881a00a004d01800b404000e0045801c0080030816c0b005702a81433c1920af05682801180889483f41820bd05601c409a03501680a69c0ce03701840ae050027801ef010007f83e81bc0d705f02000fc07903401600710007f83e81dc0be03f01e40ee057d806a03401980c90630220108048,0x1bb61b531afd1a7319e919031893182f17d917351691163b15e5157414ea1460140a1373130212b9126311f3114110ea109410310fcd0f4f0f060e950e2f0dd90d9d0d3a0cca0c8b0c010b9d0b390abc0a730a020985092e08b1081a07f70779072306a6064f05eb055404f10473040203b9032f02be026801ea018600e100700000) else (0x1f80c906082e016c0b4058026412408604202000f20680308100031f00f007483981780ad05502a00d002ce907282f015a0aa01653819c06e03081640a004f023008401d6007002000fa06102f01340414006002000fa04101d80e006f920c005082640f2059020eb832413208604201e40a804101c8063f81c20df06d035819c09e03fda02a00e806801e00e006a030014805000b5a02500a804302100d003801800b4052008003568043021005a029012801bf81be06102fd041c008003081780b80500107e030417a0ba05a02b013807dff070835c1a00c104c8183f01e008003e81d00e206802a8134078030be03f019a0b005682a814808c04001f40e805c02080b30417e0b601fe482e013209604302100a803400c6b83241700a9050026410803600c5801c008003781840b8050027811c041e00a804001c40d005002780e006002f014801ed81680b3051024810c084a204f027010c08400300135c1aa0c905b82d4132018f004001c40d0050027813406002f010002000be00a804001c40d004f01c00c005e029010002000be00ce04302100a3b00d706a02dc14009c04c822010c08400c7f03c01c20df06702d815c08003f81d80e206802f0140082030fe07802000fe07603881a00bc04f01f00c3601ac0a004f02641100860420150068018f005402000fe071034014007003001780a400fb00d606a82d414009e04c822010c08400c7f03c01c20df04001fc0ec0710340140082030017f802a0100071034013407003001680a400b4c06601b00c205f02c814009e04d0078032580fd06082f410c084038813406a030002cb815c08604201c409e04101b80a7f41a00c9060828010c0840300152800c003c8184082037017ff82f816c0b005782a81500a2047021810802eff06b832415e086042013bba0fd030d402100d005502680e006002d014805000b50086034015c09e03701800a4032007f807802000fe07903881a00b005702780e0061ae0cf0648310132048d7068032819208e04302100fe06102ff083241700b0051026410c084c9063821810804f023f0832417009904a0063b817c0af055029805d9c06e03401780b0057028013c0920440070023fc1fa0c105b82d40817e07f02000fe076030813c06e02fd5064830416a09900c7802a0100071034013c07003701780a40110007f83041780b80578283c015c08003881a00a004f01f00dc05e029f007002000fe07103401840b004f0180082920a803400e00600290130023fc1fa0fa079834816e0b5,0x1cbd1be51b681b1f1aa11a3d19d91983190618a31819177f172616f71693163015da1550149e146f13ff138f1311127a122411ce117810e1103d10010f770eac0e220d980d010c770bd30b490abe0a3309c2095208fb0864080e07eb076106e4064d06040587052404db0492044903b2036902f802af022501ce014400ba00560000))) else (if page < 27 then (if page < 26 then (0xd4062811400bba0cd03e81770417207801cf001e40b2049bf02080ffe41ea07d03adc41fc0e006703280fe07d03b01b80c205e02c014009e042009002be41e00e905481c40dc06c02c012408c0300047803000fe071036014008203801780825006801c00dc06a02f01680a40117c07e01f40e8061026810405b6007002000fe06102e015c0934003f81f40e204101b80d404118030815c0aa03701a80a40334806401a00c205502681240115406a01f40f206102a81100297e07f01fc0f206e030815c07d4804c82240d0058028011bfc1f20c105f02a41400408003e41ec0d505a82640f1f20d505a826412c08800c6c03541820b504c82200312a05501a807402c015808a480a403200d005802500252819406a02d0130096042a90528218108035012f682d014a0840168093201500980448218109c80ac0540294108024e605702a014e0860137302d815c0a7043009bf01e00ed0720330159e00c005882b81580a8d604f026012e08600b7803801a20ce06603235816c09e04b821802dc00c00508278138098f206d03581a80d3f206d03581a6052f206d03501a6052e106a834019208b04301500994409e04e021810804f0078013841ae0d0064822c09dfe0b0055029811c08b0177083541a00cd065031011804c9903c8167c0100071034014009e02f01000300113608003f81820b805b02c014007f03c80e006e02600b5d02be828813c09c0114001fc0f0070837c1ae0c105c02d81600a2050021810807d03c81c40d004f0185102781380860420124013ac0c804302100f2059c105a82c015a0aa052023005970078035c1a00ca047021810808003f81c40d005001870035413207902c8150031fe0e106c035419a0a0030520190068028013c092044003cb015807d026810406002d0127f83f41c20dc06b82640c1c20de06c035419a0a003050010006102080e006e03501800bc05b4102800c004a020007002000b800a804001f40d004101c00b4052020002e482e01600a204c8218108060,0x170416d516a616771648162615f7151e1487140a1399133512d1126d120911a5114110dd108610300fd90f830f2d0ed60e7f0e280ddf0d960d4d0d040cbb0c720c290be00b970b4e0b050abc0a800a440a0809a5094208f908a30840081e07a106ef06a305a3054d050404a103ef0399034302df027b022501cf015100ed00630000) else (0x19006802c015c09e04902080bc04000c0047f02000fe07603701840b005702a814009a04101f6f833c0c205fee073034019e0ca064023810c0840277303581900c704302100939e0c70430210092047c804201a00b0055028012405a02400a0016b4052019008604201a00b0055028013c092008ad008604201540920450037303581900c7043015c093e60d705f02e016e0b504b00da800fd05e82d410004101f00c0041e20b403c8104073ae0c905b82a413209400c6402180d0058027812408c02600b003800f4006001f40c204101e00e005a02080030416a0ad04c8102c00e004001840b00550280077fc1cc0c105f829c10c026b003fc1be0cf04001840b0050020c001fa0fa07c83981c80dc06682f014407c8003f41f40f906e030416a07cff07083781b00d00608183601700a004c822006e017003c001820b70578264081e00c003f81c40d005002080e005e0208003e41e80d806b82dc16a078d406602100e806c02e01600aa04d012005000bb00b705a826412808800c005fc81c20c105d02d8166061020c001f60f907a03b41b00b805101e2b010007103601a009a03001780b404e024007d801c007d03881840b00550104a015006801b80d4060029002dc01e008003881a009e02f9402a00e20490148098048008b803c01000710370140092029f907983781b00d706a83180adf20e606c835418e0860234001fe0f907983601aa0a903c6402600d0057028012407002000c802000fe80e607203701b00d706a834019a0c405102300a804ccc06282100920459702fc14e071027810405e026ff07c83601ae0cf06302580ad71070033810007f038818409e04d0100037fc1c20c105f02e0160040a003000fa07102080e005a0208c02600ae05501c0080032008002d602a00d806802080d405a02900600230015008604200e406b2805b02d015c0a804302100d00290046002a010007d0340104070035014808000bf20f306c035c1aa0c404a01528810c0840148026e01600a9053022005a025002d302900cc06401b00d005002781340920440078030011600af054822c0fe04101f80ba881160860420064013800a803e81a008203801b80bc0520200047d03a81cc0e406b835416e0b50516002a00f205901cf902e816c0b30196082fc0fe03f,0x1a21199718f318c4184717f117a8171e1684162b15d51572150114c5146f13e51374132a12c6127011ff1174111010ba1057100d0f900f2c0e950e320dcf0d5e0cc70c630bff0ba80b440ae00a7d0a2709c309390888084c07e8078506fa06a4064005cf05520509048b0401039e036202ff024d01ea01a1011700a7006b002f0000)) else (if page < 28 then (0x5882a411602c8003fc15e0a9050026410c084020708324160099045fe83841820be05b82d4140040f906c035416a0a004c82580312e06082fc16e08604201c409e026f1074834019e0c804582100e204eec05a82c011602c80030416e0b5050022c08002ca003000fe06102080e005fdc0b705802bc11602ee1068033c19408e0430210092047003f703a41a00cf064022c10804e8003e41e60d805c02dc16a078e104c822c10802700278035813208003f81e40e206c02f015c0a0046014805b381600a604581c40df820b1045821004e004ae0430210052027003fe83e41c20d506802640c1fe0ee05b82bc1540a60174a01800a804302100d003501680a40114007083601aa0c005b826411608404001840b204901f00c3e41c20de06c035414008b04201fc0f607203301800920450025882bc11602ca4032011606802c013c00f7007801e40e206e0340140083fa0f907b03c01d80e106f03601980c8058022c108068030014009e041017809c0094e07c833815e09904582100dc061028009c0094006001f408203e01800a4033fe0f906b82bc14c099045821006c004fe07e022c102071e106f821810805f027d80298116071037813fb81600aa053023811602ea7042009c00f8008b04081fc0e36e0b3058025c11602ed005782a4140099045ca01fe0e105782a013208b04202040e20680180098010004e1068022c10807103680b7fc1dc0e1068033c19408e0277903bc1da0e6072028a900ec06a03401940c806202301160680308154092008fe07e03ec117648afa07902c815e800c004001040760380180082e00ed06682b41000710340140083f00a804001e40d005802a80d40600290120023d01d40e607203701b00d706a8310144054fd07682180e206d0037e83e41c20cd04c81823009802c015408203500c80233b188c17404201d5201a80cc064022c0d00580248023f818007f03e81b80ae04101d80bc0417008003f41f40f407802f010007103681a00a002d9702b80fe06e01b80bc05200eb805802a414c088014009400b6007002000fa06102a81240416007002000fe06102a813c041e207902080e7841a00b8058028811008604200638416a0a904302100a8018,0x1943191418a31867180417a1173016c01684162015c91580150314a0143c13f3134212f912b01267121111bb113d107e0fb30f840f2d0ec90dbd0d250cc10c440c080bbf0b760b200af10ab50a6c0a230964090e08ab086207b00781074206de066d05d6054c050304ba0456041703a603290284022001bd015900f500c600560000) else (0x2e20f907082c0150099045821810808103881a00a004d01780b4052021b2457d070835c1aa0b805b826411001894038415008b03400dc06002f01680a6c915f41c208b0420060009f20b0056822c1020710308087e41e20e904581c65e0b605a02b815008604201a0052008ec07202c015008b0167202d01500a5051022c108029ec072034019008b0264001c40d004f02680bc05a0290100023b81d20b0054022c05ddc0e9068032011604ef0068833411608003f81c40d006102c00c0041d80d5068022c0997c0a003fc1f80f907803b41bc0d806a833413208b04202000fc07d03c01b00b805602080f00600200027c83c01b00d0066826411608403c01c40d005602a013c08a04100c0034009fe0f907b03d01b00c104c81e2800c9057826411608403c01c409e04101c80b40520080024c822c108071037813c009b00b70500278132097044021810806102c80d0031b00d6050027813208804302100c205901a00632016009904582100e206f02780138413208b0420013841900b004582100de04e0177f838415e08b042013a8010007c83d81b00d506002a413208b03c01c408203e01bf0832811c086042012408e0079b02d80ec03e01c80dc06a02600b5c42000ff07c82e016c0b0054028013208b04201b80d0030014801e500f905c82640d003001480980112e09402b815006e03400c005e02d014809801c00d0045c41ac086042013c04c016007002000f0007f83c01c20c905f02dc15c09904302100fc06e02b70834019208b04301500994006002000f204101b80c005e020,0x1202111c109c101e0fc50f620f260ea80e5f0dfc0db30d360ced0ca40c0d0bd10a830991092e086f0819077506de066e063205cf058604c7046403f3031a02a901f7017900c700710000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  let w := (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
  w
def rawSeed (i : Nat) : Nat := mkLits 128 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1828 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue) (i)
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue) (5917+i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val) < 5917 ∧ rawSeed (0+i.val) = rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val) < 5917 ∧ rawSeed (64+i.val) = rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val) < 5917 ∧ rawSeed (128+i.val) = rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val) < 5917 ∧ rawSeed (192+i.val) = rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val) < 5917 ∧ rawSeed (256+i.val) = rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val) < 5917 ∧ rawSeed (320+i.val) = rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val) < 5917 ∧ rawSeed (384+i.val) = rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val) < 5917 ∧ rawSeed (448+i.val) = rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val) < 5917 ∧ rawSeed (512+i.val) = rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val) < 5917 ∧ rawSeed (576+i.val) = rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val) < 5917 ∧ rawSeed (640+i.val) = rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val) < 5917 ∧ rawSeed (704+i.val) = rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val) < 5917 ∧ rawSeed (768+i.val) = rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val) < 5917 ∧ rawSeed (832+i.val) = rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val) < 5917 ∧ rawSeed (896+i.val) = rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val) < 5917 ∧ rawSeed (960+i.val) = rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val) < 5917 ∧ rawSeed (1024+i.val) = rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val) < 5917 ∧ rawSeed (1088+i.val) = rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val) < 5917 ∧ rawSeed (1152+i.val) = rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val) < 5917 ∧ rawSeed (1216+i.val) = rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val) < 5917 ∧ rawSeed (1280+i.val) = rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val) < 5917 ∧ rawSeed (1344+i.val) = rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val) < 5917 ∧ rawSeed (1408+i.val) = rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val) < 5917 ∧ rawSeed (1472+i.val) = rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val) < 5917 ∧ rawSeed (1536+i.val) = rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val) < 5917 ∧ rawSeed (1600+i.val) = rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val) < 5917 ∧ rawSeed (1664+i.val) = rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val) < 5917 ∧ rawSeed (1728+i.val) = rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 36, refAt (1792+i.val) < 5917 ∧ rawSeed (1792+i.val) = rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i < 1828) : refAt (i) < 5917 ∧ rawSeed (i) = rootMask (refAt (i)) := by
  by_cases hp0_14 : i < 896
  · by_cases hp0_7 : i < 448
    · by_cases hp0_3 : i < 192
      · by_cases hp0_1 : i < 64
        · have h := seedPg0 ⟨i-0,by omega⟩
          rw [show 0+(i-0)=i by omega] at h
          exact h
        · by_cases hp1_2 : i < 128
          · have h := seedPg1 ⟨i-64,by omega⟩
            rw [show 64+(i-64)=i by omega] at h
            exact h
          · have h := seedPg2 ⟨i-128,by omega⟩
            rw [show 128+(i-128)=i by omega] at h
            exact h
      · by_cases hp3_5 : i < 320
        · by_cases hp3_4 : i < 256
          · have h := seedPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · have h := seedPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
        · by_cases hp5_6 : i < 384
          · have h := seedPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
          · have h := seedPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
    · by_cases hp7_10 : i < 640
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
          · have h := seedPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
  · by_cases hp14_21 : i < 1344
    · by_cases hp14_17 : i < 1088
      · by_cases hp14_15 : i < 960
        · have h := seedPg14 ⟨i-896,by omega⟩
          rw [show 896+(i-896)=i by omega] at h
          exact h
        · by_cases hp15_16 : i < 1024
          · have h := seedPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · have h := seedPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
      · by_cases hp17_19 : i < 1216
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
          · have h := seedPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
    · by_cases hp21_25 : i < 1600
      · by_cases hp21_23 : i < 1472
        · by_cases hp21_22 : i < 1408
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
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
          · have h := seedPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<5917, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1828) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<5917, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1828
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)




set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x251838481c2c066e08b90198822dc0f66073b03e48191c1a2606d701cf80944052e089d014e81a2c1c860ddd03cb826141596064e85afc1c240e160089000b81c8c0e4e097303d981cec0f920289039f816dc06fa065903238344c0dae06e9071e8280c0e52072d03e280e7c052e02ad014e80aa41c86079701e6806540cc6032d019a822dc07fa055102118318c1582045105acc13cc0ae608450592c0e9407890ac1838581c240f8a06e9032b8247409da099306df8133414230a2103f6424760cae070903858191c0c820bbb0252812c41ae207ba80cac1c2c0e1207c5032c81c4c0e320b45025c824740eb20195022c425ce0cb20713038581c240e32033f019c80d0c0f8a08b905a2812e40eb2045901c0c13ac032b04ab025282bf201130017032c81c2c0e120647068981b5c0dd20e3d050181cac0e520195034e80a24011207c502da81d34073e0297015482b0407060371028280e0406f207ab032b8360c0d6a07350399822740ca6068b019c80ccc12e60c4f045c822dc1a5e0a79025c8197409620a108560c0a740e16070903e28191c1a2606d7032082eec1c86079701a080ce411720d99032181b3c01b6089d0571828e60d16086881a0c1c2c0e1207c503a681ecc0e6a07ab056481994065a08b906cc8247409560cc88044c065405120017032c81b5c0dd20e3d050181c2c0e120331019f80cdc06760341045b81ecc1172008903ac8145c0a2a045d028680a5c053a029f0154828e41502064f056582b1c0ca2073104a28190a1503070b038481ecc0c8e0d13032a81ca40e56072d032281cbc166e0ad30512824ac0f2e0b170440428e60c8e0af5038481c2c1172072b03948141409ea0381032b82bcc15d20d5506ab814e40c9e03f102b981e340406068b053c8313a0113070b038481ecc0c8e0d1300448141409fe0381071a81c94135a0ac9054d823740c9e06510202828e414490089838581c240f66069d03238344c0caa0729039581cb40c8a072f059b82b4c15020405020080ff40ca20a010044825141a320b25044042a060e16070903d9819640c8e0d13039581c4c0e5207d305608190c0ca206d104a2803240fa2068b062782a04040201f705af82d640f750195800b8196414060717038a81c2c0e12064703268065404fa027b045c816bc073e065f0198822dc13a2033f01b881ecc08020c2b0560c19640e16070903238344c0e26071903d981f4c15820ac903218193c0e4a092b056b8016414de07ba81cfc1c240e9a0dae80cac005c0cb206d70374838f41406070b0384818140f8a074d00ca838c405160763014b80a74073e0665019680ccc117207b305a2824740eb204ab0283406560c9a0717038a80e0c06e207ab04e881cd41b6e0664800bc1b5c0dd20e3d0501809dc002e0d11014b80a2c032a0dbd01b8838c2032b0a03036b809dc1c7a06e9068880a5c0516070b03848202c116e0017030281f140b6a064d03498191c1a260723039381c7c06fa0737039d8194c06720d1d019e822e40c9e054106018194418d6019500bd836c408a204f30549813ac179e07cb0229812dc15de07bb04b88113a1b6307090385822e40f8a06e9032b83924096204eb025b825c40f750c03832681c2c0e120647068981c5c0aa2040701e4815cc182a04af0255812c406ce064307248036c18050d11838581c240dd20277000b818140f8a05b503268191c1a2606d7050180a7405520b9501be81cec0ca60dd5019c80ccc067a064f045c822dc0a820c6b03cb81544079205730255812c41c910c6b838581c240c8e0d13032082eec01860ab5063542e56053e029d032681c2c0e120647068981b5c1406064105dd80e7c0cca032d0199822e40f66073504af82b1c0ca2064f005e820f4147603810022826bc1866086881cfc19340e16070903238344c0dae0a03038b81c5413a20371071880e7c1856036704d4823ac1b620643006d8205612be07b28302c19340dae0e3d050181c5c0e2a070b03848191c0662033f019b80d04116e07b3045c810040e76039701cd81f4c0a4e0371032180a5c1856029d05658093e1256064e800bc09dc0e16070903238344c0dae06e9071e8280c0caa0729039581cb40c8a072f059b82b4c0d3a0289014b80a74053e02a9053881ad41a22071f01be8005c0662033f019b80cec0682024f0368822dc0f6608b90724822040e7e03df054d8114406b208b102c482b2c0a8207f3065c416260e16070903d98191c1a26064f068c82ca401fe0b488232c1c240e1608b9040a81624172a064e800bc344406fa071f039381c2c0e120647068981a740dd20a03036b809dc1c7a0289014b829c40d6a02ad015581f140b6a0e4b0228813ac09da0dbf000b8114c089e0c190232806a208a7070b038480f4e08a6095a800bc392c0e160709014e8390c0f2e0647068981a7414e2072b039480f4c189e0e1905718056c11d20017032140f4e0d6a029d015581a4c0e16070903238344c0caa0729039581cb40c8a072f059b82b4c005a0143059080144119a03d3000e8198c110203570302823da1c97070b038480a741c86079703238344c0d3a0a71035a80aa40caa0729039581cb40c8a072f059b82b4c0cae0e4902588392c005a014305908014402ee001f01e9805b4110209c506e0c0d340cb90d11838581c240c8e0d13034e81ba4140606d7013b838f405120297053881ad4055202ab032a81ca40e56072d032281cbc166e0ad306e080e0c06e2050501c081eac0cae0e49012781f140e9a04b107258344416aa0b2100df8007c0f7608810726c0d2406ad0e4b839581c2c0e12072903238313c1c32015b0474800640c850e49832b81c240e160647032082eec02e60a790723c050c10d10dc1835a80a740e16070903238344c0caa0729039581cb40c8a072f059b82b4c1b82065f019880cfc066e03410368822dc0f6608b9044082b2407be0a9b0563834621b8306b5014e81b5c0e160709072181e5c1c8e06430367824ac0f66064f056482b1c1b810e47838581c241c8d) (ReplayFast.packedGroup 2 0x70b03d981cec0f920289039381c8c0cb20647068981b5c0e260719014e8045c159600ff0327809ec130a0ad7022b837740f76068b067f8002c11c10117815080a740e12070b03e481ecc0c8e0d13032883464140203d701f48045c084500ff814f80a740e16070903d981cfc0e460647068980f34159603fd03278108c130a00ff03c681a2c1bb9))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x70903238344c0caa0729039581cb40c8a072f059b82b4c07d2058303278346413e20573002c8153c0f960ce504a4c0d5c110108e181e680ff40aa2094902114045e0e12) (ReplayFast.packedGroup 0 0x160e007a064706898160c0846058d0202815041c7608d282c1c19440e16))))
def a0 : List (Nat × Nat) := [(11,0xf9074822c102071027813405a029), (68,0xf907482c0116081038813c05a029), (127,0x5c42000ff07e83e416e0b1054022c0d806802000c005a029), (139,0x5c42000ff07e83e41620a804581c40d004f026010005a029), (202,0x7e83e41d20d0060822c0c004c), (295,0x9402d015008b03400b4052019), (296,0x100078038419a0b1054022c10207103701a00c205002000b405200e), (416,0x1f20cd05b82c015008b04081c40c0040), (448,0x4001f20e407083701a00c50500218108060), (463,0x1c20cd04581c40da02d), (489,0x5301c20dd064831410c084038814009a02d), (553,0x2980e106e832418a08b038814009a02d), (562,0x12c08003e81d80dc06082b011607c036013405a029), (705,0x2000ff07e83e81f20ec06e83601820b805b02b81500a0045822010c08403e01e00e2068030815409e04c02000dc05e029), (708,0x12c09404001fe0b405702b01500a004c822c0d8068026810005a029), (770,0x3e41d208b04081c40d806102800b805a029), (1034,0x3e41c20b70578218108040), (1136,0x4001fe0fd07c83741b00c105b82800f0040), (1166,0x2900f9070836419008b034014009e008), (1188,0x2c915f41b00b80500250110018), (1209,0xf9074834014008b04081c4098041), (1288,0x5381ac0ce04302100e205e028013c09202f), (1308,0xad008604200b401a006), (1344,0x12808003fc1600a804581a008003501800bc05a029), (1376,0xa705202000ff07c83401900c1050022c0e2068030013c05e008), (1426,0xf607a82f817a0b805b82d414c036), (1452,0x4001f20f607483601920be05e82e016e0b505702a014408603c00d805e029), (1455,0xf9074822c102071030013c05a029), (1482,0xb883e41d20e1058022c10207102680b805a029), (1589,0x128054022c0d004101b80c005a029), (1752,0xa605202000f9068032014008b03e01c40d0060027813405a008), (1760,0xb704c825c116056), (1827,0x15a010c084026812408a006), (1828,0x148064022c0d0058028013c09a008), (1829,0x5c41f20e106402a0116088034014009e04d01800bc05a029), (1830,0x6c03541700a004c8220030015)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x647032082eec0caa0729039581cb40c8a072f059b82b4c0b6a041d03d981cd40e7e0b5f033180cdc065a0335013e822dc15920651016081084083e0a9b020280f9c0f92064f036a80a24052e02ad015080aa4140208d30324822d40092050504348195c0d0a0ac1048e81c840e9a0d8b032c82c840823000104f1822020583064b039f838f41406038702b2815bc07be0cfb01eb819240c8606d9016080fbe1c72075f058540b060c9e0649038581c24116e0663032581cfc0e6a072b038b81c4c0e52064703ac825f40722041101f782eac0a36074d04bb813b40f7604cd01608001c0f960c6d06118313a1757076b03b68167216bf064b038581c240f66073f039a81c5c0e260abf01f682b1c0efe0387048f816560ec2097c820ec16d4002e064b03748280c0e160709036d80cfc06720333019e822e4116e041d03248139c07020595006f815bc16720a09839181c9c0e3e082d0504813aa1673070b03848191c0c920d13032581ba41c7a0a03038b81c4c0efe08bf03b0809e412fa0363002880a74052e028b050bc0a241c610595850181ba4083a0649038481c2c1172064b038b81c4c0c8e059503dd82ce40e3e0a1682cac129414ba053f00d1816540ae50b3981c0819240c9606e9050181c5c0e26064704168285e0efe08bf03b08143c15ea097d02a0815cc0956045a84bec19240e120647071b420b60e4e0709038581cdc0f920289034e81c8c09ce0647068981ba41406082d0228813cc152604eb027682f3c0f9604b706df82bbc1702013f04b9c07a41825082d827381c2c0e120647068981ba40cae045b009f820b2117f064b038b81c4c0efe075f071c420b60cae06e9038581c240e46073703e481a74051204ed05e7836fc099a0a2100d4806bc02ed045b832b81c2c0e120647068981cac0e5204af024f824740c8607cb00bc81b3c01b60d1f06978313a0703064b038981c2c0e12071903a6812e40a2a045b03ae838e40e4603808273c19640e9a051505a2410760e12070b045c8192c0e2e071303948191c0a0a04ff027a80e1c0e7a0af303bf80d7c06c2037703278068c0f760afd05bc8107412fa0658820ec1ca40e16070903958191c0cae0c9b009f8007c0e660e19025780d5c13c6068d001c822441c910343839581c2c0a9e0551065c4007e003e064280d1c12dc0a7e0baa800fc1ca40e16070903958191c0cae0c9b00fd8365c02f20e48800bc1ba41406072b038581c240e520647036b8005c0c920505027f813d4070e0657064d8007c067e0339019980cf4068607c5045c822dc15e601a3035a81c740e4607250399836bc1b06041d03498139c105a04b703dd825c403f6019907244139e0d6a070b0384822dc0e52072b03238195c1936056302738247413b60861859c81f22105b070b038481f140e52072b0323814140cae0c9b0374838f4140608210408813340f960a2100f9835fc137e0cf10326805e41b7a036502dbc22fc0ca1041d838981c2c0e1207190323819641c6a04b902868116415d20afd0252834c20347070903858007c067208b9019f81f1406860333000b819240346065903a6825ca034704ff027a81c2c0e1208b7032382bcc0f8a0505032b80e1c0dae06e9071e8280c0caa0729039581cb40c8a072f059b82b4c04ee069300d18220412fe0e19025781e6c0286041d0275813b4179e0b4306d9823341b7e0a2105f981f22083b070904588195c0e1607c5070c8050c116e072903958191c193606e9039381d24083a0297015580aa4119a0177064582882083b070b0384822dc0e56028b0144836f40c9a0365065c80e2e0a9e01bf82668167a0347070b038481f140e52072b0323814140cae0c9b0374838f41406064105dd81c5c0e2a06cf001c83924033202a9059c82184052e064d034b8068c0e7209d1043480dbc028607ab03a6806420073070b038481f1403e601fb050b81972003f0729038581c240e560647000b819240a0a0657064d80e1c09ea04ff036b81ba41c7a0a0303d9816dc0e82041d039281c84083e09f103e281d340cb2027703498007c0cca032d0405822e4053e02a904b1826ec07e20e490327830cc16960c4f070c822d40d2e015b03218227400320898800fc19640d260277032481c2c0e1207b303a08107c0842072903958191c0cae0c9b036b81ba40c820bbb056482a6c080a065103e481a7405120297015580a840552089d041683924116a004901c2821a40716003905aa8050c112607fb000f806fc1b0109f1832481c2c0e1207b303a0816dc06620337045b822e415920a9b04b1826ec0ff6038502c1c22d41985041d838581c240f6605b7000b819240a0a0657027a813fc0dae06e9071e8280c0c8e041d035a81cd40e62065f032180cc4066e0201045b822e415e60583032c838d408ba050d06ab82bd40826008902c2c0a2c0b390583832481d040e52070b038481cac0c8e0657064d81b5c0dd20717038a809dc0d260e49015482184052e069d0145836f40c9a039702b5c22d41ab5041d800b819240e16070903d981d040b6e072903958191c0a0a0657064d80e1c09fe06d70374838f414060acd03d58107c0c86036f06de810740cca032d0198822e40f8a008906d780a5c055602a906d841076002e0649038581c240f66074103d580dbc1b7a0acd032180e1c0b6e041f039481cac0c8e0505032b8326c09fe06d70374838f414060a9b03e4810741c6a0089013d8198c052e0337015680aa41581041d834e81ca40e16070903958191c0cae0c9b036b81ba404ee0693014b82274055a02a9036882b0201130729038581c240e560647032b8326c1c7a0a03038981c640cb20e3500ca8145c0b0a0201014b8116405520b13057e4005e0dae06e9071e8280c0e26070b038481c640c8e0017032c802240e460727038f80df412e607b302db81cec0f92028905af80cc4066e033b045b822e4022e0297013d82b5c08aa045703dd81d741c6a0451027982bcc0b06041d02b5816320b070709038581f240f6608b904708160c0ca1) (ReplayFast.packedGroup 3 0xd0b03d7032780f340ca2072b032080f7c13e6064302b8833ec070e0649036c8191c1a260e3d050181c54107a005900bd80a7410260605014b819741a4e028d021a82dc40b6b0a2f032b415960e16070903e2810760e6a0992813ec1c5c0e2608bf03bf81d6412f90017871e8280c0e2e0713038581c24002e064b013e8197c0662033f019b822dc0f6608b9039f80fb40efe0e3f048f81d840a2a09fb032c81074070e03d704be410760e16070903d981cfc0dd2072b03948191c12c609eb039881014080203fd032181f240ca20d0b036a81a740512029701508227411a6068d0160c0124189d027d800b8192c0dd20e3d050181c240e16))
def a1 : List (Nat × Nat) := [(11,0x1f20e904582040e204f), (15,0x19009804581a00aa0500278134082035), (28,0x7f83f414008b0300164092019), (68,0x3f41f20e907203401900c105e822c0e206e0280130060019), (209,0x8003f41f40f9070835415a07c), (223,0x8003fc1f40f607703841ae07e), (318,0x7e83a41680b005682a011602c), (352,0xa204f027010c08401b80bc04e004), (417,0x1fe0f907b825c116016), (448,0x2000fd07c83a41c20cd054022c0c002c), (453,0x8003fc1f40f907703841ae07e), (503,0x3b01d20b005682a011602c), (520,0x5922be83601700a004400d402a005), (526,0x1fe0e106c033c182060), (557,0x3e41c20d9064022c0d0055028013c082029), (627,0xfd07082b411604c), (690,0x1fe0d80678304116060), (693,0x7f83981820bf0538218108028), (705,0x39816c0ae0538218108028), (706,0x10007f83e81ec0be03f01c40de04f), (714,0xed05a02a014a08b), (730,0x148064022c0d00610280118032008), (731,0x11805b026011605802b8104032008), (834,0xff07c83a41b00cf06082e411608604202040e206c030814009c02d), (1046,0x10007f83f41f20e907083301620ad04582200e206002a813c082029), (1072,0x2920ae04302100a004f0208080018008), (1119,0x3f41d80e905802a011602c), (1209,0x6701b80d005e02b81540a004f024811001c008), (1214,0xe405a02a014a08b), (1272,0x7c83981c80b8050022c1100810388184080028), (1284,0x2000ff07e83e41d20e106c03301620ad0458218108071030013c082029), (1291,0x7703a41600a804581c40de04f), (1436,0x7e83e41d20b0054022c0e204f02680e006002c), (1455,0x3f41f20e9070822c08002c), (1493,0x4001fe0f607683ac17c07e)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8ef0605821a40c9a078f0016800d40e76033783278059e192e064a8083c004c1c7a0a03038481c2c0c8e064105dd80e1c0ae203cd067d80f5c0c920651032781b640f06029d0477834f410d1001782d981cd400260e3d050181c5c0e2a070b03848191c002e065b06238041c02ce0401054d8257c0e760cdb0615815c419f6065103d5819240d0e0c0a80b3c1c2c0e120d53026681f2c0cb60dbf0623816cc0c8e064105dd81f241a760bf5014e8059402ae0167043481e54148a0649068980ccc066203cd01eb8346206670709038581f24080a03fd06038194206630735038581c241a460423039f82a3c0c9609650196c1a2c0523002d058e4041e0b6607350009838f41406070903858191c0c820bbb039581ca40ade04510252812c41536065703dd81f2419360d710081c0aa41a75001782d981cd400260e3d050181c2c0e12056502b781144153607c9000b81d9c0b010017836a8195c0dda0729038581c240e560647064d813440e2a0719023582f540552091c8009c1c540e160709038c8005c0f8e0013033180cdc065a033903e2822dc0f66074902688107408ce046b03b1816020027070b03848005c0f8e0e3d05018191c0c820bbb02d780d8c00260665014880cb406620333019781f140f66074905af82afc0e6a0daf00ca81b5c0d2606eb040580a740542029f0251819241a2604ab03e48390c0f2e0543038f8024407d20df90680825ac10d2002d04758014400d6006f004981b7c00ee0a7103608040c020e00e9000ec007411260b2100a6830bc0f290091838581c240c8e0649068981f140caa0729039581cb40c8a072f059b82b4c0c9e092b041e82ca411020091025781e2c167607bc82a1c1c2c0e1207b3055f826bc0f5203f1058d8193a0957070b03848005c0f8e05af01b18004c0cca0291019880ccc140607c505af81b5c0e920daf071e81ecc032a06eb040580a7c09460649014e8257c0e760651072182e520947070b038481f1416be06d703d981d24032a0daf039a838f40e560715039481c640c8e050503a08195c135e07a903d58326c0c9e097f06198313c1c220cf1019fc12c403e601e5849f819720027036302d781c2c0e12001703e38280c0e56072903238004c0a0a04ff027a8195c193601e5039281c840e4e074903a28197c0cb2033f04f881ecc135a0963054d81eb41322064f032581f2407e206510241c02f403ba0cec80f2c004c09fe050502d781c2c0e12001703e38191c1bce046d028e82ec415ea053900f282774067a033b03d98354c0f8901e58009814140e160709000b81f1c0e2a071906f3811b408d604f5032b835d415ce0647027f82ec40a72051d057a81bb40e52072b064d82bcc06c605af071e819040b020d3302508120c0946065f03dd8190c133a09bf019880cfc066e07cd00bc8166c0f6603fd03288314413d203e9042481f0a0027036302d781c2c0e12001703e38280c0e2a07190323819241a2604ab034281bbc067e07b300f28004c08a2065706f38080c0ec60523023681f2408d60d75069982b9c02ea07bb0250805e402f606430537825140c9e0acb03cb407960e16070903d98191c0c920d13039281c9c135a074504b182a6c159207ad0327834641712065880eec01cc16350013800b80d8c09560685019b817f40e160709019f81ecc0baa033b019881bbc0c9205af03e3817841c7a05f3050181c5c0e2a07190323822d415aa04670234838bc0f9604d1011c81d9c1046043d027e810fc086605ed02f58175c15e605db02ec8150c0aa20553057a819441296027b0302816ec03de001300ee80794128905bb832a81ca40e5606470396819140e5e0b37056981c2c0e12088103988271411620cb882a1c191c15e605fb038581c240f9605e702f8817a40bf205ff0613819241a2605c502e881804150a05ef038b8171c0e3205dd039781ca40bee057302ce814fc0a72054102a181014080203fd02f281eec15d20cb502e68193c1a32097d02fa8174c0b9607c904b08173c0ca2094b02f18248c16f20ba5002c817040b86050f0286816f419ca05c902ef816fc0b7508b5838581c240f8e0715038c8191c0ec6046d028e811ac116a04fd057a82ec41173053902b9422d60e160709032b8141c1aea075b03f982b9a1047075d021b8141a0d0b0649038581c240f8e0e3d050181c540e32064703e281d241c2a04d103e48119c08d6028d03b1816040aca0a1905e78194c0ff2071d03918036c1b050581838581c24116904ab838581c24002e07c7038a81c640c96058104fd822fc0e460727039f8194c067e07c5026882f3c08ce046b02558127c0ec6068482c0c192c0c9206d9038581c240c8e0d1301b1816bc002e07c7071e8280c0b0206ef019f80cec0f66096303b081cfc13d607250398837c41596054102008190c0eb2050f032881f2415ea00c90411815cc053a0451014b814941bcd05818325819240db2070b03848191c1a26036302d78005c0f8e0e3d050181c540e3207c503a482d7c1c2a04d1027380cf40f920467023581bac051a0763014b80a74117a079702a881604116b04ab024f81a161aee065682c0c1c2c0e1207c503a4815cc14320bcf03ad816040e460e3881b1c16bc0e160709000b81f1c1c7a0a03038b81c540e260719032380e1c0ade0649068981b640d0a0653019f80ccc01be07c5045b81d2410220e15026882f3c097207c9023381c8c0cb2028d037581fe40c9608bf03bf809f413f60363041380a5a0ff304b9032c81bac0e12070b025b81eec0c9206d903238190417760daf034980a5c0556029d046682b8c029a08688342c0e1c0c9206d9038581c240c8e0d1302b7815c4002e07c7071e8280c19f603d7032781d84107a029d034281994066207c5055181d240cb20daf03758202a0d0b0387032480f5c0c9e0571067d8280c0e16070903238344c107a005901ef8190c0ade001703e3815940d0a027b013b81fe40cb207bb03a2838aa0ec3064b039f809f20d0b070b03848005c0f8e056f02b281bbc0d09) (ReplayFast.packedGroup 2 0xd13031f81c6c0c9609650345800b411d60a33056882c54139a0041003a83104064602e500ed81c1c05fa02d7016d822940d8a00e88251c19240db2070b03848191c1a260655039481cac0e5a0645039782cdc15a603390064802f4009a08810327801541c320d5f01b1c00b40c950339832481b640e16070903238344c0c820bbb038b81c4c00a2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xadb0020815cc03b60707017e80b0c05ae08f5016e8333a05b706650141819240db2078301958296c123207090385816cc053a04a303cb8257c0f92093502aa80a7c0c8e) (ReplayFast.packedGroup 0 0x3b7))))
def a2 : List (Nat × Nat) := [(9,0xf9074822c102071), (11,0x3fc1f20e9070834018208b03e81c40c0040), (14,0xb883f41a00c1050021810806002680e404802100c8030010005), (72,0x25812808003f41f20d005b82d01580a8050022c11006c034018009a02d), (129,0x5241e008003881a009e02f), (131,0x7c83a41820b904581fc0e204f), (179,0x6082d41600aa052023011602c), (237,0x2fc17c08003f81f80f907b03741b00d706502e010007f03e81ec0f0077038817809604702100f807803601a80bc052027), (238,0x9482b00e204d01e00d405a029), (242,0x8003841b00cf050022c0c0056), (328,0x7802b010007103601a00a003c01680a4018005), (365,0x3f81f20f007083601ae0d006082e01580a804582000fa07103401800a004f0238100072005), (406,0x3c015808003881b00d005001e00b4052005), (408,0x4001fe0f007083601a00c105f02e011608003e81c40d00600280100052005), (409,0x7f83c01820bf057022c100071034014009e029), (411,0x6082c01540a4046022c06802c), (412,0x4a01e00c1054022c100071034013c070037), (415,0x2000f9070833c14008b0300164092019), (433,0xac04580a404a005), (577,0x2b00e206802680f006e03501780b4052008), (593,0x12808003c01c20c1054022c100071034013c080037), (673,0x9603f41f20e105c02c0116071026810005a029), (704,0x1f20e6070836418e08b), (733,0x6c03581820b805b022c110018), (944,0x3f41d20c105a02a011602c), (1020,0xfd07803841ba0d0054022c0e206e03400e005e02d), (1041,0x3c01d20e60638314150068), (1116,0x8003f41f20f60798360170078)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe1901ef81d641a7a09af032782a3c1abe0df10170c09cc065902d9838581c240f8e068703238190417760715038981c640a0a097f032b8080402e6017506f4835d410d2046b00a58050c09ca0229822c8196202d30735032681cec0f560169033281a1c12be06510377816cc00260e3d050181c240e160647032082eec0e2607190251808ec0a0a097f032b81b4404020d71012c839240f760229032c80b461626045880b4c193412be0651039d816cc00260e3d050181c5c0e2a0709070a8274406de04a280a8c00bc0c9a073b0074400be0e2a070b038481c64050a02890017403a60e2e0715038581c240c9a006f00a8402b60e6a0013071e8280c0e2e0715038581c241222064b039f81eac00b600e90326802b402a308b7029382da201d30715038581c240e320d3b0142800be051a07c706d6822da002f073503318004c1c7a0a03038a81c4c0e160709038c8005c0cca002f005681b54050a08e703c082af40dda0659013a809cc0f2a045703258110c178500ad839a8004c1c7a0a03038981c2c0e120719032681cec0f56006f055e8016c04ea02710376819640f2a0443022b401be0e12028301438385c0a0a0e30802dc280c1c7a001304888192c052a0abd036c809d40c9203770585400be0cc605b3039a8005c0cca0da700ed813ac145a070b0384802b4127e07cb052d8246400260a0303238190417760655039481cac0e5a0645039782cdc15a6063f038d80cac053a029f016b814140c920d13036c800bc0d5606b3035281bac0cb2097703dd8016c10d202d1044080f7c1bf60aab060b81cfc0e7608b100068192c0f9209650016823ac050a09cd00378224c0082007500a880c8c113e0804802dc19240db2070b03848191c1a2602a1014e80a6c0632066302d981cd409d60a2d032a819140c7e071b0335838640c86001104a6807ac121a079704848257c0c9e07c904ae80a14007e096b04748192c00aa0917008d805a412ca09328017c280c0cc6073502d98005c0cca0da700ed81c2c0e1200ad049f81f2c09d60a2d016b814140c9206d903238344c09e602a1014e80aac06560a5b048c8004c0caa06450320818fc0e56071b039480b6400b60c4f070c8190c0efa001104a681e5c079a095f03e482114050a003f04b5823a400aa0985008e8046c08660169032781084077e09a1038f815640c96044f0429800bc12b609cb049b8201200b70663000b802b40cca0da700ed816cc0e6a04eb05168280c0e160709049f81f2c05ae02d90282819240db20647068980a7c053a0319052d8246400260e3d032a81ca40e56072d032281cbc166e0ad301688220407be0dfb04578305c0e7e073b032581f2412ca0e430345800b411d60a330028801bc0082064f061f801d400b60347049682f94112602cb00a8822a401d102d1850181cd40b66070b0384824fc0f9604eb051680b5c0a0a0649036c80a740656001703328296c1232001304b48193c07ae02e103268257c0e7606510210838c405a20d0105e540b860c9206d9014e825a40c9e029f0195819940e6a0ad3032a819140e56070b038481cbc0e52072d032380a141272079704ae8192c12ca068b0016823ac139a006f0441801d406460957016ec2b64129d02d9838581c240c8e050503248344c0656073502d9824fc0f960665052d824640026064105dd819540e52072b0396819140e5e0b37056981c4c089a07ab050381cfc0f92064b049c825940f2e03cd00b8825dc0f7602d904348051c0d16002d044980034000602db860b8220205b30715038581c240e32066b070880b6202e302ab039581c2c0e12072903238196411820b5500b88313c05b30e190474800440c8502d7815480aac0e56070b038481ca40c8e06570376807a40f760977032c809c416aa0c4f070c8262405ab01f30321407a60e52070b038481cac0c8e0657064d81904177601e9016a4076e1406070903858191c0c820bbb039581ca408a2049f0252812c40cae07cb03dd8326c0dda01db015480b5602e6098906b74076e08a20657037681c2c0e12049f03e581cbc094a07bb032082be4095e056302b4815bc0e6a0013071e8280c0e2e071503898191c122208e70325819340e7e095f04d781eac07ce0cc90628813fc09ea037701b782674071e0dab01cc402b60cc6001703328004c1c7a0a03038481c2c0c8e064105dd81cac0e52065b062380a0c015a0451024f812940962065703e581eec19360d7100d780aa4030b0a630083c1a8c052900ad83318005c0cca065b008380a0c0b6607350009838f41406072b038b81c540e5e072d052d813ac12320c6f00ed8141409fe04f503a0826bc084207ab0547834040706036f005681944081a018501cc814b40ed60e35013882af40632032b047a80c8419ea02e10161c0b5413b90185839a81d040f56070d038481cac0e16064104f9819440cae06630516819940e5e0c6f048c8196c05060c4702d98191c0daa0d3b034e82fd417ca0c9d018c80ab414c6015d016a8277409220cf5023881dc4196208f50186818741c6900ad839481c2c0e12072b03238195c1936074103328196c05060c47032a819140e32095f02aa82b7c165a0d3b034e82fd417ca0683038080cac055a02a900d58298c015a0aa7019182b6c05b20185017e80be405ae0ccf01718392203b70709071e81c2c188e065b03318005c0cca05b3039a8004c14060647032082eec0c920d13036c81e0c053a04a303cb8257c0f9201db0028830f410d2078f0016837bc0c9d01db83318005c0cca0a5b048c8196c0e120e3d03858311c00260a03032481b640f0602ad0141816cc053a04a303cb8257c0f92069d00d5824840e5e072b0637815540542064706898041c0e6a072900ed8313c1c32003f00ad8190c1bea098503ca8039408460b5903274076e0e12070b02d9819940c9206d903c180a740946079704af81f240aaa02a1019580c6414b60919039a813ac05060663032a81c6405b6073f04ae826bc0842064f0547834041bea0a7b06208076c0645) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x52a82b1c1c7c0e16070903e381c540e2607190655837ec0886043d03e58190c08d60a770368807bc09ca0259010d808a20aa706ef005680aa4053a02b3014d81cd41406070b03848193412be073b032881eac0d0e0169016c819241c6207630238832ac1bf607cb0321812ae019208128238c19240db205b30009838f41406070b0384833240a0e) (ReplayFast.packedGroup 1 0x11c6015a02a9014e80acc0b660013071e8280c0e3e02d902b18379c1992076303e9811c40a0e039503cb81d4c162e))))
def a3 : List (Nat × Nat) := [(11,0x1f80f907483841a00c104581c40c0040), (23,0x1c20d004581c40de02f), (45,0x2e00f907482c011608903e81c40dc050), (55,0xf9074838416008b03f81c40de02e), (86,0x2e00f907483841a00c104581f40e2050), (116,0xf907483841820b004581c40de02e), (131,0xb803c010007103701a00a000f), (168,0x7c83a41c20d0060822c0e206f), (180,0x2c014809403e41d20e10680304116071030813c08002e), (184,0x171070833019208b03601700ae05002480bc05a029), (194,0x1700a703c019c08003f81c40dc06802b814009e049), (237,0x7d03e41d20e106c834018208b03f81f40e2040), (244,0x52019008b034015c0aa050), (276,0x3701a00ca062023011604c), (353,0x10007c83d01b00a903f81e00ee037), (360,0x14806e03541a00cd06502300d00580280130092008), (362,0x9804581640ae049), (363,0x17108003841b00c8050022c0fa07103401800b8057), (364,0xa403e41d20e106802a411608903401840a004e), (365,0x1648afa0e106482e0128018), (366,0x169c1b40ba05102780fe07d03d810804401e), (368,0x3c015808003e81c40d005001e00b4052005), (568,0x1f20e9070834019e0c1045822410c08403e81c40dc061028013808002f), (597,0x8c02600c205701b80a4032008), (681,0x3e41d20e1068030411607d038818408002e), (689,0xb003a41c20d0064822c11208003e81840a004e)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x401036a81f22013f065701598005c0cbe06ef00098280c0caa072903958191c0e5a0645039782cdc15a6009f00c98220407be018680c9c1b440402025280c3c1ca40e16070903958191c0cae0c9b015480a84053a02b3018c8197c0cc6064105dd82b4c0caa0645039781cb40e6201870129805d41ae207d9053e81a840da209cf00ab81eec034a023b01168221c0cba049d00c1822dc10f6066703e98107c08020405043b821bc151e07c90042821cc061e06e706ca4061e0e620729038581c240e560647064d80a7405660319032f8198c15a60645067c8080c03da020100fa819740f760183020f82a3c061a004b067a821bc0ae6066702a78221c0cca09cf04fa4060e0e160709038f81d040e760cd5046c834640c91009f815980cac06320017032f81bbc0cc60013071e8280c0caa072903958191c0e5a0645039782cdc15a6070b0384816a407ca056d033280a0c047609f503ec81ad40d6206d104e7807d41102088703dd8199c10de0ad90189829840646009f0547834040c9e0425038f8335201df0729038581c240e560647032b8326c055202b3015580cac0632065f03778198c0caa072d032281cbc166e0ad301388086c0d1a014307248064c02ee0cf90101808040342018100cd8067414420881043d831dc0e6203df043b81ac4139e0873044382bb40cce086f043f803bc0b520665056c829840dba03228077c198c009600ef0547825040c95004b8331819540e160709039781cb4061a030f067a82b6414c9001983778196404e20b56800bc198c00260e3d050181c240e160647032082eec0caa0729039581cb40c8a072f059b82b4c0e6a05b3000b81ae40e42072703a481d340e9e065b032c8195c00320649036c81e04055a029d01508128c0f2e03cd04af82b24084207c9033280ffc0512069d0725825ac14c6064b04348197412ba064f04b482d4c11010019839481c2c0e12072b03238005c0e9e0657064d8198c0e9a0659013881d240cb60727039081ae40b6607350009838f414060715038c80e1c135e04210547800640c9a00e9056f82a6c08060abd0328819940632032b015580ab405520987048e8392400da003b0627838640d2e0e1106478190c035201ad00aa8003c1b7e018703dd82264061e004b06e8400ee0e52070b038481cac0c8e0657064d819640cb602a9072480aac06560665032a81cb40c8a072f059b82b4c16aa068d00a18089c0446019100bb8220c0f76019b00c18055c02b20a21019180c8415b205570171821bc0faa066703278221c110a08fb04408082c13c608ab001d82c82003304ff039481c2c0e12072b03238195c19360663032c809c40cb605b30009838f41406064505698327c10d6086d032a81cbc0e5a06d5069d80a240632032b015580aa4123a0e4900368006416aa068d00a18088c145a021505bd8064402ee07bb04108066c02b20a21026681994126a0d01040c8261c1882032305758155c05c60303043881f5403b708750327821f40cd2090505bb400660e52070b038481cac0c8e0657064d8196c05520e49048e80ab40632069d033181c540e320c4f070c83844191e064300d68270c03e6018700c481974061a089d067a8006413ba089902aa802b6009206508036c19640caa072903958191c0e5a0645039782cdc15a60709010d8080416aa0e40800bc1cd40cc60013071e8280c0e12070b0323819041776072b03948005c0dde00ad01548154c0daa006d00ed814140e82065703d58326c12fe06d1010082c5402e60a7902b4c19cc10d101db83318005c0aa6006d034e81b5402a206ef005680a84053a05b3039a8004c1c7a0a03038581c240c8e064902518344c0f2e03cd04af8076c08420423039f82a3c0c960273023881a2c1bba0e088238c192c0e16070903238344c053e0655039481cac0e5a0645039782cdc15a6006b044e800b40da20e40817cc1cfc0c96070b03848191c0c920d1303458377400aa02e5802f8245a03b7070b03848280c1c7a001302d9801b40cc600170377802b4053a04a303cb8257c079a064703248344c0aa606d500a880a8406560645039582b4c0e520c9f0435821b40c820bbb032a81cbc0e5a03fd01ff837d40cca0da704b58010404760c4100ed821a4126a0adb01918156410320ad9017e80be415d6086f04388199c10ea0887043e8273c0cd20b15062482ddc0ce60671017281bcc04de08a101d2c33d40ae5006d83318005c0aa606d500a881bbc015a02a9014f80a740656031902d981cd400260e3d050181c540e160709038c81f1c08e207ab03a081cfc0e76064903258390c0f2e03cd02b481144195604f3027e81f2c0ade04670234813441af604e504118199400da03ff056d816ba00db0da7033281cd40f560741032481c2c0c8e073b042281c240f2e03cd033181cfc0c960273068981b540dde05b30569819540c8a072b038b81c4c0e5e0729038c81cb4084603a50547815340ab20ae9042982f9412960ad90660821bc08b2066703498221c00da09cf003cc01e4171d056f832481c2c0c8e0845038481f2c0daa029d03258390c0f2e03cd0331809cc1a26029f019580c640dde05b3039a82b4c0caa0645039581cbc0e52072d02b7819940a560235037b816bc023a011b021180e94151e0559042982b6410de066704438273c110a0883034782dcc00d905af8332808d40c960273038581c240c8e0649068981b54053e02a1014e80cac0dde064105dd82b4c0caa0645031f81cac0e36072f039481cb412d6098104a9825b410d20901056c81a2c11d6093b0437801dc0cce0bc5044e40e960e16070903cb80f340b660735033181cac0e52072d021180f14077e0a8f063180e940ae607e7030481eec197a060d061d415be0e16070903cb80f340b660735033181ca40e5a064705d880ff40aa2042301e280e8418c50569838581c240c8e0649068981f1c0e2a0719032b8379c0ec6050703a981d6c0a5604d102a8811ac0b020d7502b9807fc02e90471838581c240f8e055300a881bbc08e1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x877043982bb405560657000c833f40e52072b03238326c055202a3037781cb40c8a0b37056981c4c0e32017300ba8262c16260673033c8055c08b2065d039081c9c138a0cd5046c81f4c083e064f032882a3c030e09cf04438199c10de087f00458026419ea02bb02408066e0912057280c3c0acc0cbe06ef038581c2404aa0a3500d3822dc113a) (ReplayFast.packedGroup 0 0x117065503978084410f6))))
def a4 : List (Nat × Nat) := [(11,0x7e03e41d20e1060822c0e2040), (12,0xa6033011607d0388184092005), (29,0xb884001fc0f906c03381980c806082e014008b04402000fa07203701b00d006002800f806e005), (37,0xc4617c08003f01f20d806b82e011608003c01b00b803c), (54,0x2980e1066022c0fa06c03081640a0049), (60,0xf004001c40d005002680fc06002f01680ac040008), (69,0x5c42000f907003601aa0c806082e0140099045821810808003e81c40d006102e81600a804f0260100030005), (79,0xb883f01f20e90640304116071036017009e040), (86,0xb604580bc04e007), (119,0x5c41f80f907803801900c104582000e20680278134080005), (193,0x4a01b00d706a830416209904581a0030008), (195,0x171070030417e08b04001c40b004f0238080018008), (201,0xb0038010006102e0140092019), (205,0x10007c83d01b00d706982e012e078), (237,0x1a742e20e406d02d011607403901b00d40680330168088005), (370,0x25c0ae03f80c005e02d013009401c00d), (380,0x12e09403041620ae054022c0fe06801800bc01c00d), (466,0x8003e41ec0d805c01f40f0075), (568,0xb8838415808b03601840a003c01800a401c00c), (692,0xad0086042011401a006), (727,0xb883f815c0ac054022c10007d03881b80d4068030815c07c02f)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x14f044381cec1bba066703e4825ac130a008704378193c0dc6087f060682bb40f760873010c821dc16d607d88103c1c2c0c8e0729038481cac189e02a901598197c00260a0303688081c07ca0dcc8103c197c0da20647038581c241a16072903958313c053a02b303778004c1c7a0a03038b81c54040e02010102807bc03ee0795032e81eec0a0a04f3027e819240db2094d03cb80f3401160545032780354130a0c5306dc8377415ba064c8045c1c240e1607bb032f81c4c0c8e04288026c0a7405660017032f8198c00260e3d050181c4c0e16070903238022c08a205050279813f40c9206d900268190c0da20969032780f5c07ca020500f7807dc0cba07bb02a2810a605fe0665011d827d418ee0221032c81d2c08520d2c81f2c197c0dde0713038581c240e3207db0129834fc0cb20cfd03dd80c960e96030382148116205ff05a903f940bee056602ab032f81bbc0cb20271061a831da009b0649036c81c2c0e120647068980a74056602ab032f81bbc0e62070f002681b44048e07ab00a781d2c0042065900288086c05c7068d0151c19e40f7d0247838581c240e7e073b032581f24039f068b0651401360e1e0731032481b64053e029d01598197c0dde072b038581c24009a014f039f81cec0c9607c9013981a2c11d6003d051981e5c11b207cb061f80864174d014f838780f7c0e62065f037781c2c0e1207ab03a581964043607d9011d822dc0b520a9b019982a52009b070f032481b640e16070903238344c053a065f038b81c4c029e064f060681eec03ce065d046a819440672004d002a823ac006a0163832581cfc192d014f838781cc40c9206d9014e80acc055a02ab01958197c0dde06550322818fc0e360715038581c241a7a003103cb823640f96023300c381cfc0f6a07ab0564819640e8e0665010d81a3418ee028303df81a840d9a06c900a7806a402c601cf042a4061e0c9600fd813981a2c01df00fd058e4025e0e1e0731038581c240c8e044900f6807d41622065d00c181eea011702b301558005c0cbe06ef03318004c1c7a0a03032a81ca40e5606470396819140e5e0b37056981c2c0e120719032b8326c003200ef0045809d404e6064b039f82c2c1be2075f04be80da406c2064f071a80e1c06ee0dbd039281d14013e088104d8822ec016e0cf90101807b403ea09e301ab819740f760789032880524112606a7034480564106e0479008d81994047609f501088025c034a07c880acc197c0e1607090110811dc13ea011b045b405260e12070b032f807d40f7601ed032e8080c19f202b3015681c640296016f041b8088408ee011b0332808ec107e09f4808dc153c1c4900b7832a81ca40e5606470396819140e5e0b37056981c640cbe0657038581c241936009f044080aa40566064105dd805cc02ea0d7100a58055c02ba0a2103dd820dc09420b2b0110811cc0fb2023b011f82a1c116d009f815480acc0402019300b9833f41645008b8501838f40026001700778198c0cbe02ab032b800640e52070b038481cac0c8e0c9b015480acc053606ef038981c64013e0219067e81eec0116064303688080402e6017504c582c4c146a0673001181164116e018701f081c94016d008b838481c2c0cc60017032f8027c043207bb01558195c00320cfd0501838f4002600ef039481cac0c8e0c9b015480acc0dde0713038c81cc407be008b03688080402e601750589828d40ce60459045b8061c016f0727040d4022e0e12070b03318005c0cbe009f010c81eec094e02ab032b8006419fa021f0501838f4002600ef039481cac0c8e0c9b015480acc065606ef032a819140c7e071b038981c64011605a9033280a0c0476011b00b9805d416260a3500a48055c02b204590364819740e42074504028236419e60323005b8194202370017032f8022c0b520665011d80a0c0e32066301558195c00320a03071e8004c01de009f067e802640caa072f0108821ec10ee0873057681ca415a6021f044181c2c0e12072b03238326c0552032b037781914193e086b043681cb40496009703e48328c126a067303388206410fe01770575821bc02b208710333821d4110e087d0442819a402360321019182b6c0e0e0303045082dd2012f0a03014e81ca40e16070903958191c0cae0c9b03318005c0cbe021903dd8129c03da065d00c18092c0cca023b014180f7c0e6207190155800641c7a00130077833f401320ad3010f8220c042206ef038b81c54011a042500d08141c12fe078906d9820240ca2074500d280e6c012e039680d2c1994055a032b032a818fc0e56071b038c81a74126a0115044f806ac15b6077680d0c1c5c0e2a07630052c1da40739009983ae81d64106d009783b481cc40cc60709039481c640e5a097f0524836cc06d2035703278318c0e8a034902968144c106e0b0b021781a2c006e08928046c1994050603df039880a7406560655032281cac0e5e072d03238340407f6032101918194415b2086f03338221c110a069b044f82024014a070d019c4022e0e12070b03318005c0cbe009f010c81eec094e03df03988084405560657000c833f414060e3d0009803bc0e52072b03238326c055202a3014e80cac063206ef038981c6401160cf900f68092c048e065d00c181f4c083e0a8f00d080c44011a017703398052c0cf206770651811640c9a072104a182a6c08060cd50328819940c9e0283019080264014200968046c0f7c0e620a03014e81ca40e16070903958191c193604a7032e8060c083e0a8f03e980a8c00260e3d038981c6402ba016f00ac806940f920ca30345819bc0ce2064b01f38193c01320097004681e5c0aaa08d901a681c8406ba01db8248811d408b101a5825380f7c0e62032b00098280c0c8a072b05698191c0e520c9f0435821b40caa072f03968250c1536040303288199414260283017d80bfc0642081902ab82bac0ae607d5043881d6c03b501a1867a80c0c0ae6054f02aa8155c0cca0c5b01924022e0e12070b032f808640f7604a701ef81cc40115) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x74b00d5819640302027103df821ec03820877062f80c4c10e606e106ca401760db202a1018c8198c0e160709039f81cec0c9607c906c68021c04e608b7002e816a40095014f8384819540e52072b032381cb40c8a072f059b82b4c040e0881071081c2c189e0697015480a84053a02b3032f8004c1c7a0a0306e68141407ca0649035681ac4139e) (ReplayFast.packedGroup 1 0x1760e5e0b37044081c3c194a04b301ef81cc40d2e029d015680aac063206ef033181eec03ce065d062281944008a0055002e82c440e8e))))
def a5 : List (Nat × Nat) := [(38,0x2e20fc07c83a418208b038813c080005), (46,0xc4657d0b883f01f20f006a03241820ba054028813c09c045821810808003881b80d006102f01700b204f02100c005202200c0030010007), (69,0x2c00f907a03981c80e006c035c1920c105c022c10007d03c015009e020), (70,0x169c2e20fe07c83c01ae0c105f82bc13208b04001f40e206802f013c040018), (75,0x2500e906c03241820b804c822c0d006102c8124030008), (76,0x1d20e506e033419404c), (79,0xb883b01c00cd065032010007d03401840a004c0248064010005), (82,0x7703a41ce0be05802bc15408e), (91,0x5c41f20ec070033819a0c805c028011608804001f40d0058028013c098005), (119,0x7802b010007d03881b00d005001a80b404800c), (126,0x3c015808003e81c40d005001a80b4048005), (141,0x7f83e41e80d806b8304132078), (164,0xb883e41d80e0067033418209904a822c10007d03701640a004f026012408a005), (167,0xb883e41d20e0060822c0fa07102c013c080004), (172,0xb003e41c00dd06c035c1aa0c104c825411608003e81e009e020), (177,0x30416a0aa052023011602c), (195,0x3c015808b04001f40e206802800d4048005), (208,0x1d20e705f02c015e08b), (210,0x17107f033811608003e81b80bc05a028013c0980370178080038016), (231,0x3c0100071034014009e02f0168080010005), (237,0x1ec0dc06c035c1aa0d0066832818c09604a82300ac04c), (259,0x5c41f20e9070030411607d038813c032004), (291,0x78030416208b04001c40d00500278080010005), (337,0x2980cc03e81c40b80500268094018005), (369,0x14c06601f40e205c028013404a005), (381,0xb8838019808b04001f40e2059027808001e00c), (383,0x7f83e41e80d806b8304170078), (385,0x6e03541a00cd065032411804c), (402,0x3701aa0cd065032411804c), (498,0x160070032411608003e81c40b0020)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x719032c8086c0d1a07bf033c80154090a056d021e815be0aa6046882b6c09c40e8e06d9038581c240c8e0d130377819540e52072b0396819140e5e0b37056981c4c140e07ab03e481cfc0c96018706a082e3c0c9e06d102b3c303411010553838581c240f9607c7032f81cac0e2a072f038c811ac14ee048982368137a090b070b038481f1c0f2a0747032f81c540e320431060f811ac0c860d7b03688095a08fb0709038581eec0dde047903ca8272c085a065901388086c1499047983ae81c2c0e1207c7071e8280c0032044503a2810a60a0e076306f34057e009a0017039581c2c0e12072903238313c02be0649036c8006a02bf070b0384801340f8e02a9015080acc06320017032f8198c00260a03032a81ca40e5606470396819140e5e0b3705698141409fe04f501c381d040cae0c9b021481a0c0cfa00b100af805841102097f032e81cc40942078903d5827140ca207450059819640f760271010d8131c00ae04490240811d61a560ae48224c1c2c0e1207c7038c8191c08de04850574820ac0a42051d03e4820bc0cc90429839481c2c0e12072b0323814140cae0c9b03a080e1c09ea04ff002681f1c055202a1018c8005c0cbe06ef03318004c140606550396819140e5e0b37056981c6402ea01770100807b419f2020300fa8220412fe065d03dd81cc4138a08d903d5819440e8a06590695809c4043604c7002b80bfc090206650243812141056031303e480e0e0d2a0b9a802bc1d04070e0567067a82a44083d001b83858191c0e52070903958313c055202b3032f81bbc0cc6001305018344c029e005701b8816d40026066301598015c06e2065f036881c2c0e120647068981f1c053a0a03038a81c6408a205050279813f40e8e03e504c28014c129a020500f7807dc0c9e03e1000d81e5c0cba07bb02a2823a415aa02ff03268369c0a420d0681b8c197c0da2070b038481f1c0dde0715038981c640162079503a3810cc07ca046b00fb835ec0f760257063b80c6e04420303032c402c60cbe06d1038581c240f8e0715038c8080402c20a4b03ed835ec137a0658802bc1c2c0e120647068980aa40cbe06ef0501819540e52072b0396819140e5e0b3705698220400ae04510259812840cae0a4100ba4015e0caa072903958191c0e5a0645039782cdc15a6088101ef81cc40e160709068981f1c0552029d01598197c0dde06630009838f414060717038a8015c0d420695033e819340e7600b1039081d1c0e8a00b301ab8195c02ea065903dd80d1403da0c770327819741af60985027f813d406e203990189c117c0a420249869a82ba20163064d032a81ca40e5606470396819140e5e0b370569822040e160709068981f1c0e2a07190588836cc0e1e0cdd0457826141c6201ed00fa8193c0ec6065d03dd837dc0a8a0345028381d7408fa04870242811aa00af0655039481cac0c8e072d032281cbc166e0ad3044080f7c0e62070b03848344c0f8e02a9015080acc0cbe06630009838f41406005703dd80864103a00b3005881c7c0e7609c503e48092c117608e90124810cc0f29024b838481c2c0f9207c7032f81c540e5e07190235811a41af6046d042080a340cca0d8d0328409260e16070903e38197c0e2a071900b0807d408d601ab86bd81f620163070b038481f1c0c8e0d130059819540e52072b0396819140e5e0b370569822040e3200b1058881c3c115e0ce306f381964013207630283402ce0e8e0745032b8338c0cb100b1832a81ca40e5606470396819140e5e0b370569822040e16070906898141407060657067182c44011f0745032c4015e0caa072903958191c0e5a0645039782cdc15a6088101ef81cc40552029d015280c641c7a0a0300438023c0e8200568047c19540e52072b032381cb40c8a072f059b82b4c11020731038581c241a2607c7038a81c64130a064f0606833541bee054501a28195c0e42015f00b08379c0cba046b03b1812140a0e075d03ac811f419c60e2a802bc1a040caa072903958191c0e5a0645039782cdc15a6088101ef81cc40e160709068981f1c0dde06630009838f414060713038c8141409fe0a4901c180de40cae064f05888057c02c20745032e819640f120271010d81944017a0a3b002b8192c16160807028d82a3c0ed6030d0530820ac011e04d50059802c40303031b03324053e0e160647039481c240e560c4f06ee80112010f0655039481cac0c8e072d032281cbc166e0ad3044081c2c0e120d13044c8021c1162038304e240136053a0017032f81bbc0cc60a03032a81ca40e5606470396819140e5e0b37056981c2c0e12004d062781a5c040e0881039880f7c1c42014f0259801740cae0c9b00f6807d402b6065d03dd8060c009206d900c0401260caa072903958191c0e5a0645039782cdc15a60881038581c24189e0697015681c5c0e2a0649056682b3c0f12080903288226413320049032680e6408c60dc680c0c0a740caa072903958191c0e5a0645039782cdc15a6088100c180f7c0e62070b002282264010e03830404401160e2e0715038581c24007e0db900228193414a2039a8043c19540e52072b032381cb40c8a072f059b82b4c1102029d038581c24113209850458837dc0c9d005d832a81ca40e5606470396819140e5e0b3705698198c040e0881025981c241c42070b062781a5c0542029d032f81bbc00260a030282819241a2606d9002e82274010e073f039d837740c960e0903e44017e00be00548043c197c0dde070b03848191c0c920d13036c81a5c113a0655039481cac0e5a0645039782cdc15a60881038780f7c0e6202ad058881d1c0e960b87032c819741a4a08d9045b816a41c19005d8282819240db2070b03848191c1a260655039481cac0e5a0645039782cdc15a6088103878388407be0731062780a74055a06ef0009838f414060249002e830340c9e0985001f83774127a0e31023182c4200bb0645032381cac15a6072904e78221c0cce086f0125809240d4e0649036c81c2c0e120d13032a81cb400b9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x43d050382f0c0f92064b013981a2c11d6002d0035828cc007a0cc7056882a3c0c9e0797003b824a4068a089d02e0c1b440c8505bf838581c240f8e079503a38197c0e2a0713038c811ac1792046906bd8190c0aa606d10242831dc0b7b0221022c416d60e16070903e381e540e8e065f023e81eec0c9206d903238344c0dde0013071e8280c0e2a) (ReplayFast.packedGroup 1 0x56d8146823ac005a052b02b681dac1c550077832f80aac08fa0709038581eec0c9206d903238344c0f8e029f014e80acc0dde0013050181c540e260795027e816d40b7e))))
def a6 : List (Nat × Nat) := [(13,0xb883f01f20e9070030411607102700c0052004), (34,0x1820b004580a404e007), (36,0x17107c83601ae0b8058028011606e030814009e0460140060010004), (38,0x17107e03e41d20c104581c409e040), (43,0x17c07e03e41ea0e906082a414008003e81b00b8040), (46,0xb883f01f20e9070032418208b038816409e004), (47,0x2500a803400c005a02b014809801a008), (59,0x5c41f20f407483801820a8050022c0fa07102a0138090005), (67,0xb883e41d20d806a82e014008b0340118060029013006001c007), (71,0x68833c11604c), (88,0x2c00e004582000fa04e024811c032007), (89,0xa4034419e08b03401840aa008), (167,0xc104580a404e004), (175,0x17107e03e41d20c104581c4080004), (192,0xfe04581ec0ee03f), (213,0xb003801be0cf04001840b8058), (292,0x3e41d40e607203781b00d706a8318144056), (293,0x9703801a00c6057026412e08b038813805200e), (393,0xf907783981c80de06c035c1aa0d106782bc144056), (397,0x1aa0d0065032411808b03e81840ba04c), (440,0x2c00e004582000fa071027011c032007), (449,0x4b815c07f03880dc05e007), (532,0x3c01d20e4068033c1900a804582100d004e), (548,0x25c0e6072035c1aa0d3063025c11607102700dc04c00e), (570,0x1c80cc0640314108049), (572,0xa603e41d20c5054022c0fa0710308138092005), (574,0xa603e41d20c5054022c0fa071030815009c005), (578,0x2c00e006b831011608002e014009c048), (580,0x7783801be0da06b033c13c05e), (681,0x3bc1c00d6068031811604e), (691,0x1648afa0d5064830416a018), (694,0x12807f03c01de0e606a834019e0c906082b81500a0045822010007d03881a00c203001780b4052005), (695,0xe006b034019e0ca063023811604e), (730,0x1600a604a01f20e907003301820a8050022c0fa07102a0138090005), (734,0xd0066832818808c03e81840ba04c), (735,0xb003801aa0cd063031011608003e814009c048), (736,0x4c022c0c2021)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x70b032381ca40e12072b06278195c0cbe06ef04888192c0caa072d032281cbc166e0ad3038a81c641102097f05ad8196c1c36015b034b808ec157a099700d4809d404e20d8904fa806bc0f7602210647810bc106d0057839481c2c0e12072b0323814140cae0c9b01c3813d409fe0a030331838f400260017032f81bbc009a0911032581cfc0caa072d032281cbc166e0ad3038a8015c02f2019900d78098c0032009b00af8220412fe0b5b032d834ec0c9a03150332808ec05060783055e8265c0d5206a3013a828d403520df105858080c02de064f06668278c1121015f832f81bbc1222064b039f805640ca20729038581c240e560647064d81c540da202010525836240f760005000a81c3416b6065b069d808ec0c9a0315045b4056615be0ac9047381992000b000100028193c017f054505354026e0e52070b038481cac0c8e0657064d8197c0dde0911032581cfc0d6a072503988171c0c8607bb010081f6c1c6a0275028980a4c15d206d5029d82b7c0ca2001500008001414d6064e802bc1ca40e16070903958191c0a0a0657064d813fc14060663071e8004c002e065f0377801341222064b039f81c4c0e32005704c5805cc0286014b032c8026c0d6a07250398838d408b20643013a8088405260a7d036a8096c15be00a7800a8194201370505032b8280c0e52070b038481cac0c8e0c9b032f81bbc02e60143032c819e40296098b04df8172c0f760387071e8004c1222064b039f805640da2009b0053822dc0b520ac9054d819440f920015069d8096c0b9900a7832f81b440a0a0657050181ca40e16070903958191c193606ef00b98050c0cb2098b071e8004c1222064b039f8239c15be0651000a8096c146a05cc800ac008c002a0026804dc197c0da206590501838f4002606ef04888192c0e7e0717038a81c640e1a0b5b032d834ec0c9a0adf018a819440cca028303c1808ec146a0abd012d8097c04ea0df105858247c106e064f01b482a3c044200bf01cd8275401360403005382aa202b3065902828195c070e0a03071e8004c0cbe06ef04888192c0e7e0655039481cac0c8e072d032281cbc166e0ad3038b81c540e160709038c8220412fe04a701ab82d6c0cb60a21069d8055c02ba064d018a819940506023b055e8265c09ba02750585820dc06d20221023980e6c092a040302ab82aa200af070903858280c002e065f037781ca40e56064702828195c193605cb03dd80e1c0cc60e3d0009801341222064b039f819540e5a0645039782cdc15a60717038a8080403da0cf901018220412fe065d039880d5c19aa07ab01a48193c00ae0d3b03268057c19760315033280a0c0f06023b055e81aa40d460275058580da4199a039b02018056404ce083b0446405660cca0283055e809d40f0606a904cb8197c04760709038581bbc0e52072b03238195c193605cb03dd80d240e320197012b80c1c02b2083704f28222406450315839881c2c0e1205a906fe4065e0dde0271010d8050c0f020abd00bb81ac418a9015f869d819340e7e07ab038b81c5408c60b5b01cb81964080202710332801de05060abc802bc005c0cbe0505032b8080403da065d0101819540e52072b032381cb40c8a072f059b82b4c1102097f046c819440e12070b050181bbc193605cb03dd833540c9e073101c380d5c06920359027a813fc0cc60e3d0009801341222064b039f81c540f8e0b5b032c8006404e2021b03468050c0f02031500cb8222c00ae04c700bb82b940d460b6f0240835d4116604488026c005c0cbe06ef03318004c14060655039481cac0c8e072d032281cbc166e0ad3038581c24055602b30154801340f8e015f003b814140e820657000c81d140b9a02010440825fc0b9f073103d5417360e12070b032f814140cae072903958191c193605cb03dd81f1c0e8a0715038981c64137e01730589835d402860459023580884035505cb80a3807d402e5007780af81c2c0e12004d03e380aa4053e02a1014e80acc002e065f03778198c00260e3d050181c540e32064703248344c0db20571003b80864016605c702e4834fc0fb206a70368835ec08d6076704118172c028e043f00b94172e0caa072903958191c0e5a0645039782cdc15a6088102e38197c043206d903778004c0e16070903ca822bc090a045103d581f2c0b76073f05158192c116e02730016801ac0b520a8f05a4417260e16070903e38197c0dde0655039481cac0c8e072d032281cbc166e0ad3038a81c4c0e3201f700f3807d4151a0881032e81e54115e0431050380d6408d6024b06bd81a8404ad05c7832f81ad40e620d3f00fb8190a00ef070b03848191c0c920d1300af801340f8e02a9015980aac002e065f03778198c00260a0303dd811f400ee06b5038e81c940e6206430225816d40f2a08df02e2c291c07c905b5832f81bbc0e260719000c80804032607db02de4112e0e16070903e3811440952049b032b8379c02ea042586ba8154a00ef0709038581eec1406029d00af819240db2057103238344c009a07c7015480acc05560017032f81bbc0cc605b5003b81094089600190214812a40e8a075900b98050c1c5505718324815c419f603d702e1c1e3c0c9d05b5838481c2c0f760649036c8197c0dde0013071e8280c0caa072903958191c0e5a0645039782cdc15a6071503ad815140c9e0969001882204030e073f021481e540b6a08af03da410a60e16070903e3838f41406001903a2815b408510425838481c2c0f760649036c8191c1a26015f002681f1c0552029d015980aac06560017032f81bbc0cc60013071e8280c0caa0729039581cb40c8a072f059b82b4c0e2a0719003b800640e8a056d06f381d8c0a0e075303ac838ac04e2021b00a18064c02e601770440807b419f20d75032e80bfc08d601830332835ec050e0c7702958273c110e0667043782b6414c2032305478100c0849056d838581c240f8e0745032481b6400260e3d050181c540e260719027981134087e0a0705e1811ac08d207c90325811b40ad9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x65f03778004c1c7a0a03038a81c2c0e120719012d81f240daa0d3b014a81f1c051a025f83a2835e204b705050501838f40026065f0377824440c96073f038581c2402be025b045b8100419b5025b832b8197c013601af811d8065e0da20a4a80afc13d40a0a0a03071e8004c1222064b038a81c2c0e12071903e382d6c0e8a0d7902948016a0137) (ReplayFast.packedGroup 1 0x63b07bb032e829241aa20315070d8319c1976064f033280c4c063e031d041580e6402c20db90183c2694112a0e0e812dc13d40a0a))))
def a7 : List (Nat × Nat) := [(2,0xf906a830415a0a9045806402a005), (10,0x8c02600b00370100064028008), (38,0xb883f01f20e9060822c0e2040), (43,0xfc07c83a41820a904581c4080005), (59,0xb803c010007f03881b00d004f), (77,0x1700b003c01c00cd06402c01520a004582000fe07d03881a0030004), (83,0x11805b02601160580100064028008), (95,0x7c83541820b505682a4128034), (172,0x2e00f9078030416e0b0054828011608003881a00a0040), (175,0x17007c83a419a0b005782a414008b03e81c40a004e), (203,0x5801c00800308178092019), (215,0xb0038010007f030813c092019), (301,0x2e016007c83a41c00cd06082a414008b03e81c4080004), (303,0x1dc0e606783341940c8047021810804e), (387,0x5b02180ec04601f00dc06a02600b0038010007), (394,0x7f83e41820af0548264116040), (398,0x7c83c01cc0e407003601a20cc06503201820b805b02c015e0aa0548288140099047022c11008604201c40de06102f81580a804902000dc05c018007002000e004), (530,0x3bc1c00d6068033c1160860420138092047), (532,0xa604a01f20e907203541820a8050022c0fa0710308138092005), (549,0xa403e41d20e006c83541a008b034014009c008), (694,0x9403e41d20d506683241820a8050022c0fa0710308138092005), (696,0x2500f907483041720a804581a0060005), (730,0x1600a603801a00c404582000fa0710248080032005), (737,0x12805a02a011606801c00c0052005), (738,0x160070035819208b043021010007d0388184040019), (739,0xb003801820a104581f40e2055), (740,0xb004b81f20e006803041700a004582000e205c02c815409c029), (741,0x14806401a00c20550280124010005), (743,0x1a00c10580264116088)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe2b03128006400da041986278384402e903e7832b81c4c0e32062906d44096e0e16070903e38006c0e9205b3039a81bbc0c8e003b03248344c0cc6004d000b8015c053e029d015981b6c00260e3d050181c4c195604fd02b18281c0f9607ab03e481cfc083208bd032581e5c01ea025b019f8086403ce0a61055d818cc048a023505d1822da067f070b070140b66195e07ba812dc192c0da606ef038581c240c8e0d13036d8190417760b8f064681a5418d1001b838581c240f8e0017036981bbc0076064903318015c0542029d015980aac0db6001305018006c0ae2025b03ca81d1c07ca02d903dd811f4050102d9810c8171c0b910281838581c2405020659010d831dc090a01e303e540a060e16070903e381e540e8e0713038c816fc086207cb00f1831dc0b7a0256812dc1c2c0e1207c7036981bbc0c8e064906898015c0552029d015980aac00260a03032a81ca40e56072d032281cbc166e0ad3038a81c6408f20d89000c81eec0e8a05b5044081cc40852056d03ac838ac18ee01430311805dc03b30d750235400ee0cc60017002b80aa40566029b019580a9c00260a03038581c240a0a04ff027a8195c0dda003b03e38009c0da600b706c481eec035a07db004780672035b0655039481cac0c8e072d032281cbc166e025b0569406760e12070b01598195c1b1207bb039481cac0c8e0c9b015481c4c0e3207db0129805cc0313065900b7c088402ab042f022c402de0e16070903e381d040e6a0749016c81eaa004f070b038481f1c0a0a0657037681ca40e560647064d81d0400260e3d050181f140e6a05b303a4805440f56097f001380cfc02e90027839a81d040e16070903e381d240f56097f036781c340cae06ed039481cac0c8e0c9b036d8190417760715038c838441aea086902358132c09a204d303e581994157201f303cb8262c15be002700ec8293a00770663000b802dc0a0a0657037681ca40e16070903958191c1936074101c38015c055206db00098280c050207c5039a816cc123a031d018f8196401d2012700b7805b403ca003a8093c0aa4063a070b038481f140e52072b03238195c193602ad00bb8050c189e0e19034b8190c0d9e01f3044e819740312093f00d6403a6051200e8801dc1c240e160663015481f140e6a05b3039481cac0c8e0657064d82474063a0741018f805540f760659015580cac0632064105dd819540e5a0645039782cdc15a60c8f00bb821a414420b550346828b4032204eb05a08067c033a07210332822740d9e012b0093822040f120987001d8194202ab0659032b80aa40556072b038581c240e52064701118055416aa0c8f062740c7e0e16070903e281d3412ee07ab03dd807ec12fd031d838581c240f8a072903958191c0cae0c9b032082eec1ae20e4903dd825dc0cb10281805b814140cae06ed039481c2c0e12072b03238326c0e820387002b80aa405560a03032082eec0e260719014080c5c02e60d710724818840f760659025a82092062f070b03848191c0402006d04bf81d341b0502818369814140cae06ed027a813fc00ae02b3015381b6c00260a03032a81ca40e5606470396819140e5e0b37056981c2c0e120d8903dd8069c04b70201012d8099e0e62088080d3c1ca40e16070903958191c0a0a0657064d80aa40c820bbb06e68069c10d1025b81008096a034f0505015480acc04aa09bf00b98069c120d025b832a81ca40e5606470396819140e5e0b37056982204094e0a490327803cc0da60741036d81c5c0e2a070b0384807b419f2065d03c48194419ce00bb045b804d40b520d310086833dc15d20a670326402de0a0a0657037681ca40e16070903958191c1936074101c3813fc00ae02a7036d8004c140606550396819140e5e0b37056981c5c0e260719013a809cc04e2015906f88192c13fa0659039281c840e9a0745032782c2c123e065f032d80da4082a06d300c78096c016e009f00f68080c1102065d03c481944021a0265805d804d204b70275013981d040c960b0b01b4809c40cb20505027f805640e8a065b06de80de40e9a065f03928195c0dda0729038581c240e560647064d80e1c055202ad05018313c040e015b06e682e1c04060049032e4063e0e2e0715002dc0e6c0c990057836d8004c1c7a0a0303c08196400ae02750139801340c960505027f81d041616065700ac80da40dda074506ef80a5200af0013071e8280c0e160709041982af40d7206ef00a881f12009b027501398192c0e7e03ee800bc198c00260e3d05018005c0cbe06ef0026824440c96073f002b819240db20293013a80fba00af0a030331838f400260017032f81bbc009a0911032581cfc0e56070b038481ca40c8e0505027f8195c00ae0c4f002d81c940e620643010080564157a0293035181b540c9a0adf03288003c02be015b06de836e41ac5015f838581c240f8e052906f34056604ea0271071a405060daa07e8802dc015c070e050505018198c1c7a0013000b8197c0dde004d04888192c0e7e0715038581c2402b20651012d80504031e07c700af82d6c0e8a07c9002d80a341bcd018f81318099c0e160647039481c240e560c4f032b8326c0dde06550396819140e5e0b37056981c541a76015b034b837340c9a020101018220412fe0d51070d82d6c1b8e089680a0c198c002e004d002b8096c04c60265018b81ca40e16070903958191c0a0a0657064d80e1c14060e3d00098197c0dde0911032c809c404360781055e81aa40daa018f03df8050405020e49071080c3e040206428140c19340c96073f0331819540c8a0717038a81c4c0e160709038c81f1c0a52039901cb80da408020951033282a3c07ce0281018680c3c0c9e02b7815b827b204b70a03071e8004c0cbe06ef04888192c0e7e0159032881c2c0c8e0729038481cac189e0505032b8326c070e04f5027f819540e5a0645039782cdc15a60717038a81c6404b6065901388086c0f020abd053e8064c0d6206a3036c81b5413ce01ed01018220412fe0257056680c740c99) (ReplayFast.packedGroup 3 0xdb070b03848191c0c920d1300268015c0552029d015581b6c00260e3d050181c5c0e26006d01f38190c01b6005300288053c0c1e003100168091c066d03e7838483864048e0dfa8036c1c2c0e12064703248344c0c820bbb032b801b40cb2074d01f381eec085301f506b840f9e0cb204b5038581c240c8e06490689824740cae063102d98190417760713038c838ac0eb204590283818840eca0c8f03ea821a40c9e025b806781e3a00db06570312801b41c91001b837781c2c0e120647001d819241a26066300268005c00ae02a90155838f41406072b038a81ca40e3207c7000d81d2404b6065706f381d8c0a0e075d03ac80f9c0f76))
def a8 : List (Nat × Nat) := [(11,0x3f01f20e9060822c0e2040), (13,0x7e03e41d20c104581c40c204e), (19,0xbf05202300f9074830415208b038818009c041), (29,0x3f01f20e906082a4116071), (38,0x3a41820a804581f40e206d), (43,0xb803e41d20c104581f40e2041), (45,0x2f81600aa053023811602e), (54,0xf907483841820a804581f40e2061028013c082020), (91,0x5201f20e9070830415208b03401840a004e), (116,0xf907483841820b004581c40de04f), (147,0x5c42000d8064028011606e03401800a004f0268118082030), (160,0xb803c01de08003881a00a002f), (170,0x6e03541a00cd0650230098045), (172,0x3901a00c804581f40e206d), (175,0x3a41a00c8057822c0de04e), (183,0x1aa0d0066832811807d0308174098045), (196,0x1aa0d0065023011607d0308174098045), (199,0xbe058029811602e), (206,0xb883801a00c804582000fa06803081600a0020), (211,0x2e20f9074838015208b04001a00c2058028013c060020), (214,0xa003e41cc0e407003541820a904582000fa0710308164092041), (236,0x1bc0d0067832811c0860420138092047), (301,0x9402a00d004101a80c0052005), (306,0x140040010407c03c01b80d4060020), (307,0x5922be8304142018), (320,0x160070035418808b04001f40c20590280138090020), (347,0x3280fa07b03a81980c804e025810806a022), (364,0x70834019208b04302100a804c), (391,0x9804581840b2049), (395,0xa603841700b0054822c0fa06c03081640a0049), (398,0x5202000d8064028011606803001600a004f), (399,0x2000d806682c01520a004581800b2049), (415,0x1c20d0064822c0a804c), (524,0xa403841940c8051027813808e04302100d00580280124010004), (532,0x2b4052019008604201a00c2055028013c092008)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdfb060b82f6c14aa064b032c80cfc1c56073701a380d34145a045703e481f2c10460cff0017802a419ea02b5018580c04036606e900a981aec0d7a06bf044182214110e06670437821fc15da0873043b821e40cd20b7700208015411a6067100918328a03670715038581c240e3207c702358138409a204d302b9819940363055901934054e0e12070b03e480a840c8e064906898194c02a606a700918224c009e08d280a9c1ba4053a02a7033581c2c0e12064703248344c0ca606db032a819140c7e071b009982c5402220109033881a2412160041002a402a6038601b300e24015e0cc6070b03848017400ae07ca802ec19240ca606db014e81c2c0e120647068980144005a064b03c78193c0f8a074f015080a9c0caa0729039581cb40c8a072f059b82b4c1956005d009781b3c11020dfb05ed81cdc069a0c310328401760e16070903e281d3c19560649032981b6c053a0647068980144005a064b03c78193c006a02a10153819540e52072b0396819140e5e0b37056981c5c0e2600fb01c881c8c0e3e073703e4830c40242079706e282204189a0c44802bc19240ca606db014e81c2c0e120647068980144005a064b03c78193c006a06790338819d400a607c503a780aac055e02a70331819540e52072b0396819140e5e0b37056981c5c0e2600a9007c803ac01f6088301c881c8c0e3e073703e4822f40f2e01210098837140d6606c70440830fc110a0c3b04438199c10de087f0576821cc10ee087b0109806c4038a0cf5002e8015a0243070b038481f140c8e0649068981b6c02420113062482834116d00a983258193c0e16070903e281d3c0c9206530331819540e52072b032381cb40c8a072f059b82b4c025e08030367833dc110203d906fd8305c17b6073701a2822ec197207c9005482114022608b702d38154412f603c5051681314074603a9002e4006e0e16070903e281d3c053a02a70323819241a260653036d819540e52072b0396819140e5e0b3705698190401ba00df006d8030c1a360881055581e5c0c9e073306fd8305c0e1e034d01a2830fc0f960af9000d81a7c0d4e068d0345819c40ce606590325801540e6e07c90017821140082015300998215c19ee08b702d3815440ae603a901e24054e0e12070b03e48192c0c9e02a1036d8198c0e2e0647008f803ac01f6008500a9814f407560ae902898290a02a7064f0331819140e2e0647002e80e9c02a60ae9037b8334c037601c182d38210a0377032b032a819140cca098104b68229c060a08a080a9c15341bca099d02d38369a00bb064b032781c5c0c8e0a4305f48144c17d5001b838581c240ca600c303cb819540e52072b032381cb40c8a072f059b82b4c01b6088103e28037c1556034d03e581ccc0e1e0c3f03278305c068e034506fd81d3c1a2606db033181c4c0e32001b007a803e4023e00eb007d8192c1106073703e4800bc00ba089300a68054c0cb20457028980e2415d203a10094c14f40765005d838481c2c0f92064b032780a84055602af032a819140e560717039781cb40c8e0679001a8013c14860083035281a64110a08870333821bc10fe0aed0439821dc10f6021300d88071419ea0be901d082ba40a26005783df819620037070b03848194c01860797032a81ca40e5606470396819140e5e0b3705698036c110207c5006f82aac069a08bb0387837ec0e6600dd03a780c641a2606db03318006c1126002d00278192c0e6e07c90017800ec116e05a702a8825ec0ae60a2d0045400ee054202a7008981fac10ad001b838581c240f9607c503a780ac406320663038981c64028e014d00a981964089e04590577810cc145a030d00e0806ec03c208f102698283c116d001783318004c1c7a0a03032a81ca40e5606470396819140e5e0b37056981c2c0e120017036d8015c053a029f001d81924009a001b03e28025c00da00db00948220400ba0dfb039f8192c02cf068b046b401760e16070903e2819540e52072b032381cb40c8a072f059b82b4c0c9206db014e8025c00da00db0440812bc0b660735015480c640cc6005d03e381d2409d6093f051680b5c0f950097838581c240c8e0649068983864029e09a70321401760cae06ed038581c240f8a073502d98191c0c920d13048e80c740db60655039481cac0e5a0645039782cdc15a6005d04408329400da00c30067804b40252079703278091c010e0d39004b8328c0c9a03fb00b1c0d9c031d0097838581c240f8a091d032b8198c0d1a0673032c805dc0e9a0157027581974145a0d4b0045c33d406190087838b81c4c005a003500b3401b60e1607090323819241a2607170389801440f1e002d001a8058c0c9d005d832481b6c0e160709006d8082403f601f304b480ce40f76065d0327828dc0f2d001b838581c240c8e003b03248344c0cc60017002b80aa4053a06db050181bbc0036006d002e8195c010e020701008036c15c10087838481c2c002606d3002b80acc00da065706c481eec0c9206db0501819540e52072b032381cb40c8a072f059b82b4c1102073101ef8129c01160c4f00a78056c0d2e00868045c1c240e16001303698015c0566006d032b836240f760655039481cac0c8e072d032281cbc166e0ad304408129c0e6206ef03248344c0552029d015581b6c1c7a0a030123800640116050703b1838c4194608bd0624819cc0f2e00cf00b98193c03da0dc103c24022e0e12070b03dd819540e52072b032381cb40c8a072f059b82b4c110204a7036981c640eb60097045b8022c0466065d008d8324c0c4e0a8b03178026201170c7700458095a012f023b04fa831dc01170221004c401760cc60017001d8006c00da06d3037781c2c0e12064703248344c009a0057014e80acc055606db0009838f414060655039481cac0e5a0645039782cdc15a604510279813f407ca005d02b88091c01160881004b81cc4115e07ab03a58196418ee068d061a8227201170649038581c24040a01ef00fb825a40cba07bb0327815140115006d836981bbc00d9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x709006d8346c1102064f039981e1a00af0713038c809d404e2065903a68115c0eba0158800dc1c2c0e1207c5015080a74055e032b0323819241a260017032981b6c0cc60013071e8280c0caa0729039581cb40c8a072f059b82b4c0e26071903a78114409e604fd002b8037401be00db00618346c0036088103cb8193c04ea02730135809c404de) (ReplayFast.packedGroup 1 0xa9c191c0c920d13032981c5c0e2a073701cc80e74117a0cf703cb8200c024706490329819540e52072b032381cb40c8a072f059b82b4c0e16))))
def a9 : List (Nat × Nat) := [(11,0x1f80f90748304116071), (13,0x2e20fc07c83a41920a804581c40c0005), (29,0x5c41800ae04001fc0dc04101e00c005e026), (43,0x3a41c20c804581f40e206d), (46,0xb883e41e00d806b83241800a804582000fa0710340180070005), (54,0x94030415008b03400e0060005), (67,0x30416a0b004580a404a005), (69,0x17c07e03e41ea08003e81b00b803c), (75,0x128070830415008b0340104060004), (84,0xaa03500e805c02b8154088014), (144,0xf907803601a00a8050022c100071034018008203f01e80e005e005), (145,0xe106c035c1aa0c005b82a0116039), (148,0x7c83cc1780b805a82c8148034), (169,0x28012807703841b00d706a830015e0ad054029811608604202000d003c), (177,0x2f816e0b0057822c05c027), (179,0x9602b00d803c01800b4052005), (216,0x2fc0fe07c83dc16e08003f81e80dc05e), (224,0x7f83e41e80e106c02e016e078)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1703298006c0da606ef0153819240db606630009838f41406070b038480884025e0133006d8346c02220cf701088193c0c9a073700d080ad20443001703298006c0da606ef015481c2c0e12064703248344c0db606630009838f414060655039481cac0e5a0645039782cdc15a607170079803ec0c9e0c7b01ce8036c11020211032b8141c0b96076303dd80c9c094e034f071881a64113a067300b9807b40cba0213042f81c741bed0211832a81ca40e5606470396819140e5e0b370569822040da602b3038981c2c0e3204510387808440462021b010c808840cb2074b010a408c60caa072903958191c0e5a0645039782cdc15a60881032780f240e160709012b809640e660e1f03cd408460e160709011b80904047a03a6808fc006c05660319000b8004c1c7a0a0301088047c0c950211832981b4c0c9206db0331819540e52072b032381cb40c8a072f059b82b4c04e600f506418037401be00db008582202023f001b033180844002e0653036981bbc055202b3015580c64054e070b03848191c0c920d13036d8004c140603010079803ec0462045101ce8036c023e030b012b808ac045e022d01d3c1974116e07c7010980e8e08620d2681cec0a74054e070b03848191c0c920d13032981c5c0e2600530028804c40ce20035044e80e4400f60389839b8193204630717000b8194c0cc602a7018c80acc00360301007d831ec01e6064f010881b4c0dde02a9014e80aac0e1607090323819241a2606db0009838f414060713038c8195c0a0e05cb03b381d8c0f76032701a780e44006a0051006d8047c061602570118808b406bb082b03e340d3e0c9e0545038581c240c8e0649068981b6c00260e3d050181c9c0e6e0389071781f2412520c4901a280cde01b606428193c004c1c7a0a03038581c241be20727039b838bc1c560c4b03e440c2e0caa072903958191c0e5a0645039782cdc15a608810327808440ca606d3037781b6c0e160709025780c2c0e1e08af000c8172c0f7604b501a2815141ba60b13023d40c2e0caa072903958191c0e5a0645039782cdc15a60881025781ccc0c9e03c9038581c240f36034d03e5830fc0456030580f3809620603066301088005c0ca606d3032481b6c00260e3d0501819540e52072b032381cb40c8a072f059b82b4c0e26070b038481c64025e0133006e8037c01b60d1b067b822040c9e010b013a809c41be20659039381cdc08ae0455071581f240eba04c9057e8044c095e04e90272813cc116e0de502a880bf615d202d782cd81dbc0b31010b8331808440dde070b038482984061a02fd0378833d4116e025702a8812bc0b4e05728075c005c0ca6001b036981bbc053e029d0153819240db606630009838f414060715038981c2c0e12071900758368c02660d1b067b804240dca010b032781934116e020b039b829a4031e01a101b3823ac1be20759013a8146c0a0e0a6103a58086c044f02190111c0884042b09cb022c4082e0c96015381398059a003702a9015580a9c0e1607090323819241a260017032981b6c0cc600130501819540e52072b0396819140e5e0b370569818fc0e3607c5000d8195c0dda005700a981c840e9a0749032c82d540cb6068d00a18089c04460215048e839240322017703dd8067c02da0a21044e81b3c0d8e088106528082c114601c503cb8084c07a20a8280e2c030c18e90153833181c2c0e1207c5000d8015c0cae06ed015480a7c0542029d0323819241a260017032981b6c1c7a0a0300a981a340286017300bb805b40cba01f700ec807140ca20d3d0618831ac0366064f039b81d8c056b0df103ac8141a038b001b032b80aa41406070b03848191c0c920d1303768054c0286017703e2805cc02da065d00ec805740cc60017032981b6c053e00570346807dc0962029d01958004c1c7a055500dd8084c091e04cb026681994050602b5028381d4c0eb2075f029682c2c03660e3104758010c038902b581958005c0ca6076303b4806cc03890213814e80a6c0e1607090323819241a26034f01a68190c0d9e00db0014c00a4040f06750028407660e2a070b038481c640f8e04cb00ec407de0c9601e1807a8235a038b070b038481e5c0cba064703248344c002e065303318004c1c7a0a03032a81ca40e56072d032281cbc166e0ad30718836f4194606cf036581b1c11020883044280f44069a0887024780efc0cce04cf0266833dc10de066500e1c2b64064501bb832a81ca40e5606470396819140e5e0b37056981c2c0e120723038f81cdc0f920ca3036782204188a03d10722406ce0542029d038581c240c8e0649068981b6c00260e3d050182fec18620c6b06e7838c202a70663038581c240f8a001b002b8195c0dda02a9015080a740632064703248344c002e0653036d8004c1c7a0a03032a81ca40e56072d032281cbc166e0ad3038981c640cb20153022c8115c145a04b503ac81eec0a0e01e900a381d5c0eaa076703b181d940ed2065d00b9814641c5e049f00fd807e41102073300d980144005a003500dd8194417f60c31039b838c203770655039481cac0c8e072d032281cbc166e0ad30440819740e12070b03dd8198c0e2e0713062280d340e3e0491062e806d6036a0cb080d9c19540e52072b032381cb40c8a072f059b82b4c11020733032e8127c0c920653038581c2401be00c3068d81e5c0c9e034d01ae8123c078204e101d4815ca02a70659033181c2c0e1207c5000d8015c0cae06ed01548191c0c920d13000b8194c00260e3d050181d7415fa042f05898141c1c6a04a500bb81bd40eaa076303b4805b40a320e2f032e8054c036600c3009181e5a036700fb007c803d40e16070903e281294053a032b0323819241a2606db032a819140c7e071b038b81c4c00a20033001a80e440e4607370648832240f9206650267800bc02420c49019181b1c10090153838581c240f8a02a101538191c0c920d13032981b6c02a607c9061881e5c02460c49040181ad402260c91045b4054e053a02a7038581c2402a5) (ReplayFast.packedGroup 2 0x13050182b4c0caa0645039581c5c0e2a072f039481cb401d6011f043d821dc10e60aed043f821bc0cce088700d082214110600f9010f81a240266020b03cc8227419ee0675002a801ec0c9a0737042740686002e0653000d81b4c0dde070b03848191c0c920d13036d8198c0026022100d08192a044302a7007a81a2c026602118361822720343))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x66300098280c054e029d000d81bbc0da600eb03288030c18d608cf0325803ec073900eb800b8194c003606d3037780a7c053a02a7038581c240c8e0649068981b6c0cc6) (ReplayFast.packedGroup 0 0xdc194c0db6))))
def a10 : List (Nat × Nat) := [(13,0x2e20fc07c83a41800a804581c4052005), (20,0x12808c02a013006801c00c005202000c8058010005), (133,0x5f02c00fc07c83c01700b704c822c10007803881b00d006102d80f0060020), (169,0x12c05601f40e203c01800b4052005), (217,0x2e20f907703a415008b038813c082037), (218,0x3c81b40d406981d40b2055), (221,0xf907803841b00d705b82c415a08b04001c40d00500278104018008), (225,0x31185f81fc0da05d02000fe07d037017808403e), (226,0xa0030010007d02080ec06e029), (236,0x3841ae0d00458138092047), (240,0x2580ac03e81b008203001680a4018005), (251,0x2580ac04581f40d804101800a4018005), (259,0x12805401a00700300148054010005), (261,0x12c056022c0fa07101e00c0052005), (264,0xb8814007e030010007c018008), (265,0x2e20d705b82a012e08b0340104060005), (266,0xdc06803341940c904602180a804c), (273,0x34019a0ca064823010c07d03081740a804c), (275,0x1a00cd065032411808603e81840ba04c), (280,0x2c00f906c02dc11608804001840bc05c02800d0040018), (363,0x4001fe0f6075837817c07e), (382,0x2000ff07b03c81cc0e406f02f814407e), (384,0x5f02c014007e03e41d20b705682a0116071030816c07802c), (386,0x16004001840bc05c02b81540a0020), (411,0x980458104072029), (430,0x3b81bc0ca063021810804e), (452,0x5882b411602e), (462,0x2e20c005e02b415008b04001a00a003801800b0040005), (465,0x7f83e41b00d7067832412c056)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x645039581cbc0e52072d0323819741562034d05cb81e240cbe03bf01a481c9406ca015903e48042c02220109043d821dc10e60aed043f821bc0cce088704428220c043e096703cc8095c0cb20e2b0344813641c51034f832b807a40cba0ab106c48197a0653070d032b81c2c0e1207bb06c08129c10be0a49032f81f2c044b07250112408e60c9e070b038481e5c070e050501d0814f4078603c501a680da40f9603af00f482852026f070b0384822dc0a26076b03b682eac0cb2059702d38197c18ee0239026c81972008f07170389803d4008d00d18329804cc10ae03088010c0aa40e52070b038481cac0c8e0505032b8326c004201370068805cc1c3201fb02578193c0296014700a181514068a06590193c12d408f5030d815480a9c070e04f5027f8194c0e160709032181b3c00e600c50068803840f2e064f009b803ec01ea013300fd80c040cca030b808980c2604d607390326407ee0e52070b038481cac0c8e0505032b8326c0f7601e900fd819741b26074d00b540c060b4e05510162c1294136900fb83298190c0d9e007300688193c0e160709006281e5c01c20641039581c5c0e260647032581cf406be0df101c8803ec02660cf70135822dc0b4e02c502a882eac0f96077d0163c2ffc15d102c582d381554093e0bab0137c379415d1026b8089834340c99016b839481c2c0e12072b0323814140cae0c9b032082eec0e2a0713038c826fc02e60e1100ec821a41ae20e4900a581eec194e0658809bc0acc0a0a0657038581c240cbe019301008086c034e019d0079c2cd40cb10073832981c5c0e26082900978011e0c9600f3007d81cf40f5e064e800dc005c0ca606630324801cc054e0137000d8190c0d9e00db06904006e0e16070905018191c0e52072b000d8313c002e06530324801cc053a0ab503cb8344c026e0dd5032780f240cc600f5015980a9c0db60013071e838640cbe06ef036983584026600db067b805ac0cba0555025080d34078603bf03b48011c198a026b038e81c840e1e08af03c28067403ea07ba8135c0d34094206530331803d40e120e19032f81b4c1ac200db006e80f240e16064706898335c06b607bb01d4836241a96079502dc8388c1851016b832f81bbc0c9e02b3038581c24044207bb0253809ac10be016a8135c197c0e42070f04578089603da019c80b5c193c068a04a702a280f24053a070b03848191c0c920d13039581c5c0e2a0cd7061d8351c0e46072500b2823a40c9a039b06da8011c075e0903002a405960e2a070b038481c6402ca016b009dc15bc0f8d0137838581c2414060647039481cac00360c4f000b8194c0c920073014e82ad40f2e02b30331819540e5a0645039782cdc15a6013705718036c1a3608810327838640cbe06d3009d81c8c0e3e01b503e5808840f7604a7061f4088603ce0d3e80dac19540e52072b032381cb40c8a072f059b82b4c1102070b03848128410be0c44809dc01cc002e0653036d81c2c0e12064703248344c00360655039481cac0e5a0645039782cdc15a60c4f014e8280c026e0ae3006d822041c32065f036981a540dde089d068d8193c007e005504818037c01ba064b055a81e5c0566031901538198c00260e3d038b81c4c1be20391013a803ec06020133042b821ec19ee01110084822dc10ee0551043982bb410fe086f03338221c110a0883010f81a4414c2030d01298095c0cb20705067a81bec096601e3066881974058e034d026c80b141ad604930714806d2026f064b038581c2414060647039481cac00360c4f000b8194c0c920073014e82ad40f2e02ad015381b6c0cc60013071e819540e5a0645039782cdc15a6064d039b837ac0ec600f904408386407a2065f037781b4c01d600dd068d8193c1be2075903b58141c15d20afb022883794074205b902038148c0a4e03c3032d82e1c1b8100eb832681c2c0e12064706898194c01d60130807cc19340e16070903238344c0ca600db06e2803ae13520cf700c7401ce0e160647039481c240e56001b0627819241a260017032981b6c0cc60013071e8280c0f0200f900d081ae40dda06ef03748311c0f2a07c50655813f4067e0e1903e58190c002200db00f580094026e0059041482b8c0c96038901104006e0c920017032981b6c0cc60013071e8280c0e2e070b03848006c01f200eb03cb806840d5606b903778311c0f8a02250325809cc01ea0abd00fb800bc027600730326804cc11d60529067b80d9c18290225838581c2414060e3d00098005c003601a1037781f140dda0795035c803e40c9206530331819540e52072b032381cb40c8a072f059b82b4c044a0273064182af401be00db0017822040c9a07370640408960e1607090501838f400260017000d806840dda0795037781f140d7206e9065581f2c09fa0c470355803e40ca606db033181e040cb20649038a81c4c0e320221039b81f24005e0abd013a809ac04de0913022b833fc086e046b02688134c0cca0d910089804f402620857006f8346c044a064e809ec19940e160709037781f140d7207c9001781bb40f2a06e9065581f2c0d4a0655032281c5c027a032900428260412a602b584538334a044b065303328044c04ea070b03848191c1a260655039481cac0e5a0645039782cdc15a60717007d80c2414860bb904b6800d401b60889044080d1c182d02218009838f414060e39013a82af4005e064d0294838c203430653036d8198c0f020717038981c2c0e1207290396820cc12220295013a8192c023e0df104fe80fe40719011f833181c4c0e160709039781ca40e320727039b838ac14aa07c903dd80894005e04c8807cc005c0ca606630009838f414060655039481cac0c8e072d032281cbc166e0ad3038581c240d660997036781b4c10660911044081f140c96005703a7800bc07120dfa8075c1924002e0653006181b6c1c7a066305018004c00360781032c81c2c0e12064706898345c19060d0903278192c0c9a07370718837c41b4202750623814a41579001b83248005c0035) (ReplayFast.packedGroup 2 0x709070c81ca40e16072b03238195c193607150389826341b060a2103a6805dc028606588112c0aa405660729038581c240e56064702828195c1936065f00f681f6c137e019d032c81d141441021f832b82ac40f120225032f404460e12070b03318195c0dda02b3015481e5c069e07bb0253822dc0aa20cf7002381c34063202a7036d82b4c0caa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x133006881e5c19ee08b702a880d3c0f76032902538193c01a60111010f808940e6605a701ab834c413ba0ae9067a811dc06920bab039381cf41c56097b06758192a0693) (ReplayFast.packedGroup 0 0x10c0a9c070e04f5027f81c2c0e120647003980084119e))))
def a11 : List (Nat × Nat) := [(13,0x1f80f907482a0116071), (16,0x5f02e21600a403f01f20f007483201800a904c822c11008003e81c40d005002080f0060020), (35,0xa904581f408203d), (57,0x14006002a411608003e80e0060020), (104,0x14006002a411608003f80f0060020), (117,0x140094030016e0b004582000d003801800b8052020), (121,0x1a208b043021009c04c), (124,0xa004a01800b7058022c0fa06801800b8052019), (125,0x2800f907303901c20c005c02a413008b04001f406002c), (136,0x17107e03e41e00e406402e015209904582000fc07803881a00ac04101f80d8040018), (143,0x7e03b01620ad04581c40de04c), (155,0xb003e41ec0ed07582f815a08b04001f80fa020), (157,0x1c00d6068032818c08e045821810804e), (158,0x5041fc0ae04582000fa07103501900bc05101f00e806002c), (178,0x3801ac0d0045815c08e007), (181,0x5201f20e9070835c1a00a904581a00b0050), (208,0x17007e03c018008b04001c40d0050), (218,0x7c835c16e0b5050022c110018), (253,0x2900f907483841a80a904581a00a0019), (272,0xb003800fa071030815c0aa020), (284,0x14807c83d81e60e905f02a413208b034014006c034), (309,0x1600a904581fc08203f), (311,0x4001f20ea07303901b00b805b82d4144078), (346,0x15407203501980c804201d00b0056022), (354,0x8003e41ec0e106a82dc16a078), (355,0x3d81d40e607202f81700b705a828812c036), (384,0x3fc1f20e106a82dc16a078), (388,0x15208b03f810407e02e), (389,0xa904581fc08203f), (390,0xb883e41d20c0054826011608003e81a00a0030), (403,0x7a03841b00d50668310128054), (404,0x5c41f20c805b82d415209904582000fa06802a0140040018), (420,0xa403841ac0c805c02c013208b04401a00a0018)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x79b070c8172c0d16002080afc194c0e72035b015480acc054e005702828195c0dda0387000b8004c1406070b03848191c19ee0131009980274008e064f06b48057c1bd60407033280f6407ce042f02d583604096e04a50070811de0b160d4302c3410be0cca035b01598015c0a0a0657038581c240cbe042f03e58112603da0a9e8217c197c14060013000b814140cae06ed002b80d6c056602a9033280f640e52070b038481cac0c8e0c9b027a813fc0e2a0719024d810bc04020a4b04df8069c18ce07c706ba811ac153e03128217c19540e52072b032381cb40c8a072f059b82b4c1102097f01a68335a07f301730589834aa07cf0729038581c240e560647032b8326c03d2065d01f38197c07a201f5059840f9e09360555032a81ca40e5606470396819140e5e0b370569816ac136a00e105598220207b304ff0282819540e52072b032381cb40c8a072f059b82b4c0e16070903dd82bf403d2065d01e8807ec1562088081e8c1ca40e16070903958191c0cae0c9b038981c640cbe0ce300fa8361c0cb2025303e381d140986045880afc194c19ee073901ad80aa405560729038581c240e56064702828195c19360387027a813fc002e0a03038b81c540e26072d03288103c0b420af304e8816340b160369022e8282c0772065900af81eea01eb073901ad80aa4055602a7002b81ca40e16070903958191c0a0a0657064d80e1c09ea04ff000b8004c14060717038a81c4c0752039701cc837ac06d20651050580464080205a105798102c0ca601310467802ec01ea00f70327815040772058d02c581eec08ba065900afc338c12e207c4808cc1ce407520deb032881c540e2e039901b780e5c06b602a901598015c0a0a0657037681ca40e16070903958191c19360387000b8004c1406071903968199400de0283008c8197c0f8e015f020781c94016605ad03dd814fc0782025504df8319c07870d75041540f060e16070903e38197c0caa072903958191c0e5a0645039782cdc15a607190100833e40406088103f8816ec13ba048d0245820aa07730655039481cac0c8e072d032281cbc166e0ad3005d803140c9e03ad01a2822020753052701438199206b7005702828195c0dda04f5027f8005c00260e3d050181c5c0e2a0713038581c2406b60653036d820cc052a03a701d48192c0e7a0b0b04fe80da41b7a07c701d581d240e8a065903c080ebc177e064c81d7c197c0ca606db041980e9c052a0717038581c240e320647014280504116e05a105798252c15d20af5029c816740b3e058f067b835ec0fbe0c65009940eae0cae06ed0009838f41406070b03848057c1c5e014103e440ea60cae06ed032981b6c106603a7014a81c5c0e160709038c8191c12220bd3032c838d4073e072703a28197c0cb60d3b03c180a2c0c9a08b706f58168415e6065104a582ba415ea053904ed8363c0b1e023f007b81f7c18ca08ce81d3c1c2c0e120a6d04fd814440f81035b81c3813fc0a0a00170009838f414060717038a81c4c0e16070903a0805840db606d7036a8192c0efe064d01f6827ac06d2040101c680e640cca09fb0188c0a1c15790161832b81bb40e2e0715038581c240526029500de8196414da0e3503a28196c1a76078301458193416d208b6802bc14140cae06ed01c3813fc002e0013071e8280c0e160709035a81ac400ae07b304b1816b40c960161014982f4c04f60659071a81d140cb60d3b03c181934153608b680b0c1c2c0e12005703d980e1c002e06b503a0826ec0c9e05ad020f8108412c606b10350814140cae06ed027a8004c1c7a0a03039581c540e520719032380ab4053e02a900b081b440f8a01fb025b8129412ee04eb0410819640e920c33032d8313c01d20dbf00d4c384403510161815480a7c07e2064b03a081ac40d4206a7035a8195c0dda0729038581c240e560647064d819540e5a0645039782cdc15a607190440825fc1622031100b0819640e8a034f02e5800dc0f760b1d0253812f404f609e3041b810bc1125034f832d80aa4055a06a1032b81bb40e56070b038481ca40c8e0c4f07108056c18f20dcc80b0c0a7c0caa072903958191c0e5a0645039782cdc15a608810188825fc055202a501f88192c0e8205ad038581c240cae0c9b038c8338c037a0c3303dd82d2c189e053f025381fc4116608bb01dc8356c1132065102dd8271c0cca015b00b081f1c1056048b04ee8030419410311838581c240f8a0d99070c830cc0cb10057835881a9c0d6a0505032b81bb40e52070b038481cac0c8e0c9b01c38005c140606550396819140e5e0b37056981b3c0da6088104bf81f141b320e1903cd812bc0b56065901ab8050c00ae02ab01548008402e60741065280d24037a08cd04108122c13ba030d829f808960a82021f85bc8193a037b0277013c82d1a00af0505032b81bb400260e3d050181c540e260833014a82f4c04f2064b039e82c2c131a036906ef400860cae0709032a81ca40e5606470396819140e5e0b370569822040e1607c5070c836640cb2014303768326c054e02ab0154805dc02e60ca500b68197415620651000d812dc097608cd03dd8249404f2000d04f78192c0e7a0df0800dc1c2c0e1207c502d5812bc0e5208d10410819940916010f0709827740f76054104318193a002f0013071e8280c15a60655032281cac0e160709039781ca40e5a064703318005c0ca606db000d81414070e0657064d81bb4034202a7018c80aa4061a0047001081ad40d9e06cb036381b4c110607c504428386400ae04af04438199c10de021f055881944044a0a5f04018193c018e0d8100a3805cc00960665056c82984037a03108025c1c2c0e1207c502578198c0b4e08d105168012a044b070b038481f14095e0663008780434116e064d02d3823441c2a0a2d018e832940095021f8384838640e1a0657037681cac0e1607cb01a4807a40e7a0c3f0325800dc030d002183318005c0ca6001b00238280c002606db02828195c0dda0e3d00d080c340e1a02a9015980c640041) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x39701b480dbc06ca0a0b03288233c008e00f1007b8193c075a03b9045b8168415e60523028f816340b16065b03e1809ec08ba0069003181964113a0697043482d540c060b2081dcc194c054e08cf00788193c01ee03ad015480acc0cae06ed039481c2c0e12072b03238326c0caa072d032281cbc166e0ad304db803140772088103dd82bf407a2) (ReplayFast.packedGroup 1 0xc7005702828195c0dda0729038581c240e560647064d80e1c09ea04ff000b8004c1c7a0a03032082eec0e2e071503898057c031e))))
def a12 : List (Nat × Nat) := [(11,0xfc07c83a4116071), (13,0xa003f41f20dc06b830015209904b82541160780388180082037), (16,0x5c41fa0f9064030015209704a822c0e2068030010403000c), (37,0xc4617c07f83f01f20d705c026411608003c01b00c003c), (43,0x1f20e9054822c0e2021), (49,0x5c429814007c83d01d20c005802bc15208b038810406002e), (122,0xf907482bc15208b03881bc06002e), (140,0xfe07c83a415e0a904581c40de02e), (176,0xb803f41e00e4064030416008b04001c40d0030), (212,0x29c0e1067032811c08604201b80bc050027812401c007), (222,0x3f41820b004581c40da04d), (271,0x1a80b404e0254116084), (274,0x7e83e41ea0d404e0254116084), (390,0x3f41f20f504e0254116084), (392,0xb803c01de08003f81c40d8068), (423,0x2e20ce06402641160710340184042004), (429,0x2e00f907482a4116071), (467,0xb803f41e00ed072022c10007103681a00a0030), (468,0xef057822c0e206f), (469,0x17007c83a41a00c804581c40de04e), (471,0x2e00fd07c83c01cc0e4070033c18008b04001f00e206802800f005e020), (480,0x8003e41e80ee07003541820b805b02a414008b044016409c049), (481,0xee06f033c1940860420138092047), (488,0x1600a403f41c00c8062022c10007f03401540a0020), (492,0x2c014807e83e41d20d405b82a411608003f81a00a0020), (508,0x2900d5064031410806802c0140092008), (548,0xb003800fe071030815c092020), (571,0x4001fa0f907a03701b00bc05c02880f8078)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x647064d8004c14060715038c8018c0e42097f01008292c137e01a7030c81854146100638013802240c220a030009814140cae06ed002b80d6c00c6001702d68197c0e7202a701c3813fc0e160709005b8302407d203ed03278192c0ff609d70328803d601760c86805bc1ce41406001302828195c0dda005701ad8018c0f560089032f8009c06560387027a813fc002e0655039481cac0c8e072d032281cbc166e0ad30332805a4050a01130440802dc0c2e01ed00cf823640cb900b781ad80aa40a0a0657037681ca40e16070903958191c1936015e8044c197c004e073901ad80a7400ae0505032b81bb40e52070b038481cac0c8e0c9b01c3813fc002e0013050181ecc0b5a0063021082a6c12c609bb04a180e4c0cca064b03fd8193c0ca2028505128022413b10063832f80aa405660729038581c240e56064702828195c19360715038c81052004f073901ad80aa40566005702828195c0dda0729038581c240e560647064d8004c14060715038c8018c004e00b7032f803d4082b072503988190c07a30201052580f06137e01a701dcc1f1c1aea034b86bd811aa01eb0739007a8018c004e00b7032f8022415be001702d680d6c0552032b02828195c0dda0729038581c240e560647064d80e1c09ea04ff000981084153607ab0201805a4033e015f80af826fa033f0655039481cac0c8e072d032281cbc166e0ad30440819940e7207ab032f816b40e160709067c8080c03ea01ed02dd80d640f76053f02b98155c09160321011d81f1c062603c080afc19940cbe035b015480acc00ae0505032b81bb40e52070b038481cac0c8e0c9b027a813fc00260e3d050181c6402be025480b4c19940cbe035b015480acc00ae0505032b81bb40e52070b038481cac0c8e0c9b027a813fc00260e3d050181c6404020a4b04df8057e034e0a9f07168319c0f8e065d06c9835d409360313041540226002e05ad01ad80aa4053e005702828195c0dda0729038581c240e560647064d80e1c09fe0013071e8280c0e2e0713038e81c8412fe0377020f826ec0112020105058193c171e0c3304df8043e0cfa0c4e805bc0d6c0552029f014e80acc00ae0505032b81bb40e52070b038481cac0c8e0c9b01c38005c00260e3d050182d7c0e6a09af03d48193c021e07ab04bf807ec094a07fd00b4802da021f072b038581c240e52064703a681d240cb2065b05c7830cc19590027803181ce406b602a901558015c0a0a0657037681ca40e16070903958191c193600170009838f41406064105dd81c5c0e26015f01b480dbc14160027039a81eac0e9a0749032c8196c037a069305c781a5c10d2014306874009e002e019f029f8057c06de0709045981ce400c60adf0328816b406b602a502828195c070e0655039481cac0c8e072d032281cbc166e0ad3032f8009c19f202010101822040b76011b02b981cc419aa066502ab820240c9e010f005d802ba004f065f00cf81ce400c60adf0328803d406b602a901598015c0a0a0657037681ca40e16070903958191c193604f5027f8004c14060715038c80954137e01a703e3835d41af6082b02358148c004e0665032e80f9c0625019f839c81c4c0e12071703858005c02be0369050580dbc00c605ad007a80d6c055202b3002b814140cae06ed027f8004c1406064703dd82bf403d2065d00cf8197c07a201f5045b82c24080201ad82a782d9a033f0a0301ad80aa40a0a0657037681c240e1607bb00f481974002e05ad01558015c0e52072b03238326c070e0013071e819540e5a0645039782cdc15a6073500fd8127c1b06088103a681d241c320659032d8172c028e068b00de8049c171e019180cf8064202bf0739003182b7c0ca2001702d6803d406b602a9015980aac00ae0505032b81bb409ea04ff0009838f414060655039481cac0c8e072d032281cbc166e0ad3038b81c540e26070b038480e6c13a20399067b8106c082a066500af8193c0a8201ad03dd82bf407a201fb0440825fc1b66098d070c81d340a5a0147032c81dac0ede01bd06f88163411ee059080d6c1944004e065d032780d6c0566029b002b814140cae06ed01c38005c00260655039481cac0c8e072d032281cbc166e0ad300d681304096e065f00628064c1102097f0595406b600ae035b01598199407ce0651001381974002e064f02a0816b40552029b0153814140cae06ed039481c2c0e12072b03238326c070e04f5027f8004c1406072d01a5819640772040f006280ec408f60b0101fc82ba41a8a01ad03b78162a081f070b038482a8c0f890027833280d6c0552029b01958004c15720baf011a8009a07cf070b0384812940952049b032f80f66153e07ca81dcc16b40c8e062d00f4818ac0b160587032e8126c1a85034b800b815040b5a035b015481ca40e16070903958191c0a0a0657064d80e1c1406034b0316818ac103e058b02c3812a41a85034b83328005c0b5a035b015480acc0536032b01538015c0a0a0657037681ca40e16070903958191c193604f5027f8004c1c7a0a0301a581f14004e0d81025282ebc1c920209052e819740faa091902ab81e8a0697054102d68191c018a034b02c5803dc075b076f057440d2e0c6a01ad03ed403160e52070b038481cac0c8e0c9b01a580d140c8600c504234057e0cca001702d680d6c055202b3014d80cac054e005702828195c0dda0729038581c240e560647064d813d409fe0013071e8280c0e2e07130673802ec026a0bc7032581dfc13fa051501bb81dac0cb207ab0574823b408c6045f029c811840e920027067181eec02be058b02bc80c8c045e024105b64057e0fbe0b0506748080c1a6a065c807bc1c240e1607bb029c819940b16057903b9825b408fe00f1824d8197200c7073901ad80aa4056602a7002b814140cae06ed000b8004c1406072b038b81c540e5a06530031814fc0a82064f003480e6c13a20cf7033280f64081d0069832981ce40e2e0713038581c2406d2036505058194401e208ce8031c194c0e72035b015580a9c00c5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x719032381f1c1c5e0d750290811ac15d20d7b02378152c04ae049103ef80d4c1601015f832f80aa405660729038581c240e56064702828195c19360715038c80f0404a900b7832f80aa405660729038581c240e56064702828195c19360715038c81c8407a2097e8031c02240cbe002701ad80aa40566005702828195c0dda0729038581c240e56) (ReplayFast.packedGroup 1 0x15b838581c240e560647064d813d409fe00170009838f41406064105dd8067c1946015b043481a2c0d1a064b032c814541c69019f832e81c240e1607bb032f8195c0e2a))))
def a13 : List (Nat × Nat) := [(19,0x7c83a415e0a904581c406002e), (49,0xf907483801820af054822c0e2030), (52,0xa003f41d20c005782a414e08b04000d4060020), (68,0xf9074838015e0a904581c4080030), (91,0xb883e41d20e0054822c1120800340140060020), (98,0x2300d505a8254116061024810406e020), (120,0xf906c8354116056), (122,0x140040018408203701a80c005e02d), (123,0x5f82000fe07e83e41e60dc05e025011608003e01b80a803e), (135,0x510278138086042011c01e004), (173,0x16007c83a41c00d8068032015e0a9050827013208b03881580a8050024811c05e020), (175,0x17107c83a41c00d0054822c10006802c0140060020), (180,0x3f81f20e9070034415e0a904581c4060019), (200,0x2980cc036014009e04d023811001e00c), (214,0x4001fe0fd07c83901bc0d705f029c14407e), (421,0x68033c1940c604701840be04e), (470,0x1f60f207783981c80a2), (476,0x1a00ca047021810806102f8138092047), (492,0x2c00e006b021810807f03881840b0020), (499,0xb003e41b20d504581fc0e2020), (519,0x1fa0d80668304116060)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd4f04dd819441306064e8050c1bbc00120649036c81c2c0e12064706898005c00260e3d0501819540e52072b0396819140e5e0b370569802840d6a06d3036881ecc110205ad039d80f7c1a9e0e3104dd81944050e064f03b0802f4140900a18377800240c9206d9038581c240c8e0d130009838f414060715038c830140f8e0063069b80ea41c62072701d5810fc08d10063838581c240f8e06ef039581ca40c8e02b3015482a7c04aa0253032e8009c0e8e074500ba805cc0cb2005780c58050c021e089c8013c1c2c0e1207c706bd81c540e320c1d0513811aa0013001700098280c0e560717038981c2c0e12072903238141409fe04f501c38195c193606ed002b80d6c0656029b01598009c0d6e06db036b81b540f66064b05af81dfc0c9a05ad056f8258c13d603ed032f80d7c0ca2072503988100c0802038d03278190c0232050f04f480804032600150574806740fbe0009007b4009e06b6005702828195c0dda0387000b8004c1406070b03848009c0f920063032f8028c0f8e0145067c8080c03ea01ed005081eec0cba015b82d081fd2028b065f015480acc0e52070b038481cac0c8e0505032b8326c04a6017300af81d140cb2018b00a182274016f06950627402860cca0a030009814140cae06ed002b80d6c00c600b7032f8009c002e0655039481cac0c8e072d032281cbc166e0ad3038581c240402020300f6822040cba00a103d9816b40e8208d903e982f04081900a180318197c0a0a065700f6819740caa072903958191c0e5a0645039782cdc15a602010440807d404060cf9038481c2c004e07c9033280a14014607c705018004c0dda005701ad802dc055202b3015380e1c002e0e3d008980274045e04d70120802840c9e0b6d00688203411b200bb805d8194201430709038581eec0caa072903958191c0e5a0645039782cdc15a6088103e3814140cae0c9b027a813fc0e2a0719066b82924068a07250717811ac0a56076b021a8121c1c6a017700a2829d2013b0665008981c240e1607bb029f819540e52072b032381cb40c8a072f059b82b4c1102065f012b8293c0fbe055704ee816b410ba0857004e8193c1ad2034503c880ec41602065100508340a01470a030009814140cae06ed002b80d6c00c600b7032f81c240e16002703e480a84065602a7000b838f40caa072903958191c0e5a0645039782cdc15a6069d00d3833e40402020300fa807b4110207bb032e814fc011209dd02d0816b40cca0653042c808ec10ba08570527802740146064f042f81e5a0113054f02aa8155c0cca0c0f03284018e0e12070b001381f2406b602a9002b814140cae06ed039481cac0c8e0c9b000b8004c1c7a0a0300318196c19460289048e8056c0c86016901ca8280c002e0505032b81bb406b6070903858009c0f9202a900318196c0512072903958191c1936091d071e8004c00ae0ca300ad8190c02d205ab01c3802240a7e020100f98082414ba07fd032e815cc1b7e04cd0329815540aae0c4303324056e0e120e1900ad81a2c1bfd008982828195c0caa072903958191c0e5a0645039782cdc15a6070b038481eec03f601f50440838641b3200888031c16ac0a0a0657032a81ca40e5606470396819140e5e0b37056981c2c0e1207490031812c402d607bb00fd807a403ea0881032e81ccc127d016b825881d240b560655039481cac0c8e072d032281cbc166e0ad3025b80f0c1102073306ec813bc03da03c08031c1ca40e16070903958191c0a0a0657064d8190417760715038981c64137e017300b5838440f96086900f48050c029607bb032c812dc08b1002781ad80aa400ae0505032b81bb40e52070b038481cac0c8e0c9b000b8004c1c7a0a03032082eec0e2a0713038c81ce4004e006300ad8190c03f604b7011c81f1c0e9203c304df805cc07f20e1104348050c045103c382528080403e60a5d01e0c132c0cb9023980318280c0a0a0657037680d6c05520e3d000981ca40e16070903958191c19360057039c8009c02b6064300fd81294002e04b7029f816ac070e0ca30144805a404720a5d03fe8194c072a01f30104819740ae60b4102ab830e40cc90395839481c2c0e12072b0323814140cae0c9b04df805ac10a10239839481c2c0e12072b0323814140cae0c9b01008186c137e016b0510405a60b5602a9039481c2c0e12072b03238195c19360715038c81c940e9a0659072481a4c0d1a020105af8313c1c22012680adc1c540e2607090386826341c320733032d81eac1946074d0044c1a340cb1006381ad8015c0a0a0657037680e1c002e00130501819540e52072b032381cb40c8a072f059b82b4c0e160709032f802dc02b6072500448069c19f202030100807d41102035903dd8018c11760343029f8168413b9008980ad8197c06b602a901598015c0a0a0657037681ca40e16070903958191c19360013038c81f1c011206430100805a4137e07f7029180f0a01130017038481c2c1406015b01ad80aa40cbe072903958191c0a0a0657064d81f1c016607bb029f8009c056600570376813d409fe0013038c8129c00c605a105798148c011207cb06b6807b41061008982a78135413b6061f04ee4018e094e015b03928018c0112002701ad80a9c00ae00130332805a410ba085705248067e013a064e80adc280c00260505032b81bb400ae035b005b8018c0112065f001381ce40552029b015381ca40e16070903958191c193604f5027f8005c0f560cb700af8080c03ea01ed03dd819740a7e015b00bb8067c0f8e0e2f01ca8148c0a42066505748217410ae046f02a5802740c9e02390062811fc1a2a04bd06954067e0a0a065701ad80aa414060729038581c240e560647064d81bb4004e073900098015c016e07ab0031832dc0cbe015f0101807d403da015b00bb8197404020cf9004480acc054e0017071e81c5c0e260ca303398389c0cb2069300c58192c0efe025704fa80da406be022d011e822dc0c9e0b6d04678370a02b7035b01598015c0a0a0657037681ca402b5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8c9032c404660e12070b03238190417760715038981c6402ea01730708821a40b96014b00a181eec0cb204b70412402860dde0009032481b640e16070903238344c002e0013071e8280c014208e7014e8028c01ef0c0500314028e0e1607090323819241a260655039481cac0e5a0645039782cdc15a606b5036981b440f66088102d681cec07be) (ReplayFast.packedGroup 1 0x2d30647068982c84006b0717038981c2c0e12002d001a8192c0e6e0a0a80afc1c540e160709038c808ec048a0a3080a2c1c4c0e32))))
def a14 : List (Nat × Nat) := [(4,0xf907482a4116071), (19,0x14806b834011607f03401840be0580280138092008), (26,0x1fa0af04580a404a005), (43,0x5c414409e04e021810805d028013409204702280c0040008), (49,0x2e20e004582000fe07103401840b004e02480c0040008), (68,0x17e07c83dc1ae08b040018409e02f), (78,0x1600a003f81fa0f907803801b00d705c02a411608804001e00e206802f01500a004101800bc040018), (80,0x1f20e907002bc11607f03881840b0049), (81,0x2500fd07c82bc15008b034018405e021), (91,0x51027813808604200bc01e004), (93,0xb60458104072035), (123,0x2e20f0070022c10007f03881a00c205802480c0040008), (140,0x5201fa0e1064022c0d006102c0140092008), (162,0x1fa0e1068031011604c), (173,0x7f83f41f20d806b8354170078), (175,0x3841a00c604581fc0c205f), (180,0x5c41fa0af045821810804d02480a4028005), (181,0x7e83e41c20d5067822c0b2049), (207,0xb4045810407a039)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f30663408be0c9a0451038581c240c8e06490689816b40e76020d03cb80f3407f6018f01b3826a400aa098501738193c0a8203e9048180ecc076e05728106c1cec08a20655039481cac0c8e072d032281cbc166e0ad3038981c2c0e1200a301eb804ac11020c1b039881c3c19aa096f03dd8361c0cb5012b832481c240e160647032082eec0192094d0036821a20147070b03848191c0c920d130327828a40ec10075814e819240caa072903958191c0e5a0645039782cdc15a60713038581c240d6a06d3036881ecc110205ad0387801d40c9a0d4f039d8281c0ca20ac7032d8193c017a0338803ac1c2c0e1206d303d981ad40caa072903958191c0e5a0645039782cdc15a606d1044080f7c12c6064b04e78221c0cce086f038780d64194a05ad035081a9c053e02a1014e80cac0cca0649036c8344c050a00a304cf8363410fe079705768235410e607cb043b8079c10f607bb061f814fc130a002b04aa815cc133603bb003a8108c00e303f10038402860cca06ef0004819240db200170009838f414060655039481cac0c8e072d032281cbc166e0ad3038981c2c0e120719005081f2411ce0285015980a840256020d011481ad40d4206d303688273c1b1a07b304408221c0f2e03cd0387823540cce096303e5821bc0c96023504cf81f6410fe07df0576821cc10ee087b05c68083c0f760325032c408360dde0a03071e8004c0e12070b03e48239c055202a1015980a1400120649036c8191c1a2600170569819540c8a072b038981cbc0e52071903968195c02e600f7035a81a9c0d4206d304e7836340f66088703cb80f340cce09630437809340c96072704cf821fc15da0873043b821ec045e07d903ef8083c041a0659016881eea049b0017038581c240f6603cd04b1816b40cae02a9014f80a740dde0009032481b640c8e0d13050181c64158e08db032781d8407e20985058681e34029e0659013d8172c0473014b041b805c6097a07ba8095c19940dde0a03071e8004c0e12070b005081f2411ce02a90323800240c920d13000b804ac023206568095c19940dde0a03071e8004c0e12070b005081f2411ce0009032481b64002e012b06fd8170402d1012b82288005c0b56066503778280c1c7a0013038481c2c014207c9047380a84053a02a70142800240c9206d903238344c0c820bbb032a81ca40e56072d032281cbc166e0ad3039181c7c0256064b05af81cfc09ce0113045e837b412d60797006f8036c019e0869044081e6c0c9e021302a081f2c187e095506be404ae0e9e066503778280c1c7a0013038481c2c014207c9047380a740c8e000903248344c002e0daf011c81f2c025604450309805140c72024505388093402e10239838581c240dde07c9047380a740c9206d9072181e5c0e9e06470689832ac0d3a02390329832fc0da60b8f0273408e60e12070b03e481a740e3e06ef047380a84053a0649036c8191c1a260655039481cac0e5a0645039782cdc15a602f9058a81b4411aa08808095c1c2c0e120a03033281bbc1c7a0013005081f2411ce029d0004819240db20e4303cb81d3c1b5e071f039181144002e05ab015080cac050a06470689819540e52072b0396819140e5e0b37056981f2c05a6073f01e6808e40d3a02f9023882c54025603f103688108c1102079b01ab8047407760cdf012740b4e0cca023503778239c053a02a7032481b640e16070903238344c0ca60ded06ea8293c01be064f012cc150412a90239838581c240f8e074f06d781c7c09e60451000b816ac0cca06ef0501838f4002600a103e48239c053e02ab0142800240c920715038c832fc0472044f0234814ac0ed6076f05a28096408a60464812cc1bbc0c76021b031b824920473070b03848280c0cca06ef071e8004c014207c9047380a7400120649036c8390c0f2e0cbf01e681f2c046a074f06d781c7c0e460451000b816ac0c8e0d13032a81ca40e56072d032281cbc166e0ad3021b810cc028a0693011c80914113a0471036880fc41102079b01ab8108c117603bb06f08093e061a05728122c19240db2070903858191c0c820bbb034a821a4005a024186a0823aa04730665011a81bbc11ce029f036c81c2c0e1206d30527818c4167e0aa101698193c0faa07ba8050c19940dde0009032481b6400260e3d050181cac0e2a070b038481cbc0e32006f03ca8028405260295047381e0c075201f383e3838c40e8e0737064a8119c0c9607cb06d78238a014307090385801bc0f2a06ef0004819240db2064706898005c00260e3d0501819540e52072b0396819140e5e0b37056980acc053a00a100f9808a40d6a06d3036881ecc110205ad05638353c0c9e0761051481942045306ef038a81c2c0e120719060282a7c04aa07c7032e807ee0e8e0c1c80f9c1bbc0e2a070b038481c640e4e073b032981b4c153e025500dbc30740cb900a1815880a7405660451038581c240c8e06490689819540e52072b0396819140e5e0b370569816ac01420169039181c7c0e76073703298192c1baa0c6b032781e5c0a8203c900308036c01ba088100da82f6c182e0573070c81f2c187e08bb01a380b4c006a068b011a8077c112601b7012c401860ca6029d015381c2c0e12064703248344c0e560729002980144025e0035003082964189d0169814e80a6c0e1607090323819241a26064105dd837ec0c860169006d8008c004a00530028819fc0cea086880b4c19240e16070903d982d7c0e6a0ac70127402860caa072903958191c0e5a0645039782cdc15a6070b038481b4c0da207b3044081cec07be0c1a8037c1bbc0e1607090323800240c920d13000b8004c140600a1003780aa402d20119035a81b4c0e9e044d03d581cec0f65006f8004819240db20013071e8280c0e120d3701498239c00de01a7839381cdc03170daf0325405a60e16070903238344c053602b301548046408a2074f0222810fc028a015f012c8085c0f76053f025d811ec0c0e0169070c8190c00460015006d820540f2d0169838581c2402d1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7370325801841baa00db032782204036a0e1c80fdc194c0c920655039481cac0c8e072d032281cbc166e0ad3038a81c2c0e12071900758037c019e00db0327822040a820c1b01268079c1b0e01cb032e81f1c03f602568126c19540e52072b032381cb40c8a072f059b82b4c1102064f032481c2c0e1207bb062c80d141b6a07e301d88240c046b) (ReplayFast.packedGroup 1 0x936049a0ab70328409360ca6064d014e80acc054e070b03848191c0c920d13032a81ca40e56072d032281cbc166e0ad300fd81c8c0e3e))))
def a15 : List (Nat × Nat) := [(48,0x17107e830015e0a804582000d005001c00c005a020), (55,0xf907482bc11607f03881840b0049), (56,0x2580fd06082f415803001680a804800c), (58,0x5c41fc0fd07c83c01b00c9054022c10007103401840b2021), (80,0x3f81f20e904581c40c2058), (81,0x12807e83a41820b4054022c0d0037), (149,0x94030415008b03400dc060019), (180,0x17107e83e41d20e106482c015008b0340160060020), (184,0x1fa0dd0668218108054), (197,0x3841a00ac04582100e206d), (211,0x3841620af04582100e206d), (219,0x3401940c9047022c10c08403f81840be056), (249,0xb803f81e00ee07483681940c905782a013c08e045821810808003f81c40da068028013806002e), (253,0x1600a004a01fa0f907203241800b705802a011608003f81a00c205902800c005c020), (262,0x16009403f41f20e9064830415e0a804582000fe06803080dc060020), (276,0x160078038019208b04001fc0e20680308160060020), (279,0x16009403f41f20e9064830415008b04001fc0d006102c80c005c020), (282,0x7e839017a0b50540294108024), (284,0x3f41d80cd0650218108054026012408a005), (288,0x4a01580a804001c40d806802680c005e02d014809001e005), (290,0x9402b015008b04001c40d806802680bc05a00f), (294,0x2e214007e83e41c80d8064830015008b04001fc0e206803081640a004101800b8052020), (300,0x10007e83e41b00b805a81fc0ee057)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9032481b6400260e3d0501819540e52072b032381cb40c8a072f059b82b4c0e26070b038481c640c9e0761005e803540f2e088101fe815440e620b1705c88108c0e4e03f1008b80a4c11ce0bd3013d816740afa0a54808bc1c9c002e05a10004819240db20a03038a81c4c0e160709038c80a7c01fe0b1b013d81964022e045703e3807c61c5e043702344010e00ce03e100378005c00ea05a10377800240c9206d9038581c240c8e0d130009838f414060655039481cac0e5a0645039782cdc15a60713038c80504051a029d015080aa403da003d032781d8401460985049582a040f2e0043001f822040e4e03fd02a8803fc077e0d9b013b836bc069a0659008b838ac0f960553022b81eec086e01e8801ec19240caa072903958191c0e5a0645039782cdc15a6070b038480fa41596065104a2800f41102073106af830240846064b062d823ac03df096b0627407b60552029d01f0816840c920655039481cac0c8e072d032281cbc166e0ad3038581c24018600dd006d8093c0f2e088102a08154419b2057303dd81144094201e903e5401be00ce0017003a816840dde0009032481b640e16070903238344c00260e3d0501819540e52072b0396819140e5e0b37056981c5c0e2a064d003781cec08020c2b071880e6c169a0367014e826140c9e0ac305628036c04cd006f80338005c00ea05a1037781c2c0e1206470004819241a2600130501819540e52072b0396819140e5e0b3705698194c1a3606d3006f8030c01ba00db032781e5c1102054102038154419b2057303dd81144096604a102578195c0f96006f04d5807a40f8e02630291804e61ab205988033c005c00ea05a10377800240c9206d9038581c240c8e0d130009838f4140606550322818fc0e360717038981c64022a0293040780a54169a00670326838c40e4e073b039b8194c0c9606d3048882f4c04f60b03032c838ac0c9e045702a081d7415fa04f305798252c0f860ae901fa81be4025e01390029801440dfe0065052b8240200cf0a03003a81bbc1c7a00130004819240db20017008a82d34052a029302d081c5c0e2a070b038481c640c8e0d3b03e38019c05a6004d012e804340756002f056a8119c09e604fd03e58136c074e0af3004081f64129607df05748079e0a72058e8086c1c9c0e8a01bd032c402060e16070903e3819540e52072b032381cb40c8a072f059b82b4c0e2a01e700f8807b403de0da503dd81e541102053f05b881c3c07be0e2502a8816ea00cf070b0384838f414060013000b800240c9206d90377804541a7607c70473801d4169a02950149816840c8e0d13038b8194c0da6007d009c80974172601310097804340102079703e881544169e006702ce816640f96064b02ba815dc0fee01ed01fb81e5418f601f5827982ba200fb0653038581c240c8e064906898190417760053002882b8c00fe007d0434807ce190a0130808ac1c2c0e12064703248344c0c820bbb015380a7403e60053002880b4c15c60653043481b4c0ce200a18098801ee00f6089c803ac1bbc00120649036c8005c00260e3d050181c2c0e1206650050801d40cae02010101807d403fe01ed03dd81974022a02a7014e80c9405ce02d306f68194a05cf053f032a81ca40e5606470396819140e5e0b370569822040e16070903248344c07c6025702d681cc40306057302aa81944117a02e68192c0a740a7e0655039481cac0c8e072d032281cbc166e0ad30440819240c9a01f301f1808bc1c620763028381d64117e025702d681cc40ae605550328831ac05cf09bb00514095e0caa072903958191c0e5a0645039782cdc15a60881032481c2c0e120653068d8030c0c9e079701a68217c0e3a07848117c19540e52072b032381cb40c8a072f059b82b4c1102070b038481c8c0e3e073b01ab8346c041b03450327407ce0c9a029d015381c2c0e12064703248344c0e560729002880b4c006a0653062781b4c156a006103cb8192c0e6e00ea80f1c1c840e4a0655039481cac0c8e072d032281cbc166e0ad3044080f8c06ae09c501a280d34039b064f005e81942022b0009032481b6400260e3d050180a5411ce078301d580a1c0e4e0e30803ac19940dde0009032481b6400260e3d050181cac0e2a070b038481cbc0e320075014980a5411ce07830143807cc0c9900758228802840cca06ef0004819240db200170009838f414060655039481cac0c8e072d032281cbc166e0ad3038a81c2c0e120719015380acc053a0075011780454041a01130173837b401be0d0500678036c0c9e088102a0835a40e1e030d02d5807340cba01b5042f81c940f760c1d00e5c072c04ad01cd832a81ca40e5606470396819140e5e0b370569822040c9e0665037781c2c0e1201e700f181eec04ae0a4f062680d140fbe01cd0190c11fc076203a1065940c360cca06ef038581c240ae60d4b02ac81f2c03c60a4e8173c11440c920655039481cac0c8e072d032281cbc166e0ad3038581c240b5a024f02a080b4c05ce00db06a582204181a07cb00f381eea05a7070b03848191c0c920d1301698014a05f3070b03848191c0c920d1300678261405a7006d00a74093e0e1607090323819241a26064f046181d82041b0a0300098005c00120649036c80acc053a0e3d00508114400ea022f008a81994050a032b037781c2c0e1206470689819540e52072b0396819140e5e0b37056981ecc0b5a03cd01068193c0ec2098504958053c1102068b039881c3c113a08d903c5801ec0f960b7900f1814fc12aa0be48106c1c2c0e1207b302d68191c0a82020d032181ffc03de024d86a581972041b0541038581c240f6603cd02d681994194a073102b98352c1262055903e58047403c60320808ac19940e1607090323819241a260655039481cac0e5a0645039782cdc15a6065104a2822f4022a003d04c1822040f660e0b032781cc40b5a020d01f4810340845022f8501838f40026001700048028408a20075014e80acc054e04fd033281bbc0c9206d90117809340ca5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x64f03cb80a4c1a76054102a881f1c0ae6010d02288379a017b0043003380f84002e007502d081bbc001206490009838f414060655039481cac0c8e072d032281cbc166e0ad3038a81c2c0e120719005e80fa4135a0acb03288032411020731053f830240846071f019981f1c15aa0e2f0228816ea017b0043003380f8400de0017003a816840dde) (ReplayFast.packedGroup 1 0xbd85a6820ac00df076706b64010e00de0067000b801d40b4206ef0004819240db20013071e8280c0e16070901f08010c017a00cf00618037403da))))
def a16 : List (Nat × Nat) := [(30,0x4b825010007f83f41820b805a82a011606e034010006002f), (33,0x1f20e9060822c0e2061), (51,0x1f20e904581c40c2038), (55,0x3a41ac0c806382180ae049), (58,0x1fc0f9074822c0e2061), (61,0x17102800fc06002f0138080018008), (62,0x94030015008b04001bc0d005001c00c005e020), (64,0x1fe0fd07c83b818208b03081640ae04e), (80,0x1710a0030010005002080e006002f0138080018008), (94,0x2e00ff07803a41bc0d6067832819008604001c40d00570280138092030), (134,0x3f41a20cf060822c0e206d), (138,0x2e20fd054022c1000680308140070030), (156,0x16008003fc1ec0ee06782f810007e03081600a0041), (229,0x16007002000c205e02c81540a0020), (230,0xb605a022c072029), (241,0xf906c035c1aa0d104580e4052018), (243,0x8003f41f40f907983b01b807c), (246,0xb883fc1fa0f9074830415008b0340140082039), (247,0x12e057028813c09c04302100dc03e01800bc052004), (248,0xee074834019e0ca062823811604e), (249,0x6002000a004101f00e00600250100038010005), (250,0x3e41e40ea07483901920a2), (262,0xd504c8254116034), (279,0xd806a82e01620af054022c072018), (294,0x10007c83d01b00b705a822c0f0056), (295,0x12807e83a41820b4054022c0d0041), (299,0x6c035c1aa0c0054022c072018), (361,0x4a01820a804581a0070030), (380,0x94030415008b034010406a030), (390,0x4001fc0f907a03c01b00b805b82d411608003c01c40d006102c810406002f), (400,0x1e80dc06d03601ac0d505e02e016e0b504a01500a4034)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x64703248344c02d204eb025b812e40f76065900fc800ce0c96003305e7820b40cb50169838481c2c0c8e064105dd81144094a049f02578195c0f7607cb0321834bc03d2086900bc8347a01bf0a03071e8004c002e00090021801040192076303298037c0c8606cf00b4811440cae050703768080202d30653006f8190c0d9e0041000b81c2c0e12004303e2816ac00120649036c8004c1c7a0a03010181ae40dda06e903758311c0f2a0cab032c80cfc0f960381025c80e7c03d6081100b480c440cc9020383298037c0c8606cf0501838f40026001700048010c008200c9032481b640e16070903238344c0e2e071301008080c03f2064b013e8282c1c72090304fd801440487029d04194080e0e160709002181f141c7a004103b18280c00120013000b803240ca600df032181b3c0402050703a7816ac0c9206d903238344c0cb20b45019f80e0414da076b058180a7402d20ae90327831ac03fa01eb029c809340f2d0201838581c24008607c500048005c00260e3d050181d740eb208bf00fc819640e9a014480fcc19240db2070b03848191c1a26072b0394830dc171e0bd30627805de053a016d833d8014a01bf0a03071e8004c002e000900218010401920763038581c240f8a0649036c81c5c0e260d99070c837ec0cb20507061b81d7c141500c9832981c2c0e1207c502d5819240db206470689819540e52072b0396819140e5e0b3705698346c01be00c3006e8036c0c9e07970440815041b320e1902578019c1a96065902a8815640f9606eb033280a1c052a02ab0154802f41902065701a48050c02ee016d04ff402f60cca070b038481f140caa072903958191c0e5a0645039782cdc15a6088106cc819640dd607cb025781ccc0b560713039381c7c036604ed061f836bc18de0c3900f48192c1716064c8020c194c002e070b03848010c0f8a05ab0004819240db20013071e8280c0caa072903958191c0e5a0645039782cdc15a60717005e803240cca0041068d8037c018600dd006d8193c0f2e088102a0836640e66006706a5819640ab207cb0375807e40e4e071f027682fc4187203bd01dd830540c9901f980218005c0e16070903e2836640cb206eb0332800240c9206d90009838f414060647071883204149e0243003a406ce0e16070903e2819540e52072b032381cb40c8a072f059b82b4c11020d99032c838640d1a073302d581c9c0e3e097b061f80666029a08cc8020c03240cca0653005e8005c0e160709002181f140b560009032481b6400260e3d0501801040332064d071881c8c0e4e04eb025c819640dd60bd3061b801841c3201a783678190a03330653038581c240f8a0649036c80a1402260085032c812e40e9a039f027582af40d6a07a08042c19240db2072b038581c240e5206470375830dc187a0c4e8020c0664019206650329802f4002e070b03848010c0f8a05ab0004819240db2064706898004c1c7a0a03038b81c4c0c9604e70375800cc1c620a0b04738240c104d00338325819940ca6070b038481f140c9206d903238344c0c820bbb032a819140e2e0723039381cdc09da07c9048c800bc1a9a08e70089830f4187206a1019580a740542008504348020c06460051037381c0c19a60033002081c1c114d01998064819940ca6070b03848010c0f8a0009032481b64002e0013071e8280c0e2a071900bd80a740f0607c7003a81d2408d2043700a281bac17a60865032580e2404f9017b832781c2c0e12064703248344c0e5607290029837540f1e064b013e8313c0e6e0dda8064c194c017a070b03848010c0f8a06470004819241a2600170009838f414060655039481cac0e5a0645039782cdc15a600cf006a803240c9e0d1b00bd82c0c163206cf032c836641101017b800b81c2c0e12004303e2816ac00120649032580e041412027c8064c194c002e070b03848010c0f8a05ab0004819240a8200c9006f8030c00ce011782a881e5a0193070b03848010c0f8a00d5071e8033c0ca60009032481b640c8e0d1300098280c019206510605806cc0c9a0e3100d380a4a01ab0715038581c240e3207c703a4836b20193001702a0838f40e160709002181f14019e0653005e816ac0aa203c90064815ca019f0715038581c240e3206b90374836b4188d00c9832981c2c0e12004303e28005c0caa072903958191c0e5a0645039782cdc15a600c90279813f40e9e0af3006781344099a07cb0577836940cb6070b03848010c0f8a074f005e8005c0b56000903248004c1c7a0a03006a81c8c0e3e04eb025b812ec097207bb032c82e04105a013f05d48192a01ab070b03848010c0f8a0009032481b64002e0013071e8280c1c620dfb069d8190c0d9e01688067c194c017a0017038581c24008607c502d5800241c7a0a03027682e740d6a072306a6838c2019300bd000b81c2c0e12004303e2816ac00120649036c8191c1a260013071e8280c0c820bbb032b801d401920117052e8208401aa07bb025c81c9c019d0117832b81b640e16070903238344c0e2e0dbf026683264144209c905fa805ec0c9a09a906eb403560cae0017038581c24008607c502d5800240c9206d903238344c00260e3d05018190417760a5d0410813b40f7604b903918033e03f20d71032c806640552078104b882ce20193070b03848010c0f8a007502a8802f4002e05ab0004819240db20013071e8280c102207490268818f409720bcf02cc8167c0cb207230203833dc0af60b39061b838c41b920b2c803ac1c2c0e120074805ec1c2c0e12004303e2800240c920a030228812940cae07bb03768116c00eb07c703a4838ba00cf0655039481cac0c8e072d032281cbc166e0ad3006e8036c0ae604af04404010e00120649036c81c2c0e12064706898005c00260e3d0501819540e52072b0396819140e5e0b37056981c640dde007502d08019c00860653068d81b4c01be00c3006e8036c0c9e07970440815040aa20cd902b981eec08a204b30250812bc0cae07cb04d5807a40f8e02630154835640179) (ReplayFast.packedGroup 2 0x6ed037581e540cb20451048d400ce01be071f039381c8c14060e3d00098005c001200430020803240ca6070b038481f140b560649036c819540e52072b032381cb40c8a072f059b82b4c03d606cf0440836641c3204af059d81964186e003303dd407ae01be071f039381c8c14060e3d00098005c001200430020803240ca6070b038481f140b56))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xb5e806fc19240db202d300618128a0193070b038481f140cb2074d00ca4010600660043000b81ae40dd601948019c005c0e160709002181f140b5600df039181c9c0066) (ReplayFast.packedGroup 0 0xcac1f140a86))))
def a17 : List (Nat × Nat) := [(25,0xf90748300116071), (32,0xf9074822c0e2051), (33,0xf9074822c0e2061), (51,0x2000f907b03d01c20b80458104072029), (58,0x1dc0e9070832011604e), (66,0x3c015008b04001fc0e206802680e005e02d), (94,0x29814807f03f41f20f006b02c411608003b01c40d006002080d0060018), (100,0x3f41f20e9060822c0c004c), (103,0x3fc1e00ee070822c0e2051), (106,0xff077038411604e), (111,0x9404001e00e106082a011608003881a009e037), (139,0x1fe0f907b8218108036), (180,0x1f20e9070836411606802800e0040008), (182,0x12805401a0070030014803c010007), (187,0x17105401a0070030014803c010007), (189,0x2500fd07483001680a804581a0070030), (202,0x2580fd07c83a41700b004582181080710300134080029), (204,0x2980fd07083740d80550280134018005), (211,0x4c022c082021), (217,0xa603f41f20d806b02c411606c0300140068018), (252,0x3c015008b04001c40d005002680e005a020), (289,0x9483c010007103601a00a0041)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3701548392400870ca503ff8190a006f06b9038581c240f660717055e80a5c065e06d7036a822dc0c96064d05d682a6a001b070b038481ecc05060dbd045b81da411660d5b01b68348a0003070b038481ecc0e6a05b100048198404d20655039481cac0c8e072d032281cbc166e0ad3000081bbc0676000d038f81adc0e860741039d8002c0c9207c90689800bc052a032b014e80454144600e5006b81e5c1102064f0565837e411aa002b81ff81994003b0cdf03e54003600120661000080cec0dde070b038481ecc0e6a026903d5800340c9206d9000e837ec0886064300a280394037a0115014980a640a5e002f0718400760e16070903d980004001a0649036c81cd40f5606870377800240cc20269032b83324152e01ff0298814bc164e060b008c822fc1c62064f05ae80aa41b5e0a1c8006c1cd40f560687000481984067606ef013481c5c0e26070b03848191c12fe071101b780ddc0ffe06570505804640dae0daf015480a641b7a000380178385a0003070b038481ecc0e6a0009000e800040006000b03d581ea406fe0cc88005c1d0c0e820a968001c00340e16070903d981cd40012066101348000c0d6e074303a081cec0e7e02d303e48192c053a002f06d782af40ff2029703cf81bac088201448001c1c2c0e1207b3039a830bc000203e90323800240cc2000b03ff8342c001a05b1013481eac134608db022181c4418b60145032481b6405a6002b000180534010e0bb68015c19240db202d3005c819440e6a0661039581c2c0e12072903238313c029e0b99054e80046116e0a93032e40006003a0647038581c240f66000903308002c0ffe0d0b000681cd404d2064f0000830bc000e0011035b81d0c0e82073b016981d840f920059014e836bc005e0023035980a5a0023064f0000800740c8e070b03848002c1a16000d03d981cd40b6200090330809a40f5604430388805140c92076104ba81a4c037a002b01f682df20003001d038581c240f660735000480004152e0cc9029b81eaa000306570376800740c8e070b038481ecc00120661000581ffc1a16000d039a809a40c820bbb038b81c4c0e8207ab01bb80dfc14160abf03ce823740dae0daf01f88003c0f7607fd024b81f2c10020011043480004006e068b0035805f4111e03f900a18051200230d2f04c4800440d4e01790179805f411ca07d701764003e0cae0647038581c241a160661039581c540e5207190003800c4189e0e1100ba805e405e608e5051e8003c0fc208b68018c00dc1ae5001d832381c2c0e1207b3000481984001607ff039a816c404d20e19059d8005c0f760003000e8193c00620043032b81bb41ae6064b03b08020e07b60abe8021c00240cc20709038581ecc0b620b3b03dd800740c9e02bd039a8005c1c32003100058000c0c8e07ff032082ef4095a0bcd03b081e9412ca0d49032c4007600160709070c81c2c0f6605b1059d81eec00060735000b81b64001a00090330809a407d20a7f05938357c0e820a97032582f34184a06588005c1c2c0e1207b3039a816c400120655039481cac0c8e072d032281cbc166e0ad304408010c0016064f01f480f5414fe0b27021181c7c0e82073b054b8316c095a040d0630816ea00170043038581c240c8e07b3039a819540e52072b0396819140e5e0b37056982204002e0d1302d882cec0f760e190006800240cc2026900188002c07d20a7f059381d0416a20a9705bf8007200170709038581ecc0b620655039481cac0c8e072d032281cbc166e0ad3044082cec0f760e19000581cd4002e00310021819440db20d13000481984194a026905bc8020c07b60d9f005180cbc16fe0b5d032c82f340f2900838384819540e52072b032381cb40c8a072f059b82b4c11020e19038581ecc157e0c1700418192a00870709038581ecc0b620655039481cac0c8e072d032281cbc166e0ad3044082cec0f760735000b800240cc20ca5070c809a407960abf0325800b40086064f05bc8002c182e0083832b8013e0dda0d728021c1c2c0e1207b301e582afc0c9605b106a781f24005e000d039a800240cc2026903d482c9c0e8207f9046382a5a001b070b038481ecc0e6a05b100048198404d20655039481cac0c8e072d032281cbc166e0ad3002081e5c079e0943000682afc002607c9032582204005e0daf000b8035c0c9e0acb059381994065e0abc8020c19540e52072b032381cb40c8a072f059b82b4c019600cd0019c005c1101000d838581c240f66073502d8800240cc20655039481cac0c8e072d032281cbc166e0ad301e78004c11020b3b03dd8005c01ae064f03d482c9c001a0741037582a5c003b0bcd032c4005e0c9207410566400360e16070903d982afc0c960655039481cac0c8e072d032281cbc166e0ad30440838640d1605b100048198404d20acb03d482c9c15e20741064d8051c0c920a9700168305c001a08928009c1c2c0e1207b3006c803940c9e084b0324400260e12070b03238190417760a03071e8004c002e000903248344c0db2004303e2816ac0066073500208032401d20151014a80aac053a02a1014f80b4c07c200c305af8258c032a0daf034981c7c0e7607c901228390c113a07970048803fc1bf20665008e825ac0106086900278251c0126001d038f81c2c0e1207c5032a81ca40e5606470396819140e5e0b3705698220416a604af00d94030e00660a030004819240db20e3d0009801040e160709002181f1401d20151014a80a7405a603e1015381cd4002e05ab032a81ca40e5606470396819140e5e0b3705698049403da024f00968030c01b60d690332815040f2e088105528019c131e07c902ac830e201d300170021800cc01920041038581c240f8a073502d5800240c9206d903238344c00260e3d050181c840e4e074f03a4806f40cae065b0149803a4053a02a901698247401be079700ca8049c049e00db00da82882032b00330501800240c9206d90009838f400820017002180324037a0293014e80b4c07c2029f038581c240329) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x64105dd81c540e32017300ba800dc1c2207c7043481d240286014b00a2400de0e52070b038481cac0c8e0657064d805cc0c820bbb038981c641c920dcd032c821a4029604b9041240036194a020903214000600120661013481cac0e16070903948191c0f6605b1039a800040d720727029a81d3c0e92074d032b82a5c0cb60659064d806f4001a) (ReplayFast.packedGroup 1 0x59838b81c4c0e16070904198372c00b20dbd01b48282c04ee039f032c401660cae06ed00048198404d20709003a805041c2d0037839481c2c0e12072b03238195c1936))))
def a18 : List (Nat × Nat) := [(0,0x1fa0e9070822c0e2040), (1,0xe1068032016008b04201c40de04e), (4,0x7c83a4116071), (5,0xf807483201820b1), (6,0x4581e40b2049), (7,0x3e01c20c806082fc13008b03401600aa05001c00d405a019), (8,0x2000e1064828011608604201f80c0056), (9,0x7e838417008b03c8100072019), (11,0x1a00c10500264116028), (14,0x2fc0fe06b021810807f03c81b80c203e), (21,0xbf03f81ac0c105f82dc11608604201e40dc061), (24,0x32010806802c01540a004901a80b4028005), (25,0x2c915f41a00c1050022c050018), (27,0xa403f41c20c804581a00b0050), (32,0x3401820a004581e4072037), (33,0x7e830414408b04302100f2059), (39,0x32010807103401600aa0490168090028005), (44,0x5c01fa0f007483841900b0054822c10007903881a00a0041), (65,0x3f41c20c105682a4132040)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x52f032b825e40a16011d064d833e40a56075f039c8282c0dae0063035a81b441b660880808cc00240cc20001032f80cec0dde0269032a81ca40e5606470396819140e5e0b37056981c540e160709038c81c440a0600e9008c81974183a011d015981de404aa0125865282202023b0717038981c2c0e120dcb014a82af40f6606b7036b8192c07da09fb01c6404660cc2065f019d81bbc0caa072903958191c0e5a0645039782cdc15a60717038981c2c0e12086706d280b2c05ea02b3047f80a540c9e06b7036b8044e0c96035f0505403a60e160709035a81b4c0f56074103d9401860e16070903e38197c0e560715039781c6408ce0ad5002cc319c09bd0001838a81c2c0e120719002c81c9c0a6e0061039c81f24005e0001037681bbc0dd206eb062381e540156065900a282d1409720437022081434143200db8295811a200030009033080004067a0059039381c240e160061039c81f24005e0537013481cf40c960daf055e80ac4055202a1015980ab405ee02af019580dac06f6037d03a081c7c0e460655039481cac0c8e072d032281cbc166e0ad303208030c0a0204f7006d8031c01a600e103cb8193c11020c17055582ac417c20d8101a383864194a04ad045d81f2c15f20bdd0335803fc0b460af30600803a4176a0ae9037b8044c023202df008e81fb409a2051d05ce404760e160709060c8055c03a6044f05b182e020233070b038481f2c095a0661065280bbc14a601df060c8055c03720b81055d82f3202270709038581f240d3a07cb0330819540c8a02cb042c823e414a6070105f7403fe005e0661019e81b6c0cca011301658337c18720b9e8074c1c2c0e1207c7032382bcc01aa0c0105d84036e00c200090330809a40002033d002c81c9c0e12070b039c81f24005e0537039e8192c1b5e0abd01548030c09ee0501015381d040e4606db032a81ca40e5606470396819140e5e0b37056981c540e3200db03e3832ac0f960da504ca80b2c059e08b702d182bcc09a2046b02cd810ec17260bce806dc018400120661013480004067a0059039381c240e16073903e4800bc0a6e073d0325836bc157a02a90061813dc06f60741038f81c8c0db60647034e8036c01d20d0b036782e3a01d30693038481c2c0f92002f033081b6c067a0daf055e80aa40186069d006482654055602a7032a81ca40e5606470396819140e5e0b37056982204095a00e9045b8168c01fe0bf9036982e4c0f2e0c5704268381417ee0c3e807fc168c095a070b038482e8416860bd9027582f340f7607cb057782334027e0bb28074c19540e52072b032381cb40c8a072f059b82b4c11020661038482fb405960c57032e4036e00120661000080cf400b20727038481c2c00c2073903e4800bc0a6e0269039e8192c1b5e0abd017b80aa40186069d006480ba409ee0501015380dac06e6037b03a081c8c0db60655039481cac0c8e072d032281cbc166e0ad3032c80cfc028a0b45025c80af4057e044102868193c15d200db036981b3c09d6088102d1815fc17d2066501d082fb40ca100db819e81b6c0e1607090323833bc1c020131045b81e5c19ee00cd857b825620193033d036d81c2c0e12064706528190c1a1606cf00fe82e3c067d00c3832b80034006d0061802c814dc0e3e07270391800240cc20001019e81b6c04d2070903858191c0c820bbb032a81ca40e56072d032281cbc166e0ad3038b81924152e0d13006e8018400d607c9001780a540556029d008a80b4c117a00510571805ec197e07970481821a409ce03f3033c800b40d1a0a43063e80e7413f600ab03678233411020ca5025682ff409d6034d02d181f2c184206648035c1c9c0e12073b039b8192c1b5e00528030c01640a6e072700048198404d20719037481bac015606590284812e401310053838581c240c8e0649068981b6c0caa0729039581cb40c8a072f059b82b4c1066029d00308014400a606cf00168378c110100598004801640186006b00178193407520e308061c14d40e9e0a968035c016400120661000080cf40db602690384801ac0cae0a970376800340a620037045f80aa41b5e02988035c000400120661002c8192401ba070b03848191c1a26033d036d809a40c820bbb06fd8190c0d9e00c303748032400d6029503b180a741c620ae30624821a20193070b03848191c00b206490689800240cc20001019e809a40a62052f045f82d141c660e308061c00041bf606430367801640c920009033080cf40db60269038581c24195607cb0055801ac0a62052f045f82d1401aa0daf037581994053200b9817b823f200d7005900048198404d2006b0284402ae0e16070903e381c540e32076703b1811a200d7000100048198400b20649006e80cf404d2075d03ac80514117e06eb00fc4016600120661000080cf404d2070b03848191c00b2074f06fd81c440a060501027b8190c0f560d0b007081b3c00d607c7065581f2c122a0797004a802440dde06eb032c80514168a04b902208145c14320abd049781992012b002f0049c193407520dea8035c00240cc20001002c837ec0c8600e103a781c440f5604f702808140c067a0269038b81c4c0e1607090374802441b7a028b01b4801ac141602a706d7820ca01230735032181b3c0cc200e1019e81b6c0caa072903958191c0e5a0645039782cdc15a6070b038480a54054e01310097801cc19ee026b045b8168c15e600230102807f41b4a07bb032e80096096e0b408011c1c2c0e1208b702d180a5405ee029b03238190c1a160661001282654004602e90055802540f2e064f02b081f9407ea059b02718162a00b30009033080004067a06db013481c5c0e26070b03848195c0dda000d001b805fc05520059029a814c40a5e0d85027882d1400ea006b014c836bc037a0a0b04fe80ddc025e06b503d5401ae00120661019e81b6c0e2e0715038581c24005e028306de81934116e08b301b780e5c0f560cf706ad81ad40261005980048198404d20657037680034006e02a9000080cf400b1) (ReplayFast.packedGroup 2 0x74503a3819640cae050b064d833e40ebe0a0b036b82f4c00c602a5015481b4c0da2017300ba8364c0f66088100a180f6c189e08dd03f8826240d02068306808197406a208d90524819440c9e02cd0060802ba024f06650004819840002065f019d81bbc04d20655039481cac0c8e072d032281cbc166e0ad3038b81c4c0e160709003080a1c0232))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x9054b814d41be50063833281c2c0e1207c70004819840002065f019d81bbc04d20655039481cac0c8e072d032281cbc166e0ad3038b81c4c024e0725039081c9c0a6a) (ReplayFast.packedGroup 0 0x2be0f8e))))
def a19 : List (Nat × Nat) := [(0,0xfd0748384116071), (17,0x1fa0fa07c03c01c20be050826011608003f01f00e206e03401600a003f01e80e0060020), (18,0x4001fe0fd070835c1aa060), (41,0x3f41e00e106002bc15008b04001c40d8068028010407002d), (44,0x3f81c00df06d035813c061), (48,0x1fc0ee070034011604e), (49,0x7f03f41d20e6054822c0e204e), (53,0xfd07803841620af054022c1000710340140082038), (72,0x7e83e01e00e607203841600a9050826011607103701a00a0041), (73,0x16e0b004581c40de02e), (74,0x3841a00b7058022c0e206f), (85,0xe9073834011604e), (87,0x74832015008b04302100e204e), (92,0x17107c02000fe079034015c052019), (97,0xa403f41c20c804581e40d0050), (100,0xf0070834019208b03c81c40d0059028010405a00e), (102,0x3fc1e60ea07202f81700b705a8298144036), (109,0x7f03c01d40e6068033c1940c605702380dc04e), (116,0x1a00a904582200c2021), (127,0x17e07f03f41f00f007083601a00c0050022c0e206802b814008202f), (137,0x1fa0b505802a815208c045821810802c), (140,0xfd07483401920a904581fc0e206e), (142,0x2e00fd078022c10007903881b80d0050), (146,0x5922be81e40b2018)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x119029a81c9c0e4207250004819840002065f019d81bbc04d20655039481cac0c8e072d032281cbc166e0ad3032481424022a00cb007381d6c0ebe00e5006b81e5c138a08dd032780ed407d203b2808cc14d40e4e072103928015c0012066100008197c067606ef0134819540e52072b032381cb40c8a072f059b82b4c0e16070903b181da41b7a0133008e81b54023204f7032480454019600e7006e80394024e079703d9822040cca08d5046e808ec1a0207cb040081e8a023300090330809a40002065f03778015c06760535039381da41b7a011d01548043c053a0763009981a740daa0721039281c240e160647032082eec0caa0729039581cb40c8a072f059b82b4c0e320657054b832ec19360cf9053c805cc02ea0d710724821a402960a2103dd819e40ce604bd044e820dc0da606d1028a81ecc1102064b01ed81274149208d903278332c0ca200c1054c4043e0e56070b038481ca40c8e074503a3819640cae0c9b067c8392200af00090330800040cbe033b0377809a40e56070b038481ca40e32064703e38015c0ea2076703b181da40156082b0393814d40e8a074706bd819640cae0a97064d833e4026606d5008c8194c0da602550131805cc02ea0143008782cca023306d5038481c2c0cbe0d7b03a2819640e8e0657019d833e40e52072b03238326c143e07bb039381c940dde06550396819140e5e0b3705698043402320665026f8286c01ee032b03688249c1102085b03cb404ce0e2e071506dd402be0cbe06ef013180aa4015e0254808cc1c2c0e1204d503e58018c04c602a904fc802be0d6201608031c1ca40e16070903958191c0cae0c9b032082eec02e6098907234015e0e16070903e3800240cc20001032f80cec0dde0269032a81ca40e5606470396819140e5e0b37056981c5c0e2607190031802bc025a005703d981d040232072503a281d1c0cb2065702858326c19f2075f050581b5c17a606930154805cc02ea014306ba8313c13120683033e81974113a04d50368820ac1102052301ed81f2411ba0405059740466015e070b03848015c0f66074100968018c0f8e000100048198404d207170389805340266050b008c81d7c0dae0a0a8099c1c2c0e1207b303a0816940012066100008197c067606ef0134819540e52072b032381cb40c8a072f059b82b4c0e2205010218803a40f560af303e581cc41b4a06430685824540f2e0ac301fe8193c01b207b100ca4015e015e012d003181c2c0e1207c70004819840002065f019d81bbc04d20647036d81b4c00ae05a503a0804cc02320711028081eac15e60731020d8190c1a1600e1010280534086207cb03d8824540f2e019585d18136c08da0b8303d3405360e16070903e381c540e320bd0808cc1c2c0e1207c70004819840cbe033b0377809a40e560715039481c640c8e065707178326c19f20b4d023680aa40232046a8099c00040cbe06d3036d800240cc2033b0377809a40e560717038981c2c0e120729032381d140e8e010d032c8195c0a160833064d833e40ebe02a90505805cc02ea0b8f0076c050c021d005780008197c0da606db038581c240f8e0009033080cec0dde0269039581ca40c8e014d015980aa401da074503a3819640cae0c9b067c805cc02ea00570129403b6029a02a9015980a9c0002065f0369802bc025a0063038581c240f8e0009033080cec0dde0269039581c540e5207190323805f408da046b00768195c19360cf9008cc35d402e900ed838581c240012066100008197c0a4607c9061681e5c08da051d029281b4c0db6033b0377819540e52072b032381cb40c8a072f059b82b4c0a020af305d880464086207cb02ae8369404aa025301f2808ac046e07df043d821dc10e60aed0076804cc16da064f01e382bfc074203f501d98162c06d2059301e2404ce0e16070903cb815740c8e0af30097804cc01c600d302048193c17460aff01d0815fc078a036901d9403b60cbe07df036982b4c0c8a072b038981c2c0e120729038c81cb40c8e0a55010b808740f760883058f822140f7208870333821bc10fe01090076804ca02fb070b038481f1c0caa072903958191c0e5a0645039782cdc15a60715038c8119c15aa09f906d281f2a029b0001032f81b4c0db600af00968018c0e16070903e3800240cc2033b0377809a40e560717038a81c4c0e52071904fb80a4c029a064b039e81dfc13f608cb03af80ddc13fa064f028581d1c08ce07ab065b8034c18e6017980978054604c20d5880a6c1c2c0e1207c700048198404d20715038981c6417a6027b032c81d1403e204568096c1c2c0e1207c7029a8140c1be500af803181c2c0e1207c70004819840002065f019d81bbc04d20655039481cac0c8e072d032281cbc166e0ad3038b81c540e32064900578344c0db2074700938045413ee04670234810f415aa04db03e583694025a05370298814cc09f20b0f071881eac12960be3035a82ba40f2e025503d881e9c0abe0261012e8167405a6040904d98194a025b0ad3032a81ca40e5606470396819140e5e0b370004819840e16070903e3802bc0e8e0719038a800040cbe06ef0134819240db2033b00318049c022a09f7056a81f2c1b4a0467026d8344c0e260509037981d64052a080f0096804fc0f6602d301788097417ce07d903cb81f7c18220a55032782c640ec1013f8569819540e52072b032381cb40c8a072f059b819841b4a070b038481f1c09b6065f0369835640f4e025d037e80b2405a608ad003e80a3a025b0649036c800240cc2065f019d81bbc04d20655039481cac0c8e072d032281cbc166e0ad3038a81c2c0e1207190473832540c9a0e3103e581cec1b4a07b103698194a024f070b03848035c019600dd032781e5c182207b28031c1c2c0e1207c70004819840002065f019d81bbc04d20655039481cac0c8e072d032281cbc166e0ad303328018c0c9206d9005781d1c00c2052f014381424023a0753008a814ac01ba00e7007281ecc1102073b038781cc4162100af838581c24015d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x33b0377819540e52072b032381cb40c8a072f059b82b4c11020ca501ed8237400560651062d8074c116e05a506fe81eb4180e03e901f681fec070901d3838581c240f6606d5033080cec0dde023b05f68249c018207ad00dcc0fa40c9d002b832a81ca40e5606470396819140e5e0b370569822040e16070903ee80ff400550195838581c240f66) (ReplayFast.packedGroup 1 0x3a706d1060282e3c116e064b05058169407da0375020f400ae0e16070903d980a240cc2))))
def a20 : List (Nat × Nat) := [(21,0x5f81fa0f807803901920b0054829814008b04401c40d0061027810005e018), (43,0xfd074822c0e204e), (49,0xa4032011606802c015c0a004d), (87,0x2920fd07803901c00c806082c011608003881a00bc058), (118,0x14409e04e021810804d024811c08a00f), (135,0x148070034419e08b03c81a00a004f), (140,0x1fa0e90738344116071), (147,0x1fe0fd04581e4072029), (150,0x1e20e9054822c0e204e), (153,0xee058029811602e), (159,0x3fc1f00ee070037c15008b04001f80de06a03401900ae0500270104070030), (166,0xff068031811604e), (168,0x14107f837c19e08003081600a0041), (188,0xff06f833c18008003081600a004101e00e0060020), (190,0x2c00ff077034011608003c814009c020), (202,0x2e20fd07483601a20a804581c4080030), (220,0xfd06082f4116034), (233,0x1fa0f007483801820b005502a414008c045821810808003881a00c2058028013c09a040018006401c008)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x90330800040cbe01df002b80cec0e2e0715038981c2c0e1206b1035b81b640dae06d5051a8282c0c92064d045b80da413a100e780048198404d20001032f81bbc00ae01df001580aa4020a0441021b8110c0eba002d015980aac054e033b032a81ca40e5606470396819140e5e0b37056981c2c0e1201190281803a404aa025304dc808f4045a07df010b808740cba087b03dd8272c1106087702168221401ce0873044382bb40cce086f043f807ac03da018d06858220403e201ff83988005a03e30655039481cac0c8e072d032281cbc166e0ad3044081c2c0e12065306388368a03db071703898192c0e7a077f028780d7c071a064f01f680fdc0ca600d38069804ba03d700090330800040cbe01df037780acc0676025501348015c005602a900828140c005a02ab038b81c4c0e16070903238344c06f2037d0505806360d26027703c982e3a023302b3032f8077c0caa072903958191c0e5a0645039782cdc15a6070b038481924022a013500728037401ae0665044081ecc0c9e023b066a801a6147e07d88016c00240cc2026900008197c0dde005700ef800ac05520105015980cec0e26070b038481c640cb2002d03ef8117414fa025303ec8115c04760443045b803a40269002d839482b4c0012066100008197c03be033b015981bbc0e12070b0015809a400ae02a900828043c0f760d5d0441819640e26071903238026408aa04590298814340a2a0443021b810ac0882064b036b8039c0c920d130016801a201cf00090330809a40002065f03778015c03be002b015480414056602a7019d819540e52072b032381cb40c8a072f059b82b4c0e160709027b803a415d2018d012a80f94137208b7011f808f4045a065d040b82bcc110a087b02ad8221c10ee048f0333821cc10de0aed043f8039c0ca60da300708038c018e088103cb80d4c1ac900e7838581c24116e074102d281eac0b36041302c5401a60e160647039481c240e560c4f034b819540e5a0645039782cdc15a60649008a8039c01ca00dd0065822040f660797039880d641162014f046a8381a005b06d700048198404d20001032f81bbc00ae01df001580aa4020a033b032a81ca40e5606470396819140e5e0b37056981c2c0e12068b0034813dc0c92011500738039401ba002d044081ecc1126073105eb401a60a6200090330809a40002065f03778015c03be002b015480414056602a7019d81c5c0e2a070b03848191c0a120ae900748063404aa09b9058a822dc047e065d040b8193415e6055b039c8276c092a09d102d2815fc0eea036901b6801a40766064e8087c19640e260719025e80c0a020b070903858191c0c820bbb039581c4c0e520719032b83734193601730434835c41c92014b03dd81964097a04588015c00240cc20001032f8077c00ae06ef013481c240e160647032082eec0e560729038c814d40232002b032b8142c1936010501548043c1ae20e49065d81eec097a00988082c1c9c0e260709038b81c2c0232053500048198404d2002b028581d7c141606d7039481cac0c8e0657064d800040cbe01df002b80cec0dde064105dd81c540e320d3b008e82f4c0f06064d01d481964116e0397004c81004097a065303dd82c1c04c60d708015c14d40e4e00570004819840002065f019d81bbc04d20717038981c2c0e12074b032c800ac1a76011d05e98193407520dbd050580da41c61002b83a58196408720119029a800240cc20001032f8077c00ae033b0377809a40e160709032380a9c05ee02b3001581934020a02eb00ca8140403a606db036982a2c031a025504dc8085c116e023f032e81eec15e607ef04f08276c15d205a5028f82e4c13bd01d3832681c9c0e4a0717038a81c2c0e1207b3056f81944059a08b702d28274406da0a9a80cac1bbc0c9206d9008a40416005602b301958111c0e4a00570004819840002065f019d8038c016a0649036c80652016b070b038481ecc0c9a0727039280cec07ba0adf046e8194418b60401005a820e40cc9002b815981c9400ae00090330800040cbe033b0082800ac01c700dd00638038c0c91002b80828074c0daa02a10223804640e4e0725002b81c2c0e120195001580f74116601ec8082c074c0daa02a1008c814d40e4e0725002b800240cc20001032f80cec0dde0269038581c24022a05010082822cc06da01eb00f6c237407260df50661407ae0e12065f019d81bbc0daa0115045980a84056602f700ef81c2c0c8e06d306948063404aa09b9045b808fc0cba05a5057982e1203a706d5015980a9c0e960659021c804640a6a07250004819840002065f00ef8015c067606ef013481c2c0e12065305fc81b4c0f2e018d012a80f94116e023d009a8140401c60b9300e9804ba03bf0ca501028190a03a7070b0384822dc0c8e0af3032f81b4c056602f7033082a2c04aa09b9017580ba40fbe02170107808fc0cba056103dd82db413a6059702a48193c15d2076b05ef4038e0cbe06d3032a81ca40e5606470396819140e5e0b37056981c2c0e1200e3007082204194a0c5704dc81f2a026b0649009380452020b005700008197c00120661019d80acc005606d30021826e40cba06ef012a808fc0e1607090134814d40daa018d045b816940e4e074b032c806f40d3a0289017b804640c8e050105798041407ba041705c240416053e06590082804d20087070b03848191c0085018d832f80cec0dde0655039481cac0c8e072d032281cbc166e0ad3011d808a40ef20124809ac191c15e601348082c1c9c0e4203e9008280fb40c9e0b4b0325404d60b4a06d3015080aac05ee02a7032c81c9c0e4a0661038481c2c0c8e064105dd819540e52072b0396819140e5e0b370569823141812042703288316c018e0b3d009a821a4008e068d044e8342c0cda088100c6832940fbe021701748162c0a9207ba8015c015c0d3a06d5019581d2c0cb20447029a81c9c0e4207250004819840002065f019d81bbc04d20717038981c2c0e12064703d9806540a02002b06858081403a5) (ReplayFast.packedGroup 2 0x2050101811ec0a92054701748042601b2064e8070c1c2c0e120741039c8194c03e207c900708042402610205838581c240cbe01df019d83014116e06ef039581c5c0e2a0729032381eac04060d0b01aa82c54196e064d02008299a04070655039481cac0c8e072d032281cbc166e0ad3044081cc403e10201838b81c54195101eb858f83672031b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x647027b814040e22050300748095404a609b9011e808b40fbe0217010e8197410f607bb04418126410ee088504398221c15da06670437821fc03d601ed0349803840f56) (ReplayFast.packedGroup 0 0x70c1ca40e5a))))
def a21 : List (Nat × Nat) := [(21,0xfd0748344116071), (22,0x2e20fd074822c0e204c), (33,0xfd060822c0f2059), (52,0x2c00e006a021810808003081780b004d), (90,0xbf03f41a20a904581e40e2061027810007202e), (105,0x14006002000f204101e00d4060020), (112,0x57d0bc05802800fd07c03a41c00da06803241880a904f022c10c08404001e40e206803081600a004f0268108060022), (113,0x2c00e0064828011608003c813c082039), (115,0x5c41fa0e9062822c0e2030), (130,0x14807e834019008b03401600a004f), (132,0xb404581e4072019), (135,0x1fa0d5068032411604c), (140,0x2e20fd070036015008b04402000f2068028013c09a030), (154,0x5c41fe0fd054022c10007903401840a0030), (198,0x2c00fd074822c0e2031), (202,0x17107e82a011608003881a00c2038), (233,0xfd074834415208b03c81dc08002e), (239,0x4581e40c2059), (245,0x3f41d40e607203701b00d706a8310144054), (255,0xd00608264116028), (256,0xff058029811602e)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1c700e4823a40263067704344031e0cc60335032a81ca40e5606470396819140e5e0b37056981c2c0e120725035c81c840e4e074b03a781d1c0cb2065f032d809c403be021b01f2829f40fb20a8b0368808cc047607b3044081974116e08d503288031c0c9200cb01694031e0caa072903958191c0e5a0645039782cdc15a60881038581c240f660663032080f6c18fe07ad05f080fac0fce07ba804fc00ac055202b3017b800240cc20001033180cd404d20655039481cac0c8e072d032281cbc166e0ad3038581c240cae0c9b037680034018e0a97009881c940e42017f004f81f1c0e920745032f819641b26021b00318064c1516065d044081ecc093a0cd503c48050c0c9d00c1815d82a22013f072103928195c001a02a9039481c2c0e12072b03238326c02ea0173015980bdc0c820bbb032a81cb40c8a072f059b82b4c0e320dcd0724835c402ba01570434819640f76065d00a581d34106e065f025f8027c0fb20a8b0440808ec047e07b301ed81274116e0357066a81e2408e6064f032881254018207ee80bfc04c40e4e072500048198404d200c704bc82a5c0cae000d001580aa40dda0729038581c240e560647064d805d402e602f700008198c066a064105dd819540e5a0645039782cdc15a60759013a8146c0a16051903a681d140ec60769032f8196c1442013306e681b5410d2098b033982c540da606d103d98220414e60835032780d34028702bb047f82ab40ca1013180048198404d200c704bc82a5c005602a9039481c2c0e12072b03238195c193606ed0006805cc05660001033180cd40c820bbb038981c64025a0659006b801fc0a16015903b181da40156051906e6835c40e7a086903dd804cc02960673036a81164162a04b5025f81ad40cbe019304bf81eaa025b0729038581c240e560647032b8326c02ea017307248018c0286065d0627807640162065f03ed825fc01d100c78004819840cae000d037681ca40e16070903958191c1936002b0154809a40a6a05310297838bc1c92007f806b838d20057070b0384800ac00fe06ed008081e5200ff012d0063819240db2070b03848191c1a26002b0297814dc1c620531029a800240cc20001033180cd404d2064105dd81c540e320299014480a140f8e0e2f0234822dc09f20437021e838e40f5606b500be80974025e09c1034a801fc11d608688097c1c4c0e320457032c404b6018e002b0298814dc0a6a00010331809c404e600d7071c404060a5e0531029a81c540e26070b038481c640dd206eb03e3811a40cb20437022b4039e0c92070b038481d7c12fa00e584818331a018f002b0297814c40a6e071703898031c0dae06d50325804cc06d2038e8063c00240cc2026900158140c0cae000d009681ba40e52070b038481cac0c8e0c9b0298814d409f60e350724805fc0002066300ac814bc0a6e0335038b81c540532028906de80a0c0c9a039701b7822dc1bd607ab0200819440d6a06530063801ca005700090330800040cc60335013481c2c0e12002b039381adc0f020055037781ba40f8a00ab006b8142401b3073d039c8192c0f920daf001782af201af0659038981c640eba005783ac8115a00ab0663048880684009b073f0325400ae0012066100008198c066a0269038b81c4c0e160709001581ae40d5e06b3037681bbc0dd206eb03ca81f141bf6033f06558190c057207cb00fe824540f2e0095055e836bc04ea064b06f880e3c071a064f03af825f406c201010003c001c005b00d903e7400ae0012066100008198c066a0269038b81c540e26070b0384824440342064b001580a4c157a06d9036a819240c9a03a9009980e5c0ed2036901b78100416160391033281d64082602830285825bc0f8d002b80048198404d20001033180cd41222064b00d081c5c0e2a0713039781ca40e320271013a801340cb2038f03af80da406ee002b022a838ac0f6e0cfd039a81322005700090330800040cc60335013481d140e96065b0285834ec0ec601328000c00240cc20269038b81c540e26070b038481c640002065f037780cec00ae01df0015800b400aa00d7069d804740c9a03a9014181ce41bd60399045b80e5c0ca2036902008282c0ca60bd30063820cc0cb20b93013d8098416c100d7802a800b4005600090330800040cbe01df002b80cec0dde0269038b81c540e1607090281814dc0a62052f027d804141c6a017f01318063400ca0299014480a0c1b7a064d01cb822dc06de036502008102c01d2065105578194a00cb033b038b81c4c0e160709013b806f41be2065306b381b4c13fa012e802ac00b4005600570004819840002065f019d81bbc04d2072b038981c2c0e120729038c8191c0c920d13036c8039401ce0659053682b5c08aa045703ef81d7415fa00d7022180974026205370297822fc0f560e31035a81a7411360065034580154007f003f0627404c60e160709038981c64005600e7032c819240db2002d00008197c0dde0009033080cec04d20a6d056b8115c0eba0afd022a81f7c01ae0261002b81c5c1a76011d03c1814240c9a03a9045b81da41c620127060a81cec172606528073c0394005a00570004819840002065f019d809a40e160709013b809e40c9608bf029b81cdc00d100e5832481b64005a00570004819840002065f019d81bbc04d20293014c814dc0a5e0a168070c09b404fe0298806ec1c5c05260bd3013c8290c0c9500d78016800ac0012066100008197c03be0057019d81bbc04d20655039481cac0c8e072d032281cbc166e0ad3038581c2404a60a8b035a81b440f660881038781eac0a6e073b0034c34ec0f91002d8015800240cc20001032f8077c00ae033b0377809a40caa072903958191c0e5a0645039782cdc15a6070b038480acc0552010500168063401c20649008a804d401ba00d70072819940f66064f0440808ec181a00688070c0acc031a00e70016800240cc2026900008197c0dde005700ef800ac05520105017b80a9c06760ad3032a819140e56070b038481cbc01c1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xe19015781c2c187e0c3b065c80ae40f160347067082d94028e0cff006b823ca01970661019a80bdc0c92077b032781b64053a02b3015781c240e160647032082eec0caa0729039581cb40c8a072f059b82b4c0cbe03e5035a81b4c0da207b3044080b4c0e1e0c0d006581eac0f760797039d808640572090f046a81f240fb207cb00ea8074403ae) (ReplayFast.packedGroup 1 0xa1c1ca40e5606470396819140e5e0b370569822041bf60537038480cd405ee064903bd8193c17b608bb025681c3c0e66))))
def a22 : List (Nat × Nat) := [(0,0x7e83a4116071), (3,0x5a02600f207402c01540780350120080032008), (21,0xb803a4116071), (22,0x5a02600f207402c00f006a0240100064028008), (31,0xa204f027010c08401780a404e004), (38,0x6082c411602c), (42,0x17007e03c016208b04001c40d0050), (43,0x7483941a00cd065031011804c), (50,0xa003f41e20ec058022c0f2071036818409a030), (52,0x17007802b810c08404001c40d004f), (63,0x1d80e9068032011604c), (79,0x748320116071), (96,0x17807c02000fa079034016006e035), (99,0x2f816009403f01a20c904581e40e2068), (101,0x5c41f00e0068032415008b03e81c40d0058), (107,0xe9072834011604c), (108,0xb803c01c20d005882a411608604202000e2068), (110,0x5c01e00bc052022c100071034014009a030), (112,0x17004001c40d6068028013c09a030), (114,0x7202d41580a80528218108029), (115,0xe905602a014a08b), (128,0x1e20e9064822c0e2051), (150,0xb005201a00c8054822c10007d03401600a004d), (151,0xec068031011604c), (152,0xad0086042011402a006), (161,0x17107c03a41c20d6068032415008b03e81e40e20680308160084018)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := ReplayFast.packedGroup 1 0x28c01440e6e036280a1c00240cc2026900008198c0056009f018c80acc053a00c70065819540285
def a23 : List (Nat × Nat) := [(40,0x4a01620af054022c0d003801800a4010005), (161,0x74835815008b03881840b0018)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val) < 1831 ∧ newAt (outRef (0+i.val)) = (0+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val) < 1831 ∧ newAt (outRef (64+i.val)) = (64+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val) < 1831 ∧ newAt (outRef (128+i.val)) = (128+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val) < 1831 ∧ newAt (outRef (192+i.val)) = (192+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val) < 1831 ∧ newAt (outRef (256+i.val)) = (256+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val) < 1831 ∧ newAt (outRef (320+i.val)) = (320+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 17, outRef (384+i.val) < 1831 ∧ newAt (outRef (384+i.val)) = (384+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeEq (i : Nat) (hi : i < 401) : outRef (i) < 1831 ∧ newAt (outRef (i)) = (i) := by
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
  · by_cases hp3_5 : i < 320
    · by_cases hp3_4 : i < 256
      · have h := routePg3 ⟨i-192,by omega⟩
        rw [show 192+(i-192)=i by omega] at h
        exact h
      · have h := routePg4 ⟨i-256,by omega⟩
        rw [show 256+(i-256)=i by omega] at h
        exact h
    · by_cases hp5_6 : i < 384
      · have h := routePg5 ⟨i-320,by omega⟩
        rw [show 320+(i-320)=i by omega] at h
        exact h
      · have h := routePg6 ⟨i-384,by omega⟩
        rw [show 384+(i-384)=i by omega] at h
        exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val) < 401 → wantedMask (newAt (0+i.val)) = get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val) < 401 → wantedMask (newAt (64+i.val)) = get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val) < 401 → wantedMask (newAt (128+i.val)) = get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val) < 401 → wantedMask (newAt (192+i.val)) = get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val) < 401 → wantedMask (newAt (256+i.val)) = get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val) < 401 → wantedMask (newAt (320+i.val)) = get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val) < 401 → wantedMask (newAt (384+i.val)) = get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val) < 401 → wantedMask (newAt (448+i.val)) = get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val) < 401 → wantedMask (newAt (512+i.val)) = get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val) < 401 → wantedMask (newAt (576+i.val)) = get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val) < 401 → wantedMask (newAt (640+i.val)) = get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val) < 401 → wantedMask (newAt (704+i.val)) = get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val) < 401 → wantedMask (newAt (768+i.val)) = get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val) < 401 → wantedMask (newAt (832+i.val)) = get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val) < 401 → wantedMask (newAt (896+i.val)) = get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val) < 401 → wantedMask (newAt (960+i.val)) = get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val) < 401 → wantedMask (newAt (1024+i.val)) = get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val) < 401 → wantedMask (newAt (1088+i.val)) = get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val) < 401 → wantedMask (newAt (1152+i.val)) = get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val) < 401 → wantedMask (newAt (1216+i.val)) = get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val) < 401 → wantedMask (newAt (1280+i.val)) = get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val) < 401 → wantedMask (newAt (1344+i.val)) = get4 s24 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val) < 401 → wantedMask (newAt (1408+i.val)) = get4 s24 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val) < 401 → wantedMask (newAt (1472+i.val)) = get4 s24 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val) < 401 → wantedMask (newAt (1536+i.val)) = get4 s24 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val) < 401 → wantedMask (newAt (1600+i.val)) = get4 s24 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val) < 401 → wantedMask (newAt (1664+i.val)) = get4 s24 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val) < 401 → wantedMask (newAt (1728+i.val)) = get4 s24 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 39, newAt (1792+i.val) < 401 → wantedMask (newAt (1792+i.val)) = get4 s24 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i < 1831) : newAt (i) < 401 → wantedMask (newAt (i)) = get4 s24 (i) := by
  by_cases hp0_14 : i < 896
  · by_cases hp0_7 : i < 448
    · by_cases hp0_3 : i < 192
      · by_cases hp0_1 : i < 64
        · have h := newPg0 ⟨i-0,by omega⟩
          rw [show 0+(i-0)=i by omega] at h
          exact h
        · by_cases hp1_2 : i < 128
          · have h := newPg1 ⟨i-64,by omega⟩
            rw [show 64+(i-64)=i by omega] at h
            exact h
          · have h := newPg2 ⟨i-128,by omega⟩
            rw [show 128+(i-128)=i by omega] at h
            exact h
      · by_cases hp3_5 : i < 320
        · by_cases hp3_4 : i < 256
          · have h := newPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · have h := newPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
        · by_cases hp5_6 : i < 384
          · have h := newPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
          · have h := newPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
    · by_cases hp7_10 : i < 640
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
          · have h := newPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
  · by_cases hp14_21 : i < 1344
    · by_cases hp14_17 : i < 1088
      · by_cases hp14_15 : i < 960
        · have h := newPg14 ⟨i-896,by omega⟩
          rw [show 896+(i-896)=i by omega] at h
          exact h
        · by_cases hp15_16 : i < 1024
          · have h := newPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · have h := newPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
      · by_cases hp17_19 : i < 1216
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
          · have h := newPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
    · by_cases hp21_25 : i < 1600
      · by_cases hp21_23 : i < 1472
        · by_cases hp21_22 : i < 1408
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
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
          · have h := newPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
end C6SharedPacket
open Replay ReplayFast C6SharedPacket
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi
  by_cases he : i < 5917
  · exact h i he
  · have good := allReplay (seedInit f h)
    have q : i-5917 < 401 := by omega
    have rr := routeEq (i-5917) q
    have ne := newEq _ rr.1 (by rw [rr.2]; exact q)
    rw [rr.2] at ne
    change Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue) (i))
    rw [show i = 5917+(i-5917) by omega]
    change Replay.Sat f (wantedMask (i-5917))
    rw [ne]
    exact good _
