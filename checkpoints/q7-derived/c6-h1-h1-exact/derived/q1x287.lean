import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2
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
  let v : Nat := (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x2de84651d7444723509cf116c8c30a245d40a6460c0b642e20b7858609741e71efc1e51ef014415e014a063818a0634188184411b1820119118c13504dc20504fc17a05f417b05dc0cf042c1d90b502cd041c1d609800a50288250092809f07381ca066418f061017f026009503fc0fc else 0x23ac7731ded1a51ddc77946912ce123520a123048b495919b481d2086d89b5a6d35b426cb1b106c09aeb6b38e421f38c991f205dc1874b8c185847e311446f35804740004e1511e0c3f35542a82d5022b2c64230099c1f532481f332301f13221ac90578b0d0584198065cb372e10122) else (if page < 3 then 0x40f10344c893233fa4feb3fbdb713d4cf503d312eb4ec4f2e3cb4f2f3cc5b703964e564a592994eb1bbc3714e2c38ace3849b8e3649b13c16eed1e335d4d774848d7a4854be33154c54316d1ad315cc564e113996dbd28128e0a3628d0a3227d525e27dc9f849849f44b449f64bec8e8 else 0x3cf4f3739756b662456ab5ae58945ab18c95ad0dfc3824dfe61e966261e0d4634d8d3334d0c7f62d58b062b0c2d3098c2930a187e61d9871290168f5e616915a5d78e26d88a71c887245afc4251099612561964d5629608560d660593965e593d64a585560e56915a256595916f19b73)) else (if page < 6 then (if page < 5 then 0x69bd3b769a93a267258a76711a5762a58a8671da606815a08691d80b60413035f917ea5f8d9e94b852dc4b817ad5eb1a0b5b296c466f16c75b059b65b259f75b099b95b159fe490924647f520047f91ff672d9cd462518d462d9a064617fe638d7b43fecffe3fe8ff95d9cf393cf8f38 else 0x35f4c9e3170b912d1ca6c27e88ee1df8572123c30709dc1a453454cf693da506949a7e69fda546a01a8e53194c553114c353094a1527d4a06915a7769199476525466518946368d5a6b6a259226491417505140f504941150418ee63b58f4698da0269d98d563618d4636d8d769698d9) else (if page < 7 then 0x33c0ce332b0b072c14b022bf4ae12adcaa926a09a3267c99b2654936249089e226c897223087a20b881c1f9c71b1c607131c246eb1a8869319b041c106441510203fe0f843a90e643700d754cc51d946d511943d508d3e54f5d3c54ed13a04e393724ca13144bc129c48611af3a14e3b else 0x76c1d807401cd072010d04240fe03e80a1025c09107b412002edc1e7069c0a51dd450512543150bd3fa4fd93f24d293444cf53394ccd23948d523148ad22147e51f647c91e847811d34615183460117745c116737d8df337b8dea3790dda3734dc136e0d243484d1c345cd113414cf9))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x5d21869655186564d5864618985e617172d5b956dd5b716f85769558547d2be4e2d42d50a142732713c2326d3c04ef939d4e60b444e153832bfcaf94f0caf84e7939b2bdd38a4e187d24bf12f84b492cd17192d63f70f151720b461700b3e02f4b3a02f0b382a70a8e2a345bf16e85b8 else 0x16396fc4ba57433ca56475c056395b8186b5708b1c60cc15807bce1203785d53954a37084149a1c9c2d808b0b5540d49b53d3c9b728d5037394cf4e2f90e495d9168c54fda5e6975a8a62f58876991a61697d868696d86760f1a626965a555d0973e5cf573c64f97de63399155e9589c) else (if page < 11 then 0x6fddbf66fd5bf40a7d0301160e4d3d4557718784903d20f49233d6415acd807059583b2d5983d1e7168004457315cc972e5d0557955e0a5a298971b5c659285a1574039696ec5bf5413523149952d548f67d17355c618ef0950c2c4fbd47f5bcd67c284968428456e864ac1161749686 else 0x1e2568d5fc15c4570c4a62a14a8329d84bc12ec4ab002806300a4028009c0191678e0b3528a884bc536a4a852a04b312504de53914e5937f4bdd2f64ac000910d402f464d192509542664e8fce6448f0c53294a9707dc19705dc0c702dc087019c05700dc027005bff6ff9bfd6fe9bf9)) else (if page < 14 then (if page < 13 then 0x581569c0a748cb2d4cc4205980443a6c9d651509d52d393402d358753d49a1238c823402c937831800b552545e61d040d457dcab9236137b10ec16240ecd585ab8d7970412db0038d3e2d440d70034b4f0ae42db02e993b003c01002ac22405918f86261574380073c28847583d1cb0b else 0x5c8d7215bc02af1f60e62097172a094874962942d54360a5d5cd18565be95fe52d173352097b3684da140c24c3830c904e4ddd60b075023530d4c3b1cdca8b23c415c62584542c6caab59156402d6474215f81ec078c04d03019f2232586c3c8c2862750c4938f84821d489df1ce821c) else (if page < 15 then 0x5d10a0658f17140bc44665c390f30eb0c5f3199712353ce1843c89b15bfd0f10f342b6382103d4ee57290f4170a0f443d20eb570d5c583cf0f383735bec3d30e2c3b25c983892c5d8583c4ce315234e400ac98366a042ab5fe043d124d6ad58d948e29249fe274125a53756835cc172f else (if page < 16 then 0x26f09be2920d40292d68a5a24caf39e4d4137801df1b7033104508a609a026c5c2d2c800f540606980334b18a6d4dd1457011d37559fc1ee5be4dfb59f475e5ba834d43bd71f5c809325a04a4a172d678351d63d5bc8e042e140aa2f7c76509450e25a2d8955bf9736055d6e643d02f0 else 0x7088dad2c68b3f5008d7136b8dac3110e253904e1630ad44f439917232ac1a7489570038357241b6846b00b8b504e5c2f75c4c2d20b849b222c92010d8963e)))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 25 then (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x11c02bc046008a01100218042008000f401d803a007200e001b8036006a00d00198032006200c0016802c005600a80148028004e00980128024004600880108020003e007800e801c0036006800c8018002e005800a8014002600480088010001e0038006800c001600280048008000e00180018004805e else (if page < 2 then 0x2200438086010a020c0410081010001fc03f007d00f801ec03d007900f001dc03b007500e801cc039007100e001bc037006d00d801ac035006900d0019c033006500c8018c031006100c0017c02f005d00b8016c02d005900b0015c02b005500a8014c029005100a0013c027004d0098012c024810d8090 else 0x3ac07480e801ce039807080de01b8036c06d00d901b0035c06b00d501a8034c06900cd0198030005f80be017a02f005d80ba017202e005b80b6016a02d005980b2016202c005780ae015a02b005580aa015202a005380a60148028404e809c0134025c049809201220240047808e011a0230045808a0112)) else (if page < 4 then 0x5480a88150029e05380a6814c029605240a40147028605080a08140027c04f409e013a027204e009a0133026404c40948128024e048008f811d022e045808a8114022604480888110021c04340850109020a0410081813d820203f807d00f901f003dc07b00f501e803cc07900f101e003bc07700ed01d8 else (if page < 5 then 0x77c0ef01dd03b607600ea01d303a407400e681cc0390071c0e301c50388070c0e101c1038006fc0df01bd037806ec0dd01b9037006dc0da81b4036606c80d881a80293069c01ac1a5005f06140bb017502e805c80b80167008705980b2816402c605880af815d02b605680ac815802ae05580aa815402a6 else 0x91411e0239047008dc11b0235046808c8118822f045c08b01150228044e08981128224044608881108220043e087810e821c0436086810c8218042e085410a021304200838106820c041608281048208040e081810202030404080410001ff03ee07d80f781ee03da07b00f581e903c607880f081e00081))) else (if page < 9 then (if page < 7 then 0xad415a02b205620ac0157803a855a0ab015582a7054c0a9415202a305440a84150029f053c0a7414e029b05340a6014b8296052a0a50149829205220a3c147028d05180a201438286050a0a10141828205020a0013f827e04fa09f013d827a04f209e000cc26c04d609a012f025c04aa094c1290251049c else (if page < 8 then 0x10c0217842e085810ac2150429084610882108420083e1050206040b080a100c1ff83f807ee0f801e683c007620ec01d783ae07480e701c5038907100e1c1b9036106c00d441a58349066a0c2418402f505e20bc017402e305c20b6c16a801385a40b3c16582bf057c0af415e02bb05740ae415c02b7056c else 0x12482488490091c120c241048108fe11f423e047b08f411dc23b047208e211b0014c46a08d211a0233046208c2118022f845e08ba00c222d045908b01154229845208a2113c227044d0898112c2250449088c111422204430884110421f043d087810ec21d0439087010dc21b0435001310d021984320862)) else (if page < 10 then 0x15e82bc85770aec15d42ba05730ad015702ad855a0ab2148827b84e809aa130826084c0097e12f825e84bc097612e825c84b8096e12d825a84b4096612c825884b0095e12b825684ac095612a825484a8094e129825284a40946128825084a0093e127824e849c0936126824c8498092e125800fc4940926 else (if page < 11 then 0x17082e085c00b7e16ec2dd05b80b6a16d02d985b10b6016bc2d705ad0b5816ac2d505a90b50169c2d305a50b48168c2d105a10b40167c2cf059d0b38166c2cd05990b30165c2cb05950b28164c2c905910b20163c2c7058d0b18162c2c505890b10161c2c285840b0616082c085800afe15f82be857c0af6 else 0x18a831386260c4a188831086200c3e187830b860f0c14180830086000bfc17e82fc85f80bee17d82fa85f40be617c82f885f00bde17b82f685ec0bd617a82f485e70bcc17942f205e30bc417842ed85da0bb217602eb85d60baa174c2e905d10ba0173c2e705cd0b98172c2e505c80b8e17182e285c40b86)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x1ce039b87360e6a1cd0399803c8e641cc4398072f0e5c1cb4396072a0e521ca039387250e4201a6390071f0e3c1c5438206fd0df81be437c06dc0db41b5036986cf0d981b2036106b50d661ac835286830d0019f033b86750ce819c8338865d0ca0193832406460c8a1910321063a0c6c18cc31906310c60 else (if page < 14 then 0x1e2c3c507890f101e1c3c307850f081e0c3c107810f001dfc3be877c0ef41dd43ba076f0edc1db43b6076b0ed41da43b407670ecc1d903b187620ec21d803ae075b0eb41d643ac07570eac1d543aa07530ea41d443a8074f0e981d2c3a507490e8c1d103a187420e821d0039f873e0e7a1cf039d873a0e72 else 0x220c438802c90d42138426884a107820a8412081f10242044407880e0fd61fa43f307d30fa41f443e807cf0f921ee83dc87b80f6a1ec83d887b00f5e1eb83d687ac0f561ea83d487a80f4e1e983d287a40f461e883d0879f0f3c1e743ce079b0f341e643cb07950f281e4c3c907910f201e3c3c7078d0f18)) else (if page < 16 then 0x23c447808ef11d4238c47108e111c0237c46f08dd11b8236c46d08d911b0235c46a88d311a4234446808cf119c233446608cb1194232446408c7118c231446108c1118022fc45f08bd117822ec45d08b9117022dc45b08b4116622c845888b0115e22b845688ac1156229845288a4114622884508896110a else (if page < 17 then 0x27c44f809eb13d427a44f309e313c4277c4ef09dc13b627584ea89d413a627484e809cd1398272c4e509c91390271c4e309c51388270c4e109c1138026f84de8021937426e04db89b5136426c44d809af135c26b44d609ab134e2690027498e131426204c3898412b825604ab09481246244448489041204 else 0x291c5230a451488290c5208a3f147428e451b8a35146628c45178a2e145a28b05158a2a145228a05138a26144a28905118a221442288050f8a1e143a287050d0a191430285c50b0a151428284c5090a0d1418282c5050a091410281c5028a04140628085008a00003527fc4ff09fd13f827ec4fc89f313e4))) else (if page < 21 then (if page < 19 then 0x2c6058b8b16162a2c505898b1216222c405878b0e16182c2c5850aff15f22be057b8aba15722aac54e0a8e151a2a305458a8a15122a205438a86150a2a105418a8215022a0053f8a7e14fa29f053d8a7a14f229e053b8a7614ea29d05398a7214e229c05378a6e14c429845300a5e14b8296852c8a491490 else (if page < 20 then 0x2d745ae0b5b16b42d645ac003b80cb01c60824b5516a62d485a8802d96a02d3c5a70b4d16982d2c5a50b4916902d185a28b4416862d085a08b40167e2cf859d0b38166a2cd05998b3216622cc05970b2d16582cac5950b2916502c9c5930b2516482c8c5910b211640034258f8b1e163a008a58e0b1b1634 else 0x30d861a8c34186630c86188c30185e30b802b4c2c185630a86138c25184430846100c0c181230146018c0017fe2f905ee8bc617882f085da8bb2174c2e945d20ba217402e405c78b8e171a2e1c5c28b7816ee2dd85ba8b7416e62dc85b80b6b16d42da45b40b6716cc2d945b20b6316c42d845b00b5f16bc)) else (if page < 23 then (if page < 22 then 0x32186428c84190632081cdcc7d18f831ec63d0c7918f031dc63b0c7518e831cc6390c7118e031bc6370c6d18d631a86348c6818ce31986328c6418c63188630800a98c0317862e8c5a18a231406278c4e189a31306258c4a18923120623813b806f310c621001180bd3104006cc3d187830ec61d0c38186e else 0x352c6a50d491a90351c6a28d441a8635080014d411a8034fc69f0d3d1a7834ec69d0d391a7034dc69a8d301a5e34b86968d2c1a5634a86948d281a4e0a8e6900d1b1a20342c6848d071a0833f867e802a99f833a06670ccd199632f865e8cbb1956009200ec110993a327064d8c9a192a324c6470c8d1914) else (if page < 24 then 0x380c7010e001bfe37ec6fd0df91be0033e6f0041d9bb83764012cdd61ba837446e80dc71b5e36a8065c1129b3c366c6c78d8e1afc35e46b90d711ae035bc6b70d6d1ad835ac6b50d691ad0359c6b30d651ac8358c6b08d5f1abc35746ae000e9ab635686ac8d581aae35506a98d521aa235406a70d4d1a98 else 0x39887300e5a1cb0395c72a8e531ca0393c7270e4d1c98392c7250e491c90391c7230e451c88390c7200e3f1c7c38f471e0e3a1c7238cc7190e311c6038bc7170e2d1c50389c7130e231c42386c70c8e181c2e384c7090e111c20383c7070e0d077338307058e0a02ad38207038e061c0a04de02241279c08))))) else (if page < 37 then (if page < 31 then (if page < 28 then (if page < 26 then 0x3c547898f121e223c407878f0e1e1a3c307858f0a1e123c207838f051e083c0c7810f011dfe3be877c8ef81dea3b947720ed91d663a6c74c8e981d2e3a5874a8e931d243a447480e8f1d1c3a347458e8a1d123a207438e861d0839e4024408e883939dc73b0e751ce839c87388e681cce39987328e641cc6 else (if page < 27 then 0x3f247e38fc61f8a3f0c7df0fbd1f783eec7dd0fb61f423e787ca8f761eea3dd07b90f661ec83d887b08f601ebc3d747ad0f591eb03d5c7ab0f541ea43d447a78f4e1e943d247a40f471e8c3d147a20f431e843d047a00f3f1e763ce87990f2b1e543ca47928f241e463c887908f201e3e3c7478d8f181e2e else 0x4098812902320444084810101d2038406c80d10192030405880a101320244040807100b201440248041007200c40148021003200440048000fff1fe83fcc7f90ff01fda3fb07f38fe61fc40a2e0134fe11fc03f7c7ef0fdc1fb43f647ec0fd71fac3f547ea0fd31fa43f447e80fcf1f9c3f347e60fcb1f94)) else (if page < 29 then 0x431086110c1217842ec85d10b9217042dc85b10b5216842cc85910b1216042bc85710ad215842ac85310a42144428484f909e213a427084c90972118422c842908320f041dc82e104e209a41308251048208e4118822903e207a40ec81d1039207040dc81a9032206240c0817902e205a40b08151029204e else (if page < 30 then 0x45508a9915222a245408a0113f227c44f489e113a225e44b8896912c225644a489411272228443c887110d2218442c885110821f843dc87b10f5000343c887810ee21da43b087590ea21d243a087390e621ca439087110e121c0437486e0000a1a6434886890cf219c433486610ca2192432086390c6218a else 0x497092d925a24b249549289250249e4938926924c2494492492412472488490091f80e9a448486c90d1214240a48109019201022347688ec91d823ae47588e591ca239247208e391c6236e46d88da91b4236646c88d891b0235c469c8d3119c233246608ca1193232446448c7918e2318461c8b9116a22aa))) else (if page < 34 then (if page < 32 then 0x4b6496b12d325a44b4096792cd25984b2c96512c8258c4b1496212c225824b0095f92be257a4af095d92ba25704adc95a92b425664ac895892b0255c4ab495612ab25544aa495412a7254c4a9495212a325444a84950129f253c4a74947128d25184a2c945128924ec49d493a126924d0499c933126524c8 else (if page < 33 then 0x4db89b5136926d04d949b1935f26bc4d749ae135b26b44d649ac135726ac4d549aa135326a44d449a8134f269c4d2c9a49347268c4d089a0932f265c4cac995132926404c7c98f131d262e4c5898a930b26144c24984130225fe4bf097d12f825ee4bd897a92f425e24ba402952e425c64b88001d2db25b4 else 0x4f409e793ce27904f1c9e313c327844f009df13bd27784eec9dd13b927704ed89da93af27564ea89d493a8274e4e789ce939b27344e60007d396272a4e509c9139127204e3c9c6938c27164e289c49388270c4e149c1938227024e009bf937e26f84dec9bd137926f04ddc9bb010ea6ea04ba9ba0423a6e6)) else (if page < 35 then 0x5150a29944e2898512c0aad44728865108a1d9439287050d8a1a9434285a50a0a139426284a5090a1114212840507ca0f141a28325060a0b141528265038a06940c28165028a049408280e5018a02940428065008a00940027fe4ff89fe93f7006700c69f793ee00b94fa09f393e627c24f7c9ef13dd27a6 else (if page < 36 then 0x52a0a5394a6294a5290a4f149d2938526ca4d14992930525ca4b14952928524ca4914912920523ca47148d2918522ca4514892910521ca4314852908520ca411481290051fca3f147d00b751f0a3d947828e851b8a36146a28d0519c09c546128c002caa2f945e28ba5170a2d945a28b25160a2b945628aa else 0x53d8a7a94f429e653c8a7894f029de53b8a7694ec29d653a8a7494e829ce5398a7294e429c65388a7094e029be5374a6e14db29b45364a6c14d729ac5354a6a14cd29965328a6494c729825300a5f94be297a52f0a5d94ba297252e0a5b94b6296a010aa5a14b3296452c4a5814af295c52b4a5614ab2952)))) else (if page < 43 then (if page < 40 then (if page < 38 then 0x554caa8154f2a965528aa415452a825500a9f953e2a7a54f0a9d953a2a7254e0a9b95362a6a54d0a96952c2a5654a8a9495282a4e5498a9295242a465488a9095202a3e5478a8e951c2a365464a8b15122a225440a87150b2a0e5418a8295042a065408a80950029fe53f8a7e94fc29f653e8a7c94f829ee else (if page < 39 then 0x5794af215e22bc2576caed15d92bae5750ae815cf2b9c5730ae495c52b885708ae095c02b7e56f8ade95bc2b7656e8adc95b82b6e5664acc15952b1c5634ac6158b2b0e5608ac095802afe55f8abe957c2af655e8abc95782aee55d8aba95742ae655b0ab295642ac65588ab0955f2ab25560aab95562aa8 else 0x5a1002cd6832d045a04b40167f2cfc59f4b3e167b2cf459e4b3c16772cec5994b2996522c92591cb2296442c865908b2096402c7e58f8b1e163b2c7458e4b1c16372c6c5890b0f16142c1e5830b05960a2c125814b0216032c045804b0015ff2bfc57f4afe15fb2bf457e4afc15f72bec57d4afa15f32bd8)) else (if page < 41 then 0x5b8cb7116e12dc05b7cb6f16dd2db85b6cb6d16d92db05b5cb6b16d52da85b4cb6916d12da05b3cb6716cd2d985b2cb6016bd2d785aecb5d16b7006d5accb5916b02d5c5ab4b5516a92d505a9cb5316a12d405a74b4e169b2d305a58b4a96922d205a38b46968c2d1600f6b45168900295a20b4396862d0a else (if page < 42 then 0xcab8f971e2e3a5c70b8d971a2e325c6002ad7172e2c5c54b8a17132e245c44b88170f004f5c38b86970c2e16006eb8517092e105c1cb8317052e085c0cb8117012e005bfcb7f16fd2df85becb7d16f92df05bdcb7b16f52de85bccb7916f12de05bbcb7716ed2dd85bacb7516e92dd05b9cb7316e52dc8 else 0x5d78bae975c2eb65d68bac97582eae5d58ba917502e9e5d38ba5974a2e925d20ba397462e8a5d1000b57432e845d040944139ae805cfcb9f173d2e785cecb9d1739026b5ce0b9b97362e6a5cd0b9997322e625cbcb97172d2e585cac0384158ae545ca404dd72800b55c9cb9317252e485c8cb9117212e40))) else (if page < 46 then (if page < 44 then 0x5f94bf017df2fbc5f74bee17db2fae5f50be997d22fa25f40be797ce2f9a5f30be597c92f6c5ed4bd997a92f505e9cbd317a52f485e8cbd117a12f405e7cbcf179d2f325e58bca97942f265e40bc7978d2f185e2cbc517892f105e1cbc317852f085e0cbb517692ed05d98bb297642ec65d88bb097602ebe else (if page < 45 then 0x615cc2b185530a8614cc29185130a0613cc27184d3098612cc2518493090611cc2318453088610cc211841308060fcc1f183d307860ecc1d1839307060dcc1b1835306860ccc191831306060bcc17182d3058605cc0b18153028604cc0918073008600cbfe97f82fee5fc8bf897f02fde5fb8bf697ec2fd6 else 0x63d4c7798e531bc6374c6e18d631a26340c6798ce3194631cc6318c53188630cc6118c1318062fcc5f18bd316e6294c50189f313c6274c4e1898312e6258c4a9892311c6234c46188b31146224c441887310c6214c3a986f30dc61b4c36186b30d461a4c34186730cc6194c32186330c46178c2e185b30b0)) else (if page < 48 then (if page < 47 then 0x65c8cb8997032de65b8cb6996c32d665a8cb4996832ba6570cad195932b0655ccab195432a0653cca6994c32966528ca31945328264f8c9e993b327464e4c9c1937326a64bcc96992c325664a8c949928324e6498c9299213240647cc8c9916322a6450c8919113220643cc87190d32166424c7c18f731ec else 0x68e8d1c1a36345668a4d131a2434466884d101a1f343c6874d0e1a1b34326860d0b1a153428684cd0919ff33e867cccf919ee33d66780cee99dc33b66768cec99d833ae6758cea99ca338c66dccd999b2336266c0cd799ae335a66b0cce999c33366668ccc9998332e6658cca999433046600cba997432e6) else (if page < 49 then 0x6facdf51be937d06f9cdf31be537c86f8cdf11be137c06f7cdef1bdd37b86f6cded1bd937b06f5cdeb1bd537a86f4cde91bd137a06f3cde71bcd37986f2cde51bc937906a28d441a87350c6a14d421a8335046a04d399a7234e069b8d329a6434c46984d2f9a5e34ba6970d2d9a5934b06958d2a9a49347a else 0x7080e0f9c1d3838706ce0c9c18382e7058e0a1c1338247044e081c0e381a7030e059c093810701ce031c053808700ce011c0138006ffcdff1bfd37f86fecdfd1bf937f06fdcdfb1bf537e86fccdf91bf137e06fbcdf71bed37d8))))))
  (v >>> (15*(i%64))) &&& 32767
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x31c0c70281c33913e41b931c0c701530a200468c702230a7f222c2230460c7013c43bd31c059508b8c7029b06d617c858b31c04c31074c700908c701628c70299c4480628c7031c0aaa31c0a040734c701524c7021885cd1518c7031c055d0810c7031c0c7031c000120085b61d8074d else 0x31c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7013dca8e31c0c7031c0c7031c0c700cacc7031c0c7013e0c7031c0c7031c0c7031c054831c08882360a8827f8c7000f853629d8c7031c080631c0c7031c040e31c0c7031c0c7031c064e31c0c7031c0602044090b31c0140) else (if page < 3 then 0x31c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c08cb31c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c702a28c7031c0c7031c0c7031c0c7031c0c7031c0c7031c064d31c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c70 else 0x31c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c701eb4c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c04c717dcc7031c0c7017a8c7031c0c7031c0c7031c0c7031c0c7031c0c70)) else (if page < 6 then (if page < 5 then 0x31c0c700344c701534c702a948ce180cc702a70c7031c0c7031c0c7031c084331c0c7031c0c7031c0aa61804c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c05e91e9058931c08450104c7031c0c7031c0c7031c0c7031c04f631c0c7031c0c70 else 0x31c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0a8d31c060822e8c7031c0c7031c0c7031c0c7031c0c7031c0c700470c7031c0c7031c0c7031c0c7031c0c70) else (if page < 7 then 0x31c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c70 else 0x31c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c70))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x31c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c70 else 0x31c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c70) else (if page < 11 then 0x31c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c70167cc7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c701b5cc7031c0c7031c0c7031c0c7031c0c7031c0c70 else 0x31c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c70)) else (if page < 14 then (if page < 13 then 0x31c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c70 else 0x31c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c70) else (if page < 15 then 0x31c0c7031c0c7031c0c701830c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7015e8c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c70 else (if page < 16 then 0x31c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c70 else 0xc702104c7031c0c7031c0c7017d464c31c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c7031c0c70)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then (0x6e02f014809f08104042011c2041010806608084032011c204101080770810404201f8202100f80460808403e01d8f027807c02000f806802c00e8f02780bc03e010007c0340168f02780bc03e010007c03400ebe01f00d805fe01b00b803ef808403e00f8403e01b007c7013805c01e008003a01a00a5d00e806c01bd807c03600bb603b00e806fb00e806c017d807c03a01b8c026007002000c80580280088c02600b0038010006402c0148c02600b0038010006402c008b202100c8026c806402a009b201900b8027201700a8026b80dc03e017dc03e017003d701b806402fb806402e00782031010804620090018008002200e00600222009002800c002200e00600222009002800c004001100700322009002800c004001100700228804401a009a201100780261008803c013100780340130e047013803c010007802800d7807c01e007bc03e00f005cf017804401f7807c02200fbc02200f003de011007802e680b403a00d9a02d0068016d00e803400b3405a011006da01d0088036d008803400b6807401a00bb402200d005e902480a401324052019004c9014804401348064022009a4032009002d20110048016900c802400f48044012007,0xdeb0dbe0d900d620d340d060cd80caa0c7c0c180bb40b500b220af60ac80a9b0a370a0909dc09ae0981095408f0088c082807fa07cc079e07720744071706e906bc068e062a05c6056204fe04d004a20475044903e503b8038b035d0330030302d602a8027a024d021f01f201c50198016b013d010f00e100b40087005a002d0000) else (0x3081740b601df20590248067c81840b2019f206102c8127c81640aa019f205902b8067c81640ae049f206102c815f881840a2011e206102881378814409e011c20510278047881840a204fe205102781278814409e04dc205d02881368213ba084de8212fa084b682129a0847e8211da0846682111a0030010004101f00f0070030bb03d80ec0377607b01d80aeec07602b00dcd80ec03e01c00dc06402600b5b81dc06e017b703b80dc04f6e037013805f88104062011e204101880a6080c4052011e204101880b6080c405a0118203101680a78810406202f820310178046080c405e0298203101780b65c0ae01f00c005e02a013003a5c0ae03700f806002f015009a580ac01e00c005a02a0120032580ac03600f006002d0150092580ac03600f006002d0120033680b405600dd603b015802f580ec05e02bec05e02b005eb01d80b4057d80b405600bec05e02d015ca42232805400e006002901300900112805401a007003001480980492805401a00700300148090011a4062029004e9014809c013a4052027012e701b80bc04fb80a404e007,0xcae0c800c520c240bf60bc80b9a0b6c0b3e0b100ae20ab40a860a580a2a09fc09ce09b809a2098c09760960094a0934091e090808a408750846081707b307840755072606f806ca069c066e0640061205e405b60588055a04f60492042e03ca03660338030a02dc02af028102540227021101ad014900e500b70089005b002d0000)) else (if page < 3 then (0x2fc0fe04001fc0f407603700fafc0fe04001fc0f406e02f00fbf81dc0de05ffe07b037817fd81ac0b603bfe07b02d80eff81ec0d603bbc8506f00f804001e40ec07403400e2f00f804001e40ec07402c00e2f00f804001e40e806802c00e3c81dc0d2059f207703a81a7f81dc0ae037f207702b80dfc81dc0ce037fe07903b80dee2141b803c010007103701b00d0030b803c010007103701b00a0030e206d0348147881bc0da051e206f03681a6de169b703b80e006f035019809c02efe06f02780bf881bc09e02ffe07103780bff81c40de04fe206f03580bf881bc0d604ffe07103781aeda169b603b00f807003681a80c804ce206d02680b7881b40ca02de206d0328137881b40d602de206d0358136d00e803801a40cc06402400a3c81a4092029e206902480a7c81c40d2029f20710348127c81a40ca029e206903280a7c81c40d2065f2071034819ec2141b0038010006102f01700b0050b0038010006102f01700b0020b0038010006102f01700a0020b0038010006102f01600a0020b0038010006102e01600a0020fe05f02b807ff817c0ae04ffe05f02d807ff81840be01ffe06102f813f0817c0ae01ffe06102f815f0817c0b601ffe06102f816f081740aa01d,0xe320dce0d6a0d3c0d0e0ce00cb20c840c6e0c0a0ba60b420b140ae60ab80a8a0a5c0a2e0a1809b40950092208f408c608b0084c081e07f007c2079407660738070a06f4069006620634060605d805aa0546051804ea04bc048e04600432040403d603c0035c02f80294023001cc019e01700142011400e600b8008a005c002e0000) else (0x3dc1720b701bdc82dc14e037f006002c41580a804800c3c41620ad048f882c415a0a9b105682a4123e20b10578247c41620af054d882bc152091f105882bc15b620af0568246f81600af055029811c02eee05f02c015e0aa05300bbb817c0af055029811c02eef05782ac14f620af053823ec415e0ab053f602f01600ad0550290059d80bc05802b415408c0167602f015a0aa0520230059d80bc05802b414808c0167502b81580ab0510228055d60bb05782afac1760ad055dd82bc15a0abe805c02c01520a605200a3a01700a90530290110028e805c02c01520a604400a3a01700b00548290110028e705b82bc14fce0b7054829edc15e0a9053f0030014209e04e02400414209d04c82478414209f04cd0827c132091a104f82741234209f04e82677817c09f04d025811c01ebc05002741340940460072e014009904b0250110018d805c026412c0940440063c41a20b1048e8028012208e0460220021a00b0048823811808800868828412208dd10488234113a20a1048823f4412208f044e8824411e08d910478234113be0cf04f823ec415e091047e782bc13e08fcf057824411f5e09f048823f3415a091046d6827412208dd90648264113920a904c822724152091044e48264122089bf85e6fe141,0xe9a0e6b0e3c0de60db70d880d590d2a0cfb0ccc0c9d0c6e0c180bc20b6c0b3d0b0e0adf0a890a3309dd09870931090208d308a4084e07f807a2074c071d06ee06bf0669063a060b05dc05ad057e052804d2047c042603f703a1034b031c02ed02be028f02600231020201d301a401750146011700e800b9008a005b002c00160000))) else (if page < 6 then (if page < 5 then (0x3f41e20ed075fd03b81d80eb06502a80d50107c83c41d3f00e907303901900a80347c83c41d20c9f90748394153e20e90728327e41e20e9072fc83a41ce0a9f1074839c153e20e90738327e41e20e9073f083741b20d1e106f83741a30107f83841bffe0df067827ffc1c20df04ff003741b40d406602700b9fa0dd0668277f41c20dd04ef0837419a09dfd070837419bf00e006c83581a80c802c7003641ac0d406402600b1f00e006c83581a809802c7c8364192099e106c83241330107883841a3e20e10688247c41a20c9048f883841a20c9f10688334123a20cd0648247c41a20cd064f8834419e091f1070834419fa20cf0648247c41a20cf064e8833c19a091ff077837c19fdc0d0067832818c08e0277703781a00cf065023809dd80d0066832818808c0267603701a00cd0650230099d80dc066832818808c0267603701a00cd0620230099a20cf066832fac19e0cd065f403401920c60620220091d00d8068032418c0880247403601a00c90620220091ce0cf064831ffc17e0bb05bdf82ec16e09fbf05d82dc15ff40be05e02ec1640aa04d7d82ec15603bfb05f82ec0777e0bb05580eef41760ab01dfb02f81700b7059029812dee0b705380dfdc17e0b701bdf82dc14e037,0xe5a0e2b0dd50da50d4f0d200cf10cc20c930c640c350c060bd70ba80b790b490b1a0aeb0a950a660a370a0809d90983092d08d708a808790849081a07eb07bc078d075e072f070006d106a206730644061505bf0569051304bd0467041103e203b3035d030702b102820253022401f5019f01700141011200e3008d005e002f0000) else (0x15a02dab015d480a69c04f4a025a1010cf807e7403b3201993009c880463c01f1a00d89004c041fc0fc07c03801800808083f81f00f007003001010107c83c41c30107e83c41c30107e83e41c30107e83e41e30107f83e41e30107f83f41c30107f83f41e30107f83f41f30007f83e81ec0ee05f01fa000ff07d03d81bc0be03f4001fe0fa077037817c07e8003fc1ec0ee06f02f80fdfe0fa07b03b81bc0be03f4001fa0fa076037017807cfd07d03d01d80dc05e01f2000fd07a03b01b80bc03e4041fa0f506efe83ec1ea0ed8083f41f60ddfd07d83ac177fe0fd07d82ee000f907b03d01d00b803c7c83d81e80e806c02e00f10007c83d01d00d805c01e2020f907b8367e41ee0f5074c041f20f707afc83dc1ce0b7ff07c83dc16f0007883b81d80e806801c2000f107703b01d00b00387883b81d80e806802c00e10007883b81d80d005801c2000f107703a01a00b00384001e20ec0740340160070ff077833c15fe20ef06782bffc1e20ef057ff83c41de0e7f107783ac19f0107e83c41dbfa0ed06682b7f41da0e5056f883b419a0adfd07883b415be20ed07282b7f41e20ed072f883b41d60ad,0xd550d400d2b0d160d010cec0cd70cc20cad0c980c830c6e0c590c440c2f0bd80b810b510b210af10ac10a910a610a310a0109aa095308fc08a5084f07f807a2074b071b06ec06bc068d065e060705b1055a052a04fb04cb049c046d041603bf0369031202bb02640235020601d701a801790149011a00eb00bc008d005e002f0000)) else (if page < 7 then (0x6602b012604c0166402b01260480165702b012602e0167f024c0fc023fc04981f0047f009303c008fc0126070011e4024c090023ae04980b804758093016008ff813c09303f007bf013c09303e007be013c09303c007a7812607300f78027812607000f57027812602e00f56027812602c00f7f027012607e00e7e027012607c00e7c027012607800e78027012607000e67027012604e00e57027012602e00e56027012602c00e4f027012601e00e7f026012607e00c7e026012607c00c7c026012607800c78026012607000c66026012604c00c57026012602e00c56026012602c00c4c024c046018fe04982400fc010fc04982400f8010f804982400f0010f004982400e0010e004982400c0010c80498240090010ae049824005c010ac049824005801093048008c0213c0930480078021fe07ffb03dfc81e7dc0efea075f1038f781bfb40dbd606be9034f3819f940cbc2061df02fee8177640b3a2051cd026e48126c40635e02f,0xb4b0b0f0ad30a970a680a390a0a09db09ac097d094e091208d6089a086b082f07f307b7077b073f070306c7068b064f061305d7059b055f052304e704ab046f0433040403c8038c0350031402d8029c0260022401f501b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (0x5600f005ec01e00bac01a00bd8034017e00d005ce00f003dc01e007b802400fe009003d401a005a802400ba009002c600b8c00f18017a01cb78b1c0f4c1a17f81f809303f01f3f81f009303f01e3f01f009303e01e3f812607e039fe024c0f8073fe078024c0fc070fc078024c0f8070f8078024c0f0070fe070024c0fc060fc070024c0f8060f8070024c0f0060e004981cc0c1e00e004981c00c1f80ce04981f009df00ce04981e009d9c093039813bc019c093038013b8019c093030013bf819809303f0133f019809303e0133e019809303c0133c01980930380133801980930300133381980930270133f819009303f0123f019009303e0123e019009303c0123c01900930380123801900930300123381900930270123f815c09303f00bbf015c09303e00bbe015c09303c00bab81260730177802b81260700177002b81260600176702b812604e0176602b812604c0176402b81260480177f02b012607e0167e02b012607c0167c02b012607801656024c0e602cf0056024c0e002ce0056024c0c002cce056024c09c02c,0xc6f0c4f0c300c100bf10bd30bb30b940b750b570b380b190afb0ae80ad50ac20aaa0a920a7a0a3e0a0209c609970968092c08f008b40878083c080007d107950759071d06ee06b20676063a05fe05c20586054a050e04d20496045a041e03e203a6036a032e02f202c30287024b020f01d30197015b011f00e300b40078003c0000)))) else (if page < 12 then (if page < 10 then (if page < 9 then (0x7a02f01700b20520253d414bea0bdbd052fa82e6e414bca0ad052f282a414b5a0a9052d9824e6c1272e09395049d1824e4c1172608793042f903a8157c81d40cbec0e7dc0e7d40e7bc0d602bf606f035ed03580afd81b40d7bc0da06bee06f033ef034819f4819404bd40d2065da069032f3011eb011f3035e7011f3033eb033e5011f3032eb032df02d806fd817c0b77c0ba05bee05f02bdf02c815ec815402bcc0af0407a03b8203901bf500af5012ca015ca02d012da025002e5014809690128016d0148096b011ce023940475403a015aa01900af4032015,0x6cf06860671065c06470632061d05fb05d905b705a2058d05780563054e05390524050f04ee04cd04b904a504910470044f042e040d03ec03cb03aa0389036803470333031f030b02f702e302cf02bb02a70293027202510230020f01ee01cd01b9019801770163014f013c011b00fb00da00ba009a0087007400610040001f0000) else (0x23809c03d816c07802000e8053141580a8052824f6d1abc1260790308166aa024f0416e04101bef02f813e093048823f9815c0a8053824ef814009f049823b601700a004c824fd41d00b0054829ba81b40cc065822a5807103600f007602f0168093c81de0e907202ac145f00c004c02000f206802c010407c03c01c00800320089702b80dc03e01800bc04c00bb802000e2068030813c06002f8b015803c01800b804800d1e02f00f804001f00d005ae008003881b80d005001858010006102f01700a00208e00f004001d00d00500190007e83e81e80ec05d81f2dc14009d04c8258110018b701f80e006f035019802200f9600f006002d01500900192e03700f806002f015009afc07f03d01d80e206f02f00fbfc19e0be04f826812c08e00f5e00f207603a01c40b0038e105f027c134096047007ac008003081780b00500105f810007f03d01d80bc03eb802000e206c03401400617804001e40ec06802c00e2d007003481980c80480145c010007103701b009e04d0186f02f814009f04d025aa414009904b0250123cc0d6067031c10dfa0f5072fc83d41cbfa0f907af5832c157de0e7053fb83bc1cfee0e9073f783a41cfda0e5052fa83b41cbd20e5052f903a81cc0e405175839fac1cbce0e5f3049ed824f5c127aa093fd05e82eef417609dbd05d82b7e41720b7b905b8266e416e0a9,0xfaa0f460f0a0ebe0ea60e770e2e0df20db60d7a0d3e0d020c9e0c550ba40b400adc0a850a2e09d70980092908d2087c081807c1076a070606a3064c05f6059f054804f1049a044303df0396034d031102ef02cd02ab0289026702450223020101df01bd019b015f014a01350120010b00f600e100cc00aa00880066004400220000)) else (if page < 11 then (0x1740b53738b4f6a0b03698aff6e0ae04f017808203701800bc04001f0075f810007f03d01d809e03e96010407802d015009003a011b803c010007103601a009e030bc03e010007903b01c40ca038b805b82bc1520a40488222f00f804001e40e805701c005ef011c07c037010007c03c81d80e406002d015807803801000740340140095e01f008003c81d80ba05501c5e01f008003c81d00be05701c5801c008003881840bc04d0100077b81760b0057829811de20cf05f02bc1540918083f01f00df067830013f2803281240700290130023fc1e40ef072033c1452e038819c07c03b01800bc05a026ff07903c41de0e40514e80f403e01e00ec05401ad805b82641260918c00e006e02000c8050022007e506282f0170093e907282f0170093e907382f81700b7049ff03f01f60ea049fc032017009904982238416e09904982233813c09c04981380820219e04e0260126041010c001fe0fa072037817c0b7055824e000ff07d039017c0bb05b82bc1560938003e41e80e70708324171fa0e105e0274126091fc07c03d41c80938003c41dc0e8068030015c0a804801c0061b80bc0500274127c80ac05402941270007b83c41d80e705801c2000fd07a03ac1760ad03e4001fa0f407883ac17607c8003fc1f40e705f02e016e09303f4001fe0fd07283341780bb03e7f03c01de0ea073033be41da0e505e024fa815c0ac055824e000f107603a01a00affe07e837412607e016804401b500930144001fa0f907883b81ca0e105d82e00f80780384001fa0fa07a039817c0bb057829412607cff06782bc13e093be057827c132093048f0030010006102f01700a004101f00c0041b80bc04e824c1238008003081780b805002080f80700300107e838413e09d049c001f20f607883941712e02080f806e02f015004400f1e02780f804001f00d005b3c1760b7050027c126091,0x1575155d1545152d1515148b143413d0136c130812b2124e115b10f7109310220fd90f900f390ee20e990e280ddf0d880d4c0ce80cac0c700c270beb0ba20b660b100ac70a5609d80981093808fc0871083507f907a2074b06f40683061f05d6059a055e051404b1048f03f7036c033002e7025d02210197015b011100ad00560000) else (0x2820b704001fc0f404f01f00dc04001f00d6782f813e09a04c8258123c00df06d035819c09eea06d033819608aea06d033019608ae406a03301900b405602a00880256f03901a80cc0640115a40e406a03301900450f03901a80cc0640115bc0e405a02b01500256d03901680ac05400943c0e405a02b0150025280540110070030015009002800c004b782500a801c00c0054024004b7808802400a0030012da022009002800c004b4808802400a00300122e022009002800c004a081d007803801900900298d8bf20ae0175fa2e882b0059740b4e0a201170436c83801b406002d70237683800c1b70d620d606a01580a9b68d5e0d606a01580a9b60d860d602b6ae34c833809dcb8e060e607201980c9d00e2a0ea07301a80cdcb0e2e0e603371637683900c9c10db60da02d70236c83680b5b08d320d402a580048022810c084008002800c004afc5550480042bf022810c0840050018009a20cba0c802468632d8320091da8e820f203975707901cb880bae200eb880b6e200dbb583f80fddac1f807ceac72fe286ede086ddd60689d5c687d1065fd0c65dd0865bcbc637cb8635cb4633c6c5fbc685f9c645f7bf05d1bec5cf,0xdaa0d1f0cc90c800c440c080b990b4f0b050abb0a710a2709dd096008fc08b20868081e07d4077d074b071906e7069b0669061d05d1059f056d052104d504a30471043f040d03db0368033602dd02ab027902470222020c01f601e001ca01a501800168015001380120010800f000d800c000a80090007800600048003000180000))) else (if page < 14 then (if page < 13 then (0x2f01600ad0550290119720b005682a813a0918f02780bc03e01d808003e01d0077002000f207603081780b005501c008003b2e057013c07c03001780a804d7007801e40e206c02781040600299402a006e03001780b4052008e406a03200dc05e0270110048014004e200cf880e005702000e206001800bc03ffc0f907b03c01d00e006c030017008003c7101c00ae04001f80e206001800bc03f2805401c40ca03801800a404dc407002f81780aa04981f80f80609402a00d006501c00c0052026f2075039016e0a9053de01f008003c81cc0d0038dd869906d03581a9d58e06071037819005f2c03600f006002d0150032a013003801800a404c02000c805800bd58e0606a03301925807103280f006002d01547007802d0100074034005ff07e83e419a0bb03e4d80de06701f00e006e03200b71023c05e020807c034019e405a02b0088032015009002800d7809d04d026412208c9701b807c030017808e8207902a80f00700320120077ab1c0c1c807f03881bc0c92808c02a013003801800a404c02000c80580232805400dc06002d01480980117e04001fc0e606e01f4b00e206501d80bc05bca0c905c02c0152091eac70307201c40da066016eec357de01f008003c81d80d0058f207203501a4052022009002800c004f106682f015a0aa04880b2f012807c02a010007903b01c4070030014809b901a80cc029012808802400a0037203881a80d202901100480140060027c02a010007903b0194070030014809a5c0ae03881ac07c03b01800bc01d7e05b82000fe07a01f00dc03e017007cb015803c01800b405401d002c001fe0fd07a03341780bb9602b00e4071035019807803001680a80440120050018009c80e206d03300b404401200500180092c05600f006002d015004400b2c08e02b007803001680a804001d00d0032500a803400c00520260047c83c41dc0ec06802c3c41d80e7068033c1600a9f1068033415a0910470223b817c0af05502a411c02e8e02700b80410100074034019a0030017608002080ec0417808c03e016e09804001e40d005801c00dc040019bc03e010007903b01d00920389402a009203801800a404c024,0x18ca1881183817c7173d16d916681604158815721501147713f91395132412c01277122011e11195113e10c11082102b0fd40f8b0f270ed00e610e180dce0d6a0d110c790c150bcb0b810b380adf0ac70a7009f4099e09060897081b079e072d06af064b05f4053504b9045503ca0373032a02d4027e022801c4016d00c800640000) else (0x2000ff07e83b01760b7056824e000f107283401780b805802b4127c20cd05e02b413a0939700f806e03001780a805200ee2038413809304700b803c01c8003c41dc0e8068030015c0ad05400c3000e804101f00f0070032018009003a01b006fc839c17c0b7057824ff41c00bc049818005a011006e001d008203e01e00e006403001200740330007883b81d80d0054ff83c017c09303800bc02200fe203c019c0cc04f02701300930380107e013c09304801e0082021ef07582f81780bb049f883a016e0af0548293f41f20bb05c0290127fa0e105e027412608ce204001fe0f607202f015209303f7683ac17c0bc05d824f8810007e83e41ee0f407202f012607ce203e81540a504f826b811abc1b40d606a6d835783581a95f81200120086e03600f007603701800bc05a029f107382dc15a0a901471008203fe806ed03501980c9980ac049824011bc408f00f804001f00c80380172c05601b006002d01500325c06e01f00dc06002f01500a6500a803400e006e02f01680a6d30260031738144022ba00a204f008803df00c004c02000f2068030810407c03c00c8023c41da0b705782a700158080036010407c02d012008003a0119603f015809c04982400f804101e00a80492c05601b0078030016808fb817c0b005782a811ddc0be05782a814c08ee204d80be057020809a3009802c00e006e02000f80740331804c0160070037010007c032014a080f0076030016808003a00ba080f0076030016808003a01a005cb815c072037019007c03701800bc05a02200900380092805401a009203801800a400bfc0e006f83681ac0ce8e01840aa03b00f80773c17c0b005782a814d7e07f01fc0f2071037017807c0379702b80dc04101f00bc0540110076002b810006e027810407c03c01b80bc05201fc004001e40e206e028010407c03c01c00a7c018008003881b80d805002080f80780380185001800bb040010407c03b01c00470010007903b016008203e01e00dc03e019bf03f810007f03d015c07c03700fce013c09a04101e00dc04001f00e80680337807603700f807403200c,0x180617a2173116e81684162015a2150b14c2145f13d5138b132812aa1254120b11c21179113010bf10760ff80fae0f6f0f3d0f0b0e9c0e530e300df10db50d510cfa0c960c320c0d0be80ba90b120ad60a4c09c1096a092108d8088e081d07ac074806d7062505c10578052e04e504740403036c02e2024b01da015000df00550000)) else (if page < 15 then (0xdb46b1049f102c00f107403801980ac054824c0bc05c02680b0041c4070827c12608ee203f41f20f1054824e580fe07302b012609003f01a807803b01800bc01ff20b804e024c082021008fc83a01ca0bc05c02a4127c40a083e415a0a904981078814107c83c01c80a9049810405e0109603f81f20bb05c02b012607e03e01c40cc06401e00c005a02ae806ed0a082dc10007f03200f807603701800bc055c407e83ec1f20e4054824f7687102820fc07901fc0e407103500f806002f016f802b012604101880bf8814107202b4152093020f101bc09f049823803dc407f839c1700a6049f102820e607202b4152093020f102820e4054824c12007c0208042820fe05d82dc15c08003f81b807c03b01b80c005e00ec680ae04980bafc0f0057024c10007f03980fba01c0c1cc06ae203fc1d60ad049f102820ff07202f01520930480104021c407f83901780af054824f8814107e83901520930480104021c40a083f41f20a90498240082010e205041fa0f8054824c12007102080c0021c407b02bc152093e203fc1fa0f9054824f880ff07e83d81500930480104021c407f83f41ca0a80498240082010e205041fe0fd07b83d01260900320104048010e607202ec1560a8052824f8814107f03f41f00f70498240082010e203dc1e20bc05882b012609002080dc052010e203dc1e20ad049824006e010fe07b83a81cc0bc05c02b4127c407b83c41c809304800dc0600290084b009a03c01800b4054024f107582ec1600ad0525e010007f03c81d00d003801bf4037681c40de064017c001fa0f406e033415a07cfe06002000fe076037017808203e01e00e0061800ae04001b808203e01e00e006002f015003bc81e20ef07202bc145c141e5800ae04001b808203e01e00e006002f013003bc419e0be05782a814c09f8f02780c204f01f008003e016008f1023c07e03c81c80c005a02c810404001f00d0064025dc0cf05f02dc15e0a9048f8833c17c0af053024411d0007e83e81d80b903e56027013009302080b00438d0b9e0c005702b00d804101d80e0048020fe07e838417809303f010404201fe086af04981fc0be054027f10126081fc06602f015a09d04982478810007f83e41e20e605f02f01700938003e41e80e705f02e016e093,0x19ec19c7191518d8188e17e91793173d16e61668159c14f5149e13f713ae1357130d12c3125f11ee113c110a10a6107410370fb90f620ef10e800df50db80d6e0cfd0c8c0bf40b9e0b200a880a2409c1094308ec08a3083f07f3079c0705066e0625060d0576052004af03fd03a70351030702b1022401b4015b013800e200640000) else (if page < 16 then (0x17403880fc07d82c015e0aa049824403d74013c09300f5f02bc15809c049824408202c010f101ec0e405f02c015a0a904980b3880ad04c024c1220410170087880f707802c015a0a90498247880b005782b4152093048f101580a904982400fc07002080c40598d015c09304801040637e01580930167101f00e6054824c0f00700174b007803b01800b4048011005fc83c017009304401c0090018f906482e012609004400600211e01f00dc04001f00d004400fb80bb04e824c11801cdc05d82b812609001700b401bfc0dc05d824c12007e0168037880f107302bc152093d6209302b5d00e2044015c09304800c00440170088030014004e820f004981c2bf04b812609002080f806e02f01680a801a00ad5c0ff06f824c09c02f011003c00c004d5e09303501980c8056c804981c00d406903301900900280117c024c0f006a0330193a083e0126078afc128054024c0e406a03200dc06002d00c8028009fc09303f01a80cc064f906482dc132093048ce825807a01f00f00760300168090017ee0f006402f81780b705802a414c0a4049f1015e0a9049824411002ee202bc1520990498247880f0057824c12207002080840339a0bb0500274127d5838809303501900c00290138078021c40a082b41520a60498220083f20ea05f02f016e0af056824f880fa05782b4127c407c02b414c09304881e005c01ebc056828013a093048f1014009c04c024c12204101700863009802c010407001d00c805b880ae050027c126090ec05d82bc15a0a90167101f20e405782b414c0930477f038017c0af050027c127f80cf05f02f01760af055029813e0930175c02b412609104400dc05e0279402a00700300148098022005e205041700af056824c082028e203c41c20ac054824c08202c00cfe82f013a09303000b402200de203c415209304881f0083c407882bc152093048f8839416e0af054f883b01c80d005f02ec1600af0548298127c4072032018a093bc04601f00b704001e40b003801b8080032008e006e8330138093e203e41e20a90498106b815809e049824005800f,0x17e51765173316c3165215ee158a153314b51469143713d3136f130c12a9124511fc1199113610ec10c710200fee0f540ed40e880e0b0dc20d900ce90ca00c570bd90b4f0af80aae0a3d0a010981091d08ba087d080c07c3075206ee06a4065b05f705a1051704b4045003ec037b031802c10277023b01b1017400dc00a000560000) else (0xd0c16907e83e41e80f007403241800bb05c02dc1580a8051024c10007c03c01c00d604101f00f007603801b80b40540290120088025c407883a012607803801ac0cc064024010405d2c07e83e01760ac04982400f004101e00a8049e20e805b82bc12602d012f883b81d80e806482bc122070afc1c40a003c4126041016f101f80e804981e00e006b033012008202ee205a41d009303c01c00d4066032012008202e8003c41d80e8056024c0e004802080c4053c404981e00e00690330190090041017c001fc0f107603a01800ae05602a010007f03d01d80e004101f00f0070030e203f41d40e804981e0082031017fe83a81d00bc05b82c01480930147101fa0ea054829012607e03c71012607d020da00f007003481980c8048ff07d83a817c0bc05c02dc1600af05682a812602e01657e09402a012606801c00c004c00f00578024c0fc07003781a80cc0640277101fe0f9053024e820fe05b82000fe06b01f00ec06e030017fc83941780b7056824fe41c00d904981800900189704a01fe0be05702a012607203501980ac03e01c00dc06002f0150098023fe0be04982380e406a03301900ac04e00f002800c0049402a00f206501c00c0052026e80703075019ae807102740ee057829812607a02f810401fc407f839c152093ff05f02b815809304800b002200fba01c4049817c03600fba01c406f024c11c01eba009c049807357033012604cb705402701260900208084021f80f105f02f01760b005782a812608e,0x11300f850eed0e550dff0d9c0d430cb80c200b950b170a2409b3094308df08af085807a7072706b7067a05ef05a60550045d03ac034803160289024c01dc01900144011200e0007d0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1060 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<7202 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank) i else 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000002211010000000201098011040008000111010800000000025980261400040000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<7203 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<7203 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<7203 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<7203 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<7203 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<7203 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<7203 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<7203 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<7203 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<7203 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<7203 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<7203 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<7203 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<7203 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<7203 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<7203 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 36, refAt (1024+i.val)<7203 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1060) : refAt i<7203 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_8 : i<512
  · by_cases he0_4 : i<256
    · by_cases he0_2 : i<128
      · by_cases he0_1 : i<64
        · have h := seedPg0 ⟨i-0,by omega⟩
          rw [show 0+(i-0)=i by omega] at h
          exact h
        · have h := seedPg1 ⟨i-64,by omega⟩
          rw [show 64+(i-64)=i by omega] at h
          exact h
      · by_cases he2_3 : i<192
        · have h := seedPg2 ⟨i-128,by omega⟩
          rw [show 128+(i-128)=i by omega] at h
          exact h
        · have h := seedPg3 ⟨i-192,by omega⟩
          rw [show 192+(i-192)=i by omega] at h
          exact h
    · by_cases he4_6 : i<384
      · by_cases he4_5 : i<320
        · have h := seedPg4 ⟨i-256,by omega⟩
          rw [show 256+(i-256)=i by omega] at h
          exact h
        · have h := seedPg5 ⟨i-320,by omega⟩
          rw [show 320+(i-320)=i by omega] at h
          exact h
      · by_cases he6_7 : i<448
        · have h := seedPg6 ⟨i-384,by omega⟩
          rw [show 384+(i-384)=i by omega] at h
          exact h
        · have h := seedPg7 ⟨i-448,by omega⟩
          rw [show 448+(i-448)=i by omega] at h
          exact h
  · by_cases he8_12 : i<768
    · by_cases he8_10 : i<640
      · by_cases he8_9 : i<576
        · have h := seedPg8 ⟨i-512,by omega⟩
          rw [show 512+(i-512)=i by omega] at h
          exact h
        · have h := seedPg9 ⟨i-576,by omega⟩
          rw [show 576+(i-576)=i by omega] at h
          exact h
      · by_cases he10_11 : i<704
        · have h := seedPg10 ⟨i-640,by omega⟩
          rw [show 640+(i-640)=i by omega] at h
          exact h
        · have h := seedPg11 ⟨i-704,by omega⟩
          rw [show 704+(i-704)=i by omega] at h
          exact h
    · by_cases he12_14 : i<896
      · by_cases he12_13 : i<832
        · have h := seedPg12 ⟨i-768,by omega⟩
          rw [show 768+(i-768)=i by omega] at h
          exact h
        · have h := seedPg13 ⟨i-832,by omega⟩
          rw [show 832+(i-832)=i by omega] at h
          exact h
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<7203, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1060) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<7203, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1060
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x36582d580d9604260365837880d9609260365823280d9606320365824d80d96095e0365815a80d96054e0365819180d960b520365820f80d960d92036582d280d96083a0365838380d9609ee0365806680d9603020365806c80d9610560365823680d9608ce0365823f80d960f620365829080d9605ee0365828e80d9606ca0703828b81c0e071a070381ed81c0e012e0703805281c0e0e5e0703816081c0e0a36070381db81c0e0482033c828bc05cc02fd036582d380d960b560365810980d960de20365824980d9608ca0365818c80d9609360365829080d960a3a0365818480d9608da0365825780d9608ce0365824280d9608fe0365817b80d960f620365815880d9606160365815a80d960b520365820f80d960d92036582d280d96083a0365838380d9609ee0365806680d96023e0365806c80d960f060365828c80d9610560365818e80d9608960365822980d9605460365805180d9603e60365839b80d9607160365816080d960a2e0365818680d9607060365803e80452023b05a7008ec16ac023b0835008ec084c023b06f1008ec1dcc023b0783008ec1464023b0485008ec0c5c023b082b008ec16a4023b041f008ec1694023b04f7008ec1074023b06c9008ec1c1c023b0493008ec1194023b0849008ec0f4c023b048b008ec12b4023b02d9008ec14a4023b02b1008ec1c0c023b049b008ec1ec4023b030b008ec1f14023b0283008ec0e1c023b02c1008ec1474023b00b3008ec0c34023b0309008ec099c023b00cd008ec0f14023b011f008ec047406cb011501b2c043406cb02f501b2c1e7c06c9084982d3821260b560849841a82126042608498378821260602084983b9821260f060849828c82126090a0849841482126062e08498415821260b520849820f821260b4a0849827b82126083a08498364821260e0e084982498212609220849824782126091a084982d6821260caa08498369821260b2e084982c9821260b1a084982c382126108e08498245821260dbe084982568212605b20849817b821260a520849815a821260a2a08498381821260f620849819182126064e084983e2821260fda0849805982126019a0849806b82126030208498300821260812084980bf821260aea084982f982126063a014e8423c124c108f04910423c123c108f048d0423c1194108f03770423c1684108f06b90423c16bc108f05810423c1b1c108f05850423c1974108f058b0423c0f740b2108358414820d60ee6083583c1820d60a3208358007820d60b4e08358242820d6062e08358415820d60b520835820f820d60b4a0835827b820d6083a08358364820d60e0e083582d5820d6092608358248820d6091e08358246820d608ca0835841a8211e1072084780668211e01ae0847841d8211e00fe084780478211e05ee084782038211e0dbe0847835c8211e07a6084782d08211e0b02084782d78211e0b0a084783638211e0b160847832e8211e07ba0590841dc124c10770491041dc123c1077048d041dc1d5c10770399041dc1634107705ad041dc164c10770655041dc1b4c0b2d083983c1820e60a32083982d3820e6090a08398415820e60b5608398056820e60166083981ce820e606f608398245820e6095a0839816c820e6103a0839836b80ad2106b0829041ac1dcc106b0783041ac1464106b000f041ac169c106b0485041ac0c5c106b082b041ac16a4106b041f041ac1694106b04f7041ac1074106b06c9041ac1c1c106b05ab041ac124c106b043b041ac19cc106b05af041ac1684106b048b041ac12b4106b02d9041ac0ad4106b0323041ac1b5c106b02a7041ac0a0c106b081d041ac168c106b0173041ac20cc106b00ad041ac02cc06f506738246819ce092206738247819ce08ca0673821e819ce0d72067382c0819ce0b0a067382c5819ce0b22067381ee819ce0cba0673818c819ce0f060673828c819ce0b4e06738242819ce1056067382d4819ce083e067382d2819ce09ee0673820e819ce0d9206738383819ce0b5606738231819ce08c20673822f819ce102606738369819ce0b2e067382c9819ce0b1a067382c3819ce0eae067382c1819ce013606738056819ce00fe067382ea819ce019a067382bc819ce01ae0673806d819ce01be067383b5819ce0c0206738339820d60d7e0835837c820d60cee0835817b820d6081e083583f6820d6063a08358228820d60b920835836f820d60aa6083581ed820d607fa0835816b820d60b6a0835837a820d600460835811d80cea0ee7082903b9c0c5c0ee7082b03b9c16a40ee7041f03b9c169c0ee705a503b9c13dc0ee7041d03b9c1b240ee7070703b9c12440ee7048f03b9c12340ee7046503b9c0dcc0ee703cd03b9c1f540ee703cf03b9c1ae40ee7048503b9c12b40ee7058103b9c16140ee7058b03b9c16440ee703dd03b9c19740ee706c703b9c0c640ee7081303b9c1b4c0ee7059703b9c164c0ee7058d03b9c1dcc106b0757041ac026c106b0831041ac0334106b076b041ac0f44106b02a7041ac0b4405690773818c81dce0b4e0773824281dce1056077381e781dce0b560773836f81dce05ee0773824581dce0b520773820f81dce0b4a0773827b81dce083a0773836481dce0e0e0773824981dce08ca0773810981dce0de2077383d881dce0936077381c281dce0ee60835804b820d60a3208358059820d6019a0835806b820d601b2083580c0820d60c0208358051820d605f208358060820d6089608358226820d61042083580bf80f42105303170414c20ac105305a90414c107c105305a70414c1694105304f70414c1074105306c90414c1c1c105305ab0414c124c105304910414c123c105302ed0414c1234105304650414c20a4106b0835041cc20e41077043d041dc0c641077083b0423c122c108f08450423c0e5c108f03cd0423c1f54108f03a50423c084c108f06f10423c1ec4108f04850423c1b7c108f04ad0423c204c108f049b0423c0e14108f02f70423c11c4108f06d30423c025c108f05190423c165c108d) (ReplayFast.packedGroup 4 0x7c1dcc001f08290007c0c14001f03170007c20ac001f05ab0007c16a4001f05a70007c1694001f04930007c123c001f04690007c119c001f048d0007c1194001f04850007c1e0c001f05190007c003c023b0835008ec0c04023b0213008ec1bc4023b011d00cfc0c64033f049b00cfc12bc033f052100cfc0c0c033f00b300cfc02e4033f070300cfc0ad4033f02b100cfc0814033f02a700cfc0c2c033f054700cfc122c033f06df00cfc0a0c033f051500cfc0b04033f07b100cfc1474033f020f00cfc099c033f032f00cfc07a4033f025100cfc0684033f019f039bc0bbc035d054782a381cde0f5e038a8381c0b640e0702d70381c151c0e0707af01c5414860632052183c1814860a3205218415814860b520521820f814860b4e052182d28148609ee0521820e814860d920521838381486019a0521806b8148601b2052180c08148606ca0521816c8148605ae052181ed814860a8e052183d78148607160521804b8148610820521831e81486014605218060814860896051681b2c16a406cb041f01b2c1b2406cb05a501b2c107406cb070701b2c169c06cb04f701b2c033406cb018101b2c036406cb05ab01b2c084c06cb06f101b2c124c06cb046501b2c0c6406cb049b01b2c12bc06cb048501b2c20ac06cb02b501b2c0c8c06cb02a701b2c0d940a43048b0290c121c0a4303db0290c0e2c0a4305170290c025c0a4308410290c112c0145036582d380d96090a))
def a0 : List (Nat × Nat) := [(7,0x1c407c824c0f007003481980c8041), (434,0xe204001f20f107402bc12607803801ac082030), (651,0x17e07f02000fe07603701ac07c03b), (656,0xe203e41e20e8057824c0f00700358104060008), (675,0xe203f81f80ea057824c0f802c), (825,0x7400e203e41e20e8057024c0d60660320124082008), (897,0x1c408083e41e20ea057824c0f802c), (953,0x1c4078024c0f007003481980c8041), (1044,0x1c404981e00e00690330190090041), (1052,0x1c407c83c41d00ae04981e0082031), (1053,0x15c09303501980c802e), (1059,0x3f012607c03901a80cc064)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x25d803f80976019a025d812e809ce01ae0273806d809ce05520273835e809ce0d7e0273833b809ce04e20273818e809ce0782027381d4809ce071602738133809ce046a0273816b81bd20343019f00d0c0c640343025100d0c12340343049100d0c123c0343046500d0c10f4034306b900d0c16040343058500d0c162c0343059100d0c0f740343065d00d0c10ec0343078300d0c1464034305a700d0c12140343000f00d0c20ac034305a900d0c107c034305a500d0c13dc0343041d00d0c1b240343070700d0c16ac0343049300d0c068404e708390139c033404e700d70139c036c04e7069b0139c097404e702a90139c09c404e705a10139c0e7404e702670139c16bc04e7009b0139c01fc04e706f90139c1dac04e702170139c0b5c04e702930139c204c04e706730139c19dc04e703ef0139c0b2404e706d303e8409c6095a0271816c80ad204bb05a9012ec107c04bb06c9012ec169404bb041d012ec1c1c04bb05a7012ec13dc04bb00cd012ec035c04bb0319012ec094404bb0783012ec146404bb0485012ec20ac04bb05ab012ec124c04bb0465012ec13cc04bb049b012ec208404bb04af012ec099c04bb048b012ec0b6404bb0283012ec097404e3081d0138c141c04e304d50138c1af404e303230138c0c9c04e3083301cf4099e0b520267820f8099e0d92026782d28099e083a026783838099e0b4e0267827b8099e019a026782468099e0922026782478099e08ca0267821e8099e0d72026782c08099e0b0a026782c58099e0b22026781ee8099e0cba0267821d8099e1056026782498099e0b42026781ce8099e07b6026782d78099e0136076a812ec146404bb05a7012ec121404bb05ab012ec169404bb048b012ec1b7c04bb081d012ec0bdc04bb037b012ec01fc0119025182498094608ca025181388094604d2049a80d0c0c140343031900d0c1e0c0343051900d0c169c0343048500d0c20ac034305ab00d0c16a4034305a500d0c124c0343049100d0c123c0343048d00d0c11ac0343046500d0c0c040343021300d0c1bc40343049b00d0c12bc0343027100d0c068404a303030128c02cc04a300b90128c1c0c04a305070128c0ac404a302050128c0a9c04a3030b0128c151c04a3048b0128c1b7c04a302830128c0b0404a307b10128c145404a3051d0128c0c3404a3032f0128c083c04a302410128c099c04a301e90128c097404a302510139c06740c8d01a1818c80686092601a18232806860b4e01a182d580686042601a1837880686093601a18138806860f0601a1828c80686090a01a18415806860b5201a1820f806860b4a01a1827b80686083a01a18364806860e0e01a182368068608d201a180668068606ca01a182908068601ae01a1816c806860e0601a1800580686001a01a1819d80686108201a181a580686011a01a182a88068605f201a181578081a033f000f00cfc20ac033f05a900cfc107c033f05a700cfc1694033f04f700cfc1074033f06c900cfc1c1c033f05ab00cfc1244033f048f00cfc1234033f046500cfc0f5c033f07cb00cfc0dd4033f03cd00cfc1f24033f031900cfc204c033f06d300cfc165c033f059300cfc1634033f058700cfc160c033f05d500cfc15e4033f082900cfc084c033f011d00cfc0334033f00d700cfc0364033f01a100cfc09ac033f03a700cfc067c04e703890139c025c04e7078f0139c103404e7027303f5c11340145027382d4809ce083e02738364809ce0b4a0273820e809ce0e0e027382d3809ce09ee02738066809ce01be0273806c809ce01ae02738231809ce08c20273822f809ce05f60273834d809ce081a027383e0809ce011a02738040816d204d704930135c119404d7026b0139c09cc093501a183e580686079a01a1824680686092201a1824780686063201a183e480686102601a18369806860b2e01a182c9806860b1a01a1841480686060201a180d0821120f1f00d903c7c16ac0f1f05a703c7c084c0f1f030103c7c0f340f1f082b03c7c0f5c0f1f05a903c7c107c0f1f051903c7c12040f1f078f03f5c1fac106b0797041ac210c106b0549041ac210407110829818c820a61056082981eb820a60d9208298383820a60b52082982d3820a60b4a082981cd820a601360829839b820a607b2082983b9820a6015a082983f7820a60f22051883b9c107c0ee704f703b9c10740ee7081f006641cde0b560737824581cde0b4e0737823681cde08c60737823581cde08ca0737810b81cde05a60737815b81cde0422073780ea81cde050e06fe8007c20ac001f05a90007c107c001f05a70007c1694001f04f70007c1074001f06c90007c1c1c001f05ab0007c1244001f048f0007c11b4001f04630007c1234001f046b0007c1194001f03170007c20a4001f07730007c003c0e6f03d7039bc1f2c0e6f0375039bc1f240e6f048b039bc0c640e6f06b9039bc16040e6f0585039bc162c0e6f0591039bc0f740e6f065d039bc06840e6f039b039bc026c0e6f0831039bc03340e6f076b039bc0f640e6f0217039bc0b4c0e6f02b7039bc08440e6f01d5039bc0a1c0dfd01a1818c80686105601a181eb806860b5201a1820f806860b4e01a182d28068609ee01a1820e806860d9201a18383806860b5601a1810980686023a01a180668068601ae01a1806c80686030201a180cf80686071201a1804b80686108201a1839780686014601a1842180686076601a1818d80686089601a18226806860f2201a18120806860a3201a1828e806860c0201a1816980686018201a180bf80f62033f030100cfc122c033f049300cfc1194033f02ff00cfc0a1c033f01cf00cfc07b4033f07a300cfc0774033f051900cfc0bdc033f047300cfc1804033f072100cfc0be403cd011d82d5804760b4e011d8109804760602011d84158047607ae011d8245804760926011d8232804760606011d808e8067e0712019f81438067e039e019f80ee8067e08e6019f83908067e0936019f80e28079a023b00b3008ec02d4023b0519008ec1e3c0671) (ReplayFast.packedGroup 3 0xd70149c0364052700df0149c0604052705db0149c0c040527008d0149c022c052707c10149c05fc052705750149c0fac052700810149c178c0527031d00a7409ce0f8a0273828c809ce092602738248809ce091e02738246809ce0b5a0273832a809ce0da6027382cb809ce0b26027382c6809ce0b0e027383f6809ce016602738066809ce10660273806b809ce030202738180809ce011a027380bf809ce0aea02738204809ce063a027382f98053a04bb03d3042340686033e01a183c1806860a3201a182d380686090a01a1800780686105601a182d480686083e01a182d28068609ee01a1820e806860d9201a1838380686063201a18128806860342025d8422809760602025d804d80976015a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x70700d0c19bc034305ab00d0c0bb40343078300d0c1464034301a10139c097404e7048b0139c1b7c04e704ad0139c0b6404e702f70139c14a404e702510139c09c404e703230139c1b5c04e702a70139c0aa404e707330139c0a0c04e707c50139c135404e703270139c09cc0527043f0149c1154052703870149c02cc052700cd0149c20cc0527) (ReplayFast.packedGroup 1 0xd0c169c0343019f00d0c12140343000f00d0c20ac034305a900d0c107c034305a500d0c13dc0343041d00d0c1b240343))))
def a1 : List (Nat × Nat) := [(7,0xe2024c0f007003481980c8041), (142,0x1c407c03c41d40af04981e0082031), (207,0xe203e012607803801980c8041), (208,0xe203c412607803801980c8041), (296,0xf907883a81d2093), (302,0x1f809303e01a80cc064), (307,0x1c407f03f015c0930358190082030), (309,0xf107503a4192093), (312,0x3f41f20f607883a0170078), (923,0xe203fc1fa0f107502b812602a), (953,0x3f816e08003f81ac08203e01d80dc06002f)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd70156c09dc055b01f30156c037c055b00d90156c033c055b046b0156c11b4055b047b0156c0844055b03270156c1214055b04690156c118c055b04610156c117c055b07c10156c0a4c055b02f90156c0204055b02070156c0794055b05b50156c0ab4058302e90160c0014058300150160c0a9405830309001d40a4e0a320293823180a4e08c20293822f80a4e0c7a029383cc80a4e000205b4813bc079c04ef02a3013bc0be404ef03170046402461056009180cf8024607ae009183c1802460a3200918208802460b56009181ce8024603a6009182498024608ca00918189802460e42009182d380246042600918242802460b4a0091820e80246012202778244809de090e027781ad809de071602778059809de107a02778069809de01ae0277806c809de04e60277819d809de03e6027780f3809de05f202778102809de011a0277818b80ad204e705190139c02cc04e704110139c169c04e704850139c16a404e7041f0139c169404e704f70139c107404e706c90139c1c1c04e705ab0139c118c04e704610139c117c04e707750139c15cc04e707e90139c1ac404e700c70139c110404e706510139c198c04e7008102da402460a32009181ce8024603a6009182498024608ca00918189802460e42009182368024608ce0091836c8024608fe009182978024605fe009180f68024603ce00918151802460c22009183558024603b60091817c8024604ee009181848024605d20091817380246033a009181d480246067600918005802460ab60091805c802460122003a80cfc16ac033f00e100cfc0e6c033f04ad00cfc0b640a5100e182d580386057200e18245803860b4e00e182368038608d600e181098038603a602108024c003c009304330024c10bc009303130024c20ac009305ab0024c169c009304930024c12440093048f0024c11b40093048d0024c11ac009304650024c1f54009303cf0024c122c009300490070c126c01c307530070c0ae401c306d30070c165c01c305930070c163401c305870070c160c01c300e100cfc0e5c033f021300cfc074c042100e182d380386079a00e18242803860b5600e1841580386079e00e1836f8038601c2019f80568067e0eca019f82378146201c304650070c175401c305790070c169c01c303cd0070c121401c305ab0070c20ac01c303cf0070c1b7c01c302f70070c16a401c3041f0070c169401c304f70070c107401c306c90070c1c1c01c300cd0070c036401c300db0070c0384033f077100cfc1dbc033f038500cfc0bac033f07e900cfc024c033f07d30052403860b5200e1820f803860d9200e182d280386083a00e18383803860b4e00e1827b80386019a00e1806b80386060200e1841580386079e00e182d580386092600e1823280386093600e1815c80386079a00e18242803860dbe00e1817b80386095a00e182458038608da00e18235803860a3200e18297803860e7600e1803f80386011a00e1829580386042200e1818b8038605b600e1810180386056600e1818580382009305a70024c0f34009304850024c16ac0093082b0024c0f3c009306df0024c0bdc009304ad0024c122c009307d50024c003c009304330024c0c4c009305a90024c107c009305a50024c13dc0093041d0024c1b24009307070024c19bc009304910024c123c0093046d0024c11a4009304630024c11840093045f0024c1234009304650024c1264009302a90024c0ac4009308130024c0e5c009306d30024c165c009305930024c1634009305870024c160c009305d50024c15e40093019f0024c0334009300d70024c036c009300dd0024c047c009301a10024c0acc009302b50024c0c2c009302db0024c0f0c009300e10024c0b44009302070024c0f44009302f90024c070c009305190024c02340093008f0024c1804009304430024c0b94009307e70024c176c009300090024c01ec009300070024c000c009300490139c1bb404e703370139c16d404e700c50139c0d5c04e704e30139c05ec04e7050d0139c0c34023500e181e1803860b5200e1820f803860d9200e182d280386083a00e18383803860b4e00e1827b80386019a00e1808f80386072e00e1841580386079e00e1825680386090a00e182d5803860dbe00e182458038608ca00e1810a80386042e00e18106803860d6e00e181e880386021a00e1803a803860aee00e1826180386023600e1801280386061a00e18070809ce0ede02738161809ce076202738146814ba034305a700d0c0aa40343048500d0c0c5c0343026f00d0c14640343029300464067e0932019f80568067e1062019f813781462001f082b0007c1b24001f07070007c16ac001f05a90007c169c001f05a50007c124c001f04910007c123c001f048d0007c1194001f000f00cfc067c034301a10139c0dcc04e707d50139c0f3c04e706b90139c160404e705850139c162c04e705910139c0f7404e7065d0139c1b1c04e703190139c204c04e706d30139c165c04e705930139c163404e705870139c160c04e705d50139c15e404e702730160c126c058302b10160c0e5c058302c10164c085c059303d10164c1dcc059300ad0164c20c40593026f028c40b06056202c181cb80b06063202c1841580b06079e02c1825680b060b4e02c1824280b060b5202c1820f80b060b4a02c1827b80b06083a02c1836480b060e0e02c1838080b060a9202c1816880b06106202c181e880b06103e00cc8158c16ac056305a70158c084c0de1029382d580a4e0b4e029382d280a4e08da0293823480a4e05f20293803f80a4e040e0293810980e5a04e705a70139c121404e705ab0139c20ac04e703cf0139c1b7c04e702f70139c122c04e705a90139c107c04e705a50139c13dc04e7041d0139c1b2404e707070139c118c04e704610139c117c04e704710139c207404e705190139c0e1404e700970139c02cc04e700cd0139c035c04e700d90139c037c04e7008d0139c022c04e700a50139c028c04e700810139c0fa404e7044d0139c1f040b69) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x27780ce81842012304650048c10cc012305830048c1754012305790048c20ac0123019f0048c0f5c012307830048c1464012304110048c16ac0123039d0048c074c012304930048c0c4c012307210048c169c012302130048c024404ef047b013bc11f404ef06d9013bc09dc055b03030156c02cc055b072d03f6409de0f060277828c809de0b56027782d3809de1056027781ce809de0426027782d4809de083e027782d2809de09ee0277820e809de0d9202778383809de019a0277806b809de04ee02ad80f980ab6067602ad815680b0603da07ec8156c1694055b041d0156c1e0c055b05ab0156c169c055b02130156c1464055b05a90156c107c055b06c90156c1c1c055b04f70156c0334055b) (ReplayFast.packedGroup 2 0x55b01d30156c0bfc055b04870156c0a04055b01ed0156c076c055b06110156c1aac055b02e70156c0c24055b019d0156c0ba4055b033b0156c01f40071027780e9809de060602778059809de017202778355809de0fda0277819d809de090e02778140809de03b6))))
def a2 : List (Nat × Nat) := [(7,0x71012607803801980c8041), (36,0x7101e009303c01c00cc041), (72,0x17e038810007883ac126078038019408202e), (112,0x1c407e83ac15e093), (207,0xe203f41e20eb04981f00f002e), (208,0x7102500f907803a41ce09303800e0060024), (313,0x15f838812c09404701f20ac054027012606502080b403a011), (315,0xbf00fc07c83c41dc0eb05f02ec15e09303e0104062029), (329,0x15f82500a804980e006e030016809802200a), (342,0x4401f80f907883b81d60be05d82bc15a09303e0184082030), (344,0x1c407c839c15e093)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x24f81c48093e0b6a024f81438093e03f2024f81f78093e0542024f818e81c72043b02e5010ec0e9c043b05a5010ec01fc043b0301010ec16ac043b05a7010ec123c043b0469010ec118c043b0461010ec117c043b048d010ec11ac043b06f9010ec19dc043b02e9010ec0fbc043b03bf010ec16d4043b0219010ec00a4043b021d0127c0d9c049f030b0127c0854049f04c50127c17f4049d029182d480a46083e0291836480a460b4a0291820e80a460e0e029182d380a4609ee0291806680a4601b20291824c80a460b560291824980a4609220291823180a4608ca029181cd80a4604260291839080a46038a0291815680a4607120291814880b0603e602c180f380b060ac202c1817e80b06032602c1805180b06014a02c1839780b060bf202c1818d80b0605ce02c181d980b06048202c1815080b06045602c1813581e22052305ab0148c0e6c052305a70148c084c052302ad0148c16a40523041f0148c1b24052305a50148c1074052307070148c13dc052300cd0148c036405230291042140ab6039e02ad80f68079a052303390148c16ac052305a70148c0e6c052302130148c0bec052305a90148c107c052306c90148c16940523041d0148c1c1c052304f70148c0334052301810148c0364052300d70148c033c0523048b0148c11b4052304630148c11840523045f0148c11ac052302fd0148c0324052302110148c079c052306a90148c0adc052301ed0148c0ba4052303d90148c0e24052307e90148c0a4c052300c10148c0204052305750148c16d4052303bf0148c0014052300150148c1c6c052306e5001e40a0609320281818980a061056028182d480a06083e028182d580a060b4e0281824980a0608ca0281828c80a060f220281833080a060d96028181c480a06082a0281842180a0605fa0281804980a0607360281810980a060e42028180f88079a0123082b0048c0474012307ef0048c0e6c012307910048c02b40a31002b8415800ae0122002b8140800ae00560291805680a46015e0291828c80a460ef2029183c880ce2005702810015c0244005703130015c20ac005705a90015c107c005705a70015c1694005704f70015c1074005706c90015c1c1c005705ab0015c0334005700d90015c00ac052305190148c1de4052307910148c1d74052303890148c1054052300930421400ae0b52002b820f800ae0d92002b82d2800ae083a002b8383800ae0b4e002b827b800ae019a002b806c800ae01ae002b8189800ae0926002b8232800ae0936002b8140800ae04fe002b82d5800ae0572002b8245800ae0122002b8180800ae0866002b8217800ae1056002b8337800ae0922002b8247800ae08da002b8231800ae08c2002b822f800ae091a002b8235800ae05f6002b803f800ae0822002b8046800ae0c02002b8047800ae062e002b8220800ae0886002b82ed800ae07d6002b8155800ae0f92002b81d3800ae0ea6002b8369800ae0b2e002b82c9800ae0b1a002b82c3800ae0b06002b82ea800ae0af2002b8156800ae0422002b810a800ae042e002b81b3800ae07b2002b8148800ae05ba002b81e3800ae021a002b803a800ae0aee002b801580b06005205b48156c0bf4055b01d10156c028c0711029182d480a46083e0291836480a460b4a0291820e80a460e0e029182d380a4609ee0291806680a4601b60291823180a4608c20291822f80a46052202ad819c80ab6000202ad801280ab60b6a02ad804c81be2052303010148c16a40523041f0148c169c052305a50148c13dc052306c90148c1c1c052302450148c0a940523029b0148c0c74052302910156c07e4055b068f0156c1b34070102ab82d580aae091602ab82d380aae090a02ab825680aae05b202ab836b809c2050300910140c0c04050303130140c124c050304650140c126c050304330140c10c40503042f0140c20ac050305a90140c107c050305a70140c1694050304f70140c1074050306c90140c1c1c0503066f0140c12440503048f0140c118c050304610140c117c0503048d0140c1684050303d70140c16bc050307830140c1d4c050305190140c1b4c050300ad0140c01fc050304110140c165c050300cd0140c164c050300d70140c0364050300db0140c16340503008d0140c18040503008f0140c161c050303170140c1104050304430140c0ea4050305830140c176c050305d50140c0fac050305790140c09cc050302810155c09ec055705b50155c0264055704e30155c1be4055706770155c0c74055700210155c0f040557033b0155c08ec055701f90150409ee0002027b8001809ee0676027b83e180d2a04e7038b0139c024c014500918189802460926009182328024609360091821880246085e009184158024609220091824780246091a009180cf802460b42009182d7802460ea600918369802460b2e009182c9802460b1a009182c3802461056009180cf8024607ae009183c1802460a3200918208802460b56009181ce8024603a6009182498024608ca00918189802460e42009182d380246042600918219802460b520091820f802460b4a0091827b80246083a00918364802460e0e009182c1802460baa009182bc8024601220273816f809ce05ae027381e4809ce07b60273813b809ce019a02738069809ce019e0273806a809ce01ae0273806c809ce055a027381c5809ce0a5e0273813d809ce0912027381ad809ce04e602ab803b80aae067602ab80f980aae0abe02ab835580aae078202ab817480aae032202ab808580aae0cf60368813dc20ac04f705ab013dc169c04f70213013dc0b7c04f703c9013dc16a404f7041f013dc1b2404f705a5013dc107404f70707013dc13dc04f700cd013dc033c04f702ad013dc0e2c04f700df013dc036404f700d7013dc09ec055707830155c1464055701d30155c12140557046d0155c11a4055704670155c11ac055706d90155c08440557047f0155c0c9c055702ab0160c1f04058302070160c0be4058302930160c18040583033b0160c20fc0751) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x2690127c0ac4049f08130127c1464049f08390127c0e74049f06d30127c1044049f00cd0127c01fc049f05970127c035c049f00d90127c036c049f008d0127c1804049f008f0127c164c049f04410127c110c049f03a90127c0b94049f058d0127c09cc049f05db0127c09ec049f05870127c0fac049f05830127c1754049f05790127c16d4049f00990127c138c049f06f90127c19dc049f031d0127c0ba4049f00210127c0f04049f033b0127c08ec049f02190127c1834049f04eb011740876001e021d8024808760056021d8189808761056021d810e8093e04d202aa810ec003c043b0049010ec00ac043b0499010ec10cc043b0313010ec16a4043b041f010ec169c043b05a5010ec13dc043b041d010ec1b24043b0707010ec19bc043b0491010ec123c043b0463010ec1184043b045f010ec1234043b0465010ec1f24043b0813010ec1b4c043b0597010ec164c043b058d010ec161c043b0583010ec1754043b0579010ec0244043b00cd010ec035c043b00d9010ec036c043b0281010ec0bec043b0411010ec0a44043b007f010ec0234043b0601010ec023c043b0317010ec110c043b05db010ec0fac043b021d0127c0ce4049f00010127c16d4049f00990127c00840df1021d81d3808760b4a021d803f808760602021d82d480876083e021d836480876083a021d8383808760b4e021d827b80876019a021d806d8087608c6021d82308087608be021d812280876043a024f80498093e0132) (ReplayFast.packedGroup 2 0x7c20ac001f05a90007c107c001f05a70007c1694001f04f70007c1074001f06c90007c1c1c001f066f0007c124c001f04910007c123c001f04630007c1184001f045f0007c1234001f04650007c003c005704310015c10cc005700490015c00ac043b0499010ec0874049f05a10127c0f5c049f05af0127c1e0c049f))))
def a3 : List (Nat × Nat) := [(7,0x38809303c01c00cc041), (72,0x6340e203e01e20ea04981e0082031), (317,0xfc07c832416e09303e00a4012007), (341,0x1c407e83e41e20e8072024c0f8078), (342,0x7883b817c0bb05782b414c02e)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x26f813a809be03ce026f82e0809be063a026f809c8056a049f04930127c1194049f04790127c11c4049f049b0127c074c049f06e300f3401ae1056006b8181801ae016e006b805d801ae017a006b8058801ae0a32006b8024801ae073a006b81c5801ae0fe6033a8024c169c009304850024c16ac009304930024c1194009306df0024c11c40093046f0024c126c009300e101bd400360b4e000d824280036001e000d82d5800360562000d8024800360dbe000d812780036001a006b805b801ae0176006b81bd801ae08de05188006c093c001b02b10006c003c001b00490006c09cc001b039f0006c1234001b04910006c123c001b07570006c1634001b05930006c165c001b06d30006c124c001b03990006c16b4001b05a70006c1214001b05ab0006c1b7c001b02f70006c12b4001b02a90006c1264001b04950006c16a4001b041f0006c1694001b04f70006c1074001b06c90006c1c1c001b046b0006c0334001b00d50006c0364001b01810006c003400d707710035c1da400d7026f0035c0dec00d7051f0035c1b5400d702b50035c18d400d703610035c0b6c00d700a30035c0e5400d700c90035c031c00d7010d0035c01d400d7006b0160c188400d9027382d3809ce090a027382d5809ce06520273810b809ce056e027381688149a001b05190006c16a4001b041f0006c1b24001b05a50006c1074001b07070006c169c001b04f70006c0334001b00d70006c1234001b04910006c123c001b02b10006c093c001b07570006c1634001b05930006c165c001b06d30006c124c001b03990006c16b4001b04850006c16ac001b000f0006c0124001b06df0006c0bdc001b04ad0006c0aa4001b04950006c11b4001b04690006c0e7c001b02730006c1904001b06670006c0494001b02f90006c02fc001b00c10006c022c001b02070006c0b94001b02150006c0d84001b02910006c0e54001b02db0006c150c001b05390006c0d0c001b000d01c740a4603020291806a80a460d92029182d580a460b520291808680a4600ea0291826580a460196006c8139c093c04e702b10139c0e7c04e705190139c16a404e7041f0139c1b2404e705a50139c107404e707070139c169c04e704f70139c033404e701810139c035c04e700d10139c0e6404e7036f0139c121404e705ab0139c003c04e700490139c1b7c04e702f70139c12b404e702a90139c0bb404e702810139c20ec04e701730139c145c04e702730148c05f4052300c10148c030c052301650148c02740523008d0148c18040523008f0148c0c5c0523038f0148c0ad4052302b30148c0934052302db0148c0c2c052303430148c0e54052300030148c01ec052301030148c192400a5028181cf80a060a32028182d480a06083e0281836480a060b4a0281820e80a060e0e028182d380a0609ee0281806680a0602ba0281806b80a06095a0281824280a06063e0281841580a060b560281823680a0608d20281833380a06024a0281817c80a060182028180ad80a06040e0281839280a0606360281810a80a06041a0281826a80a0606c20281816d80a06021a03948139c0e7c04e705190139c16a404e7041f0139c1b2404e705a50139c107404e707070139c169c04e704f70139c033404e701810139c037c04e700d70139c034404e707570139c163404e705930139c165c04e704850139c16ac04e706df0139c0bdc04e704ad0139c124c04e7071f0139c124404e7048f0139c123404e701730139c145c04e705530139c05f404e700c10139c030c04e701650139c10b404e7008d0139c180404e705bf0139c0c5c04e7038f0139c173404e702b50139c0acc04e7024d0139c0b6c04e7030b0139c0d0c04e703950139c100c04e7007b00294093e0b4e024f82428093e0b56024f80078093e0092024f836f8093e05ee024f82568093e0562024f81548093e0b52024f820f8093e0b4a024f827b8093e083a024f83648093e0e0e024f80588093e019a024f806b8093e01b6024f8127809ce0a320273803f809ce0cce02738046809ce0c0202738047809ce062e0273815a809ce056602738168809ce05b602738134809ce0f8a027380a2809ce013606be8134c169404d3007f0134c16a404d3041f0134c1b2404d3041d0134c1c1c04d305a70134c13dc04d300b10134c033404d301810134c036c04d3031f0134c16ac04d302ed0134c1d5404d307730134c052404d306450134c1afc04d307590134c138c04d305ef0134c032404d302e90134c0fbc04d306270134c05f404d300050134c001c04d3081b0134c042c04d3010d00164093e0b52024f820f8093e0d92024f82d28093e083a024f83838093e0b4e024f827b8093e0162024f80668093e0302024f806d8093e01b2024f82428093e0b56024f80248093e0dbe024f817b8093e0562024f824c8093e092a024f818f8093e1056024f81768093e08d6024f83b88093e0e86024f83b48093e0ede024f828f8093e0daa024f81758093e043a024f80498093e0c72024f83f48093e09d2024f830b8093e0a0a024f83b68093e0292024f83228093e0eaa0618810ec1c1c043b05ab010ec16a4043b05a7010ec1694043b0781010ec0e34043b014903ac40126056200498415801260b520049820f801260b4e004982d28012609ee0049820e801260d92004983838012609260049824880126091e004982468012608ca004981bb8012607a6004981ce801260d7200498058801260b0200498066801260b0a004982c5801260b22004981ee801260cba00498015801260ee200498407801260716004981ed801260ee607668015c1234005704910015c123c005704650015c20ac005703770015c1ae4005705810015c16140057058b0015c1644005703dd0015c1974005705a90015c107c005706c90015c16940057041d0015c1c1c005705a70015c13dc005700b10015c0334005700db0015c035c005704930015c0f4c005705a10015c16bc005705190015c01fc005706670015c211c005707290015c026c0d7d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x82b00e9c0ddc03a706b900e9c160403a7058500e9c162c03a7059100e9c0f7403a7065d00e9c167403a7049300e9c0f4c03a705a100e9c16bc03a703e100e9c170c03a705a900e9c107c03a706c900e9c169403a7041d00e9c1c1c03a705a700e9c13dc03a7006b00e9c033403a7077100e9c0e2c03a7018100e9c057403a7039d00e9c1d1403a701c100e9c0c8c03a702a700e9c0f6c03a7020900e9c0cec03a701d3013ac125c04eb05c5013ac05040a2d01d382d58074e0b4e01d384158074e073a01d381098074e08ca01d381bb8074e091a01d382488074e091e01d381ef8074e0da601d382cb8074e0b2601d382c68074e0b0e01d382c18074e0baa01d382bc8074e0d7201d382c08074e0b0a01d382c58074e0b2201d381ee8074e0cba01d381c58074e0b5201d3820f8074e0d9201d382d28074e083a01d383838074e09ee01d380668074e030201d3806c8074e01aa01d382498074e08c601d382308074e08be01d3824d8074e0b8201d380e9809d6027202758329809d6082a02758050809d6019202758063809d6012a0275800c809d6002e0275800a809d60aea027582da809d6076a027581ad809d6078202758244809d60f6e027583ce809d605ea027583f180da204df02fb0137c093c0399020982d3808260382020983a2808260b56020981098082605f60209824280826063e02098383808260b52020980f7808260f7a020980c380826049e020983df80826039a02098104809be062e) (ReplayFast.packedGroup 0 0x3a7048d00e9c124403a7048f00e9c119403a7))))
def a4 : List (Nat × Nat) := [(6,0x7101f20e704981e00cc041), (21,0xe203f0150093038819808202f), (36,0xe203f41f20e6054824c05c02c), (53,0x7101f20e604981c4082031), (233,0x3880fc07c8398152093038819808202e), (270,0x1c40a083f815c0ac04f024c12007101f00c005e02c), (295,0x1cc0be05d82c015e0a9053029412602e), (308,0x1c407f03e41c00d9057024c0fe07103481980c804802080bc052009), (311,0x3a01cc0be05d82e01600af054829812602e), (313,0x3880ff07e83e41ce093), (320,0x3880fe07e83e41ec0ae054024c0e206e032810406002e), (328,0x71028209e03f81d80e206f030810403e016)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x21b82bc816d203bf05a900efc107c03bf06c900efc169403bf041d00efc1c1c03bf05a700efc13dc03bf00cd00efc036403bf051900efc103403bf004500efc0bfc03bf018100efc037403bf00d700efc19bc03bf02ed00efc18f403bf008d00efc180403bf00c500efc0b9403bf015300efc0fc403bf021b00efc18ec03bf0371030d4069e05d601a7817c8069e03be01a7831e8069e05ca01a68112c12b4044b05a70112c1214044b05ab0112c16a4044b05a50112c0c9c044b020f0112c0aec044b01970112c08140569022382488088e08c6022381138088e044a02238111817e203f7059300fdc163403f7058700fdc160c03f7006b00fdc00d403f705ab00fdc169c03f7021300fdc16a403f7041f00fdc1b2403f705a500fdc107403f7070700fdc13dc03f700cd00fdc036403f7051900fdc103403f7004500fdc060403f700d700fdc121403f7031f00fdc119403f702fd00fdc102c03f700c900fdc025403f706b900fdc175403f7058100fdc15e403f7058500fdc162c03f701fb0154c065c055302f90154c08140553063d0154c0234055306010154c0acc055301530154c16c40553063b0154c0934055306bb0154c001c0f8d01fb817f807ee09f201fb82db807ee03f602a9814980aa605f202a9834a80aa60a4601e6813ac16a404eb041f013ac003c04eb000d013ac01ac04eb06c9013ac169404eb041d013ac1c1c04eb05a7013ac13dc04eb00cd013ac036404eb001d013ac146404eb040d013ac011404eb05ab013ac20ac04eb0485013ac0bfc04eb017b013ac00d404eb021d013ac165c04eb0593013ac163404eb0587013ac160c04eb025d013ac1b7c04eb052f013ac127404eb04ad013ac122c04eb0213013ac060404eb00d7013ac0c7c04eb046d013ac11a404eb046b013ac119404eb06ad013ac028404eb00a3013ac1ae404eb03fb013ac0bf404eb00c9013ac160404eb0211013ac161404eb02b7013ac162c04eb07c5013ac175404eb02750154c081c055301970154c0c8c055301fb0154c05fc0553031d00f3409d60af20275828c809d6081a027582d3809d6090a027582d2809d608c602758230809d608be0275817c809d6040a0275831e809d60c0202758159809d607d2027582d8809d6049a0275835d809d6000605b4810ec124c043b0491010ec123c043b048d010ec1b4c043b07cf010ec1954043b042102d64074e092601d382488074e091e01d382468074e0b9201d381de8074e0da601d382d681952032f05ab00cbc169c032f021300cbc1c1c032f046d00cbc11a4032f020700cbc0c8c032f017f00cbc0c74032f01e700cbc065c03c9003582d5800d60b4e00358109800d60a3200358206800d605fe003582d4800d6083e00358364800d60b4a0035820e800d60e0e0035827b800d6019a003580ae800d601b20035806b800d6063e00358415800d6092600358232800d6062600358333800d6024a00358329800d602720035824d800d605f200358045800d602b60035825f800d60ae20035817e800d6014200358070800d6063a0035801a8074e078201d380f28074e0326033a80bdc0e7402f7083b00bdc1b7c02f7031302974011605fe0045804b80116026a00a2800ec16a4003b041f000ec1b24003b05a5000ec1074003b0707000ec169c003b04f7000ec003c003b000d000ec01ac003b00cd000ec0604003b00d9000ec0354003b0485000ec16ac003b0493000ec11b4003b0463000ec1184003b045f000ec11ac003b0465000ec1dc4003b01d3000ec122c003b06df000ec1d0c003b02f7000ec11c4003b049b000ec1da4003b0319000ec0384003b0275000ec0874003b02a9000ec20ec003b036f000ec0e7c003b0653000ec04e4003b02fd000ec0324003b00c7000ec0254003b00a1000ec0844003b06d5000ec0b9c003b0203000ec0d84003b0685000ec1f64003b0599000ec1654003b058f000ec1764003b0583000ec1754003b0579000ec0b04003b0749000ec05ec003b0045000ec16d4003b001b000ec0074059303530164c0e440593025b0286405ee08d2017b8233805ee08d6017b817a805ee00e2017b825a805ee036207a88022c0d84008b05a50022c011402f704ad00bdc16a402f7041f00bdc1b2402f7041d00bdc1c1c02f705a700bdc13dc02f700cd00bdc057402f700dd00bdc035402f7048500bdc0c7c02f7066f00bdc01b402f7006f00bdc043402f703f500bdc0e5402f700c500bdc0b6c02f7017b0164c0ad40593031700ad40b0608c602c1823080b0608be02c1800a80b0600e602c183f1816d2055305a90154c107c055306c90154c16940553041d0154c1c1c055305a70154c13dc055300cd0154c1dc4055301810154c036c055300d90154c0c7c055302ed0154c024c055306390154c1dbc055306170154c1f14055302090154c1fa4055307550154c10240ce1021d82d480876083e021d8364808760b4a021d820e808760e0e021d82d38087609ee021d8066808760ee2021d824280876063e021d82d58087608da021d82348087608d6021d81bd80876071a021d83b7808760292021d8175808760eb2021d810e80aa605d202a9801280aa6042a02a980d980aa6040e02a9818780aa606460724813ac16a404eb041f013ac1b2404eb05a5013ac107404eb0707013ac169c04eb04f7013ac033404eb00db013ac036404eb05ab013ac11b404eb046b013ac0be404eb0201013ac084404eb02fd013ac082404eb0653013ac0dec04eb038d013ac052409990209841d808260f8a020980a48133203a705a900e9c107c03a706c900e9c169403a7041d00e9c1c1c03a705a700e9c13dc03a7006b00e9c033403a7077100e9c036c03a700d900e9c20ac03a7049300e9c124403a7048f00e9c123403a7046500e9c0ddc03a703d300e9c168403a7038b00e9c1ae403a705af00e9c160403a7058500e9c162c03a7059100e9c0f7403a7065d00e9c074c041303010104c024c041306390104c211c041307290104c099c041300a70104c0be41041) (ReplayFast.packedGroup 3 0x1a7812d8069e100e01a7800d8069e002601a7810d8069e011a01a780ab8069e0c0201a7812a8069e061a01a782458069e042601a780c08069e08da01a782358069e044a01a7828a8069e042201a780d38077e047e01df81198077e074601df81d08077e00ee01df80858143a034f05a900d3c107c034f051900d3c1034034f02ff00d3c1b24034f05a500d3c1074034f070700d3c169c034f04f700d3c0334034f00d900d3c0294034f02e700d3c04ec034f05ab00d3c084c034f00d700d3c1214034f049100d3c11b4034f046900d3c118c034f022b00d3c17e4034f019300d3c069c03bf020700efc0c8c03bf02af00ef4086e08c6021b82308086e08be021b82328086e0812021b80408086e0baa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1a780668069e01ae01a7806c8069e008a01a782d58069e105601a782428069e05fe01a780bd8069e006a01a7810e8069e0b2e01a782c98069e0b1a01a782c38069e0b0601a7812e8069e095a01a780708069e0dbe01a782978069e093a01a7809d8069e100a01a783278069e0f8a01a780fd8069e014a01a7827e8069e094201a781738069e0446) (ReplayFast.packedGroup 1 0x69e001e01a7813a8069e003a01a7828c8069e081a01a782d28069e083a01a780068069e00d601a782d48069e083e01a783648069e0e0e01a782d38069e09ee))))
def a5 : List (Nat × Nat) := [(14,0x7101f20a904981e00cc041), (26,0x7101cc0af054024c0e206502080c005c02d), (34,0x9601c40d603c01d80c005a024), (189,0x3e41760b805702b015009303e01a80cc02e), (203,0x1c40bf03f81700af055029812609103f81e807c02e), (211,0x1c407c824c122078033010405c02d), (233,0x1a6419c09303501980c804e), (253,0x1a183880fe07c83d01d40e807302bc15009303f81e00e206d02080b805a02b), (260,0x9703f815c09303881a80cc06401f00c0054026), (269,0x1740126037014809c014004), (270,0x6af04981a80cc064), (273,0x7603a81b80cd062024c11804c), (274,0x7102fc0fe07e83ec1f20e806e82bc12609103f81e007c02e), (314,0x1c407c824c0f006c033010405c02d), (352,0x2bf047812604101f00dc05a01f00d004401a00a)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5ab009bc169c026f0487040e400d60a32003582d4800d6083e00358364800d60b4a0035820e800d60e0e003582d3800d609ee00358035800d6019a0035806b800d6006a01378180804de00fe013780a4804de09e601378333804de104207c4801ac1464006b05a9001ac107c006b06c9001ac1694006b041d001ac1c1c006b05a7001ac13dc006b006b001ac0334006b015d001ac035c006b0485001ac0c7c006b082b001ac16ac006b0493001ac11ac006b0465001ac069c006b0313001ac199c006b0125001ac1044006b049b001ac0be4006b00bf001ac0304006b0571001ac022c006b0821001ac00d4026f06df009bc12b4026f00e1009bc0ae4026f073b009bc14bc026f039f009bc1b54026f052b009bc0d84026f0291009bc0b6c072900358172800d6104200358415800d60b56003582d3800d60716003581ce800d607b6003581e0800d6090e003580e8800d60f4200358109800d60f3a003580c9800d606d200358148800d60676003581e4800d60012003582a180d2a0017001b0005c0074001705190005c16a40017041f0005c1b24001705a50005c1074001707070005c169c001704f70005c003c0017000d0005c01ac001700cd0005c0604001700d70005c12140017082b0005c16ac001704690005c119c0017031b0005c00d4001702fd0005c03240017044f0005c0594001701530005c05ec001702f90005c01fc001708210005c069c001703130005c1044001701370005c077c0017008b0005c0e74001703db0005c0b94001701970005c0cec001700090005c002c044f034b0113c0ea4044f024d00d640596006a01658227805960b52016582d58059601920165800d80596003a0165828c80596083e01658364805960b4a0165820e805960e0e016582d38059609ee0165800780596001a0165803580596019a016580c08059601ae016582428059602ca0227836f8089e095a0227817b8089e03f6022781808089e00fe022782798089e0cce022780468089e0c02022780478089e10420227818b8089e0f8a022780bf8089e06460227815a8089e05660227816d809a203f7082b00fdc089c034d016584158059600560165811380972006b001b001ac0074006b05a9001ac107c006b06c9001ac1694006b041d001ac1c1c006b05a7001ac13dc006b000f001ac0034006b006b001ac0334006b00df001ac20ac006b05ab001ac124c006b0465001ac00d402cb01fb00b2c089c02cb01a700b2c0c6402cb044d00b2c04cc02cb049b00b2c154c02cb01650115c0e2c04570487040e40596095e0165828c805960b520165820f805960d92016582d280596083a01658383805960b4e0165827b80596019a016580c08059601ae0165806880596090a01658415805960b5601658249805960e3e0165824880596091e016582468059609160165836f80596103a016582a58059605ee016583f68059606fe016582c3805960c9e016582c680596071a016582c98059602fe016580be805960b2e01658191805960182016580618059602ca022b8216808ae056a022b8159808ae0c02022b82df808ae05b6022b8185808ae06fa022b82e6808ae0706022b8126808ae0682022b8201808ae00f600528113c1464044f05a90113c107c044f06c90113c1694044f041d0113c1c1c044f05a70113c13dc044f006b0113c0334044f01810113c035c044f04850113c16ac044f04930113c11b4044f046b0113c1194044f03130113c199c044f049b0113c0be4044f00c10113c2084044f02210113c122c044f06df0113c0384044f02b90113c0a04044f073b0113c080c042102218415808860d9202218383808860716022181ce8088607b6022183d780886064e017e80fdc00d403f7031b00fdc16a403f7041f00fdc1b2403f705a500fdc107403f7070700fdc169c03f704f700fdc01ac03f700cd00fdc037c03f700d700fdc121403f7082b00fdc16ac03f7049300fdc119403f7015300fdc112c03f7017b00fdc0be403f700bf00fdc030403f7082100fdc069c03f7031300fdc04dc03f7049b00fdc077c03f7038b00fdc0e7403f703db00fdc0ed403f7048700fdc074403f707af00fdc084c03f7014700fdc0c9c03f703c100fdc154c03f7079d00fdc0da403f7029100fdc015c03f703c900fdc1bec06b501df82498077e08ca01df824d8077e063a01df82d38077e090a01df82d58077e0dbe01df80708077e057201df839d8077e073e01df81c88077e04fa01df80a38077e0442039280d3c16ac034f05a700d3c20ec034f025d00d3c0874034f021300d3c122c034f00e100d3c165c034f07b100d3c164c034f07ed00d3c16340b0d017b828c805ee0cce017b8046805ee04ba017b817b81b7a006b0519001ac16a4006b041f001ac1b24006b05a5001ac1074006b0707001ac169c006b04f7001ac01ac006b00cd001ac036c006b00d7001ac0c04006b007f001ac1afc006b04f3001ac199c006b0149001ac0514006b082103e24006e003a001b828c8006e0b52001b820f8006e0d92001b82d28006e083a001b83838006e0b4e001b827b8006e001e001b80068006e00d6001b80668006e01b6001b806c8006e01ae001b82068006e003600358049800d609d20035835e800d602a606be800dc16a40037041f000dc003c0037000d000dc01ac003706c9000dc16940037041d000dc1c1c003705a7000dc13dc003700cd000dc03640037001d000dc14640037040d000dc0114003702ff000dc035c00370485000dc20ac003705ab000dc118c00370461000dc117c0037017b000dc00d40037025d000dc1b7c003704ad000dc03840037052f000dc13f40037049d000dc12840037021d000dc165c00370593000dc163400370587000dc160c0037057f000dc15ec00370275000dc04ec00370805000dc193c003707c5000dc07ec003700a5000dc0b9c00370223000dc096c00370807000dc006c034f001300d3c086c034f063d00d3c1804034f02e500d3c069c03bf057300efc16e403bf033300efc000c0fc9) (ReplayFast.packedGroup 3 0x58d00bdc164c02f7059700bdc1b4c02f7021d00bdc204c02f705af00bdc168c02f7017300bdc05f402f7051700bdc0c3c02f7042700bdc0c8c02f700c100bdc1f6402f702b500bdc023c02f7059900bdc0b6c02f702e500bdc165402f7038300bdc087c02f7058f00bdc03bc02f7010d00bdc12cc02f7032f00bdc0d7c02f7017b00d3c1dcc0bb1017b82d5805ee0b4e017b8234805ee08d6017b8109805ee032601b280b2c12b402cb048500b2c0a9c02cb02d1015a400d60b4e00358242800d61056003582d5800d6092600358232800d6006a0165818c80596028a016580a08059609360165825780596026e016581c58059606f6016581c6805960dbe0165815b8059605a20165810981452026f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb00acc007402b3001b00acc00d402b3015b00acc0c5c02b3016500acc121402b305ab00acc1b7c02b302f700acc12b402b3048b00acc146402b3012d00acc049402b3015900bdc0c2402f7018100bdc035c02f7049300bdc124402f7048f00bdc118402f7048d00bdc125c02f7013700bdc153402f7038700bdc1fb402f7037d00bdc161c02f7) (ReplayFast.packedGroup 1 0x2b305a700acc1c1c02b3000f00acc0c7c02b3000d00acc01ac02b305a900acc107c02b306c900acc169402b3041d00acc13dc02b300cd00acc057402b3))))
def a6 : List (Nat × Nat) := [(5,0x7101f209303c01b40cc041), (13,0x7101f209303c019808202d), (26,0x7101f20e6054024c0e206f036019808202c), (155,0x1c407c839415a093), (172,0xe203f41f20e504981e00cc041), (178,0x1fe0fd07c83a016e078), (253,0xe203e41cc0a804981c40dc06a033010405c02c), (272,0x38817e07f03f0126076037010405c02c)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6f81eb801be006a006f81c4801be0f5e006f815b801be07b2006f8193801be039e006f8006801be0b4e006f80e2801be0426006f824a801be0b52006f820f801be0d92006f82d2801be083a006f8383801be09ee006f8066801be0ec6006f828c801be0302006f80ae801be01ae006f806a801be019e006f8007801be018e006f804e801be07fe006f81fd801be0f96006f8333801be024a006f805f801be0182006f8037804b602fe012d82ba804b6063a012d80aa804b6077e012d8354804b60326012d80ca804b60672012d8372800e200df031f0037c056c00df05710037c0c7400df03bf0037c1aa400df01930037c065400df03670037c1b9400dd00798005801e60b5600798415801e607ae0079801a801e60712007983d7801e6056e007981ec801e6064e007980e7801e6001a007982d3801e6038a00798109801e6092a007982d4801e6083e00798364801e60b4a0079820e801e60e0e0079827b801e6019a007983b1801e60a32007980c0801e601ae00798232801e606ea00798246801e6092200798247801e60f920079824c801e6102600798369801e60b2e007982c9801e60b1a007982c3801e60b06007982ea801e60af200798007801e600f2012d80bf804b60aea012d818e804b60282012d81df804b60d52012d83e5804b60326012d8333804b6024a012d819c804b60436012d80028022a00f30519003cc169c00f305a5003cc11b400f30469003cc118c00f30461003cc117c00f30323003cc030400f30207003cc023c00f30483003cc0d2400f30007003cc000c0b69006b828c801ae0cce006b8092801ae0436006b81f48022a006b05a9001ac107c006b06c9001ac1694006b041d001ac1c1c006b05a7001ac13dc006b00cd001ac0364006b00d7001ac1194006b000b001ac0dd4006b048d001ac1244006b048f001ac1f24006b000d001ac1264006b0813001ac1b4c006b0597001ac164c006b058d001ac161c006b0583001ac1754006b0579001ac20ac006b03d7001ac003c006b05ab001ac0bfc006b00350035c0e6c00d7006b003cc1f2c00f30653003cc105400f30139003cc0bf400f300c9003cc031c00f30095003cc028400f300790096c1464025b06670096c0494025b021b0096c0fa40115007982d5801e61056007981eb801e60916007982d3801e6073600798109801e608d600798236801e604220079815b801e607b2007980e2801e603020079806a801e60d9200798383801e60b4a00798240801e60e8a007980cb801e6064600798253801e60672007982ba801e60c1600798160801e6077e007980ca80d9a00d705a90035c107c00d706c90035c169400d7041d0035c1c1c00d705a70035c13dc00d700cd0035c060400d700d90035c126400d700450035c0bdc00d7040d0035c146400d7080f0035c20b400d707450035c050400d70323028b400d601b60035806c800d6091a00358248800d6091e00358232800d606ea0035835c800d60b02003582c2800d60b16003582c8800d607ba0035832e800d60f9200358383800d60b52003582d3800d60b4a00358049800d60c7200358394800d60ed60035835f800d607b20035840781462001b048d0006c1244001b048f0006c1194001b000b0006c0dd4001b06b90006c1604001b05850006c162c001b05910006c0f74001b065d0006c1674001b07c90006c0f84001b082b0006c0f5c001b000f0006c16a4001b041f0006c169c001b05a50006c13dc001b041d0006c1b24001b07070006c170c001b000d001ac02dc006b00cd001ac0364006b001d001ac125c006b00e1001ac1704006b063901cd400760b56001d8245800760b52001d82d3800760926001d82368007608ce001d8232800760936001d82e2800760962001d80228007605ee001d82068007608fe001d824081462001b000b0006c1f24001b03e10006c170c001b048d0006c1244001b048f0006c1194001b03750006c1ae4001b05810006c1614001b058b0006c1644001b03dd0006c1974001b059d0006c16ac001b082b0006c0f5c001b048b0006c003c001b05a90006c107c001b05a70006c1694001b04f70006c1074001b06c90006c1c1c001b046d0006c119c001b03890006c0034003b0497000ec12c4003b0473000ec0a2c003b05c5000ec11fc003b0481000ec120c003b0519000ec0d24003b00bb000ec0334003b00d1000ec035c003b00db000ec0604003b001b000ec0e6c003b07af000ec073c003b02b7000ec0774003b03d9000ec07ac003b0141000ec145c003b0339000ec0304003b00c3000ec01e40c7d001b82d48006e0b4a001b80a28006e013606be8006c1234001b04910006c123c001b04650006c0dd4001b06b90006c1604001b05850006c162c001b05910006c0f74001b065d0006c20ac001b03d70006c16a4001b041f0006c169c001b05a50006c13dc001b041d0006c1b24001b07070006c124c001b049b0006c1704001b00e10006c0e6c001b00b10006c0334001b00d70006c1d8c001b05190006c01fc0ccd000b80078002e063e000b84158002e0b52000b820f8002e0b4e000b82d28002e09ee000b820e8002e0d92000b83838002e0b56000b82498002e08ca000b80068002e00d6000b80668002e02ba000b800e8002e0a32000b800d8002e00160035801a804b602b6012d8092804b6025a015981c58056604ba0159824380566103a0159818c8126a025b001d0096c1464025b000f0096c1c1c025b031f0096c0034025b006b0096c16a4025b041f0096c1b24025b05a50096c1074025b05a70096c13dc025b00cd0096c0574025b000b0096c006c025b00350096c056c025b012d00acc049402b3031700acc035c02b3048500acc20ac02b305ab00acc124c02b3046d00acc11ac02b3046500acc122c02b306df00acc12b402b302f700acc059402b3015900bdc126c02f7073b00bdc14bc02f7031900bdc0ae402f700e100bdc14ac02f701fb00bdc1f1402f7021100bdc0b6c02f7007f00bdc080c02f7066b00bdc09a4011d) (ReplayFast.packedGroup 3 0x55819380156056e005581ec8015600de0055803c80156082e0055820880156081e005583e5801560b6a005580a08015602fe005580be8015606460055806180156061e00558103801560906005581a48015600060055802a8049605ea012583fb80496096e06e48037c002c00df00350037c0e2400df039b0037c1ebc00df03270037c003400df05a70037c071400df05a90037c107c00df06c90037c169400df041d0037c1c1c00df04f70037c033400df00df0037c033c00df082b0037c0f5c00df000f0037c01bc024b05530092c0174024b03fd0092c0fe4024b00590092c0d9c024b07ad0092c0d64024b05090092c0ce4024b03c70092c03bc024b007d001c401be0016006f82d5801be1056))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5580c08015601a2005582328015606ea0055824680156092200558247801560f920055824c80156102600558369801560b2e005582c9801560b1a005582c3801560b06005582ea801560af2005584158015607ae00558007801560b56005582368015608d2005582318015608c20055822f8015608d6005581cd801560426005580e2801560f5e) (ReplayFast.packedGroup 1 0x55800680156092a005582d480156083e00558364801560b4a0055820e801560e0e005582d38015609ee005580668015600160055801a801560712005583b1801560a32))))
def a7 : List (Nat × Nat) := [(5,0x3880f904981e00cc041), (6,0x3880e604981e00cc041), (13,0xe204b80e206b01f00c005e029), (14,0x74038a87102580fd075039812607103300f006002d), (26,0x710126078033010406002d), (42,0x710126078033010406002e), (53,0x2e804a01500930388194070037018009001a00a)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6950055c06440dcd008982498022608da008982348022608ca0089823a8022608e60089824d80226038a0089810380226094e01e6803cc038400f305ab003cc073c00f305a7003cc084c00f30487003cc0bfc00f30493003cc119400f30287003cc077400f30473003cc126c00f30721003cc07140559006f82d5801be090e006f817f801be0b4e006f82d2801be0926006f8236801be08d2006f8232801be066e006f8198801be0e6a006f8143801be0426006f80e7801be01c2006f80ee801be08ea006f8239801be040e006f80e28126a007f02fb001fc16ac007f0487001fc169c007f05a5001fc13dc007f0707001fc16a4007f0171001fc181c007f02f5001fc00fc00df03370037c0cc400df07350037c200c00df02130037c1d0400df05310037c096400df03350037c1e7c00df00750195400fe0b56003f82d3800fe0b4a003f827b800fe0b52003f8383800fe02e2003f8303800fe05ea003f817d800fe090e003f8192800fe091e003f8234800fe08ce003f8246800fe0fee003f8177800fe0906003f82a8800fe035e003f8185800fe030a003f8129800fe007e006f81cb801be071e006f8143801be048e006f816e801be025e006f814f801be0536006f837e801be09460278801fc123c007f05a7001fc1544007f030b001fc1234007f0325001fc11a4007f02ef001fc16ac007f05a5001fc13dc007f05a9001fc1c1c007f0171001fc181c007f02f5001fc120c007f0467001fc06bc007f0185001fc094c007f0487001fc1eac007f0183001fc1b24007f0213001fc1ebc007f01cf001fc1444007f0327001fc0adc007f003f0037c01c400df070b0037c0d5c00df015f0037c157c00df057502a0400fe0b56003f82d3800fe0426003f82d2800fe09ee003f82d4800fe0e0e003f80b8800fe0c0e003f80c1800fe0d92003f81b1800fe06d6003f82af800fe02be003f82ba81502001f000b0007c20ac001f05a70007c1694001f04f70007c1c1c001f05ab0007c16a4001f000f001fc1464007f00ad001fc02cc007f00b9001fc0dec007f038b001fc0cbc007f0213001fc122c007f003f0037c05c400df06070037c1fec00df05370037c0e0c00df00750037c01ec00df035f0037c14440681003f82d3800fe0016003f8181800fe001a003f8007800fe0a32003f8059800fe015a003f81bd800fe1056003f81c5800fe0172003f8197800fe01c2003f802a800fe070a003f801f801be0fda006f82c3801be0b1a006f82c9801be0b2e006f8192801be0b4a006f820e801be0e0e006f80b6801be0c62006f822d801be062e006f8097801be043a006f81be801be048a006f8037801e605420079814780a7200df05ab0037c169c00df00b30037c02b400df037b0037c084c00df082b0037c0e2c00df03850037c169400df04f70037c1b2400df07070037c16a400df04930037c119400df031d0037c0a5400df07210037c0e3400df02830037c145c00df08370037c060400df02dd0037c181c00df03830037c0bd400df00750037c1e7c06bd005581c280156092600558232801560616005582a88015606820055807e8015601f6005581be8015607060055813580156048a0055816e801560a3a0055814e8015605060720801fc16ac007f05a7001fc084c007f05a5001fc0c8c007f015f001fc0e34007f02d3001fc0a54007f02b70167400d6064a00358383800d60b4e003582d2800d6068200358302800d6011207868007c0034001f082b0007c003c006b00b5001ac02ac006b0035001fc0e5c007f07910198400d6001a00358181800d6064a00358415800d60b4e003582d2800d609ee0035820e800d60e0e003582d5800d60b520035801a800fe0f22003f83dd800fe0f7a003f81a3800fe05ca003f80c3800fe0f72003f81d2800fe0c0e003f807e800fe01a2003f80b881e1a006b0745001ac16ac006b05a7001ac084c006b082b001ac1694006b04f7001ac1c1c006b05a9001ac0cec006b0337001ac1f6c006b06b3001ac1e34006b080f001ac14b4006b074b001ac0b74006b0607001ac0cd4006b02f5001ac01d4006b079f01954003e0b4e000f82408003e001a000f81818003e1056000f82d28003e09ee000f820e8003e0d92000f83838003e0b56000f82d48003e0926000f838f8003e0922000f81c28003e0716000f83f68003e0f22000f82458003e0b0e000f81978003e0fe2000f82c68003e0d12000f801f8003e015e000f82c98003e023e000f81bd8003e0b2e000f81098003e0fb6000f83598003e0382000f83a28003e0f1a000f82a48003e094e000f82968003e0f16000f82768003e03ce000f816e8003e0612000f81078003e0706000f81618003e061a000f808a8003e0232000f827d8003e020605be8006c0c0c001b03250006c20ac001b05a90006c107c001b05a70006c1694001b04f70006c1074001b06c90006c1c1c001b00b70006c02ec001b00bd0006c02c4001b05190006c0034001f038b0007c0cbc001f037b0007c1eec001f07bd0007c1d14001f03410007c0b94001f01870007c0c8c001f037d0007c04a4001f00fd0007c1ad4001f06870007c1394001f03830007c0d7c001f05090387400360b4e000d8240800361056000d82d28003609ee000d8383800360b56000d82d48003608da000d82348003608ce000d82438003608de000d823f80036001a000f81ce8003e0662000f82588003e0ec6000f83038003e05ea000f825a81fda001b046d0006c16ac001b04870006c119c001b05a70006c1204001b046f0006c11fc001b07f30006c1e8c001b07af0006c0af40675000b80078002e0016000d8006800d606060035805b800d601760035805e800d60162003581c4800d60a320035819c800d60fe6039a8006c0034006b0495001ac002c006b000f001ac16a4006b041f001ac169c006b05a5001ac13dc006b041d001ac1b24006b0707001ac0334006b00d7001ac036c006b0035002ac0e2400ab0763002ac146400ab00550037c006c00df007f0037c199c0f95) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5490059c0d4c0167015f0059c02cc016b0207005ac12a4016b02a1005ac091c016b019d005ac0914016b023b005ac068c016b01a5005ac0e54016b04f1005ac0e4c016b0545005ac0d84016b010b005ac1a04068500b381cb802ce0b4e00b382d2802ce09ee00b38364802ce0e0e00b382d5802ce0b5200b38296802ce094e00b3816e802ce054200b381ca802ce047600b3803b802ce072600b38303802ce030205748055c16ac015704870055c0bfc015705a70055c124c0157046d0055c119c015704650055c084c015707af0055c073c015700e10055c01e4015700890055c07740157067f0055c0a2c0157028d0055c0af40157018d0055c126c0157047f0055c0714015704830055c07a40157) (ReplayFast.packedGroup 2 0x2d6048e00b58122802d6072a00b581c7802d6025e00b5807c812f2016700ab0059c0e5c016702870059c16ac016704870059c0bfc016703250059c16a4016705a70059c16940167046d0059c11a40167046b0059c0844016701dd0059c076c016703270059c0adc016704750059c0b9c0167018d0059c0e7c0167))))
def a8 : List (Nat × Nat) := [(5,0x1c404981e00cc041), (6,0x38809303c81c4082031), (7,0x3880ac0498198082031), (26,0x1c40bc046015809804981e40b003801880b0052020), (31,0xe205e41fa0b0056824c0f207002080b8052010), (42,0x7e83a816e0b005782b012609103c81c00b202c), (55,0x1c407e82c015a09304801c005c010), (60,0xe203f41e20b005782b412602e), (68,0x1d40be05b82c015e0ad055029412602e), (85,0x3880fd05802bc15a09304881c008202e), (89,0x1c407e839c17c0b005682a812609103c81c008202e), (90,0xbc03c41a20ae049824410007903b00e005c029)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2c30055c0b4c0157025b0055c0d5c015700570055c187c015703630055c16d40157021b0055c14440157063d0055c000c068d000f82d58003e0916000f80058003e1056000f82d48003e0922000f82478003e091a000f82328003e0a32000f83c88003e06e6000f83ea8003e0d72000f81f08003e0b02000f82c28003e0b16000f82c88003e07ba000f832e8003e001e00ab8238802ae08de00ab81c2802ae015e00ab81e8802ae0e9a00ab8407802ae072e00ab82e1802ae012600ab82e0802ae08b600aa8057c20ac015f05190057c1e44015f000f0057c11bc015f03850057c0bdc015f048d0057c1244015f048f0057c1194015f03730057c1ae4015f05810057c1614015f058b0057c1644015f03dd0057c1974015f07d50057c16a4015f041f0057c1b24015f05a50057c1074015f07070057c169c015f04f70057c0034015f00cd0057c0604015f00d90057c002c015f03290057c057c015f00af0059c116c016706c70059c025c016705170059c112c014500af8007802be05ee00af8415802be0a3200af83c8802be0b5600af8245802be0b5200af820f802be0d9200af82d2802be083a00af8383802be0b4e00af827b802be001a00af8066802be02e200af8005802be064a00af8337802be0bb600af80b6802be061600af82a8802be068e00af807d802be080200af81e1802be0a6e03568007c1234001f04910007c123c001f04650007c20ac001f05190007c1e44001f03730007c1ae4001f05810007c1614001f058b0007c1644001f03dd0007c1974001f07d50007c169c001f04810007c16ac001f048b0007c16a4001f041f0007c1b24001f05a50007c1074001f07070007c13dc001f000d0007c0334001f01710007c0364001f000b0007c11b4001f04670007c11fc001f03210007c12c4001f07630007c0e14001f000f0057c07bc015f03970057c024c015f00ab0057c1cac015f076b0057c1104015f04150051402ae105600ab83c8802ae0b5200ab820f802ae0d9200ab82d2802ae083a00ab8383802ae0b4e00ab827b802ae001a00ab8066802ae0ec600ab81c2802ae091a00ab8248802ae091e00ab8232802ae06e600ab835c802ae0b0200ab82c2802ae0b1600ab82c8802ae07ba00ab832e802ae0faa00ab81f0802ae0b5600ab8245802ae02e200ab806c802ae001600ab8192802ae092600ab81e8802ae042e00ab8407802ae056e00ab824d802ae0b8600ab8371802ae0b8200ab820a802ae014600ab8220802ae02d600ab80b7802ae061600ab8191802ae0aa200ab836d802ae058e00ab81a3802ae04c600ab807d80f0a001f082b0007c1464001f07910007c16a4001f041f0007c1b24001f05a50007c1074001f07070007c169c001f04f70007c0034001f00cd0007c11b4001f05ab0007c122c001f04670007c1204001f047f0007c12c4001f07630007c0e14001f03210007c1234001f04910007c123c001f04650007c0dcc001f06b90007c1604001f05850007c162c001f05910007c0f74001f065d0007c1f54001f03e10007c05c4001f00d90007c002c001f03250007c124c001f000f0055c02ac015f03d10057c1d34015f080f0057c0adc015f03970057c126c015f05c30057c024c015f06e30057c1704015f04150057c028c015f04410057c05ac015f016f0057c0c2c015f03230057c1544015f06db0057c0b1c015f03470057c098c015f00fb01e1402ae0b4e00ab828c802ae090200ab8192802ae0e0e00ab82d2802ae02be00ab8395802ae0c0600ab818b802ae074a00ab80c38071a001f05a70007c1464001f04810007c1c1c001f05ab0007c1694001f02010007c085c001f01cd0007c0f44001f03170395400360016000d8192800360b4e000d82d28003609ee000d820e800360d92000d8383800360b56000d82d48003608da000d82348003608ce000d818180036001a000f8007802ae05fe00ab8243802ae00de00ab828c802ae090200ab8237802ae08fe00ab8055802be096200af83b1802be0c0e00af8344802be05ea00af8056802be066e00af83fa802be096a00af83d5802be0ff200af810a814fa015b05190056c11bc015b05ab0056c169c015b04930056c1194015b06cb0056c1cb4093500ab8415802ae0b4e00ab81e7802ae0a6a00ab83c8802ae0f1a00ab819d802ae015e039c8037c16ac00df04870037c0bfc00df000d0037c0c0c00df082b0037c16a400df041f0037c169c00df05a50037c13dc00df06c90037c1c1c00df00ad0037c02e400df003f0037c0f3c00df039d0037c0cec00df02130037c1ebc00df01cf0037c200400df03270037c18b400df055f0037c064400df07050037c0ed400df03c10037c0da400df035b0037c01c400df00570037c181c00df05ff0037c1a0c00df03db0037c0d2c00df07510037c120c104d003f82d5800fe090e003f817f800fe1056003f82d4800fe007e006f8037802ae015600b381cb802ce050e00b38059802ee041600bb8106802ee0c5a00bb80ee802ee03b600bb823e802ee031a00bb826a802ee058600bb816e81e120167082b0059c02ac016703970059c02dc016705ab0059c124c016704650059c02d4016700b3024d402de050e00b782d5802de090e00b7817f802de0b5200b78236802de08ce00b78258802de08e600b780ee802de03ae00b7823f802de041e00b780c7802de031a00b78388802de058600b7816e81e12016b0487005ac11b4016b046b005ac0ae4016b01d10108402ce015600b381cb802ce050e00b382d5802ce090e00b3817f802ce105600b382d2802ce083a00b38383802ce0b5200b382d3802ce092600b38236802ce08d200b38232802ce093200b38059802d605fa00b58107802d60e6e00b581cf802d602be00b5805a802de016e00bb8273802ee094e00bb8254802ee053600bb8103802ee05ba00bb823a802ee08ee00bb80eb802ee058600bb80c7802ee031a0784805bc0e5c016f02a1005bc0a7c016f0317005bc09ac016f02dd005bc12f4016f038f005bc03e40729) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xab806b802ae092200ab8247802ae091a00ab8232802ae0d8e00ab821e802ae063200ab8225802ae089a00ab8409802ae0d7e00ab83e0802ae0aa600ab8369802ae0b2e00ab8402802ae0b2600ab82c6802ae0b0e00ab83ab802ae0b0600ab8109802ae0baa00ab82bc802ae015600b98059802e606ba00b9802b802e60c3e00b981b5802e6015e00b9828881aea0167025b0286402be05f600af8231802be08c200af822f802be0b6a00af810d802be0006063c8055c16ac015705a70055c084c015702fb0055c122c015705a90055c107c015706c90055c16940157041d0055c1c1c015704f70055c0334015700d90055c035c0157082b0055c118c015704610055c117c015702b70055c18740157) (ReplayFast.packedGroup 2 0x5cc0c8401730455005cc124c017307d5005cc16bc017305a3005cc0adc017302d3026a402ae083200ab82d4802ae083e00ab8364802ae0b4a00ab820e802ae0e0e00ab82d3802ae09ee00ab8006802ae019a00ab806c802ae014600ab818d802ae0e5e00ab8005802ae08b600ab8190802ae001e00ab82d5802ae091600ab806f802ae01b6))))
def a9 : List (Nat × Nat) := [(6,0x1c40498198082031), (7,0xe203f41260910380198082028), (31,0x7101fa0b0056824c0f207002080b8052010), (55,0x71015a09303c8104062029), (85,0xe806ed0e203f415809304881f80ea070033010405a02a), (86,0x7101e20e405802b4126028), (87,0x1740afc12804980dc06002d0148064014004), (89,0x1fa0cd05e0274126091), (90,0x1fa0eb05f02ec15a093), (91,0x1c407e83c41ca0b0056824c12207c), (92,0x74107e83b017609303f01f00ea070)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4b82d58012e0b4e004b81ab8012e06a2004b81698012e050e06fe8001c1694000705a70001c1c1c0007041d0001c002c0007000d0001c16a40007041f0001c1b24000704f70001c0334000700d70001c05c40007000f0001c004c000700bd0001c0bec000702eb0001c16ac0007048b0001c036c000700d30001c0c94000704930001c12440007048f0001c118c000704610001c117c0007048d0001c1194000703d10001c0f54000703790001c168c000707c50001c16bc000703190001c204c000706d30001c165c000705930001c1634000705870001c160c000705d50001c15e40007010b0001c012c0007008d0001c184c0007016b0001c0bdc000704170001c10340007040f0001c0c2c0007038d0001c1544000702870001c07e4000701dd0001c0d340007003f0001c075c000702fd0001c013c000700030028c1be400a302e70028c063400a305b50028c0ff400a304d701ae4012e001e004b80098012e0216004b82328012e06f2004b835c8012e0b02004b82c28012e0b16004b82c88012e07ba004b82468012e0922004b82478012e0926004b81ea8012e0b46004b82d78012e0b4a004b82d38012e0e0e004b820e8012e0016004b80068012e0b52004b820f8012e0d92004b827b8012e019a004b806b8012e02e2004b805e8012e0f8a004b818c8012e1026004b83698012e0b2e004b806a8012e01a6004b82348012e08ce004b80978012e0b62004b8025801460186005180b18014602d2005180288014e05de005382418014e0aa2005380c58014e0496005380d78014e07960053817a8014e037a005380dc8014e06ba005381b58014e00ae0053834b8014e00da005382dd8014e020a005382de8172a00a304650028c0de400a3048d0028c124400a3048f0028c1b4c00a305970028c164c00a3058d0028c161c00a305830028c175400a305790028c1ae400a305810028c161400a3058b0028c164400a303dd0028c0bec00a305ab0028c122c00a305a90028c107c00a306c90028c169400a3041d0028c1c1c00a305a70028c13dc00a300cd0028c047c00a300df0028c034400a304630028c118400a3045f0028c0d3400a307a70028c0d7400a305370028c143400a303cb0028c0c3400a3007b0028c046c00a306570028c014c00a30051004ec100c013b0003004ec16ec013b05b5004ec172c013b009d008cc16f402330177008cc10b40aa5004b81e88012e08ca004b81bc8012e0d72004b82c08012e0b0a004b82c58012e091a004b82488012e091e004b82498012e07aa004b82d18012e0b5e004b82d28012e0b4e004b83838012e083a004b80058012e001a004b82d48012e083e004b83648012e09ee004b80668012e01ae004b80b88012e001e004b80098012e017a004b83e28012e0632004b84098012e0da6004b82cb8012e025e004b82d88012e048a004b818b8012e0216004b817d8012e01ba004b81928012e0cde004b80628012e02da004b81858012e0aa2004b81a68012e00960119807d804660c7a011981e580466071a0119816e80466050e011980fc80a6a021705ab0085c122c021705a90085c107c021706c90085c16940217041d0085c1c1c021705a70085c13dc0217000d0085c0334021701710085c002c021703250085c19bc021700c10085c05bc0217016d0085c02140217030b0085c176c021705510085c0d34021704010085c03ec0217035d0085c14dc079500bd817d802f6064a00bd840a802f6024e00bd8060805ba017702fb005dc16a4017705a5005dc01fc0177009b005dc20540f8900ab82d5802ae091600ab82d3802ae08da00ab8235802ae042e00ab815b80842002705ab0009c122c002705a70009c11b40027046b0009c02ac002702fd0009c004c01770217005dc0adc0421001380558004e002600bb8005802ee08b600bb8007802ee05d600bb82d4802ee07a200bb83e2802ee03f200bb804d800fa015700130055c002c0157045b0055c1154015704190055c003c015702fb0055c0bac015705a90055c107c015706c90055c16940157041d0055c1c1c015705a70055c13dc0157000d0055c0334015700db0055c035c015704930055c12440157048f0055c1234015704650055c02ac017703d1005dc0de4017705a3005dc1f1401770287005dc07e4017706b9005dc16bc01770319005dc00fc01770581005dc204c0177007f005dc1afc01770585005dc1b4c0177008d005dc18040177031d005dc162c01770597005dc0c5c017705b1005dc0914054100ab8005802ae08b600ab820c802ae05f600ab82d4802ae083e00ab8364802ae0b4a00ab820e802ae0e0e00ab82d3802ae09ee00ab8006802ae019a00ab806f802ae01ba00ab806d802ae01ae00ab8337802ae0b5600ab8234802ae08d600ab810b802ae0ea200ab815b802ae0f5e00ab839b802ae072e00ab803f802ae0d7e00ab837c802ae011a00ab833b802ae05d200ab80b3802ae077600ab8411802ae018a00ab8228802ae0aa600ab8033802ae099203628009c0c84002705ab0009c122c0027082b0009c169c0027046d0009c118c0027046b0009c1194002700130055c0e140157038d0055c0b4c015702170055c0adc015705290055c0844015704d50055c0bf4015701d50055c0a0c0a75001380058004e08b6001382d58004e0916001382d48004e0b4e001382368004e08d600138009802ae05fa00ab804b802ae0f8a00ab810b802ae056e02108009c1064002705ab0009c122c002705a90009c107c002706c90009c16940027041d0009c1c1c002705a70009c13dc0027000d0009c0334002700d90009c20ac002704910009c123c002704630009c11840027045f0009c1234002704650009c028c0027072f0009c02940027031b0009c02e4002700ab0009c18cc0027065d0009c165c002708050009c0f74002705930009c02cc002705910009c16340027058b0009c161c002705850009c160c002705810009c201c0027057d0009c1ae40027061f0009c004c01770579005dc0f940b69) (ReplayFast.packedGroup 3 0x4b0085c0314021705370085c1434021701690085c0f0c0217030d008d4027608d2009d823580276099203628036c16ac00db00030036c0adc00db05a70036c085c00db00130036c003c00db02fb0036c16a400db041f0036c1b2400db05a50036c107400db07070036c13dc00db000d0036c033400db01710036c036c00db00d70036c002c00db03250036c023400db016b0036c05bc00db040d0036c0c2c00db03230036c154400db00530036c0b3c00db02d30036c0b5400db03470036c03ec0785005380558014e05fa005382d58014e056e005382d38014e042e005382458014e0b4a0053818e8014e0dc60053835f8014e00a20053814a8014e0f5e03848028c02ac00a302fd0028c1cdc072d))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf0025c122c009705a90025c107c009706c90025c16940097041d0025c1c1c009704f70025c0034009700cd0025c047c009700df0025c0374009700db0025c002c0097066f0025c0e14009707af0025c1d5c009706770025c1afc009706f90025c0eec009704510025c0ba4009705530025c202c0097009d0025c015c009700670025c018c0097) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x48f0025c1f54009703190025c204c009706d30025c165c009705930025c1634009705870025c160c009700ab0025c0bf4009705ab0025c0adc009705a70025c085c0097) (ReplayFast.packedGroup 0 0x97048d0025c12440097))))))
def a10 : List (Nat × Nat) := [(1,0x1c407f03f412609103f01c00cc041), (9,0x1c407e824c12207e03a81c00cc041), (37,0x1c407f83f41e009304881c00d60690330104058026), (40,0xe203fc1fa0ea057024c0e002e), (41,0x71025c0ff07e83bc12607001f00c0058029), (54,0x3880fd04982440fc0700340198082026), (78,0x7f83c019e0be04982380e001e), (85,0x1c407f83f4154093), (93,0xe204a01fc09303f01e40cc03801800bc056029), (94,0x5e02500b704001e40e806501c00dc060029)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x29827b800a6001a00298066800a601ba0029806d800a60cde002982d5800a6092600298234800a605da00298235800a606020029803f800a60d7e0029837c800a60cee00298062800a605d2002980e9800a607e60029805f800a608b200298065800a602ea002980bc800a60b5a0029832a800a60b7a00298014800b60ffa002d810a800b60bfa002d8280800b60ef6002d817a800b6036e002d82e8800b6100e002d8023800b6080e002d81f3800b6067e002d8321800b6005a00438021817a2008f021d0023c165c008f05930023c1634008f05870023c160c008f07070023c1694008f02ed0023c1194008f05d50023c1aec008f00430023c03ec008f067902fa400a60b4a0029820e800a60d92002982d4800a6083e00298383800a60b4e0029827b800a6001a00298066800a601ba00298337800a600fe00298062800a607e6002980b8800a601aa00298005800a6064a00298247800a605da00298246800a60c96002980148011e008e00f182e5803c60b7600f1822e803c602da00f18185803c6084600f182a8803c60bb600f1819f818a2017f0181005fc037c017f05a9005fc107c017f06c9005fc1c1c017f04c1005fc202c0aa500858194802160e0e008582d5802160b52008582328021605fa008582058021601920085835c802160aea008580bf802160b020085818e8021608a6008582c280216043a008582c5802160b2e008582c8802160b26008582d88021607ba008582c680216048a008580e9802160b0e00858036802160eae00858049802160fda008581438021603f202a08036c16ac00db05a70036c084c0abd004b80098012e0b4a004b80058012e0006004b80af8012e0652004b80078012e05f6004b82d48012e083e004b83648012e083a004b83838012e0b4e004b827b8012e001a004b80668012e0302004b80b88012e01ae004b81928012e08ca004b832f8012e0e56004b825e8012e0832004b822d8012e08ba004b80468012e05f2004b82048012e00fe004b835c8012e0b02004b82c28012e0b16004b82c88012e07ba004b80368012e0aea004b80bf8012e00960085818e8021608a6008582f98053a00db048d0036c124400db048f0036c119400db000f0036c169400db041d0036c003400db02fb0036c16a400db041f0036c1b2400db07070036c169c00db04f70036c033400db00d70036c000c00db000b0036c05c400db072b0036c106400db008d0036c102400db06b90036c160400db05850036c162c00db05910036c0f7400db065d0036c02fc00db015f0036c12f400db030b0036c154400db045d0036c116c00db04930036c0c9400db065f0036c16b400db02eb0036c16ac00db048b0036c035400db02ed0036c032c00db01730036c05d400db06550036c17d400db00f10036c109400db07b50036c174400db02f30036c137400db0537029f4012e0302004b806f8012e0b52004b820f8012e0d92004b83838012e0b56004b82d38012e0926004b838f8012e0922004b82478012e091a004b82ba8012e0982004b82a98012e084a004b82168012e0b7e004b82e68012e0b2e004b82e48012e0b26004b82c68012e0eae004b81098012e032607128009c16940027000b0009c000c0027015f0009c0ca4002705a90009c107c002706c90009c1074002707070009c169c002704f70009c0034002700cd0009c0604002701710009c037c002704910009c123c0027048d0009c1194002703730009c1f54002706b90009c1604002705850009c162c002705910009c0f740027065d0009c004c0097072b0025c12f40097045b0025c11740097030b0025c1b1c009705bb0025c1544009703190025c05cc009705170025c0d1c009708130025c1304009704530025c03d4009705530025c172c0097042d02de4004e091a001382488004e091e001382328004e06e60013835c8004e0b02001382c28004e0b16001382c88004e07ba0013832e8004e0faa001382d28004e0016001380018004e02be001381948004e001e001382d58004e0916001382d48004e083e001383648004e083a001383838004e0b4e0013827b8004e001a001380668004e03020013806f8004e08c6001380938004e025e001383638004e074a0013818c8004e02e6001383b98004e0a2e001384098004e0aea001382608004e072e0013818e8004e08a6001383698004e0776001381878004e0aa6001382cb8004e046e001380c98004e045a001382c98004e0bee001382c68004e0166001382c38004e06ae001382c18004e00ae08088001c003c000705ab0001c122c000705a90001c107c000706c90001c16940007041d0001c1c1c000705a70001c13dc0007000d0001c0334000701710001c002c000703250001c20ac0007066f0001c004c000700030025c012c00db00c10036c05bc00db016d0036c0c5c00db00850036c0c2c00db05510036c019c00db03470036c03ec00db06ed0036c0f0c00db053701ab4019e01560067817e8019e0b560067815b8019e0b4e0067810b8019e05a6006780318019e05060067813f8019e0a7607368025c000c009700ab0025c0bf4009705ab0025c0adc009705a70025c085c0097082b0025c01b4009703170025c012c00cf02d30033c018c00cf02830033c09fc00cf053b039b4018e05a60063815b8018e0926006382328018e09aa006382588018e0aaa006381528018e035602a28025c01b4009700030025c02ac009702fd0025c1694009705a70025c1c1c0097041d0025c002c0097000d0025c16a40097041f0025c1b24009704f70025c0334009700d70025c05c40097000f0025c004c009700bd0025c16ac0097048b0025c037c009700d90025c19bc009704910025c123c0097048d0025c1194009703730025c1f54009706b90025c1604009705850025c162c009705910025c0f740097065d0025c1b1c009703190025c204c009706d30025c012c00c702ff0031c103400c7072f0031c028c00c700a50031c201400c7044d0031c02cc00c705530031c1bcc06ad) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7070014c169c005304f70014c0034005300cd0014c0604005300030014c057c005300130014c0c5c0053012f0014c0214005303290014c0bac005305ab0014c122c005300d90014c20ac0053066f0014c0bb4005300290016c20ec005b01f30016c00fc005b07ed0016c1034005b072f0016c028c005b08050016c0c6c005b00b30016c0904005b013d0016c201c005b02a10016c190c005b031d0016c0a5c005b017f0016c1c94005b063b0016c1724005b01750016c04440bd500298246800a6092200298247800a60cba0029810e800a60b2e002982c9800a60b1a002982c3800a60b06002982d2800a60016002980af800a605d6002982d4800a6083e00298364800a6083a00298383800a60b4e) (ReplayFast.packedGroup 2 0x2d8231800b608c2002d822f800b608ca002d82be800b60d72002d82bc800b607ca002d81f3800b607c605b48014c002c0053000f0014c012c005301270014c0874005305970014c164c0053058d0014c161c005305830014c1b24005305a90014c107c005305a50014c10740053))))
def a11 : List (Nat × Nat) := [(1,0xe203f412609103f01c00cc041), (9,0xe203f41e009304881c00cc041), (20,0x6990e203f412609103801a80cc041), (22,0xb9c093), (37,0xe203f412609103801a00cc041), (49,0x1fe0fd07883b01d00bb04982440f8070), (51,0x1c407f83f41e20e804982440f8070), (54,0x3880f106782bc154091), (66,0x7102fc0fd07883a012609103f81d80e0066032012007c02b), (95,0xba01c40a0824c0fe07a03b010405400f)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4780958011e03d6004783f981462003f0807000fc002c003f0325000fc1694003f041d000fc000c003f0707000fc16a4003f041f000fc1b24003f05a7000fc13dc003f000d000fc0334003f0171000fc15bc003f000f000fc16ac003f048b000fc124c003f0491000fc123c003f046d000fc119c003f048d000fc1194003f0459000fc011c003f0481000fc007c009706d30025c0874009703190025c204c009705af0025c168c0097080f0025c126c009704b10025c11c408fd0047822c8011e100e004782d48011e083e004783648011e0b4a0047820e8011e0e0e004782d38011e09ee004780068011e019a004780b88011e01ae004780698011e0016004781928011e1056004781768011e08ca0047828c8011e0256004783158011e02de0047825e8011e08120047820d8011e0616004782ea8011e00c20047827f8011e0aa20047835d8011e061a0047807d8011e01ea0568800fc00b4003f0581000fc1614003f058b000fc165c003f02ed000fc1c1c003f05a5000fc1074003f05a9000fc107c003f082b000fc002c003f06c9000fc169c003f04f7000fc0034003f00cd000fc034c003f0171000fc000c003f003f000fc16c4003f0593000fc1634003f0187000fc007c008f07bd03ab400fe08b2003f8192800fe0252003f8301800fe097a003f820d800fe01f2003f8079800fe00c2003f827f800fe061a0568800fc0c04003f0003000fc003c003f000b000fc0c94003f05a5000fc1074003f0707000fc16a4003f041f000fc1b24003f05a7000fc13dc003f000d000fc0334003f0171000fc15bc003f0597000fc164c003f058d000fc004c003f080f000fc1204003f00ab000fc16ac003f0217000fc161c003f0493000fc1164003f05ad000fc167c003f00c9000fc122c003f00d9000fc034c003f048d000fc1244003f048f000fc00b4003f0581000fc1614003f058b000fc1644003f03dd000fc1974003f0029000fc125c003f01d1000fc1b64003f04ab000fc171c003f07ed000fc1854003f02e7000fc007c007f0805001fc08fc007f0229001fc0c34007f0255001fc0184007f05d1001fc143c007f0417001fc106c007f04e9001fc055c02dd00298249800a608ca0029824d800a60a3e002980fa818da002705a90009c16ac002700c90009c0c7c0027041f0009c1b24002705a50009c1074002707070009c169c002704f70009c0034002700cd0009c0574002700db0009c002c0027002d0009c1f140027044d0009c11440027015b0009c0c5c002701290009c04ac002703ab0009c1464002701870009c1204002700130014c0c04005304cd0014c1e6c005302f90014c1c34005302f700e54004e0f7a039e8007c000c001f02eb0007c16ac001f048b0007c16a4001f041f0007c1b24001f05a50007c1074001f07070007c169c001f04f70007c0034001f00cd0007c0604001f01710007c0364001f00d70007c002c001f03250007c00b4001f05810007c1614001f058b0007c1644001f03dd0007c0bb4001f03290007c057c001f056f0007c003c002704590009c0c9c002700c90009c032c002701730009c0874002705970009c164c0027058d0009c161c002705830009c004c005306930014c0c74005301490014c051c0053083b0014c074c005302130014c1ebc005307150014c064c005307ed0014c14640053040d0014c1cbc005300a50014c04ac0053062b0014c022c005300a30014c2014005302e70014c1024005300810014c0b94005303e90014c02cc005302330014c06a4005306190014c201c005302f5034f4004e0016001381928004e0b4a0013820e8004e0006001383838004e0b520013820f8004e0d92001382d38004e09ee001380068004e019a001380b88004e02be001382b78004e001e001380b98004e043a001382cb8004e0b26001382c68004e0b0e001382c18004e0922001380ba8004e09260013822c8004e0b5a0013832a8004e0b7a001382d58004e0196001382458004e01a6001382468004e091e001380168004e0b02001382c28004e0b16001382c88004e07ba0013832e8004e061e001380218004e021a001380898004e0ba2001382e58004e0a6e001382dd8004e100e001382b38004e080a0013803880182001f000b0007c0c94001f05a50007c1074001f07070007c16a4001f041f0007c1b24001f05a70007c13dc001f000d0007c0334001f01710007c057c001f056f0007c0ca4001f01810007c035c001f05ab0007c00b4001f05810007c1614001f058b0007c1644001f03dd0007c0bb4001f05750007c05fc001f04c10007c0c74001f01490007c0504001f030f0007c20ec001f021d0007c074c001f02130007c165c001f07150007c164c001f05190007c1634001f012b0007c18ac001f05870007c197c001f072b0007c12f4001f04090007c160c001f045d0007c1094001f00430007c043c0be9000382d48000e083e000383648000e0b4a0003820e8000e0e0e000382d38000e09ee000380068000e019a000380c08000e01be000380058000e005a000382c08000e0b0a000382c58000e0b22000381ee8000e09260003838f8000e0922000382478000e091a000380078000e0006001381948004e02be00138009800a600960029818b800a6024e00298097800a6010a00298014800fe02e6003f83b9800fe0a2e003f82ba800fe0982003f82a9800fe063a003f8216800fe0b7e003f83bf800fe0b32003f82ca800fe0b1e003f801f8011e0da200478023803c60b0600f182c3803c60bb200f182c6803c603e600f182d9803c6048a00f1841f803c6051e029c8023c10b4008f030f0023c16ac008f048b0023c16a4008f04930023c1c7c008f04910023c010c008f00570023c0434008f08070023c14dc0ba5004382d58010e0b4e004383fe8010e10120043810a813d2007f002d001fc1604007f0585001fc162c007f0591001fc0f74007f0597001fc1724007f0593001fc16c4007f023b001fc1634007f0757001fc07cc007f083f001fc0a3c0539) (ReplayFast.packedGroup 3 0x3af0030c0e0c00c306550030c04cc0d81001f82d48007e083e001f83648007e0b4a001f820e8007e0e0e001f82d38007e09ee001f80068007e019a001f806f8007e0016001f80ae8007e0006001f80078007e064a001f80b88007e0ade001f80238007e0aa6001f806d8007e0b56001f80168007e0b02001f82c28007e0b16001f82c88007e07ba001f84038007e003e0061817a8018600e20061803b801860ffa0061802180186042a006182808018609e20061817480186032200618025801860c460061839180186029601d28025c0e7c0097025f01ca4011e063e004783838011e0b520047817e8011e0156004783e28011e08a60047804b8011e089e0047804d8011e02b6004781c68011e073e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6182c2801860b16006182c88018607ba006182338018608d60061817a801860f56006180d88018605ce006180308021600ea008583fe80216042a008582808021609e200858174802160c460085839180216029601d28030c123400c304910030c123c00c3002d0030c160400c305850030c162c00c305910030c0f7400c3065d0030c174400c3) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x618178801860b520061820f801860d92006182d280186083a00618383801860b4e0061827b80186001a006180668018601b60061806c801860b5600618016801860b02) (ReplayFast.packedGroup 0 0x1860602))))))
def a12 : List (Nat × Nat) := [(1,0x7101fa09304881c00cc041), (7,0x7101fa09304881fc0cc041), (9,0x31a07101fc09304881f80f60710330190082020), (15,0x17403880fd04e024c122076033017808201a), (20,0xea07303241700ae05582a4126091), (31,0xbc047013808003e01ec0f207603881240780380100074034012), (33,0xba01c406f024c12201e), (35,0xe205c01fa09304881f80f2071033019006002b), (37,0x37c15c09f04981f80c002e), (48,0x3ab17403880e006602f013a09304881c40cc06402080bc054021)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5a7000fc13dc003f000d000fc0334003f0171000fc0574003f00db000fc002c003f0325000fc1234003f0491000fc123c003f002d000fc1604003f0585000fc162c003f0591000fc0f74003f065d000fc124c003f0463000fc1194003f056f000fc011c003f001f002dc017c00b7005b0030c018401cb00e30072c021401cb03c50072c0f2c01cb05d10072c16b401cb00ab0072c196c01cb06550072c1a3401cb04db0072c029c01cb03190072c146401cb03170072c0be401cb01d50072c120401cb01f50072c11bc0399008582d5802160916008582d4802160b4e0085829b80216100e0085802b802160ffa0085802180216042a0085812f8021201c705ab0071c122c01c705a90071c0e5401c7039f0071c14dc01c708070071c015c01c707fd0071c097c008500618007801860006006182d5801860916006182d480186083e00618364801860b4a0061820e801860e0e006182d38018609ee0061800680186019a006180ae8018601b20061841580186091a0061824880186091e00618016801860b02006182c2801860b16006182c88018607ba0061832e80186092600618109801860196006182e8801860cca006180e780186078a006181c1801860b5a0061803081952019704690065c11ac019705370065c201c019700570065c1ff40197019102624018601c2006182d580186091600618383801860b52006182d380186026a0061802280186097e0061817b80186081a0061818b80186105e006180f78146200b7005f002dc007c00b7000b002dc0c9400b705a5002dc107400b70003002dc1c1c00b705a9002dc107c00b706c9002dc169c00b704f7002dc003400b700cd002dc05c400b7056f002dc003c00b705ab002dc122c00b700d9002dc123400b70491002dc123c00b7002d002dc160400b70585002dc162c00b70591002dc0f7400b7065d002dc124c00b7005b0030c201c00c305370030c02cc00c303c50030c0f2c00c305d10030c0ebc00c305ad0030c085c00c302b70030c195400c300e30030c0184019703b90065c0e54019702990065c1ebc019707150065c0e0c019705190065c10340089005b80058016e001a005b82d48016e083e005b83648016e0b4a005b820e8016e0e0e005b82d38016e09ee005b80668016e02ba005b80018016e001e005b80238016e01b6005b82d58016e091a005b82488016e091e005b80168016e0b02005b82c28016e0b16005b82c88016e07ba005b832e8016e0926005b838f8016e08c6005b82328016e00ae005b802d8032e0ffa00cb80218032e042a00cb80428032e056e00cb80558032e04be00cb81308032e078a00cb82e88032e0ba600cb81dc8032e0b5a00cb832a8032e0da200cb80728032e063200cb82cb8032e074600cb82c98032e0b1a00cb80658039e060200e7800d8039e0cee00e780ea8039e0a3200e7817c8039e030e07b28065c0c7c019705a90065c107c019706c90065c16940197041d0065c1c1c019705a70065c13dc0197000d0065c03340197015d0065c002c019707570065c1ebc019703830065c04d4019706750065c14640197018703de4021608d200858235802160f8a008581e580216098a00858174802160322008583118012a00bf001f002fc002c00bf000d002fc16a400bf041f002fc1b2400bf05a5002fc107400bf0707002fc169c00bf04f7002fc033400bf015d002fc000c00bf000f002fc0c9400bf0171002fc15bc00bf0047002fc0c7c00bf011f002fc036400bf082b002fc16ac00bf0493002fc1c7c00bf0491002fc0c4400bf007b002fc201c00bf0057002fc016c00bf0077002fc158c00bf07fd002fc010c00bf05bf002fc021400bf00a5002fc131c00bf04c3002fc046c00bf0419002fc0c8400bf00e7002fc0c3400bf005f0065c133c019700cb0078c0b8401e3072701c64032e091600cb815b8032e04c200cb81618032e051a03808052c1194014b030b0052c03ec014b05510052c1aec014b033f02ea40216076e008584028021604c20085827d80216075a008580738130a00f70311003dc000c00f705ab003dc122c00f705a7003dc11a400f70467003dc11ac00f70465003dc0bc400f7050d003dc02cc00f7030d003dc021400f702f5003dc01ec014b00750052c06c4014b07fd0052c0854014b04f10052c066c014b04d30052c1aec014b033f02ea4007e0016001f80068007e0b52001f820f8007e0d92001f82d28007e083a001f83838007e0b4e001f827b8007e019a001f80ae8007e0006001f80078007e064a001f80b88007e0ade001f80238007e0b56001f82458007e01be001f82498007e08d2001f82338007e08d6001f82a98007e08b2001f82d68007e003e00a58178802960a6e00a5828680296016600a581868029600c200a580528032e010a00cb817a8032e00f600cb803a8032e036200cb83fe8032e042a00cb82788032e032200cb80cd8032e09a603428052c124c014b04590052c16b4014b031f0052c1c1c014b05ab0052c169c014b048d0052c1244014b048f0052c00b4014b05810052c1614014b058b0052c1644014b03dd0052c1974014b03cb0052c1744014b03af0052c0e54014b02170052c1954014b01330052c1144014b015b0052c12e4014b012b0052c0ee4014b05190052c0a640e29006182d58018609160061828680186061a00618059801860a6e0061800580186001a006182d480186083e00618364801860b4a0061820e801860e0e006182d38018609ee006180668018602ba0061800180186001e0061802380186091a0061824880186091e00618016801860b02006182c2801860b16006182c88018607ba0061832e8018606020061803080296010a00a581e5802960ba200a5833480296015600a5832a802960ffa00a5818c80296036e00a583d58147a010b05a90042c107c010b06c90042c1694010b041d0042c1c1c010b05a70042c13dc010b000d0042c0334010b011f0042c002c010b050b0042c046c010b00ed0042c0c2c010b00fb0042c15440689) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7fd0030c038c00c3007102814017e0b4e005f82d28017e0182005f80078017e0006005f82d48017e083e005f83648017e083a005f83838017e09ee005f80068017e019a005f806d8017e01ae005f80058017e0b56005f81e58017e056e005f80558017e05fa005f802f80186072a00618334801860cee006183fe8018600860061813080ee200bf05a7002fc169400bf00c1002fc0c8c00bf0745002fc1ebc00bf0519002fc0e0c00bf012b002fc10340119005b82468016e0922005b82478016e005a005b82c08016e0b0a005b82c58016e0b22005b81ee8016e0cba005b82e88016e072a005b832d8029a003f000f000fc000c003f05a9000fc107c003f06c9000fc1694003f041d000fc1c1c003f) (ReplayFast.packedGroup 2 0x30c16ac00c3048b0030c14dc00c308070030c16a400c3041f0030c1b2400c305a50030c107400c307070030c169c00c304f70030c033400c300db0030c035400c302170030c0adc00c302d50030c0b3c00c302cd0030c0c7400c302310030c097c00c300a70030c0e4c00c3))))
def a13 : List (Nat × Nat) := [(15,0x5d00e203f412609103b01980bc041), (45,0x3ab04b81c00ae04981c40c806001f00c0054026), (47,0xba01c407e838012609103b81980c0041), (48,0x2e807101fe0fd07b038415c09304881f80c004101800a804c016), (61,0xba01c407e827412609103301840bc041), (66,0x174038812e07e838412609103f01c40cc06403000f806001b), (82,0x174016e09304881e40c2059), (101,0xba00fd07082f81780af049824407601b)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1382d38004e09ee001380668004e02ba001380018004e001e001381928004e02e2001382b78004e008e001380388004e003e001381878004e00860013806f8004e01b6001382498004e0922001382478004e091a001380728004e07aa001382d18004e073e001383e28004e0b5e001383118004e0632001384098004e00ca001384058004e0da6001382a98004e0b2e001380098039e0b26058c8072c002c01cb000d0072c16a401cb041f0072c1b2401cb05a50072c107401cb07070072c169c01cb04f70072c033401cb015d0072c000c01cb000f0072c0c9401cb01710072c15bc01cb00470072c01c401cb001f0072c0c3c01cb00430072c16ac01cb048b0072c036c01cb002d0072c0bb401cb02170072c0adc01cb00ab0072c203c01cb00e50073c125c01cf03190073c074401cf053d0073c087401cf083b0073c0b5401cf05970073c19b401cf05930073c042401cf00a50073c041401cf00750073c163401cf04c70073c18c401cf04190073c115401cf045d0073c1c3401cf05f50073c054c0c8900e582408039605f600e582498039608c600e582328039603aa00e5824d8039603ea00e58237803960a96082e8038c003c00e300030038c16ac00e3048b0038c16a400e3041f0038c1b2400e305a50038c107400e307070038c169c00e304f70038c003400e300cd0038c05c400e3015d0038c002c00e303250038c124c00e304910038c123c00e304630038c123400e304650038c160c00e305870038c163400e305930038c165c00e306d30038c01c401cb056f0072c011c01cb021d0072c10ec01cb03190072c204c01cb05af0072c168c01cb02b70072c02ac01cb00e50073c075401cf00e70078c146401e304810078c1d8c01e301f50078c11bc01e3054b04174039e0b0e00e782c68039e0b2600e782cb8039e001600e781928039e0b4a00e7820e8039e0e0e00e782d48039e083e00e783648039e0b4e00e7827b8039e001a00e780668039e02e200e782b78039e043a00e7806d8039e092600e7838f8039e0b3600e782478039e091a00e780958039e003600e780b78039e097a00e782ec8039e08ba00e781858039e0b1e00e782a88039e0b2a00e781a18039e0b3200e7807a8173a01cb05830072c161c01cb058d0072c164c01cb05970072c002c01cb03250072c169401cb041d0072c1c1c01cb05a90072c107c01cb06c90072c169c01cb04f70072c003401cb00cd0072c05c401cb056f0072c087401cb00d90072c1ebc01cb007b0072c146401cb012b0072c05bc01cb04bd0072c106401cb030b0072c011401cb05510072c175c01cb03410072c162401cb00f50072c163c01cb07d90072c16640b29007b8180801ee0b4e007b82d5801ee042e007b8240801ee03de007b83a6801ee101e007b80e0801ee0a96026e803bc0c9400ef062b028c401c6091a00718248801c6091e007182c1801c60b0e007182c6801c60b26007182cb801c60da600718007801c60006007182d4801c6083e00718364801c60b4a0071820e801c60e0e007182d3801c609ee00718006801c6019a0071806b801c60016007182d5801c609260071822b801c6064600718060801c602c6007183ec801c60b32007182ca801c60b1e007182c4801c600e2007782ec801de01c2007783a2801de10260077828c801de0b5e00778095801de011a007782d1801de081a0077815b801de0f5e05d68038c002c00e305a50038c058c00e307d90038c166400e305950038c163c00e305890038c124c00e304570038c16b400e305a70038c030400e3048d0038c124400e3048f0038c160c00e305870038c163400e305930038c165c00e306d30038c003c00e300030038c16a400e3041f0038c1b2400e3041d0038c1c1c00e304f70038c003400e300cd0038c05c400e3015d0038c036c00e300d90038c035c00e300e30038c0c4c00e3045b0038c18e400e300bd0038c175c00e30763028c4007e001e001f80018007e0b52001f820f8007e0d92001f82d28007e083a001f83838007e0b4e001f827b8007e001a001f80668007e02e2001f80ae8007e023e001f806d8007e01ae001f80058007e064a001f80168007e0b02001f82c28007e0b16001f82c88007e07ba001f82498007e0e3e001f82488007e091e001f82468007e003e0071822b801c6064600718060801c602c6007182d6801c600e200778188801de00f600778052801de100e0077803b80396023600e580808039601fe00e582dd803960b7e00e582e5803960b9a00e582de803960b2e00e582c9803960b1a00e58065803960e8a00e583ab8039601c600e5822d803960246016a8071c011c01c7065b02664032e064a00cb828c8032e025600cb80468032e0832016a8038c169400e305a70038c007c00e300c30038c030400e303230038c115c00e300030038c16ac00e3048b0038c16a400e3041f0038c1b2400e3041d0038c1c1c00e304f70038c003400e300cd0038c035c00e300d50038c002c00e304690038c11ac00e304650038c017c00e300610038c084c00e307450038c032c00e305190038c04ac00e3008d0038c184c00e304070038c0b9400e305d50038c150c00e306bb0038c192c00e307fd0038c0644098900618007801860006006182d480186083e00618364801860b4a0061820e801860e0e006182d38018609ee0061800680186019a006180b88018602ba0061806b80186001600618030801c605fa00718023801c6015600718189801c608b6007181cf801c6017a00718049801c60a32007183b180e3200c3000f0030c000c00c305a90030c107c00c306c90030c169400c3041d0030c1c1c00c305a70030c13dc00c3000d0030c033400c301710030c036c00c300d90030c035c00c3000b0030c123400c304910030c123c00c3002d0030c160400c305850030c162c00c305910030c0f7400c3065d0030c124c00c300610038c168c00e3039f0038c16bc00e304cd0038c1ca400e303130038c194c00e3045b0038c0e3400e300bd0038c1d8c0a31) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x70009c0304002704570009c01c40027001f0009c0c3c002700430009c003c002700030009c16ac0027048b0009c16a40027041f0009c1b240027041d0009c1c1c002704f70009c0034002700cd0009c05c4002700db0009c035c002700d50009c034c0027000b0009c0bb4002704650009c1464002700cb0009c04ac002708150009c02340027030b0009c0294002706130009c101c002705510009c017c002705d50009c1aec002705370009c02140027004f0009c201c002706090009c10a40e2d000780388001e003e000781878001e0086000780078001e0006000782d48001e083e000783648001e0b4a0007820e8001e0e0e000782d38001e09ee000780068001e019a000780b88001e02ba0007806f8001e01ae0007806a8001e0016000781928001e05da000782328001e0ade000780238001e00260007828c8001e00ee000780958001e08120007832f8001e02de0007825e8001e0baa0007820c8001e0616000780528001e0116000782a88001e0d76000780278001e000e0065810d801960d86006581fe801960aa60065821581c5a002700710009c007c0027030f0009c010c0027000f0009c16ac0027048b0009c002c002705a90009c107c002705a70009c1694002704f70009c1b24002707070009c004c00cb03010032c01ec00cb07bd0032c1eec00cb01870032c0d3400cb03ab0032c03f40d0d001380058004e001a001382d48004e083e001383648004e0b4a0013820e8004e0e0e) (ReplayFast.packedGroup 0 0x2705a70009c16940027))))
def a14 : List (Nat × Nat) := [(3,0x7101fa09304881d80cc041), (9,0x7101fa0a804982440cc041), (15,0x2e807101fa09304881980bc041), (48,0xba01c407e83d81c20ae04982440e4066030010404c016), (56,0x17443880fd04982440cc041), (59,0x5e02500a804982000f207603880e0060026), (61,0x7101fe0bc05782a4126091), (101,0x5e02500a804982000f207102c00e0060026), (113,0x75638187102e012e07e824c12207e03c81c40cc06401f00c005e026)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x71808d801c6033200718278801c6036a00718403801c602020071807f801c60b76007182de8172a00cb05a70032c16ac00cb02150032c0c4400cb07070032c0adc00cb00ab0032c011c00cb02c70032c0b3c00cb030f0032c098400cb02d30032c045c00cb00e901dd4011e05fa0047818e8011e03c60047805381d5a002705a50009c002c0027015f0009c169c002700c10009c0c8c002704570009c000c002705ab0009c122c002705a90009c107c002706c90009c1074002707070009c13dc0027000d0009c0334002701710009c036c002700d70009c124c002705af0009c168c002702b70009c02ac002702fd0009c004c008f00cb0023c1f54008f02d30023c0b3c008f031d0023c1b8c008f02950023c029c00a1001382d58004e056e001381888004e09160013808f8004e0e0e001382d38004e0926001382328004e0902001380278004e0e9e001384078004e09360013836d8004e00fa001383718004e05a6001381638004e0faa001381878004e01de01168007c0c44001f05a50007c002c001f015f0007c169c001f00c10007c0c8c001f04570007c000c001f05ab0007c122c001f05a90007c107c001f06c90007c1074001f07070007c13dc001f000d0007c0334001f01710007c047c001f00d70007c0c94001f04930007c1194001f02f30007c01d4001f000f0009c011c002705af0009c004c00cb05a30032c032c00cb07470032c085c00cb02b70032c203c00cb04810032c013c00cb00ef0032c126c00cb04c30032c1b8c00cb030f01634011e0b4a004782d38011e0186004780608011e0646004780018011e0b56004782458011e0b520047820f8011e0d920047820e8011e0e0e0047827b8011e001a004780668011e01ae004780688011e0016004782488011e091e004782468011e003e004783698011e0b2e004782c98011e0b1a0047802f8011e0902004783a28011e009e0046802fc123400bf0491002fc123c00bf002d002fc160400bf0585002fc162c00bf0591002fc0f7400bf065d002fc13e400bf0465002fc146400bf0815002fc1b1c00bf043d002fc175400bf0579002fc1aec00bf063f02db4003e05e6000f81888003e0b4a000f80058003e02be000f82d38003e0182000f81918003e08ae000f80018003e0b56000f82458003e0b52000f820f8003e0d92000f820e8003e0e0e000f827b8003e001a000f80668003e01b6000f806c8003e01ae000f82468003e0922000f82478003e005a000f82c08003e0b0a000f82c58003e0b22000f81ee8003e0cba000f827c8003e0926000f82368003e08d2000f82338003e08ca000f82418003e001e005f802f801960a320065840a8019600260065800f801960d8e0065836980196087a0065818c801960b2e006582ea801960b26006582bc801960b1a006582db801960b0e00658030801960eae0065810980196040e006580e2801960936006582588019608fe0065817b8019608e6006583f6801960fd202928030c16a400c305a50030c009400c3009b037c4004e0b56001382d38004e0926001382488004e091e001383ea8004e0b5e00138009801860b46006182fd8018604620061810b80186056e0061816980b3a00bf05a5002fc002c00bf015f002fc169c00bf00c1002fc0c8c00bf0457002fc000c00bf05ab002fc122c00bf000d002fc124c00bf0491002fc123c00bf048d002fc1d1400bf004f002fc011c00bf058d002fc164c00bf0597002fc1b4c00bf001f002fc1f5400bf05af002fc168c00bf02d3036d4013e08da004f82338013e0962004f8238811fa008f07570023c161c008f05a90023c107c008f06c90023c1694008f041d0023c1c1c008f05a70023c13dc008f00cd0023c036c008f082b0023c1d6c008f07630023c0094008f07ed0023c024c0151001f81f08007e07be001f84098007e093205c28009c16ac002705a70009c124c002707d50009c16bc002705a30009c085c002702b70009c0b4c0599000f82d38003e0906000f803a8003e05e6000f81888003e0b4a000f80058003e02be000f80618003e0182000f81918003e0006000f82d48003e083e000f83648003e083a000f83838003e09ee000f80068003e019a000f80b88003e023e000f806f8003e01ae000f806a8003e019e000f81928003e0b56000f82498003e08ca000f818f8003e0196000f83a38003e0e8a000f838c8003e01de000f82618003e022a000f81878003e061a000f80038003e037e000f81788003e0fc2000f81738003e0072000f84058003e004a000f83ab8003e073e000f81c98003e0b1a000f810b8003e056e000f80558003e058e000f82c98003e05fa000f818e8003e0ab2000f82cb8003e0aa6000f83458003e0626000f822680872000f02ef0003c123c000f04690003c119c000f048d0003c06bc000f04ef0003c062404a5000382d48000e083e000383648000e0b4a0003820e8000e0e0e000382d38000e09ee000380068000e019a000380b88000e02ba0003806d8000e01a6000380058000e064a000380168000e0b02000382c28000e0b16000382c88000e07ba000382498000e0e3e000382488000e091e000382348000e08ce000382468000e0006000780078001e00e20007800f8001e061e000780218001e000e0013822b8004e0646001380608004e02c6001382d68004e0026004783a28011e008e004f80528013e020a004f803a8013e0b7e004f80278017e096a005f80de8017e100e005f834b8017e0b76005f82e68017e0b96005f82cb8017e0b7a005f82c98017e0b1a005f83ab8017e01c6005f822d8017e0246016a8027c1194009f004f002fc1aec00bf033f02ea4013e0622004f82d58013e0916004f808f8013e01a2004f83838013e0b4a004f82478013e091a004f83528013e0d46004f84038013e0806004f82868013e0166004f82e68013e061a004f84028013e01da01148023c001c008f03230023c004c008f07450023c1694008f05a70023c030c008f00c10023c115c008f00710023c018400bd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5f83648017e083a005f83838017e09ee005f80068017e019a005f80b88017e023e005f806d8017e01ae005f80688017e005a005f82c08017e0b0a005f82c58017e0b22005f81ee8017e0cba005f827c8017e08da005f82348017e08d6005f82328017e0a32005f80658017e102a005f83638017e087a005f82ea8017e0af2005f82db8017e00fa005f802f801c6090600718103801c600ca007181e8801c600e20085840480216096e0085817480216036a008584038021600ea008581808021603c20085803c802160fda0085835080a4a00eb0757003ac026c015100718188801c6005a007182c0801c60b0a007182c5801c60b22007181ee801c6092200718247801c6091a00718187801c60d32) (ReplayFast.packedGroup 2 0x17e091a005f82488017e091e005f82d38017e0b56005f80078017e0ffa005f810a8017e0026005f800f8017e0da6005f82cb8017e0b26005f82c68017e0b0e005f82d28017e0016005f80af8017e02c6005f80618017e0182005f81918017e0006005f82d48017e083e))))
def a15 : List (Nat × Nat) := [(1,0x3880fd04982440cc041), (3,0x7c03801700a90500264126058), (7,0xba01c407e824c0ee066030816008201f), (9,0xe821c407e82f812607703301840b0041), (15,0x1d00e06066), (35,0x63409703bc1560a704980f8060026), (39,0x1fa0e505e02e0152093), (47,0xba01c407e82a012607703301840b0041), (48,0x1c409701ac07c03001780a403e011), (50,0x18d038816009703fc1fa0f6053827c12607e03801840b003e0180098040011), (58,0xc6812e057024c0d603e01d80c004c00e)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3230007c0304001f015f0007c003c00b7030b002dc05a400b7005b003cc1d1400f30519003cc184c00f3008d003cc0b9400f3040d003cc017c00f302b7003cc1d0400f307af003cc002400f30341003cc120c0359005f81728017e08d2005f82338017e067a005f80048017e069a005f8241806b200b7000b002dc003c00b70169002dc0c2c00b705a5002dc057c00b705a7002dc030400b70457002dc16a400b7041f002dc1b2400b7041d002dc1c1c00b704f7002dc003400b700cd002dc035c00b70493002dc124400b7048f002dc11a400b70467002dc123400b7005b002fc168c00bf05af002fc007c00bf06d3002fc165c00bf0593002fc163400bf0587002fc160c00bf005f003cc03e400f300fb003cc0eac00f3034d003cc120c00f301ad003cc0b9400f30189003cc184c0a31005b82d28016e0016005b80af8016e0b4e005b80608016e0646005b80018016e0b52005b820f8016e0d92005b820e8016e0e0e005b827b8016e001a005b80668016e01b6005b82d58016e042e005b80558016e010a005b817e8016e00b60079819b801e6072e00798374802a200b700ab002dc0bf400b7000b002dc003c00b70169002dc0c2c00b705a7002dc169400b700c1002dc0c8c00b70003002dc16a400b7041f002dc1b2400b7041d002dc1c1c00b704f7002dc003400b700cd002dc035c00b70469002dc119c00b7005b003cc146400f30741003cc184c00f302e5003cc002400f300790061c0d0c0187048300d6401e60a32007982d3801e60b560079810b801e60016007982d2801e602c600798060801e608ae007982d4801e6083e00798364801e6083a00798383801e609ee00798006801e6019a0079806d801e601ae0079800d8206200b700ab002dc0bf400b705a7002dc16ac00b70217002dc002c00b7000f002dc05a400b70493002dc115c00b705ad002dc169400b7015f002dc058c00b700c1002dc0c8c00b70003002dc122c00b705a9002dc107c00b706c9002dc107400b70707002dc13dc00b7000d002dc033400b7015d002dc036c00b700d9002dc119400b70481002dc013c00b7074f002dc203c00b70763002dc1b6c00b7049b002dc0b5400b70319002dc01c400b70617002dc194c00b7005b003cc20ec00f304e1003cc02a400f30505003cc0ba400f30025003cc0084102d007181bd801c6101a00a88007c002c001f05a50007c058c001f07d90007c1664001f05950007c163c001f05890007c124c001f04570007c16b4001f015f0007c169c001f00c10007c0c8c001f05ab0007c122c001f05a90007c107c001f06c90007c1074001f07070007c13dc001f000d0007c0334001f01710007c036c001f00d90007c035c001f04910007c123c001f048d0007c003c00e305830038c161c00e3058d0038c164c00e305970038c1b4c00e3001f0038c16bc00e300790038c168c00e300850038c176400e300ab0038c1f5400e302fd0038c032c00e304cd0038c120400e3004f0038c196c00e307630038c194c0bad000f82498003e08ae000f82d68003e0b3e000f82d28003e0016000f80af8003e0b4e000f80608003e0646000f82d58003e0916000f82d48003e083e000f83648003e083a000f83838003e09ee000f80068003e019a000f80b88003e01b2000f806b8003e0922000f82478003e091a000f8007801c600e200c382c68030e0b2600c382cb8030e0da600c3800f8030e0b5e00c382d18030e015600c3817e8030e00f200c380428030e0faa00c380658030e090200c380278030e101e00c383b18030e0db600c382e38030e05aa00c3832980e0a010b00ab0042c0bf4010b05ab0042c0adc010b05a70042c085c010b048b0042c0b4c010b07370042c1b8c059d007982d5801e60b4a007980af801e609260079822b801e60b5e007982d1801e6056e007982d3801e6042e00798060801e6064600798383801e60e8a00798065801e60faa00798169801e6052a02ce8038c000c00e300130038c003c00e305a50038c002c00e3015f0038c169c00e300c10038c0c8c00e305ab0038c122c00e305a90038c107c00e306c90038c107400e307070038c13dc00e3000d0038c033400e301710038c036400e300d70038c161c00e3005f0038c1d1400e305190038c032c00e30071003cc0adc00f300ab003cc1ebc00f302fd003cc1fb400f3040d003cc15cc00f304cf003cc1e4c100d0071828c801c60b520071820f801c60d92007182d2801c6083a00718383801c60b4e0071827b801c6019a0071806c801c601ae00718232801c606f2007181e8801c60baa007182bc801c600ca007183f6801c6081a007183f480a4a00cb03010032c07b400f1005f82c38017e0006005f80098017e0b4a005f80058017e02be005f82d38017e0182005f82d48017e083e005f83648017e083a005f83838017e09ee005f80068017e019a005f806d8017e01ae005f83ab8017e004e005f803a8017e0152005f817e8017e0126005f80558017e0fda005f83e28017e0176005f81898017e0ec605188013c16ac004f05a70013c11a4004f046b0013c0ba4004f0027002fc009400bf07fd002fc085400bf04c5002fc0f2c00bf04c901dc4004e05da001382328004e065a001383678004e0baa05788007c1694001f000b0007c057c001f05a70007c0304001f03230007c000c001f05ab0007c122c001f05a90007c107c001f06c90007c1074001f07070007c13dc001f000d0007c0334001f011f0007c036c001f00d90007c20ac001f048d0007c1244001f048f0007c00b4001f05810007c1614001f058b0007c1644001f03dd0007c1974001f04930007c11b4001f04690007c003c002707fd0009c085400270013002fc0f8400bf001f002fc1b4c00bf0597002fc164c00bf058d002fc161c00bf005f0032c120400cb07450032c013c00cb02070032c1e9400cb07570032c1d6c00cb07630032c070c00cb06610032c0bd400cb07ed0032c170c00cb03190032c024c00cb05c10032c02a400cb06390032c01940eed) (ReplayFast.packedGroup 3 0xe5839f81cc201a705190069c16ac01a7048b0069c16a401a7041f0069c1b2401a705a50069c107401a707070069c169c01a704f70069c033401a700db0069c11b401a704670069c0bdc01a7040d0069c11fc01a704b10069c01e401a700c30069c1d0401a70731019b4030e015600c3817e8030e0b4e00c382d58030e042e00c380388030e0ea200c3839b8030e00a200c38374802a200f300ab003cc16ac00f302b7003cc169c00f30217003cc1ebc00f3053b003cc0b4c0709005b81928016e02de005b820c80232001f00030007c16a4001f041f0007c1b24001f05a50007c1074001f07070007c169c001f04f70007c0034001f00cd0007c035c001f000b0007c16ac001f04690007c119c001f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x41d0017c1c1c005f05a70017c13dc005f000d0017c0334005f00d70017c1464005f008f0017c000c005f000b0017c05c4005f000f0017c01dc005f00e50017c0c94005f06250017c02ac005f02fd0017c036c005f00d90017c030c005f02ff0017c133c005f051f0017c00bc01cf03190073c02a4107500e5828c803960b4a00e583a080396066e) (ReplayFast.packedGroup 0 0x5f05a90017c107c005f06c90017c1694005f))))
def a16 : List (Nat × Nat) := [(7,0x3880fd04981dc0cc041), (9,0x2e8024c120010), (19,0x2e8071012607e03000bc02200f), (23,0x3880ff07e82b8150093033010404c024), (45,0x5e02500a804001e40ec06801c00c0052026), (47,0x7f036016e09304801f8052009), (50,0x3880fd07882bc15a093), (56,0x12e07f82f815c0ac049824007c03001600a804c011), (60,0xe203fc1fa0e4057824c0e002c), (66,0xe203fc1fa0f607882b812607e), (97,0x1c409703fc1fa0ae04982400e003e01800b004c011), (105,0xe203fc1fa0b8054024c12007002080c004c025), (114,0x3880ff07e82a01260900380104060010)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2382d58008e042e002381948008e001e002380018008e0916002382d48008e083e002383648008e0b4a0023820e8008e0e0e0023827b8008e001a002380668008e02e20023806c8008e0016002381928008e1056002382468008e0922002382478008e005a002382c08008e0b0a002382c58008e0b22002381ee8008e0cba002382498008e05da002382328008e05f6002382408008e009e002383a78008e101e002383a68008e0ec60023824d8008e06320023836c8008e00e2002380618008e0d8e0023801d8008e0172002384068008e02de002383018008e0c2e0023825d8008e1076002380118034e004205de8061c003c018700ab0061c0bf40187002f0061c1024018705ab0061c122c018700030061c16a40187041f0061c1b24018705a50061c1074018707070061c169c018704f70061c0034018700cd0061c12040187004f0061c1d3c0187074d0061c1d8c018704930061c11940187080f0061c126c018703190061c01c4018702170061c1b64018706e30061c0adc018703290061c05c40187011f0061c03640187000b0061c0c940187082b0061c116c0187016f0061c180c018703170061c1114018704410061c028c018703850061c0df4018702d30061c0b2c018706eb0061c0b140187030f0061c090c0187023d0061c0c34018703830061c0dfc0187007d03be400ee001e003b8055800ee05fa003b8017800ee0812003b82d5800ee0916003b8001800ee0b52003b820f800ee0d92003b82d2800ee083a003b8383800ee0b4e003b827b800ee001a003b8066800ee0902003b8027800ee0e9e003b83a6800ee0ec6003b8249800ee08ca003b8407800ee0936003b818c800ee00e2003b810b800ee0db2003b8371800ee05f6003b817c800ee0652003b80b8800ee019e003b8005800ee064a003b8415800ee091a003b8248800ee091e003b8016800ee0b02003b82c2800ee0b16003b82c8800ee07ba003b832e800ee0d8e003b810e800ee0faa003b805c800ee05a6003b80b7800ee0c06003b8294800ee0dd6003b818b800ee0f9a003b825d800ee08fa003b8184800ee0396003b811e800ee0be2003b8172800ee100a003b81c3800ee0032003a8038c16a400e3041f0038c1b2400e305a50038c107400e307070038c169c00e304f70038c003400e300cd0038c05c400e300db0038c036400e3000b0038c0c9400e304630038c118400e3045f0038c119400e3056f0038c20ec00e3021d0038c141400e305970038c164c00e3058d0038c161c00e305830038c1fb400e305d50038c185c00e305790038c16d400e307e90038c004400e300210038c106400e306c10038c1a4400e3015300b7400be0156002f817e800be0b4e002f82d5800be042e002f8007800be0006002f8245800be0b52002f820f800be0d92002f82d2800be083a002f8383800be09ee002f8006800be019a002f80b8800be01b6002f8005800be064a002f8016800be0b02002f82c2800be0b16002f82c8800be07ba002f8249800be08d2002f8235800be08ca002f8017801c6090200718027801c60e9e00718407801c60e9a0071824d801c60632007180388030e0ade00c3841d8030e043a00c380548030e0cee00c382cb8030e0b9200c381748030e004a00c382c98030e099200c382c68030e0ffa00c382c38160a00e305ab0038c122c00e300030038c16a400e3041f0038c1b2400e305a50038c107400e307070038c169c00e304f70038c003400e300cd0038c00bc00e304810038c013c00e3074f0038c02ac00e302fd0038c036400e307630038c036c00e3074d0038c085c00e300710061c185c018704930061c11940187080f0061c126c018706d90061c1b8c018703190061c0bec018702b70061c0ca40187000f0061c05c40187011f0061c002c018703250061c20ac018702ed0061c014c018702d30061c14a4018702cb0061c1bac018702c50061c0c840187030f0061c0c240187030d0061c09940187016f0061c180c018700c30069c0e5401a7007d026c4030e062e00c380548030e099a00c382828030e004200c382688030e02a200c382f18030e086601308029c0e5c00a706e90054400be0b56002f815b800be001e002f8001800be0b52002f820f800be0d92002f82d2800be083a002f8383800be0b4e002f827b800be001a002f8066800be02e2002f806d800be01ae002f8005800be0a32002f803b800be01ca002f80178014e03fe005380698014e0186005383d78014a01a705190069c103401cd005382d58014e056e005382d38014e042e005381948014e00a600d381c28034e05a602ce8017c1c1c005f05a50017c1074005f000b0017c0034005f05a90017c107c005f06c90017c169c005f04f70017c0334005f00d70017c05c4005f000f0017c01dc005f05ab0017c0adc005f02170017c000c005f048b0017c20ac005f046d0017c119c005f00d30017c00bc01d307af0074c039c01d300790074c0e1401d304950074c12c401d302d30074c145408fd00e782d58039e056e00e780178039e0f5e00e782d48039e083e00e783648039e0b4a00e7820e8039e0e0e00e782d38039e09ee00e780068039e019a00e7806b8039e0a3200e780478039e000600e780058039e02e200e780078039e00ee00e780728039e001200e7806e8039e0cde00e780628039e07e200e783cc8039e064a00e783128039e015600e7817e8039e065200e7806c8039e105600e782488039e091e00e782338039e05da00e782468039e08ca00e782b98039e014600e783978039e0fd200e7818d8039e052600e782bc8039e01ce00e9821e803a60baa00e982c1803a60b0e00e982c6803a60b2600e982cb803a60da600e9800f803a6017200e980b6803a60bb600e982118179a01cf00ab0073c16ac01cf02b70073c169c01cf02170073c122c01cf048d0073c124401cf048f0073c00b401cf05810073c161401cf058b0073c164401cf03dd0073c197401cf06c70073c087401cf07d50073c201401cf02d30073c14940a75) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6c90028c107400a307070028c169c00a304f70028c003400a300cd0028c05c400a300d90028c035c00a3000b0028c20ac00a304930028c124400a3048f0028c0bb400a3048d0028c119400a300e50028c014400f3003b003cc103400f30617003cc1fa400f300a3003cc1cbc00f305e1003cc086c00f3031b003cc160c00f30587003cc163400f30593003cc165c00f306d3003cc007c00f307d5003cc02e400f302d3003cc02f400f304d5003cc1c4400f3013d003cc12c400f3075f003cc0c64093500518055801460b56005180e7801460ea20050801dc16ac007702b7001dc0dec00770385001dc01e4007702d3001dc12c400770283026a4008e005e002382048008e01560023817e8008e0b4e) (ReplayFast.packedGroup 2 0x34e08d200d382338034e090601ac8061c0bfc018700450061c1fa40c350079839e81d0200a305a50028c00bc00a300230028c146400a300810028c01fc00a304090028c0be400a300ab0028c0bf400a305ab0028c0adc00a303290028c000c00a305a90028c107c00a3))))
def a17 : List (Nat × Nat) := [(17,0x7101fe0fd054824c0cc041), (23,0x7101fe0fd0498198082026), (29,0x1c407f83f415809303e01c005c02c), (40,0x7101fe0fd04981c00cc041), (41,0x9703fc1e00be057024c0e003e01800a804c011), (56,0xe202b815809303b01c40d406602080a8044011), (60,0xe205041fe0fd07a02a01260900320104048010), (97,0x4b00e407103300f007603001680a8048022009004400c004), (105,0x1b00b704c824c110018)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6901e84021e05f6008781928021e02de0087820c8022a00d305ab0034c169c00d302130034c122c00d305a90034c107c00d306c90034c169400d3041d0034c1c1c00d304f70034c033400d301810034c037c00d300cf0034c145c00d305750034c130400d3031d0034c050400d304530034c0eec00d306a90034c154c00d302e90034c065400d303630034c043400d300730034c015c00d303c30034c00f400d303570034c0b9c0db90051817d801460046005182d480146083e00518364801460b4a0051820e801460e0e005182d38014609ee0051800680146019a005180b88014601ae0051800580146073e00518028801a60e560069820c8022a00a304930028c1c7c00a304910028c16a400a3041f0028c1b2400a305a50028c107400a307070028c169c00a304f70028c003400a300cd0028c060400a300230028c0e7c00a3000f0028c05cc00a304c10028c037c00a305170028c114c00a305530028c10b400a305bf0028c1d5c00a3058d0028c164c00a305970028c050400a303970028c15d400a303930028c0c7400a302fb0028c000c00a301710028c002c00a303250028c123c00a3048d0028c0c5c00a3012f0028c0e3c00a300510034c08d400d3016d0034c14cc00d3045d0034c0b7400d305cd0034c041c07290033821e800ce00620033817d800ce004600338007800ce0b520033820f800ce0d92003382d2800ce083a00338383800ce0b4e0033827b800ce001a00338066800ce02e20033806e800ce01b60033806b800ce001600338192800ce0cde00338176800ce018a003383cc800ce0c560033802d800ce011e0033818b800ce025e0033820c800ce02da003382b5800ce006600698028801a60ee60069805d801a6010200698030801a6015200698282801a60bba006981b5801a605d20069826f801a60ef60069807d80f2a00a300230028c003c00a300030028c16a400a3041f0028c1b2400a305a50028c107400a307070028c169c00a304f70028c003400a300cd0028c060400a300df0028c002c00a304930028c1c7c00a304910028c0e3c00a303970028c0e7c00a307570028c05cc00a305170028c163400a305750028c130400a3031d0028c114c00a305930028c0e4c00a305530028c165c00a302350028c10b400a305330028c16fc00a302dd0028c13ec0729003380c0800ce01be003382d4800ce083e00338364800ce0e0e003383d7800ce00ca00338193800ce07a2003382ba800ce02fe00338260800ce077600338229800ce061e003382a9800ce00d2003381b1800ce032a07608018c008c0063000f0018c16a40063041f0018c1b24006305a50018c1074006307070018c169c006304f70018c0034006300cd0018c0604006301710018c03740063000b0018c0c940063066f0018c00b4006305810018c16140063058b0018c1644006303dd0018c12440063048f0018c1234006302e50018c0024006300510018c0c2c0063016d0018c18c40063045d0018c04ac006300870018c16ec006300c50018c0264006300310019c00cc018707af0061c0194018703270061c0f44018707d50061c0d1c018704c10061c007c018705430061c1a9c018703c30061c172c0187010302de400ce03020033806e800ce0d9200338383800ce0b52003382d3800ce09260033838f800ce092200338247800ce091a003381cf800ce0686003383ab800ce02e6003382a1800ce0b1a00338260800ce072a003382c9800ce0d4e00338081800ce0b2e003382df817320063043d0018c0014006300090018c0004006302e50018c16a40063041f0018c1b24006305a50018c1074006307070018c169c006304f70018c0034006300cd0018c047c006300dd0018c036c006300d70018c002c006302ed0018c0c04006307730018c02ec006300810018c01840063034d0018c02a4006305dd0018c150c006300330018c00c4018704df0061c0f2c018706a7008b402660926009982d480266083e00998364802660b4a0099820e802660e0e009982d38026609ee0099800680266019a009980b88026600160099819280266001e009980048026600a2009981858026602da0099822a802660b5a0099831880266010e009980958026608b600998002802660002009981728026600460099808f8026601b6009982468026609220099824780266005a009982c0802660b0a009982c5802660b22009981ee802660cba009982348026608ce00998176802660f8a0099836380266043a0099832a802660faa009982cb8026600ca009982c9802661076009982c6802660b0e009982c18026600f20099824180266035e009982a18026605ea009982e880266010200998317802660816009983228026601520099805f802660066009980bc8045a010300210040c0264015100798232801e60d760079819f8175200a302e50028c0bec00a300230028c000c00a305a90028c107c00a306c90028c169400a3041d0028c1c1c00a305a70028c13dc00a3000d0028c033400a300d70028c002c00a304650028c017c00a300d30028c1aec00a3033f0028c175400a305830028c161c00a3058d0028c164c00a305970028c00bc00a303470028c019400a303430028c1dcc00a3007f0028c20540439002f8011800be001e002f82d4800be083e002f8364800be0b4a002f820e800be0e0e002f82d3800be09ee002f8006800be019a002f80c0800be02e2002f8005800be064a002f82b7800be043a002f80a08145a0047000f0011c000c004705a90011c107c004706c90011c16940047041d0011c1c1c004705a70011c13dc0047000d0011c0334004701710011c0364004700d70011c002c004703250011c16ac004702ed0011c0adc004700ab0011c0bf40047002f0011c1024004700230028c146400a3007f0028c020400a30051003cc15bc00f3012b003cc197c00f3016f003cc12f400f30419003cc0c8400f3030b003cc022c00f302e5003cc01e4018700090061c0014018700c30072c034c01cb03430072c1ebc0681) (ReplayFast.packedGroup 4 0x18c0bec0063000f0018c000c006305ab0018c122c006305a90018c107c006306c90018c16940063041d0018c1c1c006305a70018c13dc0063000d0018c0334006301710018c0374006300db0018c035c006300cf0018c002c0063066f0018c1234006304910018c123c0063002d0018c1604006305850018c162c006305910018c0f740063065d0018c118c006304610018c117c006304650018c00c4006700870019c049c0067012b0019c0144006700c50019c1e640067008f0019c00cc00d302f70034c101c00d306c70034c087400d307d50034c165c00d300650034c0a1c00d305930034c20ec00d3058d0034c020400d305870034c160c00d305d50034c1f5c00d305790034c0b9c00d305b50034c076400d302fd028240146001600518383801460b4a0051820e80146001a005182d480146083e00518364801460b4e0051827b80146019a0051806b8014602e200518007801460062005180438014602560051809380146091a0051824880146091e00518016801460b02005182c2801460b16005182c88014607ba0051832e8014600fe00518028801a60d8e0069841d801a600ca07d48028c169400a3007f0028c0be400a3000b0028c1c1c00a3041d0028c003400a305a90028c107c00a306c90028c169c00a304f70028c033400a300d70028c05c400a3000f0028c00c400a300870028c04ac00a300230028c000c00a305ab0028c014400d307af0034c073c00d300650034c0c9c00d3))
def a18 : List (Nat × Nat) := [(17,0x3880ff07e824c0cc041), (23,0x35787101fa09303f81c40cc041), (24,0x1c407e82b412606602080b0052011), (60,0x2e80260126018), (64,0x12e05700f8076030017809802200b), (67,0x2f012804001e40ec06801c00c0052008)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x378027800de09360037801b8013604da06e0801bc0de4006f03d5001bc118c006f0461001bc0bb4006f045f001bc0e7c006f069d001bc1414006f002102da400ce067a0033828d81f72006300090018c0bfc006300230018c003c006300030018c16a40063041f0018c1b24006305a50018c1074006307070018c169c006304f70018c0034006300cd0018c05c4006300d90018c035c0063000b0018c0c94006305ab0018c0c4c0063045b0018c10540063016f0018c02f4006304410018c1464006300a10018c1d2c006300310019c146c0fb900318004800c60006003182d4800c6083e00318364800c60b4a0031820e800c60e0e003182d3800c609ee00318006800c6019a00318189800c600160031806b800c602e20031822d800c6017a0031828c800c60e960031817f800c601b20031820a800c6064a00318007800c602de00318220800c601420031800a800c6002e00318051800c60126003182d5800c60192003180b6800c60cde003182ed800c60846003182b7800c6086200318217800c6004600318245800c6030200318233800c605da003182ba800c602fe00318260800c6063a003182b2800c6029e003182f2800c60bda0031807d800c6021e00318377800c60f26003181a7800c60dee003181a9800c6032a03548004c008c001300030004c16a40013041f0004c1b24001305a50004c1074001307070004c169c001304f70004c0034001300cd0004c05c4001300d70004c002c0013082b0004c00240063033d0018c004c0063032f0018c160c006305870018c1634006305930018c165c0063002f0018c0cdc006300650018c0cc4006307730018c0874006303130018c116c0063075b0018c02f40a310009801180026001e000982d5800260916000982d480026083e00098364800260b4a0009820e800260e0e000982d38002609ee0009800680026019a000980c08002602e20009800580026064a000983378002609260009838f8002609220009824780026091a00098004800c60a3200318240800c6009e003183b1800c6071a003183f6800c60b0e003182c6800c60b26003182cb800c600620033822d800ce006600378395800de02da00378301800de098200378222800de06fa003780ba800de0bb6003782df800de08460037827d800de0b9a003781c1800de01ea003781a0800de031205428018c002400630031001bc1464006f05a9001bc107c006f06c9001bc1694006f041d001bc1c1c006f05a7001bc13dc006f000d001bc0334006f05ab001bc122c006f0481001bc013c006f0763001bc008c006f038d001bc1fb4006f0587001bc1634006f0593001bc165c006f002f001bc0e14006f048d001bc1244006f048f001bc1b4c006f0493001bc0e1c006f05ad001bc167c006f000f001bc000c006f0181001bc033c006f021d001bc171c006f0173001bc1dcc006f0517001bc070c006f0575001bc0dec006f031d001bc0e04006f06b3001bc07c4006f060f001bc1584006f0309001bc08e4006f02e9001bc00dc009b007d01c1400ce061e003382d4800ce083e00338364800ce0b4a0033820e800ce0e0e003382d3800ce09ee00338006800ce019a003382d5800ce091600338240800ce009e003383b1800ce0046003381c6800ce0fda003382c3800ce0b1a003382c9800ce0b2e00338017800ce070a003381b6800ce001e00338001800ce02e200338005800ce064a00338337800ce09260033838f800ce092200338247800ce091a00338232800ce08b600338395800ce02da003382b2800ce088a003383ec800ce0bb6003382cc800ce0846003382ca800ce0e12003382e6800ce0b1e003381c0800ce0b7e003382c4800ce020600338087800ce0bae003381c1800ce06be003382ea800ce0066004d83ca801360f4a004d80dd81aea006305190018c16a40063041f0018c1b24006305a50018c1074006307070018c169c006304f70018c0034006300cd0018c16ac0063048b0018c12040063004f0018c1d8c006300230018c0e34006307ed0018c161c0063058d0018c164c006305970018c00bc006303850018c003c006301710018c002c006303250018c19bc006302e50018c00c4009b021d0026c116c009b072b0026c05b4009b04450026c0c2c009b05db0026c013400a300d301a0400c6091a00318248800c6091e0031828c800c60b520031820f800c60d92003182d2800c6083a00318383800c60b4e0031827b800c6001a00318066800c60ec6003183f6800c60b0e003182c6800c60b26003182cb800c60da600318249800c6070e003182d6800c60b3e003181c6800c6090200318217800c60632003183b9800c60b8e00318330800c606f600318136800c603e201c88004c008c0013000f0004c16a40013041f0004c1b24001305a50004c1074001307070004c169c001304f70004c0034001300cd0004c0604001301710004c002c001303250004c124c0013071f0004c12440013048f0004c1234001300310004c0e34001307ed0004c161c0013058d0004c164c001305970004c0144001302e50004c002400d303410034c150c00d300d30034c0e0c00d3030b0034c05b400d3045b0034c117400d3021d0034c05cc00d304c10034c040c00d301070034c16fc0b9900518018801460fda005182c3801460b1a005182c9801460b2e0051801180146071a00518007801460006005182d5801460916005182d480146083e00518364801460b4a0051820e801460e0e005182d38014609ee0051800680146019a005180c08014602e20051806f8014601ae0051806780146001600518249801460e3e0051824880146010e0051809380146043a005180b9801460ee60051828b801460aea005182608014606f60051822980146070200518187801460aa600518216801460b7e005183bf801460b32005182ca801460b1e005182c4801460bae0051805f801460066005180868014600e60051802b8014607060051801e8014606a20051817381b720067035f0019c06541011) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5184208014603ce005182768014605fa00518107801460ae600518397801460586005184038014604b608048026c112c0a2d00378018800de00120037817f800de004600378001800de0b5600378245800de0b520037820f800de0d92003782d2800de083a00378383800de0b4e0037827b800de001a00378066800de01b60037806c800de092600378248800de091e00378246800de08ca0037819e800de07aa003781bc800de0b46003783e2800de0b5e0037818c800de012e0037800f800de0c2e00378369800de0b2e003782c9800de0b1a003782c3800de0b06003782ea800de0af200378019800de099e00378360800de05ee00378206800de026a00378225800de0a32003781e8800de0902) (ReplayFast.packedGroup 2 0x5182d5801460916005182d380146090200518027801460926005182328014601c20051824d801460e8a0051825280146038200518109801460602005182cb801460b26005182c6801460b0e005182c1801460b520051820f801460d92005182d280146083a005183838014609ee005180668014601b2005184158014603e2))))
def a19 : List (Nat × Nat) := [(4,0x3880fd049819808202c), (24,0x3880fd04981980ca041), (25,0x7f03f417609304801f805a00d), (27,0x3880fd04981f80cc041), (38,0x17e07f02000fe07603681ac07c03b), (40,0x6ae0e203f41e20ee07602bc15209302080c005a011)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5a50007c1074001f07070007c169c001f04f70007c0034001f00cd0007c036c001f082b0007c0c8c001f00c10007c1d14001f039d0007c05140999000982d3800260a3200098240800260006000982d480026083e00098364800260b4a0009820e800260e0e0009827b80026001a000980668002602e20009806e80026001600098192800261056000983378002602de000980b6800260c060009818b800260616000981d4800260aa2000980c3800260696000980e58002600820009817c80312000705a90001c107c000706c90001c16940007041d0001c1c1c000705a70001c13dc0007000d0001c0334000701810001c03640007000b0001c0c94000700030004c003c001300230004c0024002b02ff000ac00c4002b0037000ac0054005f07390017c004c005f05830017c161c005f058d0017c164c005f05970017c0874005f07730017c025c005f004d0017c0cc4005f00a30017c1d14005f040d028c40056006e001580188005600120015817f80056004600158007800560b520015820f800560d92001582d280056083a00158383800560b4e0015827b80056001a001580668005603020015806c80056005e0015828c80056081a0015800a800e6043a0039804b800e6009a00a2800ac16a4002b041f000ac0024002b000d000ac1b24002b05a5000ac1074002b0707000ac169c002b04f7000ac0334002b00d9000ac00bc002b0519000ac1034002b07e9000ac00dc002b0031000ac008c002b000f000ac000c002b0181000ac037c002b00d7000ac033c002b05ab000ac00b4002b0581000ac1614002b058b000ac1644002b03dd000ac1194002b0597000ac0144002b0593000ac0bf4002b040b000ac0324002b0093000ac025c002b058d000ac15d4002b017f000ac1304002b083b000ac161c002b01d3000ac0c74002b0213000ac160c002b05d5000ac15e4002b0293000ac0be4002b021b000ac0794002b0811000ac0014002b0015001cc06540073003d001cc01cc0ff9002f801b800be0062002f8004800be05fe002f8011800be001e002f82d4800be083e002f8364800be0b4a002f820e800be0e0e002f82d3800be09ee002f8006800be019a002f80c0800be01b2002f806a800be0b56002f8016800be0b02002f82c2800be0b16002f82c8800be07ba002f8231800be08c2002f822f800be08ca002f801c800be0d5a002f8017801a605fa00698064801a6018e00698049801a6012e0069804a801a60aea006980bf801a610760069810e801a603a60069818e801a6042600698305801a60b2e006980ca801a60b26006982c6801a60b0e006982c1801a60baa006983fe801a60af200698039801a60582006983f1801a6014200698209816d2005f00370017c00c4005f00090017c0bfc005f00230017c003c005f00030017c16a4005f041f0017c1b24005f05a50017c1074005f07070017c169c005f04f70017c0034005f00cd0017c05c4005f00d90017c002c005f03250017c16ac005f04910017c123c005f048d0017c028c005f06590017c1064005f02e70017c0064005f00170017c05bc005f03170017c0164005f06d30017c00bc00d3021d0034c007c00d307d50034c1dcc00d308410034c1f7c00d303910034c096c06a5005982cb80166100a005982c9801660b1a005982c3801660b06005984038016604b607e0801cc169c00730481001cc0bec00730037001cc00c400730009001cc0bfc00730023001cc003c007305a9001cc107c007306c9001cc16940073041d001cc1c1c007304f7001cc0034007300cd001cc060400730171001cc03640073000b001cc0c94007305ab001cc00b400730581001cc16140073058b001cc0bb40073004d001cc087400730597001cc164c0073058d001cc161c00730583001cc00e400b3017f002cc1c9400b3063b002cc032400b30175002cc014400b302f7002cc101c00b30419002cc17c400b3016f002cc05b400b30603002cc159400b30317002cc16c400b30131002cc17d400b30071002cc03dc00b301c1002cc01e400b3018900e5400e60062003982d4800e60e0e00398364800e6083e003982d2800e6083a003982d3800e609ee00398006800e6019a003980c0800e6001e00398011800e6006e00398026800e6043a003982cb800e60b26003982c6800e60b0e003982c1800e6091a00398248800e6091e00398016800e60b02003982c2800e60b16003982c8800e607ba0039832e800e60d8e0039818d800e609020039817d800e600120039817f800e60006003982d5800e60916003980b8800e601be0039806d800e601b200398005800e6064a00398415800e608da00398231800e608c200398233800e608be00398232800e6063a0039801c801661076005980a48016601260059828280166029a005983ea801660c2e005980e98016600a20059817b80166080e0059820c8016608fe005982ea8016602de00598301801660af20059818b801660f9a00598098801660b6a0059811a80166027e005982f880166054a0059809e8016608b20059815f80166060e005982a9801660d8a0059802c801a60fc208068028c165c00a305930028c163400a305870028c160c00a300690028c1cbc10090039818e800e60062003982d4800e60e0e00398364800e6083e003982d2800e6083a003982d3800e609ee00398006800e6019a003980c0800e6001e00398011800e6006e00398026800e6043a003982cb800e60b26003982c6800e60b0e003982c1800e6091a00398248800e6091e00398016800e60b02003982c2800e60b16003982c8800e607ba0039832e800e60d8e0039818d800e6001200398001800e602e20039806c800e6019e00398005800e60b5600398180800e6042600398028800e60faa003980a9800e60276003980a3800e602aa00398395800e6100a003980e9800e6083200398034800e605fa0039804f800e60c1600398174800e6032a0039801c801f600e607fc8034c15cc00d304cf0034c201c00d302e70034c096c0fc1) (ReplayFast.packedGroup 4 0x17c16a4005f06c90017c107c005f05a50017c1074005f07070017c169c005f04f70017c0034005f00cd0017c0364005f00df0017c0024005f02ff0017c028c005f082b0017c000c005f000b0017c035c005f01710017c0054005f03cf0017c1e44005f05190017c008c005f025d0017c1134005f07c10017c154c005f04cf0017c0b9c005f04650017c0ddc005f048d0017c1244005f048f0017c124c005f03d30017c1684005f05af0017c007c005f06d30017c165c005f05930017c1634005f05870017c160c005f05d50017c15e4005f066f0017c16ac005f046b0017c176c005f06f30017c0fb4005f035b0017c02bc005f04890017c191c06950023822d802f2002b0653000ac04d404b900098232800261056000980018002606ee0009824680026092200098247800260926000981e9800260b42000982d780026003e00098369800260b2e000982c9800260b1a000982c3800260b06000982ea800260af2000982d480026083e00098364800260b4a0009820e800260e0e000982d38002609ee0009800680026019a000980b88002601b60009806c800260016000981928002608c6000982308002608be0009817b8002608320009820a80026081a000982098002604ba0009828c800260902000983c880026079e0009809a800260cb200098007800260c0600098004800560752001582da80056030e001581fb800560ada0015831180e72001f00030007c16a4001f041f0007c1b24001f))
def a20 : List (Nat × Nat) := [(1,0x1c407e824c0cc041), (4,0xe2024c12206602080b4054025), (7,0x1c4054824c0ee071035819808202a), (10,0x4b01f809303e01c40da06601e00c005a02a), (17,0x2f012805b82000f206501c00dc060029), (23,0xe2024c122074033010405a02a), (44,0x1ab81fa0bb049823009801c)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x18415800060002001180088005e073a0017803f802020023082b0008c000c002305a50008c169c002307070008c10740023000b0008c0034002305a90008c107c002306c90008c13dc002300cd0008c035c002301710008c008c0023025d0008c0c64002300090008c0e2c002300df0008c1ebc002305470008c0c9c002305530008c0174002303690008c144c002303c10008c0014002303cf0008c03ac002301430346400160b56000580e7800160f5e000582d38001604260005818080016090e000582d28001603da0005814a80016104e000580fe8079a000300050000c20ac000300030000c1694000305a70000c1c1c0003041d0000c002c0003000d0000c16a40003041f0000c1b24000304f70000c0334000300d70000c05c4000305190000c008c0003025d0000c0c64000305ab0000c00240003038b0000c121c000304650000c0ddc0003048d0000c12440003048f0000c124c000303d30000c1684000305af0000c007c000306d30000c165c000305930000c1634000305870000c160c000305d50000c15e4000300db0000c118c000304610000c117c0003021b0000c16d4000305050000c00040023039d0008c184c002302130008c1ebc002301cf0008c151c0023012b0008c0f3c002301ed0008c0a54002308270008c07f403cd00058415800160006000582d2800160b4e0005838380016083a0005800580016001a000582d480016083e000583648001609ee000580668001601ae000580b8800160a32000580118001604ba0005818c800160012000581c5800160b56000583cc80016081e000580028004605f20011803f800460116001181ce80046025600118109800460a8e001181e780046052a02ac8004c11940013082b0004c000c001303770004c1234001304910004c123c001304930004c0f4c001305a10004c16bc0013001f0004c1b4c001305970004c164c0013058d0004c161c001305830004c1754001305790004c16a40013041f0004c1b24001305a50004c1074001307070004c169c001304f70004c0034001300cd0004c05c4001300d90004c035c0013000b0004c0bfc001300090008c0cec00230011000bc0bec002f040d000bc008c002f07e9000bc0974002f0293000bc025c002f0617010d400461056001180018004600120011819d8004605fe001182328004606ee0011824680046092200118247800460926001181e9800460b42001182d780046003e00118369800460b2e001182c9800460b1a001182c3800460b06001182ea800460af2001182d480046083e00118364800460b4a0011820e800460e0e001182d38004609ee0011800680046019a001180b88004601b60011806c8004601a20011800580046064a001182d58004608c6001182308004608be0011828c80046090200118017800460c2e001180188004604ba00118010800460e8a001180e080046006e0011819180046079e0011809a80046008a0011832c8004605ee0011820b8004608320011800c80046002e00118008800e602de00398301800e6076a003981ad800e60b6a0039818b800e60752003983db800e603960039817a800e60312003982a780d2a004302ff0010c0f4c004303770010c118c004304610010c0bb40043045f0010c0e74004305050010c16d4004300110010c0084007306c1001cc112c0d390037818f800de0e0e003782d5800de0b4e00378109800de0e8a003780e0800de0f1a00378359800de0fb6003780f8800de0f1600378407800de0a5a0037812480b8a0063002f0018c20ac006300030018c00240063033b0018c0bfc006304650018c0ddc0063048d0018c12440063048f0018c124c006303d30018c1684006305af0018c007c006306d30018c165c006305930018c1634006305870018c160c006305d50018c15e4006305a90018c107c006306c90018c16940063041d0018c1c1c006305a70018c13dc0063000d0018c0334006301710018c036c006300d90018c002c006305ab0018c0c4c0063045b0018c1054006307e90018c028c006304cf0018c1abc006304410018c1f4c006304890018c1cac0063039d0018c1d3407b5002f8001800be0b52002f820f800be0d92002f82d2800be083a002f8383800be0b4e002f827b800be001a002f8066800be02e2002f8005800be064a002f8415800be0b56002f8249800be08ca002f817e800be0126002f804b800be073a002f812e800be0426002f83a2800be0382002f8189800be0646002f82b7800be079e002f8390800be03e201e68004c000c001305a90004c107c001306c90004c16940013041d0004c1c1c001305a70004c13dc0013000d0004c0334001301710004c035c0013000b0004c0c940013082b0004c0024005f00930017c025c005f039d0017c0974005f00230017c1464005f07910017c1d14005f03cf0017c0c8c0add0009817f800260006000982d480026083e00098364800260b4a0009820e800260e0e000982d38002609ee0009800680026019a000980b88002601be0009806d8002601b20009806b80026001600098192800261056000982d5800260012002f8051800be0e5e002f8267800be0636002f81da800be002a002f81e7800be0f22002f8120800be0a32002f8011800be04ba002f8225800be089a002f835f800be0f82002f81ce800be03e6002f8017800c60062003781f4800de0c3e00378045800de06b60037818b800de091200378286800de05420037828e800de04ae0037814a80b8a006305190018c11940063082b0018c000c006303770018c1234006304910018c123c006304930018c0f4c006305a10018c16bc0063001f0018c1b4c006305970018c164c0063058d0018c161c006305830018c1754006305790018c16a40063041f0018c1b24006305a50018c1074006307070018c169c006304f70018c0034006300cd0018c0374006300d70018c002c0063066f0018c118c006304610018c117c0063021b0018c16d40063008f0018c0234006303f10018c059c0189) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x182d480006083e000183648000609ee000180668000601ae000180b8800060a32000180118000604ba0001818c800060b56000180048000607160001824380006091a0001824880006091e000182498000607a6000182d0800060b5e0001800f800060da6000182cb800060b26000182c6800060b0e000182c18000601be00018000800460676001180088005e0602001781098005e0f5e001780e78005e0a8e001780f58005e064e001784138005e0ffe001782a98005e0cfa0017802b80d6a0023082b0008c000c002300010008c0cec002305a50008c169c002307070008c10740023000b0008c0034002305a90008c107c002306c90008c13dc002300cd0008c035c002301710008c1464002300230008c0974002303190008c00240023038b0008c1194002303770008c1234002304910008c123c002304930008c0f4c002305a10008c16bc0023001f0008c1b4c002305970008c164c0023058d0008c161c002305830008c1754002305790008c037c002300db0008c118c0023039d0008c00ac002306bf0008c1be40023007f0008c19dc002303cf0008c0c74002304510008c0ba4002303c10008c07e4002305530008c08ec002303fd0008c2094002303170008c04bc002302a10008c0ea4002302890008c0a14002304eb0008c126c002302190117400060a3200018001800060b520001820f800060d92000182d280006083a00018383800060b4e0001827b80006001a000180668000601b6) (ReplayFast.packedGroup 0 0x18415800060006000182d2800060b4e0001838380006083a0001800580006001a))))
def a21 : List (Nat × Nat) := [(0,0x3880a8049819808202a), (2,0xe203fc1e20ea05782b412602c), (4,0x1c4049819808202d), (27,0xe203f01f00f106002bc152093)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x382c98000e0b1a000382c38000e0b06000382ea8000e0af2000383378000e08c6000382308000e08be000380018002e0fda000b80548002e014e000b82ab8002e0c9a000b81e78002e07e6000b83c88002e0676000b830b8002e010205b48004c20ac0013039d0004c1234001304910004c123c001300010004c10d4001303150004c124c001304370004c1684001305af0004c1d4c001306d30004c165c001305930004c1634001307ef0004c02c40013079101e74000e08da000382d58000e090e000382338000e0b4e000382408000e08de0003823f8000e0642000382d28000e0002000384158000e073a000380418000e0b520003820f8000e09ee0003820e8000e0d92000383838000e019a0003806d8000e02e2000383b88000e014e000381eb8000e089200038223805ba0003082b0000c16a40003041f0000c169c000305a50000c13dc0003041d0000c1b24000307070000c16ac0003048d0000c12440003048f0000c00b4000305810000c16140003058b0000c1644000303dd0000c19740003059d0000c124c0003046d0000c119c0003000b0000c0c940003000d0000c0334000300db0000c000c000303d30000c1684000305af0000c007c000306d30000c165c000305930000c1634000300090000c0e2c000304870000c0004001f02fb0007c1204001f07630007c11bc001f07970007c1254001f04970007c0c4c001f054b0007c11fc001f039d0007c1714001f049f0007c026c001f02670007c1dac001f02170007c003c002303cf0008c1e44002301f70008c0cec002301cd0008c0774002302f90008c0814002300470008c083c002300750008c19dc002302a30008c0b1c002300250008c0f040023055d01b44003e0b4e000f82d48003e0e0e000f83648003e1056000f80018003e0012000f81c58003e083e000f82d28003e083a000f827b8003e001a000f80668003e0002000f83b18003e0626000f82468003e0922000f82478003e005a000f82c08003e0b0a000f82c58003e0b22000f81ee8003e0cba000f82408003e05f6000f83cb8003e073a000f82498003e07a6000f82d08003e0b5e000f82ce8003e092a000f824b8003e0b8a000f804d8003e0ed6000f82368003e0b56000f82438003e08ce000f82378003e08fe000f81908003e0a96000f800f8003e0da6000f82cb8003e0b26000f82c68003e0b0e000f82c18003e02e2000f806d8003e0016000f81928003e001e0011831180046028a001180b6800460c06001180538004607520011817c80046039a001183d98004603ea001180c4800460676001181a58004601f600268000c20ac000300030000c00240003038b0000c16a40003041f0000c1b24000305a50000c1074000307070000c169c000304f70000c0034000300cd0000c05c40003015d0000c035c0003000b0000c1464000300230000c0974000303190000c00040023009b0008c113c002304530008c0e74002305470008c0014002303cf0008c04ac02b5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3150001c16a40007041f0001c169c000705a50001c13dc0007041d0001c1b24000707070001c16ac0007046d0001c119c000704810001c0024000700cd0001c05c4000700030005c0bf4001700930005c0e2c001704870005c11bc001707710005c1d740017047f0005c0f5c0017049f0005c0c84001701610005c07740017016f0005c07dc0017012101e74000e0b520003820f8000e0d92000382d28000e083a000383838000e0b4e0003827b8000e0012000380668000e01ba0003806d8000e01b2000380008000e1056000381ce8000e0106000382328000e0872000382468000e0922000382478000e086a0003818a8000e09260003821b8000e0b42000382d78000e0ea6000383698000e0b2e) (ReplayFast.packedGroup 0 0x2607e2064c8001c20ac0007039d0001c00040007))))
def a22 : List (Nat × Nat) := [(0,0xe2024c0cc041), (1,0x3880fc05702a4126041), (4,0x136037819c07c03801b80c8012007)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1061 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1061 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1061 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1061 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1061 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1061 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1061 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1061 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1061 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1061 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1061 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1061 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1061 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1061 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1061 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1061 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1061 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1061 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1061 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1061 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1061 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1061 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1061 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1061 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1061 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1061 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1061 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1061 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1061 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1061 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1061 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1061 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1061 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1061 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1061 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1061 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1061 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1061 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1061 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1061 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1061 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1061 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1061 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1061 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1061 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1061 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1061 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1061 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1061 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 48, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1061 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<3184) : outRef i%2≠0 → outRef i/2<1061 ∧ newAt (outRef i/2)=i := by
  by_cases he0_25 : i<1600
  · by_cases he0_12 : i<768
    · by_cases he0_6 : i<384
      · by_cases he0_3 : i<192
        · by_cases he0_1 : i<64
          · have h := routePg0 ⟨i-0,by omega⟩
            rw [show 0+(i-0)=i by omega] at h
            exact h
          · by_cases he1_2 : i<128
            · have h := routePg1 ⟨i-64,by omega⟩
              rw [show 64+(i-64)=i by omega] at h
              exact h
            · have h := routePg2 ⟨i-128,by omega⟩
              rw [show 128+(i-128)=i by omega] at h
              exact h
        · by_cases he3_4 : i<256
          · have h := routePg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · by_cases he4_5 : i<320
            · have h := routePg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
            · have h := routePg5 ⟨i-320,by omega⟩
              rw [show 320+(i-320)=i by omega] at h
              exact h
      · by_cases he6_9 : i<576
        · by_cases he6_7 : i<448
          · have h := routePg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
          · by_cases he7_8 : i<512
            · have h := routePg7 ⟨i-448,by omega⟩
              rw [show 448+(i-448)=i by omega] at h
              exact h
            · have h := routePg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
        · by_cases he9_10 : i<640
          · have h := routePg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
          · by_cases he10_11 : i<704
            · have h := routePg10 ⟨i-640,by omega⟩
              rw [show 640+(i-640)=i by omega] at h
              exact h
            · have h := routePg11 ⟨i-704,by omega⟩
              rw [show 704+(i-704)=i by omega] at h
              exact h
    · by_cases he12_18 : i<1152
      · by_cases he12_15 : i<960
        · by_cases he12_13 : i<832
          · have h := routePg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · by_cases he13_14 : i<896
            · have h := routePg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
            · have h := routePg14 ⟨i-896,by omega⟩
              rw [show 896+(i-896)=i by omega] at h
              exact h
        · by_cases he15_16 : i<1024
          · have h := routePg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · by_cases he16_17 : i<1088
            · have h := routePg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
            · have h := routePg17 ⟨i-1088,by omega⟩
              rw [show 1088+(i-1088)=i by omega] at h
              exact h
      · by_cases he18_21 : i<1344
        · by_cases he18_19 : i<1216
          · have h := routePg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
          · by_cases he19_20 : i<1280
            · have h := routePg19 ⟨i-1216,by omega⟩
              rw [show 1216+(i-1216)=i by omega] at h
              exact h
            · have h := routePg20 ⟨i-1280,by omega⟩
              rw [show 1280+(i-1280)=i by omega] at h
              exact h
        · by_cases he21_23 : i<1472
          · by_cases he21_22 : i<1408
            · have h := routePg21 ⟨i-1344,by omega⟩
              rw [show 1344+(i-1344)=i by omega] at h
              exact h
            · have h := routePg22 ⟨i-1408,by omega⟩
              rw [show 1408+(i-1408)=i by omega] at h
              exact h
          · by_cases he23_24 : i<1536
            · have h := routePg23 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
            · have h := routePg24 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
  · by_cases he25_37 : i<2368
    · by_cases he25_31 : i<1984
      · by_cases he25_28 : i<1792
        · by_cases he25_26 : i<1664
          · have h := routePg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · by_cases he26_27 : i<1728
            · have h := routePg26 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
            · have h := routePg27 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
        · by_cases he28_29 : i<1856
          · have h := routePg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · by_cases he29_30 : i<1920
            · have h := routePg29 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
            · have h := routePg30 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
      · by_cases he31_34 : i<2176
        · by_cases he31_32 : i<2048
          · have h := routePg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
          · by_cases he32_33 : i<2112
            · have h := routePg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
            · have h := routePg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
        · by_cases he34_35 : i<2240
          · have h := routePg34 ⟨i-2176,by omega⟩
            rw [show 2176+(i-2176)=i by omega] at h
            exact h
          · by_cases he35_36 : i<2304
            · have h := routePg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
            · have h := routePg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
    · by_cases he37_43 : i<2752
      · by_cases he37_40 : i<2560
        · by_cases he37_38 : i<2432
          · have h := routePg37 ⟨i-2368,by omega⟩
            rw [show 2368+(i-2368)=i by omega] at h
            exact h
          · by_cases he38_39 : i<2496
            · have h := routePg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
            · have h := routePg39 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h
        · by_cases he40_41 : i<2624
          · have h := routePg40 ⟨i-2560,by omega⟩
            rw [show 2560+(i-2560)=i by omega] at h
            exact h
          · by_cases he41_42 : i<2688
            · have h := routePg41 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
            · have h := routePg42 ⟨i-2688,by omega⟩
              rw [show 2688+(i-2688)=i by omega] at h
              exact h
      · by_cases he43_46 : i<2944
        · by_cases he43_44 : i<2816
          · have h := routePg43 ⟨i-2752,by omega⟩
            rw [show 2752+(i-2752)=i by omega] at h
            exact h
          · by_cases he44_45 : i<2880
            · have h := routePg44 ⟨i-2816,by omega⟩
              rw [show 2816+(i-2816)=i by omega] at h
              exact h
            · have h := routePg45 ⟨i-2880,by omega⟩
              rw [show 2880+(i-2880)=i by omega] at h
              exact h
        · by_cases he46_48 : i<3072
          · by_cases he46_47 : i<3008
            · have h := routePg46 ⟨i-2944,by omega⟩
              rw [show 2944+(i-2944)=i by omega] at h
              exact h
            · have h := routePg47 ⟨i-3008,by omega⟩
              rw [show 3008+(i-3008)=i by omega] at h
              exact h
          · by_cases he48_49 : i<3136
            · have h := routePg48 ⟨i-3072,by omega⟩
              rw [show 3072+(i-3072)=i by omega] at h
              exact h
            · have h := routePg49 ⟨i-3136,by omega⟩
              rw [show 3136+(i-3136)=i by omega] at h
              exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<3184 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<3184 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<3184 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<3184 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<3184 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<3184 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<3184 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<3184 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<3184 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<3184 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<3184 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<3184 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<3184 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<3184 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<3184 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<3184 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 37, newAt (1024+i.val)<3184 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1061) : newAt i<3184 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_8 : i<512
  · by_cases he0_4 : i<256
    · by_cases he0_2 : i<128
      · by_cases he0_1 : i<64
        · have h := newPg0 ⟨i-0,by omega⟩
          rw [show 0+(i-0)=i by omega] at h
          exact h
        · have h := newPg1 ⟨i-64,by omega⟩
          rw [show 64+(i-64)=i by omega] at h
          exact h
      · by_cases he2_3 : i<192
        · have h := newPg2 ⟨i-128,by omega⟩
          rw [show 128+(i-128)=i by omega] at h
          exact h
        · have h := newPg3 ⟨i-192,by omega⟩
          rw [show 192+(i-192)=i by omega] at h
          exact h
    · by_cases he4_6 : i<384
      · by_cases he4_5 : i<320
        · have h := newPg4 ⟨i-256,by omega⟩
          rw [show 256+(i-256)=i by omega] at h
          exact h
        · have h := newPg5 ⟨i-320,by omega⟩
          rw [show 320+(i-320)=i by omega] at h
          exact h
      · by_cases he6_7 : i<448
        · have h := newPg6 ⟨i-384,by omega⟩
          rw [show 384+(i-384)=i by omega] at h
          exact h
        · have h := newPg7 ⟨i-448,by omega⟩
          rw [show 448+(i-448)=i by omega] at h
          exact h
  · by_cases he8_12 : i<768
    · by_cases he8_10 : i<640
      · by_cases he8_9 : i<576
        · have h := newPg8 ⟨i-512,by omega⟩
          rw [show 512+(i-512)=i by omega] at h
          exact h
        · have h := newPg9 ⟨i-576,by omega⟩
          rw [show 576+(i-576)=i by omega] at h
          exact h
      · by_cases he10_11 : i<704
        · have h := newPg10 ⟨i-640,by omega⟩
          rw [show 640+(i-640)=i by omega] at h
          exact h
        · have h := newPg11 ⟨i-704,by omega⟩
          rw [show 704+(i-704)=i by omega] at h
          exact h
    · by_cases he12_14 : i<896
      · by_cases he12_13 : i<832
        · have h := newPg12 ⟨i-768,by omega⟩
          rw [show 768+(i-768)=i by omega] at h
          exact h
        · have h := newPg13 ⟨i-832,by omega⟩
          rw [show 832+(i-832)=i by omega] at h
          exact h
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg0 : ∀ i : Fin 64, outRef (0+i.val)%2=0 → outRef (0+i.val)/2<7203 ∧ wantedMask (0+i.val)=rootMask (outRef (0+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg1 : ∀ i : Fin 64, outRef (64+i.val)%2=0 → outRef (64+i.val)/2<7203 ∧ wantedMask (64+i.val)=rootMask (outRef (64+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg2 : ∀ i : Fin 64, outRef (128+i.val)%2=0 → outRef (128+i.val)/2<7203 ∧ wantedMask (128+i.val)=rootMask (outRef (128+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg3 : ∀ i : Fin 64, outRef (192+i.val)%2=0 → outRef (192+i.val)/2<7203 ∧ wantedMask (192+i.val)=rootMask (outRef (192+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg4 : ∀ i : Fin 64, outRef (256+i.val)%2=0 → outRef (256+i.val)/2<7203 ∧ wantedMask (256+i.val)=rootMask (outRef (256+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg5 : ∀ i : Fin 64, outRef (320+i.val)%2=0 → outRef (320+i.val)/2<7203 ∧ wantedMask (320+i.val)=rootMask (outRef (320+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg6 : ∀ i : Fin 64, outRef (384+i.val)%2=0 → outRef (384+i.val)/2<7203 ∧ wantedMask (384+i.val)=rootMask (outRef (384+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg7 : ∀ i : Fin 64, outRef (448+i.val)%2=0 → outRef (448+i.val)/2<7203 ∧ wantedMask (448+i.val)=rootMask (outRef (448+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg8 : ∀ i : Fin 64, outRef (512+i.val)%2=0 → outRef (512+i.val)/2<7203 ∧ wantedMask (512+i.val)=rootMask (outRef (512+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg9 : ∀ i : Fin 64, outRef (576+i.val)%2=0 → outRef (576+i.val)/2<7203 ∧ wantedMask (576+i.val)=rootMask (outRef (576+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg10 : ∀ i : Fin 64, outRef (640+i.val)%2=0 → outRef (640+i.val)/2<7203 ∧ wantedMask (640+i.val)=rootMask (outRef (640+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg11 : ∀ i : Fin 64, outRef (704+i.val)%2=0 → outRef (704+i.val)/2<7203 ∧ wantedMask (704+i.val)=rootMask (outRef (704+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg12 : ∀ i : Fin 64, outRef (768+i.val)%2=0 → outRef (768+i.val)/2<7203 ∧ wantedMask (768+i.val)=rootMask (outRef (768+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg13 : ∀ i : Fin 64, outRef (832+i.val)%2=0 → outRef (832+i.val)/2<7203 ∧ wantedMask (832+i.val)=rootMask (outRef (832+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg14 : ∀ i : Fin 64, outRef (896+i.val)%2=0 → outRef (896+i.val)/2<7203 ∧ wantedMask (896+i.val)=rootMask (outRef (896+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg15 : ∀ i : Fin 64, outRef (960+i.val)%2=0 → outRef (960+i.val)/2<7203 ∧ wantedMask (960+i.val)=rootMask (outRef (960+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg16 : ∀ i : Fin 64, outRef (1024+i.val)%2=0 → outRef (1024+i.val)/2<7203 ∧ wantedMask (1024+i.val)=rootMask (outRef (1024+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg17 : ∀ i : Fin 64, outRef (1088+i.val)%2=0 → outRef (1088+i.val)/2<7203 ∧ wantedMask (1088+i.val)=rootMask (outRef (1088+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg18 : ∀ i : Fin 64, outRef (1152+i.val)%2=0 → outRef (1152+i.val)/2<7203 ∧ wantedMask (1152+i.val)=rootMask (outRef (1152+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg19 : ∀ i : Fin 64, outRef (1216+i.val)%2=0 → outRef (1216+i.val)/2<7203 ∧ wantedMask (1216+i.val)=rootMask (outRef (1216+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg20 : ∀ i : Fin 64, outRef (1280+i.val)%2=0 → outRef (1280+i.val)/2<7203 ∧ wantedMask (1280+i.val)=rootMask (outRef (1280+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg21 : ∀ i : Fin 64, outRef (1344+i.val)%2=0 → outRef (1344+i.val)/2<7203 ∧ wantedMask (1344+i.val)=rootMask (outRef (1344+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg22 : ∀ i : Fin 64, outRef (1408+i.val)%2=0 → outRef (1408+i.val)/2<7203 ∧ wantedMask (1408+i.val)=rootMask (outRef (1408+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg23 : ∀ i : Fin 64, outRef (1472+i.val)%2=0 → outRef (1472+i.val)/2<7203 ∧ wantedMask (1472+i.val)=rootMask (outRef (1472+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg24 : ∀ i : Fin 64, outRef (1536+i.val)%2=0 → outRef (1536+i.val)/2<7203 ∧ wantedMask (1536+i.val)=rootMask (outRef (1536+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg25 : ∀ i : Fin 64, outRef (1600+i.val)%2=0 → outRef (1600+i.val)/2<7203 ∧ wantedMask (1600+i.val)=rootMask (outRef (1600+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg26 : ∀ i : Fin 64, outRef (1664+i.val)%2=0 → outRef (1664+i.val)/2<7203 ∧ wantedMask (1664+i.val)=rootMask (outRef (1664+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg27 : ∀ i : Fin 64, outRef (1728+i.val)%2=0 → outRef (1728+i.val)/2<7203 ∧ wantedMask (1728+i.val)=rootMask (outRef (1728+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg28 : ∀ i : Fin 64, outRef (1792+i.val)%2=0 → outRef (1792+i.val)/2<7203 ∧ wantedMask (1792+i.val)=rootMask (outRef (1792+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg29 : ∀ i : Fin 64, outRef (1856+i.val)%2=0 → outRef (1856+i.val)/2<7203 ∧ wantedMask (1856+i.val)=rootMask (outRef (1856+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg30 : ∀ i : Fin 64, outRef (1920+i.val)%2=0 → outRef (1920+i.val)/2<7203 ∧ wantedMask (1920+i.val)=rootMask (outRef (1920+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg31 : ∀ i : Fin 64, outRef (1984+i.val)%2=0 → outRef (1984+i.val)/2<7203 ∧ wantedMask (1984+i.val)=rootMask (outRef (1984+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg32 : ∀ i : Fin 64, outRef (2048+i.val)%2=0 → outRef (2048+i.val)/2<7203 ∧ wantedMask (2048+i.val)=rootMask (outRef (2048+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg33 : ∀ i : Fin 64, outRef (2112+i.val)%2=0 → outRef (2112+i.val)/2<7203 ∧ wantedMask (2112+i.val)=rootMask (outRef (2112+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg34 : ∀ i : Fin 64, outRef (2176+i.val)%2=0 → outRef (2176+i.val)/2<7203 ∧ wantedMask (2176+i.val)=rootMask (outRef (2176+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg35 : ∀ i : Fin 64, outRef (2240+i.val)%2=0 → outRef (2240+i.val)/2<7203 ∧ wantedMask (2240+i.val)=rootMask (outRef (2240+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg36 : ∀ i : Fin 64, outRef (2304+i.val)%2=0 → outRef (2304+i.val)/2<7203 ∧ wantedMask (2304+i.val)=rootMask (outRef (2304+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg37 : ∀ i : Fin 64, outRef (2368+i.val)%2=0 → outRef (2368+i.val)/2<7203 ∧ wantedMask (2368+i.val)=rootMask (outRef (2368+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg38 : ∀ i : Fin 64, outRef (2432+i.val)%2=0 → outRef (2432+i.val)/2<7203 ∧ wantedMask (2432+i.val)=rootMask (outRef (2432+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg39 : ∀ i : Fin 64, outRef (2496+i.val)%2=0 → outRef (2496+i.val)/2<7203 ∧ wantedMask (2496+i.val)=rootMask (outRef (2496+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg40 : ∀ i : Fin 64, outRef (2560+i.val)%2=0 → outRef (2560+i.val)/2<7203 ∧ wantedMask (2560+i.val)=rootMask (outRef (2560+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg41 : ∀ i : Fin 64, outRef (2624+i.val)%2=0 → outRef (2624+i.val)/2<7203 ∧ wantedMask (2624+i.val)=rootMask (outRef (2624+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg42 : ∀ i : Fin 64, outRef (2688+i.val)%2=0 → outRef (2688+i.val)/2<7203 ∧ wantedMask (2688+i.val)=rootMask (outRef (2688+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg43 : ∀ i : Fin 64, outRef (2752+i.val)%2=0 → outRef (2752+i.val)/2<7203 ∧ wantedMask (2752+i.val)=rootMask (outRef (2752+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg44 : ∀ i : Fin 64, outRef (2816+i.val)%2=0 → outRef (2816+i.val)/2<7203 ∧ wantedMask (2816+i.val)=rootMask (outRef (2816+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg45 : ∀ i : Fin 64, outRef (2880+i.val)%2=0 → outRef (2880+i.val)/2<7203 ∧ wantedMask (2880+i.val)=rootMask (outRef (2880+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg46 : ∀ i : Fin 64, outRef (2944+i.val)%2=0 → outRef (2944+i.val)/2<7203 ∧ wantedMask (2944+i.val)=rootMask (outRef (2944+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg47 : ∀ i : Fin 64, outRef (3008+i.val)%2=0 → outRef (3008+i.val)/2<7203 ∧ wantedMask (3008+i.val)=rootMask (outRef (3008+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg48 : ∀ i : Fin 64, outRef (3072+i.val)%2=0 → outRef (3072+i.val)/2<7203 ∧ wantedMask (3072+i.val)=rootMask (outRef (3072+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg49 : ∀ i : Fin 48, outRef (3136+i.val)%2=0 → outRef (3136+i.val)/2<7203 ∧ wantedMask (3136+i.val)=rootMask (outRef (3136+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldEq (i : Nat) (hi : i<3184) : outRef i%2=0 → outRef i/2<7203 ∧ wantedMask i=rootMask (outRef i/2) := by
  by_cases he0_25 : i<1600
  · by_cases he0_12 : i<768
    · by_cases he0_6 : i<384
      · by_cases he0_3 : i<192
        · by_cases he0_1 : i<64
          · have h := oldPg0 ⟨i-0,by omega⟩
            rw [show 0+(i-0)=i by omega] at h
            exact h
          · by_cases he1_2 : i<128
            · have h := oldPg1 ⟨i-64,by omega⟩
              rw [show 64+(i-64)=i by omega] at h
              exact h
            · have h := oldPg2 ⟨i-128,by omega⟩
              rw [show 128+(i-128)=i by omega] at h
              exact h
        · by_cases he3_4 : i<256
          · have h := oldPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · by_cases he4_5 : i<320
            · have h := oldPg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
            · have h := oldPg5 ⟨i-320,by omega⟩
              rw [show 320+(i-320)=i by omega] at h
              exact h
      · by_cases he6_9 : i<576
        · by_cases he6_7 : i<448
          · have h := oldPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
          · by_cases he7_8 : i<512
            · have h := oldPg7 ⟨i-448,by omega⟩
              rw [show 448+(i-448)=i by omega] at h
              exact h
            · have h := oldPg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
        · by_cases he9_10 : i<640
          · have h := oldPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
          · by_cases he10_11 : i<704
            · have h := oldPg10 ⟨i-640,by omega⟩
              rw [show 640+(i-640)=i by omega] at h
              exact h
            · have h := oldPg11 ⟨i-704,by omega⟩
              rw [show 704+(i-704)=i by omega] at h
              exact h
    · by_cases he12_18 : i<1152
      · by_cases he12_15 : i<960
        · by_cases he12_13 : i<832
          · have h := oldPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · by_cases he13_14 : i<896
            · have h := oldPg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
            · have h := oldPg14 ⟨i-896,by omega⟩
              rw [show 896+(i-896)=i by omega] at h
              exact h
        · by_cases he15_16 : i<1024
          · have h := oldPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · by_cases he16_17 : i<1088
            · have h := oldPg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
            · have h := oldPg17 ⟨i-1088,by omega⟩
              rw [show 1088+(i-1088)=i by omega] at h
              exact h
      · by_cases he18_21 : i<1344
        · by_cases he18_19 : i<1216
          · have h := oldPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
          · by_cases he19_20 : i<1280
            · have h := oldPg19 ⟨i-1216,by omega⟩
              rw [show 1216+(i-1216)=i by omega] at h
              exact h
            · have h := oldPg20 ⟨i-1280,by omega⟩
              rw [show 1280+(i-1280)=i by omega] at h
              exact h
        · by_cases he21_23 : i<1472
          · by_cases he21_22 : i<1408
            · have h := oldPg21 ⟨i-1344,by omega⟩
              rw [show 1344+(i-1344)=i by omega] at h
              exact h
            · have h := oldPg22 ⟨i-1408,by omega⟩
              rw [show 1408+(i-1408)=i by omega] at h
              exact h
          · by_cases he23_24 : i<1536
            · have h := oldPg23 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
            · have h := oldPg24 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
  · by_cases he25_37 : i<2368
    · by_cases he25_31 : i<1984
      · by_cases he25_28 : i<1792
        · by_cases he25_26 : i<1664
          · have h := oldPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · by_cases he26_27 : i<1728
            · have h := oldPg26 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
            · have h := oldPg27 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
        · by_cases he28_29 : i<1856
          · have h := oldPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · by_cases he29_30 : i<1920
            · have h := oldPg29 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
            · have h := oldPg30 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
      · by_cases he31_34 : i<2176
        · by_cases he31_32 : i<2048
          · have h := oldPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
          · by_cases he32_33 : i<2112
            · have h := oldPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
            · have h := oldPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
        · by_cases he34_35 : i<2240
          · have h := oldPg34 ⟨i-2176,by omega⟩
            rw [show 2176+(i-2176)=i by omega] at h
            exact h
          · by_cases he35_36 : i<2304
            · have h := oldPg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
            · have h := oldPg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
    · by_cases he37_43 : i<2752
      · by_cases he37_40 : i<2560
        · by_cases he37_38 : i<2432
          · have h := oldPg37 ⟨i-2368,by omega⟩
            rw [show 2368+(i-2368)=i by omega] at h
            exact h
          · by_cases he38_39 : i<2496
            · have h := oldPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
            · have h := oldPg39 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h
        · by_cases he40_41 : i<2624
          · have h := oldPg40 ⟨i-2560,by omega⟩
            rw [show 2560+(i-2560)=i by omega] at h
            exact h
          · by_cases he41_42 : i<2688
            · have h := oldPg41 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
            · have h := oldPg42 ⟨i-2688,by omega⟩
              rw [show 2688+(i-2688)=i by omega] at h
              exact h
      · by_cases he43_46 : i<2944
        · by_cases he43_44 : i<2816
          · have h := oldPg43 ⟨i-2752,by omega⟩
            rw [show 2752+(i-2752)=i by omega] at h
            exact h
          · by_cases he44_45 : i<2880
            · have h := oldPg44 ⟨i-2816,by omega⟩
              rw [show 2816+(i-2816)=i by omega] at h
              exact h
            · have h := oldPg45 ⟨i-2880,by omega⟩
              rw [show 2880+(i-2880)=i by omega] at h
              exact h
        · by_cases he46_48 : i<3072
          · by_cases he46_47 : i<3008
            · have h := oldPg46 ⟨i-2944,by omega⟩
              rw [show 2944+(i-2944)=i by omega] at h
              exact h
            · have h := oldPg47 ⟨i-3008,by omega⟩
              rw [show 3008+(i-3008)=i by omega] at h
              exact h
          · by_cases he48_49 : i<3136
            · have h := oldPg48 ⟨i-3072,by omega⟩
              rw [show 3072+(i-3072)=i by omega] at h
              exact h
            · have h := oldPg49 ⟨i-3136,by omega⟩
              rw [show 3136+(i-3136)=i by omega] at h
              exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.H2 := by
  intro f h i hi
  change Replay.Sat f (wantedMask i)
  by_cases e : outRef i%2=0
  · have eq := oldEq i hi e
    rw [eq.2]
    exact h _ eq.1
  · have good := allReplay (seedInit f h)
    have rr := routeNew i hi e
    have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
    rw [rr.2] at ne
    rw [ne]
    exact good _
