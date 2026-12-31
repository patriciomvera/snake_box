import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2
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
  let v : Nat := (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0xc2c5450be42f819a42ff0bf853e14f42f41d443040c0c54115002f519846600bf54411d401850618404063018851001330f9413f04d813a05b80f115b011402803e102840a20358420015041a1058309026009904b409f06e41b701d810d06a81a6069400a05c0160057810303fc0c8 else 0x1dd87af1d64a591d4ca5b2c34a571d80a5d1d54b121d60a582ea856115dc85b103440c21d44270c64310243430f0c4c9c80c489080c54a550c5090b0c3890a2718907536d4a8511019121601950650193536949505088400524145051817805dc92924ac92a02b483f02c40b021bc865) else (if page < 3 then 0x550151654114b2528147f5138deb1e6c7991e5c7951d98dce1dac7653744e1a373c67a19f067f19e4d9119ece0b19f8e391550e081548e1755a548b51a53c70c943240c8cdca3620d87074c1d20740dcc3724d9205f4ca3328553b543d4ff537d4ac526947951207741dd4a6a1e00778 else 0x58296055799564547150a5290bcd2f28bc92f20e4d57b4b732ed0bb62edce403b1d604579556352dd4a32cdcb352cc55ec2b5cb1a2c74eac5791562546950853a14b652894825148dec29e0a7729d4a632988a683760ea93b1142926009d32760d9757a08c22470e993a995b055b555e)) else (if page < 6 then (if page < 5 then 0x3f311283f243ea0b842e20b8c2e60b942e44150fec3fad04b42590943f1102d421d0834208fc13efd02a4191062415d0534145021407c0fc3fdcff202ec0bc3fccfb63ed4c5e317ce8e3a40c60319ce913c08c683a48f033ce960c582d606579d565555154754754b95294be42f78bdd else 0x402900d402d1d92178fd53f4cfd247a91b61e707a11e8079f1e790b642d50ba42e514745190b3463d0bc42ed14945210b445e517842dd18d1cf473e1d207461d11167193865619486501945164445d169159456740d5033458503214a453814a853114b1115400912b3ff512c1044412) else (if page < 7 then 0x495d2804a8cbe7466d246464d26f465d2424671194466128d466924549b8b9f2e74b992e68bba45b8bbe48911242c10b002bf0afd4960a7e29f50d043190c543290c9430d202433524043312052924a4c48791f026e49c326f89bb26f11de4869068477492440f921724149002408901 else 0x46f51bf4d651c04dad3584dcce5539651a3468932e4db0e48390ce473911186461531c4d6ce2345790db43610d74c590da4365328435931241f8ddd3770dda379cde637a4de8361107141c12c94108cac46a4c49313cc4d312cc4a31e0c7c46c0c7e46c925446d12563204c7746d4c7b))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x3dfcf7e3df4f7c3decf7a4ac52b24ad537a4acd2b64ded2b84df53a94ad12b74df12b94df93aa4ae937f4ead3b43dd8f733dc8f6f3d88f613d78f373cccef83becefa497d25e49813924e94eda3b5924c492d3344e84ecd3b2d23848dd23d4e54eae3abd2153a2ce853a20e873a191ba else 0x341ccfa33c0ce5336cc052d78ac3283497d23348151bfc61113b03b80aa5612583d32537192bc32352ae31612892e8526a2c18f843de4f663cecf173c24ee03b54ebd3a4ce633948e343808d982fe0b482a5ca6924f487a215c7bd1db0680160855510d84000c9c1d4061012b03b4095) else (if page < 11 then 0x4088fd03f38fbb3ee0fb43e9cfa23e78f993e50fbe3e54e0f3c6c93a3b0cea732a4ca81f00e3c38e043410c83fb329032e0048673273866d2f4c6722734ba619c4ba4152c913151cb4215249122c2cb090ffc8560fdcb450fe43f82a6803c21243ee040808201a803600c80283460d0f else 0x29d0a6c0520c820bb51233e1400629b560e24792af3b2477f2c443161e0cbd92d1cbd758352684eb93ad4eb11d64e793904e1d10d4da53564d28f894a6918148cd28c46012324a2d154483114f4a05153482d26d454920a49b110f446d11e478d11d478927f4768fa13e8111440e5037)) else (if page < 14 then (if page < 13 then 0x1d2818b14cc01114fcbda1e1107c3138bc4320c66f1de477a1ddc3e21dc8792100d19e15696101d881890448b2910082f132107881560bf71dc4581294884126f4e542ca8fe12ea090f0ba4f8604f09c5101453429d879a11b852b292c52745e8f5a3d6014304e08591d08b341efc796 else 0x45105981d3440610901963db8a5419286591d380520ca405000e04213dd400e2d0465e10d49b80c152b02f2cd1608043f53db0d0d04f8a5c314467615582f20bac5591dbc21e34383022bfc3072e703013d5cce4345cfaf41ecfb2431cb0e467c31836f12e92118f2f46a8c4c3fa418f) else (if page < 15 then 0x1128ded3f886d91e4078e2ebc5dc2cf8747198c6082f1866e14e865719906751cf06661df0a892cfc78100e4cf346587be316877d0c202f019d06671df92ea199477b49d92751d7cc502f15052311cd0a2cb0b2b4a58b3633c874b29ac7861e1cd0510c0ba9273cb3d0ca8a5f1e34d04 else 0x17f70c1828d0b9cd1200003fc057cd142eb4ce61974d20183cb07344cbae45290b82d003171b9cd11339c6831a04d0629b8c5b02ad076))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := 0x2500a208c40a7800d006202640718011019a01140448003000e005c057802b0016040403d80090052035405980b5005e00041148015003a03cc0908043048601b401680490042041c0a8814b02ea04f407a803701be0164009805500660304049800f007e015c0028105
  (v >>> (15*(i%64))) &&& 32767
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0xe4039009403900e403900e403900e401600e403900e403900e403900e403900e400a000800800e403700e403900e401400e402e0060039000c03900e40390030039001c033007c01500a002300e403800e401300e401b00e403900a801c00240300010034009c02400ac00100b001e else 0xe403900e403900e400d006803900e403900e403900e403900c4039002c03900e403900e402200e403900e402f00e403900e403900e400600e403900e403900e4020008403900a403900e403900e403900e403900e403900e403200e4039001403900e403900e402d00e403900e4039) else (if page < 3 then 0xe403900e403900e400f00e403900e403900e403900e403900e403900e403900e403900e403900e401100d4039004003900e403900e403900e400e00e403900e403900e403900e403900e403900e403900e401900e403900e403900e403900e403900e403900e4039004800000e4026 else 0xe403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e4039)) else (if page < 6 then (if page < 5 then 0xe403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e4039005c03900e403900e403900e403900e403600e403900e401d00e403900e403900e403900e403900e403900e403900e403900e403900e403900e4039 else 0xe403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e4039) else (if page < 7 then 0xe403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e4039 else 0xe403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e4039))) else (if page < 12 then (if page < 10 then (if page < 9 then 0xe403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e4039 else 0xe403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e4039) else (if page < 11 then 0xe403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e4039 else 0xe403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e4039)) else (if page < 14 then (if page < 13 then 0xe403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e4039 else 0xe403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e4039) else (if page < 15 then 0xe403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e4039 else 0xe403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e4039))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then (0x184082021008e1020808403384042019008c101080640238408202100ee101080740230404201d008e101080740330404201d00cc201d00c80470810404201fc202100f80460808403e011c202100f80660808403e0198403e019008e1010807c03b0404201f00ec201f00e80463e1118203f010807e3c09e01f008003e01a00b003a3c09e02f008003e01a00b003a3c09e02f00f804001f00d005a3c09e02f00f804001f00d003a3c09e02f00f804001f00b003a3a1118e027007802000e806802800c8e02700b803c01000740340148e02700b803c010007403400c8e02700b803c00e806802800c8e02700b803c010007402800cba01d00d80363409a02d00e803c01b009002ad807c03a01bf807403600b8c026007002000c80580280088c02600b0038010006402c0148c02600b003800c80580280088c02600b00380100064028008b201900b8027f01b807c02f1604b015803c01800b804800d5c06e01900bee01f00c805e080c404201188024006002000880380180088802400a002000880380180088802400a0030010004401c00c8802400a0030010004401c008be04f00f803e780bc03e00f9e01f007801e7807c01e00b9e02f008803e7807c02200fbc03e011007c3011804c016004001a00a0024d016807401b3403a011006da01d0088036d00e8034017d008803401748064022009,0xfb10f830f550f270ef90ecb0e9d0e6f0e410e130de60db80d8a0d5c0d2e0d000cd30ca50c770c4a0c340c060ba20b3e0ada0a760a1209fc0998093408d0086c080807da07760748071c06b8065405f0058c055e053104cd049f0472044403e0037c031802b402860258022a01fc01ce01a00173010f00e100b300860059002d0000) else (0x2800c0040010407803801800830408203f010ff01f80dc03ffc07e037017fe037017807ff80fc07602ffe03f01d80dff01d80dc05ffc08203f00fff02080fc05f0407e02f00fff02080fc06f0407e03700fc101f80dc05ffc08203f01dce817407a01f00f007603200d5d80ec05601b9b02d80ec03e01c00dc0640269b02d80ec03e01c00dc0640169b02d80ec03e01c00dc04c016b703b80dc04fdc06e02700bf102080c4023c4062029008f102080c405304062029008f101880b4023c4082031016c101880b40230406202d014f101880bc023c4082031017c101880bc023c406202f014e202f0148046080c405e0298203101780b7101780b40532f094cbc23f2f088cb815c03e01800bc0540260074b815c06e01f00c005e02a0134b815c06e01f00c005e02a0074b815c06e01f00c005e0260074b815c06e01f00bc0540260074b42532d08ecb015803c01800b40540240064b015806c01e00c005a02a0124b015806c01e00c005a02a0064b015806c01e00b40540240064b015806c01e00c005a0240066d01880b401bb405a02b006e202f01680af580bc05a02bec05e02d015ca015003801800a404c0240044a015006801c00c00520260124a015006801c00c00520260044a015006801c00c00520240046701b80bc04fb80bc052027,0xf060ea20e730e450e170dea0dbc0d8e0d610d330d050cd70ca90c7b0c4d0c1f0bbb0b8c0b280ac40a600a310a0309d509a70979094b091d08ef08c1089308650837080907db07ae078007520725070f06f906e3067f061b05b7055304ef04d904c3045f03fb0397033302cf02a102730246021801eb0187012300bf005b002d0000)) else (if page < 3 then (0x58426f61097d8425b6108fd8423b6108cd842236007002000c205e02e01600a16007002000c205e02e01600416007002000c205e02e01400416007002000c205e02c01400416007002000c205c02c0140041fc0be04f00fff02f815c09ffc0c205f00fe102f813c03ffc0c205f027ff030817c0af840be05b027fd02e813403bf40ba05500efd030817403b840ba04d00efd030817409b840ba05500efd03081740abf40ba05b00efd03081740b7e40c205900cf903081640ab840b205700cf903081640af530a2d4c2375308bd4c207c40c2051008f1028813c023840a204f008f1030814409fc40a204f026e1028813c09b9e06f027803f3c0be04f007e7814409e00fcf037814409f9e05f028813fe81b40ba04dda04d0228037140ca04d022e2815409a045a084de8212fa084b682129a0847e8211da0846682111a0020008203e01e00e0060020a0030008203e01e00e0060020a0030010004101f00f0070030a0030010004101f00f0070020a0030010004101f00f0060020,0xbdb0bc50baf0b990b830b6d0b570b410add0a790a1509b1094d091f08f108c3089508670839080b07dd07af07810753072506f706c9069b066d063f061105e305b5059f05890573055d052f050104d304a504770449041a03eb03bc038d035e0330030202d302a4028e02780262024c02360220020a01f40190012c00c800640000) else (0x2fa179be85c6fa161be8506fa12fbe84b6fa11dbe03f010007d03d01d00d803cbe03f010007d03d01d00b803cbe03f010007d03d01b00b803cbe03f010007d03a01b00b803cfa07b0368176f6163bd03e80fc07b03901a80b403afe07b02d80eff81ec0d603bfe07d03d80eff81f40f605bfe07d03d81aef2171bc8586f2141bc847ef211dbc03e010007903b01d00d0038bc03e010007903b01d00b0038bc03e010007903a01a00b0038bb858eec0f603c01dc0e406602b00dbf81dc0ae037fe07903b80dff81e40ee067b88586e2141b884bee212db884a6e211fb88476e2119b88446e00f004001c40dc06c0340142e00f004001c40dc06c03400c2e00f004001c40dc06c02800c2e00f004001c40dc06802800c3f81bc09e02fe206f02780bff81c40de02ffe071037813ff81c40de067fe07103781aeda10db603b00e006d035019009802cfa06d02680b7e81c40da02dfa0710368136d2163b403a00e00690330190090028f207103480a7c81c40d2065f2071034819ec6153b18516c2141,0xc0a0bf40bde0bc80bb20b9c0b860b700b0c0aa80a4409e009b2099c0938090a08dc08ae08800852083c0826081007fa07e40780071c06b806a2063e061005e205b4059e05880572055c05460530051a050404ee048a042603c2035e0330030202d402a60278024a023401d001a201740146013000cc009e00700042002c00160000))) else (if page < 6 then (if page < 5 then (0x5b827c12e087b704f826412f3e09904b821f5013809804a8248108014b0050024411c08c0440043401400910470230110010d0058024411c08c0440043401600a00488238118010d0058028012208e0440043401600a00488230110010b1050824411b6209104682268412208d044d0824411e08ddf067827c11f9e0af04f823f3c13e08f043e7827c11e08bcf057824411f9e09f048823ebc13e091047e7824411e0879f048823c10f9e091047822f7419a09d046e682b413a08dcd056824411b9a09d0488236b413a091046e6824411a08b9d0488234117940aa04d023811808b0055882a4122089a104c8244113900a8048022410c0840046402a01300890430210011520990488226a4122089043cc82441120878103c81840830207d0308106040fa071030c081f40f20618103f81840830207f03c8106040fe079030c081fc0f20718103f81f40830207f03e8186040fe07d038c081fc0fa079bf85f6fe179bf85c6fe161bf8506fe13bbf84defe12fbf847efe11dbf03f810007f03d01d80dc03ebf03f810007f03d01b80bc03ebf03f810007f03b01b80bc03e,0xceb0cbc0c8d0c5e0c080bb20b5c0b060ab00a5a0a0409d509a609770948091908ea08bb088c085d082e07ff07d007a107720743071406e506b606870658062905d305a40575051f04c9049a046b043c040d03de03af03800351032202f302c4029502660237020801f201dc01c601b0019a0184016e01580142012c00c800640000) else (0xe90548294113d20a90538226c41520a7044f482a414e0a5e605702a014e0a2043009adc15e0a7043db82a414e087af054829c10f6e0af054829e020e106082870014209e04e0260120020e0060028413c09c04c0083801800a104f0270120020e0060028413c0980480083801800a104e0260120020e10508264123820a104c82478414209d048e0828413a091e10508274133820a104e82668413a099048f0830414209fe1050827c123820a104f82478414209f04ce0828413e099a104f8264123c20a104f82770414209f04ed0827c13a091c105f828413f7c0a004f826812c08e00f6f028013e09a04b023803dbc0be050027c13409600f6f02f814009f04d023803dbc0be050027c12c08e00f5f828413e09bbc05002741340940460073701780a004e826812801cdc05e028013a09a04600737017809d04d025011801cdc05e028013a09404600737414209d04dd08274136095bf05d827c137b409e04e026c12408a00d6d02e813809b04902280357609f04d822eec13a09b045dd827c13a09b9f04e826c117b00a004c825812808800c6c02e014009904b0250031b00b804c825812808800c6c02e014009904b0220031b00b8050026412808800c6c8284132095d904c825c113b20a104c825e6412e095044dc82dc132097d605b026012e092043005b5816c09e04b824810c016,0xf900f610f320f030ed40e7e0e4f0e200df10dc20d920d3c0ce60c900c3a0be40bb50b860b570b280af90aca0a9b0a6c0a3d0a0e09df09b009810952092308f408c5086f081907c3076d071706e80692063c05e60590053a050b04dc04ad0457040103d203a30374034502ef0299024301ed019701680139010a00db00ac00560000)) else (if page < 7 then (0x80830417e0b180830417e0b98083fc1820bffe06002fc16c0ae04f00fbfc17e0bb04fff82fc1760afbf05d82bc13ffe0bf05d82defc1760b704fdf82ec16e0afff06082fc13f820bf057827f0417e0b704fff830417e0bbc105f82ec13f820bf05d82bf0417e0bb05bfd02f81780bb05902a8075f40be05e02ec16409a01d7d02f01760b20550268075f40be05d82c815409a01d5d82ac13603bbf05d82ac1377a0bb05580eefc17a0bb055fb02f81700b7059029812dec0be05c02dc1640a601b7b02f81700b7059025806dec0b805b82c814c09601b7b02f816e0b2053025806d010788304163e00c005882b81580900187803001620ae0540240061e20c10588247c41620a9048e082c4152091f105882b4123820b10568246c415a0a9048e082c415a0a9f105882bc123e20c105882bf041620af048e082c415e0a9ee05802bc1540a604700bbb817c0b005782a811c02eef05882bc157620af055829ef01600ad055029011802cec05e02c015a0aa05200b3b01780b005682a811802cec05e02b41540a404600b3b01780b0056829011802ced05682ac14bda0b105682aec415a0ab046d882b41560a5ea05702b01560a204500aaec15e0ab045dd82bc15a0abe805c02c01520a605200a3a01700a90530290110028e805c02c01520a604400a3a01700b00548290110028,0xf6c0f3c0f0c0edc0e860e570e280df90dca0d9b0d6c0d3d0d0e0cdf0cb00c810c520c230bcd0b770b210acb0a9c0a6d0a3e0a0f09b90963090d08b70861083107db07850756072706f806c9069a066b063c060d05de05af0580052a04d404a50476042003ca0374031e02c80299026a023b020c01b601870158010200ac00560000) else (0x8083841b20a18083841ba0a18083841ba0d98083841be0a18083841be0dde106f83741b30107f83841bfc00df06d035819c09e02f7f03801be0da06b02780bdfe0df067827f841be0cf04fff83841be0cf8083f41c20ddfc07003741b40d40660173801ba0da06a033013805cfc07003741b40d404e0173f01ba0da06a033013805cfd06e833413bc20dd0668277f41c20dd066c041f20e106cfc03641ac0d406402600b1f20e106c8267c41c20d1048f8834419a091e10688334123e20e10688337c41a20cf048f0834419e091f1070834419fa20cf0668247841a20cf066f703781a00cf065031811dde0cf047813f7c19e08f027e7832c11e04fef067832c09fbe0cf065813fbc1a20cf027ef834419e04fec06e034019a0ca0460133b419a0c5046ee833418a08ddd066832c18b9e0cd065822f3418a085022c001820be05e02e01600a0c105f02f01700b00500102000c105f02f01700a00204001820be05e02c014004080030417c0b805802800810006082f01700b00500102020c10508106020c10588106020c10588286020c105c8106020c105c8286020c105c82c6020c105e8286020c105e82c6020c105f81070417e0a1020c041820bf050e082fc162041,0xe200df00dc00d900d600d300d010cd10c7b0c250bf60bc70b980b680b120abc0a660a1009e109b20983095308fd08ce089f08700841081207e307b407850756072706d106a206730644061505e605b705880532050304d404a50476044703f0039a034302ec0295023e020e01de01ae017e014e011e00ee00be008e005f002f0000)))) else (if page < 12 then (if page < 10 then (if page < 9 then (0x2020fe07e03e01e00e00404041fc0fc07c03c01800808083f81f80f807003001010107f03f01e00e00600202020fe07c03c01c00c00404041f80f807803801800808083c41c20c18083e41c20c18083e41e20c18083e41e20e18083f41c20c18083f41e20c18083f41e20e18083f41f20c18083f41f20e18083f41f20f18083fc1c20c18083fc1e20c18083fc1e20e18083fc1f20c18083fc1f20e18083fc1f20f18083fc1fa0c18083fc1fa0e18083fc1fa0f18083fc1fa0f98003fc1f40f607703780fd0007f83e81ec0ee05f01fa000ff07d03d81bc0be03f7f83e81ec0ee06f02f80fd0007e83e81e80ec05e01f2000fd07d03d01b80bc03e7e83e81e80ec06e02f00f90007c83d81e80e805c01e3e41ec0f40740360170078f107703b01d00d005801c2000f107703b01a00b00384001e20ee07403401600708083c41d20b1f107783a4163e20ef07682c7c41de0ed074c041fe0f1077ff03c01de0ea07302b80dde00ef075039819c0ae0377f83bc19e0aff1077833c15ffe0f1077833e020fd07883b7f01e00ed075039015806cfc07683a81c80cc05601b3f41da0cd056f883b419a0adfd07883b415b0107c83c41d3e00e907303901900a80347c03a41cc0e406402a00d1f20f107482a6000e106f03701b00d00307083781b80d806802800c10007083781b80d00500182000e106f03601a00a00304001c20dc06c03401400608083841a20a1,0x10560fff0fa80f510efa0ea30e4c0e1c0dec0dbc0d8c0d5c0d2c0cfc0ccc0c9c0c6c0c3c0c0c0bdc0bac0b7c0b4c0b1c0aec0abc0a8c0a3509de0987093108da0883082d07d60780072a06d3067c064c061d05ee05bf058f053904e304b404850456042603d0037a034b031c02ed02bd0267021101e2018b013500de008700300000) else (0x3e01e60c803c0123cc1e00c80380123cc1c00c80300123cc19c0c80270123cc1980c80260123cc1900c00240103cc1900ba02400ebcc1900b602400dbcc1900ae02400bbcc1900ac02400b3cc1900a802400a3cc190048011f9832013c04800f79832013804800e79832013004800c798320090013f30640240090010e20707741b7e7833b9e04ee283138a044e0830382040dd82eb7603adb82db6e036808207fc0fffa07df903cf981cfc40e3de06fed036f481a7840c3be05fdd02eec8167440a39a04dbf01fdc80e6c40635e02fab015d3809e9404b420219f00fce80766c037320199700bca8056440231e00f8d006c5802e240130e007,0x7ca078e0752071606da069e0662062605ea05ae05720536050704cb048f0453042403e803d203bc03a60390037a0364034e03380322030c02f602e002ca02b502a0028b02760261024c02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000)) else (if page < 11 then (0x4d82341178e097043d3825c10f4e089043cb822410f1e089043e2829410b8a095042e2823410b2a08d042e2822410b160878b042f903a8157e81e40ebb40d602bf606d035f7034819f6819408ba40ca045b101c80d4066032008bd817c0b77c0ba05bee05700bd902b805ea811402b640aa045a901c80b405602a004a8806402a01300900450027d01e8077e80f405be80b403bf408203d8203d00ec101e80b7e80f4077e80ec03b0407a03bf203900cf901c80a790148067c81040730407201982039014f901c80de080e406fd402bd404b28057a80e7900ae6015ec06e033b404a005b4052025e806402bb006802e700b801ee009003c500a80162803400b14012005fe07983200fc048fc07983200f8048,0x8930871084f082d080b07e907c707a507830761073f071d070806f306d206b10690066f064e062d060c05c205a10580055f053e051d04fc04b2045b043a041903f903d803b70396037503550334031302f202d202b10290026f024e022d0219020501f201de01cb01b80198017801580139011a00fa00db00ba00990078003c0000) else (0x17004001c40d806802800c2e008003881b80d804f02680c25803c01d80c005e02d0148033760c1020f6833418a0b0050024411c010de05f028013e09a04b510248114086042408044012005001800970078033c100071036017c09e030e206da5e0fc05602000fa07a03600f006002d0157083781b80d80680307f01e00ea07202f01600ad05502900d9fc0e004001fc0fa06e03081780b805001d80dc0417e07f02000fe07d0370178076037a002000fe06102080f006e030008fc038010007903a01a00c205e02c0140070020bf03f810007f03b01c40c204f01f7380f2039e701f407bce0e006dbcc167f60f3f7079fa83cfcc147e60ebf3073f98397cc127e60dbf306bf98357901a80cc0640314109fa0c105ee082f413b820bd056fe82f41777a0bb04ede82ec15b820bd05dfc82e4133f20b9054dc82a4133f20c105ce082e4133820b9054fc82e416f720b704cdc82dc153820b905bfa02f01700b205202529412b7a095bd052dc8256e414b7a0b9ad05482967412a0859904a821674132095cb04d822eac13608b,0xc5d0c060ba20b3e0b1b0ab80a6f0a3309e90978096208d7088e0811076d06fc068b05f405830560053d051a050504f004db04c604b1049c04870472045d04480433041e03d503b30391036f034d032b030902e702c502a30281025f023d021b01f901d701b50193014a01350120010b00f600e100cc00aa00880066004400220000))) else (if page < 14 then (if page < 13 then (0x14004001c408203c01c00dc05a02000fc001840bc05802800f804001f00d003b6018209d04c8220031f40e406d03301500900450168088009bb04e01f40f206102e00740337e07f02000fe07a03b013c07df008003c81d80e806102f01600a00380107702f81600af053023a000c105f02f016e0a00206d817603be003040833a05d01fc0b603e01e00ec06401de006002000c205e02e014008203e0180082800c0040010407c0300106002000c205e02e014008203e01c00c004118030815c070037010006402940060020008203c01c00bc0416007002000c205c02b81400411e02780f804001f00d005b6e0bf04fc780b205701f008003e01ae786dec008003e818409e04d020807e7813805c01f00f006e02000f807403401900747013805c01e008003a014005ed81820b701bd8410007903b016004001900b40010407c03c01c00b404001d00d0050023cf0608107f01c008003e81e80e806102e01600a003c0105841f809c04001f40f405c01e008003a01adb81fc07fc40dc06c03081780b005002080b4041bb03d806ee008003881b00c204f01800be5807103600f007602f0168093b01820ad0548230059b70bf03f810007f03e81b80bdc00db02dc06fc20cd0580274122088bf03f80fe076037016c09e03e01df3c1fc0b604001fc0dc06803380f806e032014e803341600a905102801240910470042ec14409f04d82181091c03e818407802000e80500197004001fc0fa07102800c005e02d8f017807c02000f806802db00c105b827c13208800c5c010007103701a00a0030b002000c205e02e0140041c00d806002e013c09904b024011002000c7082e013209604a0220031820be05b82bc1540a904700bb0417009f04c825812808800c6dc1f40aa04f8276000fd07d03d01d80bb03e4001fa0fa07a037017607c9600f006002d01500900190006102e01600a003c010007402800c9701b807c03001780a804db7070827c134096047007af007903b01d00e205801c5880fe072037819009e022b001e40e206102f01600a0020,0x177d16ff1682163915bd155914f5146b142213cb13a813851314128a123311a9114510e1107d102610030fac0f960f320e9b0e370e070da30d190cf60c5f0bd40bb10b350b120aae0a4a0a01099d096d092408b3081b079e075506f10680062905d3057c0525049b044503e2037f034202eb0294023d01c00169011200bb00640000) else (0x1e60e006c83201316008003cc1c00c805e028013408c040017809002000e4401e60cd064027411a061027812008202000fc781e60e0066832018a0c10580280100079038817809004101f00f007002000f807002dfe0f306c03201820b8050027409001f00bcb81e60cd06402f01600ae04e81b809003e01d80dc06000e8003fc1e60cf05f01fa000f307883b81a00cd0640120082031017e282f014009d04d0214039b80c104e826813201cb004001e60c805e02000f8061027812004001fe405a02b008803a015009002800d7803c81d80e407103001680ac04801c007403001500970036c17e08e02000fe07202f016809e03e01e008804001d00d005c02400f005001a3804501e008003a01a002c001e60e106401fc0ee04801b807c02f0007f83cc1e20e106781faf811c04001f40e807203881700b4056024011407802000e8068024004ff079838419004802080e63010007983841bc0dc068032009003801b808003e01ddb81dc02f8a0bc05802b415408501650010007102080f80780380100046000f907983601837c03f81f40f407902e00f3cc1bc0cf064030415e07e0244701e60d006403041600a004701f409003c0100074034010f306c0320182096048812003a0158003fc1e60f106082bc0fd0007983341900bc03e0122380f3070032018209102400f004001d00d0032fc07f03e81e80e205e01f00bf841820be05c02b4152040f3078832018206102e812003b0007f03e81840bc05001d808003a01a8e03cc1900c1030812007802000e8068028011f306803341820b004c824411c010f3064030415e06102f013809003e01e00d804001f00d5000e206102080f807802901079834019a0c806082c015e04801d8078021e60f1066832018207c0247983c419e0c805782000fe06102400f804001f008f982e016e0af04b00dbcc1900bd05d82000fa06102f014009003e0100047cc1780bb0578268075e60f106402bc10007c030817809003e01d008003e011fd07983c41b80bb03e7983c41900af0270123cc1dc0de06402f80fc048e706d82020f3042f702ec1600af053023b981ac0c8063821bc419e0be05782a8123fc0fc079832010007902f013409004101d80de020fc07c037c19e0c004ff381e60c8060829012804802080c4023e60ee06f033c1980c8062823809df00f30700364191e60c505602a014a0248003e41e20e806c03401700b005101e3f81f80f007083781b80d006002836e10006082e01600a00205c02c01520a605202228208003081780ae05001f008003e00e,0x1d151cd91c271b8f1a7519eb192c18e21857180117b8172016b115ff14f2149b141d13c612e0128a11d811b5115f10ee10b1105a0ff70f380ec80e710e1a0d820d1e0cc80c650be80b500ae00a2f09cb094108eb084707fe075a07110660061705ce0578053b04f204b6046d03d6037f030102910255020c018e011e00c7007e0000)) else (if page < 15 then (0xf306c032018a0c1050027c09001c00c78038019c0c8058028012208e0440143cc19e0c806282c014009f0488222c011c08c03cc1c00c8050824410007d03c812007803800f5801c008003f81c40c20580278082c00f307003641900a104f82000fa0710240082020f3064012008203bb803e01e60f007083781b80c805e02000dc06c027812006001cf306c032014009f04e8120082039f306f02f81760a7050027c132096048807a820f3078032015c09004001f40f204f02400f806002000efc03cc1c20de067832014007d03881b409001cbe03f010007d03d015408a03cb803cc1e00e106f03601900a004001fc0fa06802e812006001ddb03f01e60e0066830417c0bc05c02dc14009f04e826010808003e81e80e805801e00e004001c00cfe03cc1c00bc050027413409400e5041e60e00640260100079032014009804802280e006e02000ed042020fd07c83cc1e00e0067832018a0a004f813c09004100eef033c17c0bb051028013e096042007b6e17808e04601f00f307003201780a004001c409003c01d80e004001da084041fa0f907983801900b7038813c0900300107983201760ab0388120082031f306402f817009f0240104073f80f8079838019a0c8060827410007102e01600a004801e00e00411c03e818408a03c010007400be60cd064030415209d03e81c40da048ff079833c15e09fb805881e008003e81c80e206e0280104052022b804041f80f307803801b00c806002ec1700ab034013c090041a084041fa0f907983801900b8038813c0900300105801e60c805c01fc0c205c0278120040011b805802200f0070033c12008003c81c80e206102e013c0900450180080024011a083f41e60f0070033c1900c505e028413e09104001e409e0480208076820fd07983c01c00cf06403141780980488238100079027812008202000ed041f20f3078038019e0b804001c40c205c02780c0041f00f307803a4191b70bc04702300f80798320130080038818409003c01d80e004001db804401fe0f307803bc1b80cf0668320120080028013c0900300104041f20f3078836016ff20f3074036016fe60c802400ec03fb70800304140040db83f81f80f8079838419008003d01c409004001f00f3cc1900c504e824411b0007c83cc1c00c8060827408100079838419009d03e0122fe0fc07c03cc1c20c805f02e010007a03b01c409004001e00e2820fe07e03e010007f03e81e80f207603880f8078038fd07983b01b80bcbc03e010007903b01c40ca038f306402f015209104601f40e206d0244601e60c804e82540f206102400e006e02000ffe03c010007d03a01c40dc06102680f0061f808003e81d00e206102f01340780208003e81e80e206102f0134078020e704001e60d806401e00917807c02000f207402b80e002f7e04001fc0fa06e02f00f80777008083f01e60f007003601900c005c020009e048016f9832015e09602401040737807982000fc07d03c81840ba05802a00e006c0170095c0100071034018409e041017d801e60e006c832014209d040017809e0480104001e60d806402e00f0048,0x236c22ef22722202214320d2203a1ff01f241eb41e2a1d6b1cd41c701ba41a6319f31927185b17de16f8165315f0158d14b5145113d4139813001234118f110410040f1e0e2b0d790d3d0c640b8b0b410b050ac90a8c09da0991092d08d6080a0758071c06b8063b05a30519049c042c03d50371030d025b0205015300ef00570000) else (0xa084001f80f3078838419a0c804f820009004101e00ec04001ce705042000fc07983c41c20c804001fc0f405c02400f0070020008f983841900c10240104076010e283cc1e20d006402c014009f04882300210007983841900c104f81f8091e60c8060020009004101d8082f010007e83cc1c20de068032018a09f04001fc0900158003f41e60c8024007402200de004001e60f1070832013e07e024798380190080024010407700079832018209f030817c09e048a084001fc0f3070033c1900b804c020009e04802080f804001e00ec001fa0f3070032017809c0247e03cc1c00c805d827c13204800e5040fe07d03d01e40c203e01e00e006f0007983c419e0c804f81f8091e60f0064012008203bdb03cc1820b704f8266000e106f033414009d048f9832018209f02401040737008003cc1e00de06402000d804f02400c0023b707d037814009f04e826407601e8003cc19e0c8060827c0fc0488003cc1bc0c803881bc09e048db83cc1bc0c80500238090041010807a3810007e83cc1c20cf064024409003c010007b9c10007983a01900780245c01e008003881b00d004f0185041f80f307083741b20d0064031414009104702000e2048020c601e60c804c016009004101c0074011e60e106e83401900c5050027412208e,0xee00e140d3b0cd80c4d0be90b860ad40a7009ff09a90938085f07fb078b070d06a90660061605bf056904d1046003fc0398031a0282022b01c700fb007d0000)))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<991 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<6135 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank) i else 0x20000000000000001100a000200002100000000008000000100000000000001021800000110000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<6136 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<6136 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<6136 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<6136 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<6136 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<6136 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<6136 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<6136 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<6136 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<6136 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<6136 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<6136 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<6136 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<6136 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<6136 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 31, refAt (960+i.val)<6136 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<991) : refAt i<6136 ∧ rawSeed i=rootMask (refAt i) := by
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
        · have h := seedPg15 ⟨i-960,by omega⟩
          rw [show 960+(i-960)=i by omega] at h
          exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<6136, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<991) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<6136, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<991
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7730123c1eb4048f00e30123c130c048f03cb0123c1264048f04b30123c14d4048f05010123c077c048f02470124c12540493006f0124c138c0493024901aac136406ab04f901aac175c06ab04c701aac149406ab035101aac1c4406ab040301aac070c06ab04af01aac19d406ab0219036740d4609860351825680d4607a60351827f80d460ac6035180e180d460cea0351810b80732049304df0124c1264049304b30124c139c049305c30124c16fc049303eb0124c0964049304050124c101c0493078d0124c0f4c049304af0124c17b4049304ff0124c0f7c049304d50124c14b4049303ab0124c0414049304a301384091e0f3a024783d58091e07a2024782688091e0066024783978091e09ce024783b98091e0f5a024780718091e0986024781e58091e09320247829a8091e0ba6024782728091e0f320247826c8091e0bae024782638091e09b6024783098091e0a4a024782668091e06a2024781aa8091e020a024780218091e09ee0247812380926048602498124815b60962056d81fa815b60d2a07108124c1cbc049307730124c1eac049303cb0124c1e74049303d10124c1e64049304d90124c1264049304b30124c139c049305d30124c1704049305bf0124c1014049307930124c1e34049304ad0124c0f54049302570124c12fc049304ef0124c1e24049300b90124c103409d5024382e28090e0b9a024381578090e0562024382b68090e048605f28123c1324048f02530123c09fc0c0d004381ed8010e049202ae8019c1cbc006704e70019c1dcc0067079d0019c1eac006707ad0019c038c006704c30019c0f2c006704990019c14d4006705d50019c174c006705d10019c173c0067010f0019c0844006700330021c1304008707250021c1394008700730021c01bc008704df0021c138c008703d10021c0484008704d90021c13e4008705d70021c131c008704c90021c136c008706590021c167c0087027d0021c13340087034d0021c1a8c008706110021c1db4008704af0021c0f64008703f50021c1054008704f70021c1c44008702950021c13b4008701c30021c12340087000b0021c19d40087063d0021404860982012183928048609ca012180398048609be0121824c80486096601218273804860b7e012182e38048607d60121812c80486080e012183c68048607b2012182f68048609aa012182de804860ad6012182b7809d2006702110019c07e40067072f0019c139c006707730019c1e74006707ab0019c1eb4006700e30019c130c006703cb0019c1264006705350019c1404006701df0019c00cc024300790090c138c024300990090c1364024304f90090c175c024306750090c131c024301c30090c13fc024303d303884026607d6009981e2802620067072f0019c139c006707730019c1e74006707ab0019c1eb4006705010019c077c006702110019c07e4006700e30019c0f2c006704990019c14d4006704df0019c0f44006700330090c01bc024304e30090c0264024304b10090c0fac0243070d0090c1364024304f90090c12e4024301a50090c175c024304ef0090c1324024304db0090c1964024302570090c0cbc024303250090c09f4024304cd0090c0d540c0d0099825980266080a009982038026607a600998257802660d9e04fe8019c1e74006707ab0019c137c006703d10019c1cbc006704e70019c1dcc006707ad0019c1404006701df0019c0844006701f90019c0454006700e30019c130c006703cb0019c1264006705350019c174c006704e50019c1a44006704f70019c1e64006704d90019c13e4006705d70019c19d4006704c70019c136c006706130019c1b5c006705250019c070c006704cd0019c127c006703510019c0d54006704ff0019c1c44006703d30019c12b400670033004cc12bc01330121004cc0abc013301f1004cc121c01330247004cc1484013300990276400ce09c60033826f800ce0a02003380fc800ce021a003380f6800ce03de003380ca800ce0a4600338276800ce006607b3819b81ece048e07b38241809b20f33049903ccc12cc0f3304e703ccc0fac0f33025903ccc101c0f33078d03ccc1e040f3304d502f641a460f3a069183d581a4609be069181e881a4601c6069181e581a460932069183b981a460e5e0691827381a460f320691812481a460962069181f581a460e1a0691827c81a46034a0691827781a4604ae06918197809c2079707ab01e5c1dcc0797053501e5c1cbc079704e701e5c1ecc079702d301e5c1e5c079707b501e5c038c079707b901e5c0f2c0d2301090348c128c0d2300bf0348c031c0d2300cd0348c13bc0d2304ed0348c13ac0d2303690348c16dc0d2305a301d140f2e0f5603cb83d980f2e0f7203cb833580f2e09ba03cb826a80f2e0c8e03cb83ce80f2e0ee603cb829a80f2e0ba603cb82e780f2e0b7e03cb82e380f2e021e03cb808a80f2e07960691826081a460b760691839281a460d5e0691822081a4608860691827281a460b7a0691825781a46096e0691820a81a460f5e069182b981a460ae20691827681a4600820691834881eee0a3e009681e5c0844079701f901e5c0454079707ab01e5c1ecc079707b901e5c1cbc079704e701e5c1dcc079707b501e5c038c0797079701e5c0b4c0797064701e5c12cc0797079d01e5c12ec0797053501e5c1404079701df01e5c1eec079704af01e5c1ef40797015901e5c13dc079703cb03dfc101c0f7f04b103dfc0fac0f7f070d03dfc13e40f7f04b903dfc06940f7f04ef03dfc0cb40f7f043703dfc12dc0f7f041703dfc07c40f7f04ed03dfc14840f7f00c703dfc001c012d07bd829a81ef60ee607bd83ce81ef60f5607bd83d981ef60c8e07bd839781ef609ce07bd83cb81ef60f6a07bd83dc81ef60a0207bd80ef81ef60f7607bd825781ef60cd607bd826e81ef609aa07bd816981ef60b7e07bd82e381ef609ca07bd82dc81ef60f7a07bf82de81efe0ade07bf82b880aaa0f7b072f03dec139c0f7b053503dec1dcc0f7b079d03dec1ef40f55) (ReplayFast.packedGroup 3 0x730012c0094049300790124c1394049301050124c138c0493052d0124c1dbc049303d3027f4091e09a2024780198091e0e5e024782738091e0ee6024783ce8091e0f56024783d68091e01c6024781e58091e09320247829a8091e0baa024782e98091e0ba2024782e78091e09be024781e88091e048e02498260809260242024983928092609b202498272809260bae0249803780926098e024982648092609b60249832c8092609c602498292809260b3e0249813e80926099a0249808280926069a02498351809260c22024983b68092607ea0249820a8092605220249827680926046e02498062813aa048f079d0123c1eac048f04df0123c0f44048f04d10123c00cc048f072f0123c139c048f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x33803c800ce09aa00338272800ce09c6003383bf800ce0e4a003383cd800ce095a003381e9800ce03be00338278800ce09fe003381a8800ce0ac6003380e1800ce09f2003380e6800ce03fe00988012c0f2c004b04990012c1eac004b079d0012c1dcc004b05350012c1cbc004b04e70012c1344004b07ad0012c038c004b00330012c091c004b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x25829a800960e5e00258273800960f56002581e580096093200258012800ce0bf200338335800ce0f2e003383da800ce0f720033807e800ce09b60033826e800ce00e6) (ReplayFast.packedGroup 0 0x2583ce800960ee6))))))
def a0 : List (Nat × Nat) := [(18,0x1e60c8040012008203b), (33,0x7083341780a004e826812201c), (144,0x4001fa0f3070834019e0c8024010404201e), (289,0xf306e02f014009d04d024410c01c), (424,0x1e60e106c832013208003f81f40f404f02400f8070037)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x25827a80096099e002583978009609ce002582e9800960ba2002582e1800960b8a002582df800960b9a002582818009608b2002582298009606d60025827f800960d1a00258280800960ac60025829c80096004a00af8245802be026e00af8114802be0bda00af82eb802be09a600af826a802be09ae00af826c802be07da00af83a5802be088a00af8277802be097200af81de802be076600af81db802be018600af838b802be09ee00af81d2802be045e00af815b802be057200af8057803c6092200f1813d803c60efe00f182f9803c6092a00f180aa803c60afe00f181f0803c6075e00f1825b803c60c7600f180fe807aa015f072f0057c139c015f000b0057c13d4015f036b0057c0ef4015f03ed0057c13fc015f048b0057c13ec015f04fd0057c04dc015f074b0057c13bc015f00c30057c08bc015f02b70057c123c015f00130057c1404015f04e30057c01ec015f05330057c051c015f00af0078c139401e301550078c144401e301690078c05d4006900af8397802be09ce00af81de802be07da00af8005802be09ea00af81b5802be09fe00af8117802be057200af815b802be09f600af827e802be0a0200af829c802be0ac600af825c802be0e2e00af827b802be0e9600af8277802be0b8a00af82e6802be0b7200af814c802be0ea200af82f9802be095e00af813f802be09e200af8078802be015e0247837a8091e0152024780538091e011a024780408091e09da02478198813aa015f00af0123c06ec0e69022f827d808be09fa022f8280808be0a72022f82b1808be0972022f838b808be09ee022f8005808be09ea022f8397808be09ce022f82e1808be0b7e022f824c808be0596022f8162808be09c6022f8272808be028e022f80aa808be02d2022f81f0808be02e6022f80df81cd20453048b0114c14040453068d0114c13fc0453072f0114c139c0453000b0114c13d4045305030114c0dac045304fb0114c1754045305d10114c1324045304db0114c166c045304cd0114c16bc045302210114c0e84045302290117c1244045f027d0117c1884045f034d0117c0a54045f04830117c15e4045f02fb0117c161c04750229826d808a6099a0229827f808a6098e02298293808a609920229827d808a609fa0229809b808a60a02022982b1808a60a0602298273808a60ba602298271808a600f6022980a3808a60452022f8272808be0c26022f814d808be0ec2022f8246808be045e024781188091e0d3e024782588091e02d6024783398091e02ea0247836b800d2046305cb0118c1724046304b90118c0c8c084d022f8273808be07da02268114c125404530155033b4089e09ce022782e28089e0b9a022782728089e0536022783b08089e0bea0227815c8089e0b120227813f8089e04ba05f28110c002c044304f50110c1cbc044304e70110c0b2c044302c50110c138c044304e50110c05540ced002580058009609ea002582818009608a6002582808009608b20025827f800960e5e002582738009606d600258267800960baa002582e9800960ba2002582e78009609be0025816780096004a022182f6808860cda022182eb8088609aa0221826b8088609b2022181f68088604b20221822280886056e0221815c808860766022180718088604e20221813a808860066022181c68088606720221819a808860712022181438088609d602218276808860b320221828981a2a01c704930071c170c01c705c50071c1ca401c7057f0150400ce04e20033813a800ce067200338241800ce0ad6003382bb808e2004b072f0012c139c004b000b0012c13d4004b02cf0012c14e4004b04c70012c1324004b04db0012c149c004b059b0012c1334004b05af0012c0e84004b04a30012c0ce4004b03350012c0cac004b04eb0012c13b4004b04ef0012c062c004b01930012c144c004b00810012c18e4004b00a300444002e0e5e000b82738002e0baa000b82e78002e0b7e000b82e38002e0ee6000b83ce8002e004a000b80198002e09f6000b80058038e0cd600e383da8038e09ba00e381138038e044200e3826a8038e09fe00e382808038e0d5e00e382d38038e0b7600e382de8038e0ae200e382b9816620017072f0005c139c001707730005c1e74001700250005c00cc001704fb0005c14d4001704d10005c1eb4001702270005c038c001702210005c13fc001705010005c002c045305d70114c1364045303eb0114c0f14045301210114c03f4045301070114c0b34045303d302024041e0a02010782688041e09f6010780058041e0bae0107826c8041e078a010781178041e09c6010781148041e0a5601068117c12ec045f04a30117c02fc045f00c70117c13bc045f04ed0117c108c045f0415021b408a609f602298392808a609ca02298271808a60a2202298295808a60a02022983d7808a609fe022982e9808a60ba2022982e7808a6021e02298086808a6008202298257808a6088202298205808a60b1a02298256808a6087a022983c1808a6081a02298000813aa01fb04fb007ec03f409bd000b83928002e09ca000b827f8002e0caa000b8005808a60e2202298037808a607a604e2807ec0b4401fb05bf007ec171c01fb05ed007ec175c01fb04d5007ec136401fb03eb007ec096401fb0407007ec0f6401fb05bd007ec15bc01fb056b013a4002e0e4a000b82728002e0a02000b827f8002e0ba6000b82e78002e098e000b826d8002e0caa000b82928002e099a000b83888002e0f12000b83518002e0c22000b81e98002e081a000b82578002e07b2000b820a8002e09c6000b82758002e09ee000b82768002e0a22000b8005803f6018a00fd8020803f6021e01068019c174c006705d10019c173c006702290019c08bc006702310019c140c0067079f0019c1404006704d90019c1e2400670033007ec175c01fb04d1007ec0dac01fb05bb007ec112401fb042d02214026605920099819e80e8a006705d30019c1744006705cf0019c136c006706590019c1334006704490019c10b40c21) (ReplayFast.packedGroup 3 0xaf006bc137c01af007b006bc13f401af0137006bc140401af01df006bc14e401af04db006bc133401af0641006bc132401af04c7006bc130c01af04e5006bc055401af0511006bc03c401af04ef006bc068401af00c3006bc069c01af01b3006bc085401af01bb006bc011c01af0205006bc037c01af00d70304403c60e5e00f18273803c6001600f1827a803c6015e00f1826f803c60a0200f1829c803c609b600f18266803c60cb200f18264803c6094200f18130803c60c2e00f18184803c6093e00f18276803c6032600f18003803c6019600f1804d803c603ea01ec8057c136c015f04cd0057c16bc015f04c90057c166c015f06590057c0b3c015f033901d04009609fa0025827d800960016))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xaf827e802be09f600af82e8802be0b9e00af82e4802be0b8e00af8271802be0dfe00af821d802be096a00af8208802be015e00d7826f8035e026e00d7806b8037e092a00df81628037e044e00df81d08037e096200df82518037e066200df81948037e09da00df82778037e0c4a00df810a81b0201af072f006bc139c01af000b006bc13d401af) (ReplayFast.packedGroup 1 0xaf825f802be0a0200af80ef802be001600af827a802be09b600af8266802be0b5e00af8264802be0b3600af8320802be0e5e00af8273802be0cb2))))
def a1 : List (Nat × Nat) := [(5,0xf3064012008203b), (18,0x10107983c01c00c804001f809003b), (25,0x3401900c506082801300970488238118010), (76,0x100078830417c0bc05c027c132091), (87,0x1b707e03e41e60f0070033c19009804001fc09003b), (113,0x3cc1900c505d026c12208d), (126,0x70036c10007e83cc1a00c804f8180090010), (131,0x8003cc1e20de064030013007c03c018009004101f00f0040011), (272,0x1bb079832014207d03c818409003b), (280,0x1e60f007783381620ab)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x77e80c4c057c0313071300c4c13dc0313074300c4c05540313074d0272405ee0986017b82ea805ee0ba2017b8386805ee0bc6017b8253805ee01ea017b8278805ee0696017b8177813ba02bb000b00aec13d402bb072f00aec139c02bb00df026f4038603be00e1829c8038609f600e1800580386099e00e182eb8038609ae00e180af803860cda00e182618038609ea00e183978038609ce00e18256803860dfe00e183cd8038609e200e1828b8038601e600e182f180386041e00e181098038601c2015d80b8805760926015d82578057602aa015d837681392029f05c900a7c171c029f04b502084037e04b200df82e28037e0b7e00df82e38037e0b9a00df819c8037e0ef600df82b58037e0b7a00df81e1818aa01af04fd006bc13ec01af000b006bc133c01af00af006bc175c01af04d7006bc04c401af0025006bc13d401af072f006bc139c01af0499006bc0b3c01af02cb006bc0b1401af038b006bc0e3c01af0393006bc137c01af04e3006bc139401af0537006bc144401af00d7006fc119401bf04ff006fc1ce401bf0533006fc051c01bf0777006fc05d401bf017b006fc00c401bf0483006fc000401bf04eb006fc0c0401bf049b006fc162c01bf04ed006fc001c01bf00cb006fc182c01bf0097006fc12bc01bf04b7038f4035e0e5e00d782738035e001600d7827a8035e059600d782718035e058a00d782728035e0a2200d7829b8035e0dfe00d781c78035e071600d781608035e093200d780128035e09f600d782678035e015e00d782eb8035e09ae00d780af8035e09fa00d780cf8035e026200d782f68035e09aa00d782698035e098600d782ea8035e0ba200d782e78035e0b8a00d782e48035e0b7e00d782e38035e0a0200d7823f8035e03be00d7806b8037e0e2600df825f8037e09e200df81a58037e09ee00df821d8037e074a00df825a8037e04f200df82088037e05f205988057c0094015f04fd0057c002c015f04f50057c1cbc015f04e70057c1754015f05d10057c131c015f04c90057c136c015f06590057c1904015f059b0057c1334015f05af0057c02bc01bf0465006fc13fc01bf068d006fc037c029f03a100a7c03c4029f014f00aec138c02bb062100aec09f402bb048300aec0d3402bb029500aec15e402bb02fb00aec161c0475014f827d8053e09fa014f82638053e0c82014f827f8053e0e5e014f82738053e0cb2014f80058053e09ea014f82648053e0b36014f826d8053e099a014f82d78053e01be014f81d08053e01e2014f826f8053e026e014f82518053e0386014f82748053e09c2014f825e8053e028e014f803d8053e0452014f827c8053e044e014f80eb8053e02d6014f80b48053e0aa6014f80ae8053e095e014f80a7806260e3e018982a480626096e018980c2806260362018980d4806260bfe018980ce806260336018980c48155a0363053700d8c131c036304ff00d8c149c0363000b00d8c13d4036304db00d8c1334036305af00d8c06cc036301b10117c07640eb101d7829b8075e098e01d7827f8075e0a4e01d780058075e09ea01d7826d8075e099a01d782d78075e02ee01d780ba8075e03ae07588113c13ec044f04e70113c1394044f029b0113408a60986022982ee808a6042607768113c051c044f02270114c12c4045302630114c05ac045302bf0114c123c0c95022780a38089e0b8a022782e68089e05760227815c8089e091e0227813f8089e04ba022783258089e0be6022780b48089e0b120227825780ac201e304a30078c149c01e3000b0078c13d401e303390078c0cd401e3032b0078c13ac01e304ed0078c13bc01e3018b0078c020401e305130078c068401e3008d0078c022401e300b300554037e09fe00df80058037e09ea00df826d8037e099a00df82d78037e09fa00df827d8037e0e5e00df82738037e09d200df82708037e097a00df824c8037e059e00df81658037e058a00df826f8037e09c600df82728037e026e00df80a38037e01be00f180b5803c602d200f182a9803c602ba00f18257803c6029e00f180a9803c60e3e00f182a4803c609ee00f1825b803c6083200f180c2803c609da00f18065803c601e2022780d48089e0bfe022780ce8089e0336022780c48155a01e3072f0078c139c01e3000b0078c13d401e302c50078c139401e305370078c0b2c01e304990078c131c01e304ff0078c149c01e301b30078c06c401e301d9039b4037e0e5e00df82738037e001600df827a8037e058a00df82728037e0a6e00df81658037e093200df82638037e09fe00df82938037e02ee00df80ba8037e03ae07368057c002c015f04f50057c136c015f04cd0057c16bc015f04c90057c166c015f072f0057c139c015f06590057c131c015f00250057c130c015f04fd0057c13ec015f05010057c11fc015f00af006fc13e401bf0131006fc067c01bf015f006fc18d401bf0213006fc085401bf00d7006fc0e8401bf04a3006fc069c01bf01a9006fc12d401bf0193006fc1cc401bf04ed006fc12b401bf06ff006fc0cd401bf016b006fc1e8c01bf0075026f4035e098600d7827d8035e001600d7827a8035e0e5e00d782738035e093200d781628035e0bca00d780aa81392015f05010057c002c015f04f50057c136c015f04cd0057c16bc015f04c90057c166c015f06410057c1cbc015f04e70057c1964015f04fd0057c13ec015f05d50057c1744015f00af006bc1e8c01af02cb006bc09f401af03a1006bc0d3401af049d006bc035c01bf04df006fc04dc01bf0075006fc037c01e304b10078c098c01e306bb0078c124c057d00df82648037e0baa00df832c8037e0b3600df82e88037e04fa00df81a68037e093a00df81658037e092200df826d8037e099a00df82e48037e0b9a00df815b8037e0eb600df812f8037e04c200df82c38037e05ee00df817d8185201af04a3006bc140401af01df006bc14e401af000b006bc13d401af0335006bc0cac01af04ed006bc13bc01af0193006bc023401af05eb006bc06840155) (ReplayFast.packedGroup 3 0x898195802260c3e008982768022609de008980db802260a260089807a80226011200f18078805d6093a017581a5813c2006301470018c057c0063019f0018c04c4006307770018c177c006301750018c06fc006305230018c069c0063003100c4c128c0313048303bd405ee01ae017b8012805ee09f6017b8005805ee099e017b8057805ee0bae017b826b805ee02be017b827e805ee033e017b8098805ee09b2017b82f6805ee09aa017b8261805ee09ea017b8397805ee09ce017b82e8805ee0b9e017b8280805ee08fe017b829c805ee03be017b825f805ee0b4e017b8070805ee0876017b825a805ee029e017b80ae805ee02f60189810980626042a018980d6806260312019b803a8066e00f6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf182df803c60b8e00f18272803c60e5200f18078805d60112017581bf805d60ef601758138805d60ad6017581e1816f201e307290078c16ec01e305bf0078c171c01e305910078c0e3401e302ab0078c1dec01e303dd0078c15ac0b7900898275802260316008982988022600160089827a802260baa008982e88022607420089825180226066a) (ReplayFast.packedGroup 1 0xf18397803c609ce00f1826f803c604b200f180ae803c6001600f1827a803c608ca00f1827f803c60b76))))
def a2 : List (Nat × Nat) := [(24,0xf807983c01c00cf064031414009f04c024410007f03c81c40d006102780e0040019), (68,0x79832017c0bc05c02a014009104001fc0f2071037014009003b), (87,0x1b708083cc1e00e0064020009003b), (107,0x10107983c01c00c8050820009003b), (111,0x1e60cf06403141820a9050027c122010), (112,0xdb03cc1c00d906402000fe07d037014009003b), (120,0x8083f41e60cf064031414008003f81c40dc05002400ec038010), (167,0xf307803a41900a8), (174,0xf3067832018a0a90500120076010), (189,0x10107e03cc1e00e0064020009003b), (276,0x1c008003f81d80e206102c013c07c020)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7b82eb801ee09ae007b8099801ee0e5e007b8273801ee09b2007b83c8801ee0f52007b82f6801ee09aa007b8272801ee0efe007b82dc801ee00f600d782998035e028e00d783398035e038600d782788035e06ce066e805ac02d401af04fd006bc002c01af04cf006bc13d401af0025006bc00ac01af072d006bc175c01af04d7006bc13ec01af00af006bc04cc01af072f006bc139c01af04d9006bc1e4401af06d1006bc169c01af00e1006bc069401af04ef006bc0da401af032d01cd402d6001600b58267802d609ea00b58012802d6005600b58396802d60bae00b5826b802d609f600b58057802d6026600b58397802d609ce00b5826c802d60f2200b580ef802d60a7200b583d4802d6033e00b58070802d60da200b5827f802d6016a00d7803a8035e02aa00d7830e8035e03f606ce805ac002c016b04f5005ac0094016b06d1005ac13fc016b072f005ac139c016b04cf005ac00ac016b072d005ac175c016b04d9005ac1e44016b04d7005ac17b4016b04d5005ac1394016b077f005ac16e401e900af8397802be09ce00af8012802be001600af827a802be099e00af8015802be0e5a00af82eb802be09b200af83c8802be0bda00af826a802be09f600af82df802be0b8e00af826f802be04b200af805a802be067a00af81e4802be0f6e00af80578035e0ade00d7827f8035e0b7a00d783688035e0d6e06fe805ac002c016b04f5005ac0094016b002b005ac1cb4016b05ed005ac1354016b04cf005ac175c016b04d9005ac0574016b04eb005ac137c016b072f005ac139c016b0791005ac077c016b0539005ac130c016b04fb005ac135c016b07a9005ac13f4016b0131005ac067c016b00e1005ac1b44016b04ff005ac14c4016b018b005ac02d401af0155006bc00c401af06cf006bc1e6c01af0219006bc178c09e100b58005802d609ea00b58368802d609fe00b582b1802d60e5e00b58273802d6099e00b58396802d60bae00b5826c802d60f2200b58261802d609ae00b583d4802d60bda00b5826a802d609ca00b583bf802d60b7200b580a3802d6039600b5810b802d60bc600b58386802d609e200b58253819ba005700250015c13ec0057000b0015c13d4005704cf0015c1cbc005704e70015c0b3c005702cb0015c0b14005704df0015c1bfc005706d10015c13fc005700890015c14040057002b005ac0884016b0133005ac136c016b04d702eb402260b7607a48015c1cbc005704e70015c002c005704f50015c0b2c005704e30015c13ec005700250015c1bfc005706d10015c13fc005701470015c0b14005704e50015c14dc005704990015c133c005705010015c0884005701550015c158c005704db0015c1914005705d70015c077c00570791026c4009609f6002580058009609ea00258267800960e5e0025827380096004a002b822e800ae08de002b81a1800ae08d2002b8281800ae09fe002b8280800ae0a72002b80ef800ae005600898044802d60bae00b5826b802d602be00b58057802d6026600b5805a8035e0d7a00d7803a8035e0d9e00d780fd805b2016b04fb005ac0094016b000b005ac13d4016b0343005ac1174016b0503005ac11bc016b04ff005ac11a4016b0501005ac00ac016b00af005ac133c016b072f005ac139c016b0089005ac175c016b04d7005ac04cc016b015f005ac17b4016b04d5005ac134c016b01df005ac14e4016b0563005ac1a34016b04e5005ac1dfc016b05b9005ac1244016b007b005ac14cc016b0147005ac1914016b0673005ac0544016b01c3005ac13dc016b04f1005ac0e94016b059b005ac0d9c0ec500af8005802be099e00af8397802be09ce00af827a802be011200af82eb802be09b200af82f6802be09aa00af80ef802be0a7200af82df802be0b8e00af826f802be0ef600af81e4802be02ba00af812c802be0ad600af8138802be09d600af82de802be090e00af8394802be049600af8358802be09ca00af8276802be09de00af835e802be016a00af82fd802be03ea06ce8044c1324011304db0044c19640113059b0044c1334011305af01d0400ae0016002b827a800ae004a002b822e800ae0a06002b8234800ae0a02002b80ef800ae0a72002b8237800ae09fe002b82b1800ae09f6002b8267800ae0e5e002b8273800ae0932002b8167800ae0596002b8162800ae0442002b826f800ae09c6002b8272800ae09b6002b80a3800ae0d7a002b82eb800ae0c8a002b80998135a004b04fb0012c002c004b04f50012c133c004b072f0012c139c004b04e10012c12f4004b04fd0012c0094005704c30015c02bc005705ed0015c19b4005705d70015c1354005704d70015c035c0057017b0015c16ec005704650015c13fc0057068d0015c0224005700f50015c138c0057077f0015c1e6c005705370015c01d4005704f10015c145c005700f30015c149c005701c30015c1774005702290015c08340057020f0015c0504005701450015c036c005700dd0015c19a40057048f0015c1434005705490015c04ec005500f580cf803d609f600f58098803d600f600f580a3803d60eee00f580df803d602fa00f5807a8062602ea018982758062601a2018980c58187a02eb000b00bac13d402eb05a300bac03c4074100f5827d803d6001600f5827a803d60e5e00f58273803d6094e00f581b3803d6045200f580e1813c201e3000b0078c13d401e304a30078c0cc401e303290078c13b401e304ef0078c023401e300f50078c004c0151008980058022609ea008980bd8022608ca0089827f802260b760089806b8022609fa0089801280226099e00898057802260bae0089826b80226033e0089827d8022602620089826c802260bda0089826a802260986008983978022609ce0089826f8022602ba00898275802260a62008980c58022601e200898018802260b4a008983cd80226011201758278805d6094e017581b4805d6038601758277805d60bba0175805e805d6042a061e8018c13fc006304fd0018c13ec006304e30018c01c40061) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x298257800a6092a00298393800a609ee002982de800a609fe00298346800a6025a0029808e800a60236002982c4800a60ae6002983bf800a60b3200298299800a6028e002982cd800a602e200298278800a60426002980bf800a60a2e00298079800a603860029806d800a60cea00298100800a6005200af80f1802be0c0600af80c28152200f7072f003dc139c00f70025003dc002c00f704f5003dc133c00f7002b003dc1cb400f705d7003dc136400f70791003dc13ec00f704d7003dc1ea400f70539003dc077c00f700af003dc04cc00f700b5003dc13fc00f7068d003dc158c00f7007b006bc01d401af0155006bc1b3c01af01fb030e401ee09fe007b8005801ee099e007b827a801ee0e5a) (ReplayFast.packedGroup 2 0x25827d8009600160025827a80096099e002583978009609ce002582748009609c2002582ea800960ba6002582e780096097a002582df800960b8e00258012800a6005600298396800a60bda002982eb800a609a60029826a800a609ae0029826c800a60f52002983c8800a609860029803d800a60a02002982dd800a6088200298044800a60d8a))))
def a3 : List (Nat × Nat) := [(18,0x1e60e0064020009003b), (24,0x1f00f3078038019e0c8062828013e09804882000fe068027812007001d), (68,0x8003f41e60e00640304138048), (120,0x4b81e60c805882a40fe06e0278120076011), (186,0x12e079832017c0bc05482800fe06e0278120076011)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa381698028e0e5a00a382eb8028e09b200a381f58028e0bda00a3826a8028e096600a3826f8028e02ba00a381e38028e09d600a382038028e080a00a382988028e031600a382578028e095a00a380e58028e03fe06ce803dc140400f70539003dc002c00f704cf003dc13d400f7072f003dc139c00f70025003dc0b4c00f70029003dc1cb400f705d7003dc135c00f707b5003dc174400f705cf003dc13fc00f706d1003dc169c00f703d3003dc10f400f704e3003dc12d400f7007b0051c1034014704eb0051c14bc0147008d0051c0004014700850051c129c014703670051c0da4014704f10051c13bc014700810051c0694014700bb0051c004c014700a70051c02cc010d00858275802160052008580058021609ea008583978021609ce008580128021605a6008581cf802160736008582dc802160b6e0085825180216065a008582728021609da0085827780216000e00858289802160bf60085805180212011b00250046c12cc011b072f0046c139c011b000b0046c133c011b04f50046c0b4c011b00290046c1cb4011b05d70046c1364011b03eb0046c0f14011b04070046c12bc011b05ed0046c1354011b05c30046c16fc011b04df0046c0964011b033d0046c1e04011b07b70046c0eac07bd007b82e8801ee0052007b82e7801ee09fe007b8005801ee09ea007b82d3801ee087a007b825a801ee0e5e007b8273801ee004a007b83da801ee0a02007b80ef801ee0a72007b8267801ee05a6007b8396801ee0bae007b826c801ee09ae007b82f6801ee09aa007b827e801ee029e007b80cf801ee02ba007b803d802360732008d81cd802360b6e008d82538023606d2008d82768023609de008d80c9802360196008d800980236011a00af82f5802a200f7000b003dc133c00f704f5003dc1cbc00f704e7003dc009400f702d3003dc00a400f7072d003dc175c00f704d7003dc13f400f705ed003dc135400f704d9003dc057400f70135003dc1ed400f7019f003dc128c00f700f1003dc06ec034d00298012800a600160029827a800a6099e00298262800a608e200298239800a608be00298235800a609fe0029827e800a60a0600298280800a60ac6002980ef800a60a7200298014801ee0bae007b826b801ee033e007b803d802be026a00af8057802d601ba00b58276802d60b6e00b5805a8035e09d600d782988035e01a200d780c58035e01ae00e180d380386095a00e180ec8072a01bb0193006ec032c01bb01f1006ec07f4035100af805780376001600dd826780376005200dd82eb8037609ae00dd80128037609ea00dd82398037609fa00dd803d80376026a00dd822f803760a0600dd80cf803760bda00dd8269803760cda00dd8235803760a0200dd829c8037603be00dd82388037609fe00dd82b180376098a00dd83978037609ce00dd82748037609c200dd825e80376094e00dd81b38037606d200dd82788037609de00dd828b803760a4e00dd80e180376018600dd8009803760cea00dd810580376041a00dd810780376042a00dd810b80376043200dd805480376014e00dd806d803760cd200dd80d4803760c0a00dd838e803760ece00dd82b080376010600dd82a7803760a9200dd80c28155a01af000b006bc133c01af0029006bc175c01af04d7006bc009401af04f5006bc11cc01af04fd006bc01ec01af0135006bc1cbc01af04e7006bc136401af03eb006bc117c01af0503006bc067c01af046b006bc140401af0539006bc077c01af0471006bc13fc01af0563006bc131401af00d1006bc062c01af002b006bc069c01af0191006bc07f401af04f7006bc1b3c01af03c1006bc12bc0bd100b5803d802d6004a00b58005802d609ea00b58239802d609fa00b5822f802d60a0600b58267802d6005200b582eb802d609ae00b580cf802d608d600b58280802d60a7200b580ef802d608e200b5827f802d60ac600b58262802d60e5e00b58273802d605a600b582d1802d602ea00b5835f802d603ee00b58276802d6032601f08057c002c015f04cf0057c00a4015f05d70057c135c015f00250057c13d4015f04730057c13f4015f007b0057c04d4015f072f0057c139c015f04d90057c0fac015f045f0057c140c015f019f0057c11ac015f05010057c14e4015f01df0057c11c4015f04ff0057c158c015f04c50057c0b4c015f04e50057c1da4015f05b90057c07c4015f002b0057c07f4015f01f70057c062c015f01a90057c13ac015f00c30057c05d4015f03690277401ee004a007b8005801ee09ea007b8239801ee09fa007b822f801ee0a06007b8267801ee0052007b82eb801ee09ae007b80cf801ee09b2007b82f6801ee09aa007b8235801ee0a02007b829c801ee03be007b8238801ee09fe007b82b1801ee098a007b8397801ee09ce007b8169801ee09be007b80ae801ee078e007b8275801ee0316007b803d802be03e200af8015802be03fa00af8097802be035600af827b802be094600af805e802be0d6204ee803dc002c00f704cf003dc00a400f705d7003dc136400f7072f003dc139c00f704df003dc096400f70025003dc0f1c00f704f5003dc11ac00f70501003dc11cc00f704fd003dc0b4c00f70191003dc064c00f704f7003dc13b400f70335003dc092c04e1002b80f8800ae03fa01ac8014c00940053000b0014c13d40053046b0014c1404005305390014c117c005305030014c077c005304730014c13f4005304710014c13140053064103954009600160025827a80096099e002583978009609ce0025827d80096004a00298262800a60052002b8280800ae0112002b8162800ae0e4e002b8396800ae09fe002b82eb800ae044a002b83c881362005300250014c1314005304fb0014c002c005304f50014c133c0053072f0014c139c005305d30014c1744005305cf0014c08b40053022b0014c087c005304fd0014c13fc005305030014c1e44005306d10014c169c0053036b0014c1124005304d90014c1bfc0053043d0014c10c4005305d70014c0b2c0d09) (ReplayFast.packedGroup 4 0xa382e78028e0ae600a382cc8028e0b4e00a3827f8028e0f6a00a382cd8028e09e200a380e18028e01e600a3828b8028e0b4600a382758028e09a600a3827b8028e023600a3808e8028e0ba600a382218028e096e00a382678028e0bae00a3826b8028e098600a382748028e09c200a3825e8028e09fa00a380cf8028e025e00a380c58028e035a00a383168028e042a00a381008028e040a00a383178028e02ca00a380f08028e0a9200a380c28155a00f70025003dc1cbc00f704e7003dc002c00f704cf003dc13d400f702d3003dc00a400f7072d003dc175c00f704d9003dc0fac00f704d7003dc1ed400f704b3003dc170400f705bf003dc140400f701df003dc01ec014704bf0051c028c016b03c5005ac1014016b04ad005ac0f54016b079b005ac13c4016b00f3005ac149c06a100a382808028e00f600a382b18028e0e5e00a382738028e004a00a380058028e09ea00a380148028e0f6a00a380ef8028e0a7200a382678028e05a600a383968028e0bae00a3826c8028e07d600a3826b8028e096600a3827e8028e033e00a38051802d6026a00b5806e802d609da00b58057802d609d600b580c5802d601a200b58015802d6034e00b580c8802d603fa00b5827b802d60d9e00b581e0802d6095e04068057c16dc015f05a30057c0cc4073100a382808028e00f600a382b18028e097e00a383978028e09ce00a380128028e001600a3827a8028e005200a383da8028e03be00a3829c8028e099e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xa3803d8028e0b7600a383978028e09ce00a380128028e05a600a380148028e0e5a00a382f68028e09aa00a382df8028e0b8e00a382608028e0d8a00a382de8028e0ae2) (ReplayFast.packedGroup 0 0x28e001600a3827a8028e0baa))))
def a4 : List (Nat × Nat) := [(18,0xf3070032009003b), (20,0x101079832009003b), (21,0x7e03c010007d03d01d00e206e03601a00a003c), (61,0x1f80f3064020009003b), (66,0xf3078832017c0b805401a009003c01d80e0022008), (70,0x3f01e60f10640120076010), (81,0x1e60f0064020009003b), (87,0x2000c105682a4140040)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16d0042c12bc010b01550042c1394010b07290042c16cc010b035d0042c0aac010b07550042c1614010b00ff0042c14ac09c50025823c8009609860025827e800960016002582658009609b600258268800960bae0025826b8009609f6002580988009608ea0025826c800960a020025827a800960a7e00258279800960932002580128021609be0085806980216010a008781f68021e0e96008781bb8021e0d3e008782778021e0972008780468021e0ea6008780438028e0cbe00a380c081dd2011b04990046c1754011b05d30046c1634011b05ad0046c0d6c011b029b01714021e097e0087827e8021e09ea008782e88021e0b9e008783a98021e08760087832f8021e096a008780de8069a010b04fd0042c13d4010b00250042c137c010b00d30042c1264010b04750042c13ec010b000b0042c132c010b04db0042c1344010b05d70042c135c010b05010042c14fc010b05d50042c1744010b04e70042c0b9c010b02e50042c0584010b05ad0042c0214010f07030043c0a24010f01810043c03fc010f06650043c1494010f04a70043c0d2409e1008582ea802160932008580128021605ca00858173802160b0a0085823a802160b5a008582e780216001600858279802160b66008582cc8021609220085826f8021609960085826d8021609a2008582eb8021609ae008582738021600220085827d8021602c20085825f8021608f20085827e802160a020085827a802160a7e008582e9802160ba20085821d80216096a008580a78021605fe00858014802160c36008581ad8021606ba00858247802160926008583a380216036a00528012c1264004b04750012c11e4004b04fb0012c13f4004b000b0012c132c004b04db0012c1344004b05d70012c1364004b04d70012c1404004b04f50012c14fc004b04f30012c1754004b05d30012c0094010b074b0042c0ddc010b02c90042c0b0c010b04ef0042c138c010b04e50042c0304010b052b0042c1444010b01550042c03fc010b010f0042c1cec010b00470042c1634010b049301ad4009609320025827e800960016002582658009609b600258268800960bae0025826b8009609f6002580988009608ea0025823c8009609b2002582808009609ea0025829f8009609e6002582738009602c200258042800960256002580d18009609de002581ba80096010e0025801280236095a008d837f8023602d6008d81448023605aa008d80c0802360e12008d803d8023601fe008d82d880236019204ec8043c139c010f04f50043c002c010f04f30043c1754010f05d30043c1634010f04a50043c1684010f06a70043c0d74010f04f10043c124c010f07550043c039c010f004f0043c044401fd0085827d802160016008582658021609b600858268802160bae0085826b8021609ce008580b08021609320085823a80216097e0085827e802160262008582808021609ea0085829f802160bda008582698021609d200858270802160ba2008582e780216097a008580428021e09d6008780a78021e0a52008780678021e01fe008780c08021e037a008780b58021e02da008783a48021e095a008782a58021e0292008780c28021e0876008782a48021e0b5a008780a18138a010b04fb0042c002c010b04cb0042c136c010b04d10042c175c010b04d70042c139c010b01610042c1264010b04fd0042c04c4010b04750042c13d4010b05010042c13cc010b05d50042c173c010b05ab0042c0094010b04ad0042c1bfc010b028d0042c0214010f04ed0043c16c4010f058b02cc402160326063e803dc175400f705d3003dc170c00f705c5003dc0d6c00f7035d003dc124c00f7058101514009609f6002580058009609960025826d8009609a2002582eb8009609ae002582738009602c20025824c8009608ea0025825f8009609fa002580988009608f2002582808009609ea0025829f8009609e6002582e8800960b9e0025821d80096096a0025801480096004a007b82d9801ee0b62007b8272801ee09da007b80aa801ee0e16007b80df818720053000b0014c132c005304db0014c1344005305d70014c135c005304f50014c13cc005303710014c0dd4005304f10014c13bc005305250014c197c005301bd03824009608ea0025825f800960b9e002582e88009608760025825a8009609320025827e800960016002582658009609b600258268800960bae0025826b800960a020025827a800960a7e00258279800960baa002582e9800960b86002582e28009606b6002581ae800960926002582c0800960eaa002583a3800960546002580de8009605aa0025807f800960a5604e28005c1754001705cf0005c1704001705bf0005c171c0017072f0005c139c0017000b0012c133c004b04f50012c0094005304b30014c0b4c00530029003dc1ed400f7072d003dc17b400f705d7003dc135400f704d9003dc0fac00f7007b0042c0214010f04c10043c16ec010f06c50043c16f4010f05710043c15cc010f05990043c1694010f05a70043c13fc010f02230043c13f4010f03c50043c1014010f04ad01ea4021600f60085800580216099e0085827a802160e5e0085827380216004a0085816980216005200858396802160bae0085826b802160f6a008582e8802160b9e00858280802160a720085810e8021604360085827e8021609fe00858046802160da2008582d38021607a60085821e8021609c60085825a80216081a00858275802160a5e0085800080216010a008782538021e06ce008781b48021e09e2008782778021e034a0087805d8021e0026008780408021e014e008780598021a00f70025003dc1cbc00f704e7003dc002c00f704cf003dc13d400f702d3003dc00a400f7072d003dc175c00f704d9003dc0fac00f705ed003dc135400f704b3003dc175400f705cf003dc170400f705bf003dc171c00f7007b0051c1304014705bb0051c1b14014705bd0051c15c4014705730051c1664014705a50051c169c014700a3005ac0f14016b0405005ac12b407a9) (ReplayFast.packedGroup 3 0x5ab0028c168400a304e30028c13ac00a304f10028c033c00a300e70028c009c00a300ff0028c199c00a301110028c055400a300510043c1394010f049303b04021609ea0085827d8021600d6008580128021608ea0085825f8021608f20085827e802160016008582658021609b600858268802160bae0085826b802160a020085829f8021609e6008582ea802160ba6008582e8802160b9e0085821d80216096a0085801480216010a008783858021e0e8e008782768021e0b62035c8042c13d4010b04fb0042c01ac010b000b0042c132c010b04db0042c1344010b05d70042c135c010b01610042c04c4010b053f0042c17b4010b04d50042c13cc010b05d50042c174c010b01bd0042c06fc010b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x87803d8021e06ba0087824a8021e0e52008782c28021e0eaa008781558021e01fe008782578021e0a3a008782948021e03d60087838d813aa00a304f50028c13ec00a304e70028c01ac00a3000b0028c132c00a304db0028c134400a305d70028c135c00a301610028c04c400a305010028c14fc00a3058d0028c164400a304a50028c16b400a3) (ReplayFast.packedGroup 1 0x21e0a020087827a8021e0a7e008780058021e09960087826d8021e0bda0087826a8021e09e6008782ea8021e0ba6))))
def a5 : List (Nat × Nat) := [(5,0x79832009003b), (18,0x2020fc07983c01c00c80600284100048), (20,0x7f83cc1900c005f82000e20680308120078020), (40,0x7e03e41e60e006403001720a004f02000e2048), (61,0x3cc17c0bc05d827813803a), (66,0x10107e03cc1e00e006c03201800b8048820009001f), (67,0xbe05001f80f3064030017c0bc050027813209104001c4090020), (70,0x3e41e60e006002f81760b9050827c12003a)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc182788030609de00c1801380306003200c180d1803060cb600c1805480306092600c1824f80d62016b04a7005ac1634016b04e7005ac002c016b04cb005ac136c016b04d1005ac175c016b04d7005ac13cc016b0457005ac1684016b04f1005ac0de4016b0027005ac1a9c016b0493032d4028e004a00a381fc8028e07fe00a3824c8028e09ce00a3827a8028e016600a3827e8028e001600a382658028e09b600a382688028e0bae00a3826b8028e0a0200a3829f8028e09e600a38051802d609be00b5809a802d6002200b5805a80306094e00c1808080306021600c1808b80306037a00c1800e80306090600c1805d8030609fe00c1839c8030608fa00c181ba8030609de00c180d1803060c3e00c1805380306031600c1824e8030609d600c1818280306060600c182c580d02017704fd005dc115c01770051005dc140c017704b5005dc067c034d00b58273802d6001600b58265802d609b600b58268802d60bae00b5826b802d609be00b58008802d609fa00b5809a802d6093200b58279802d6005200b5805a802ee0b6600bb82d8802ee09ca00bb8276802ee032600bb8003802ee035200bb80d78007a016b04e7005ac002c016b04cb005ac136c016b04d1005ac175c016b04d7005ac137c016b0011005ac13f4016b0135005ac1264016b04f5005ac14fc016b04f3005ac1754016b05d3005ac173c016b007b005ac0d6c016b02d9005ac0a9c016b04e3005ac1664016b052b005ac03fc016b010b005ac06f4016b001d005ac06a4016b0001005ac064c016b04eb005ac162c09d900b3827e802ce001600b38279802ce0b9600b382e3802ce094600b38067802ce019200b383aa802ce09d600b38276802ce0b6200b382c5802ce063a00b3825b8179a014705010051c13d40147053f0051c1264014700250051c0b84014704e30051c14ac014700850051c129c014701030051c06f4014701110051c0ffc014704e70051c13f40147000b0051c132c014704db0051c1344014705d70051c1364014704d70051c13cc014700a30059c16c4016704ed0059c064c016707870059c17bc016704b50059c01440167047d0059c0dc4016703750059c13c4016704ef0059c009c0167001900264028e0a0200a3827a8028e0a7e00a3824c8028e004a00a381708028e09c600a382958028e094e00a380818028e022e00a380888028e09fa00a380058028e099600a3826d8028e09a200a382eb8028e09ae00a382798028e0baa00a382e98028e014600b3823e802ce06e200b381ba802ce09e200b38277802ce004e00b3800c802ce034600b3832d802ce015200b38249802ce093e03588051c13d40147053f0051c1264014702e10051c138c0147052b0051c040c014702110051c06f40147010f0051c0b74014704e50051c1444014703ff0051c13f40147000b0051c132c014704db0051c1344014705d70051c135c014704570051c0144014705030051c12d40147014f0051c067c014701670051c080c014707870051c07a40147071b0051c121c00810085827a80216004a008581708021609c6008582958021605ba008581fe8021607f2008582008021607fe0085824c8021609fa008580058021609960085826d8021609a2008582eb8021609b20085826b802160a020085829f8021609e6008582e5802160b8e0085803d802160b1a008582c9802160b6200858276802160192008580c98021601fe0085820e80216037a008583c380216096a00858014802160bfa0085827b8021600a20085827f8021608fa008580c580216098600858275802160d3e008581db80216075e008581358021604ce03008028c174400a305cf0028c12fc08750029825c800a6033e069e8012c13f4004b000b0012c132c004b04db0012c1344004b05d70012c1364004b04d70012c1404004b04f50012c14fc004b04f30012c13ec004b04790012c11d4004b04c30012c0094005300290028c125c00a303ed0028c1d2c00a303770028c1a7c00a304ef0028c0ef400a300c10028c0ae400a304930028c0a6c00a304e50028c01dc00a301550028c0144010b07530042c1cec0cbd005182728014609ea00518252801460b5a0051832f8014609c600518087801460a2200468014c0094005304fd0014c002c005304cb0014c136c005304d10014c175c005304d70014c13ec005301310014c11d4005305010014c13d40053053f0014c1754005305d10014c139c005301610014c01ac005300510014c0214005304df0014c034c005300870014c00a4014704ad0051c05ac014701810051c03fc014706650051c1494014705290051c129c014700eb0051c13c4014704eb0051c13bc014702ef01a54021e09ea0087827d8021e00d6008780058021e09960087826d8021e09a2008782eb8021e09ae008780b08021e0262008782808021e09e6008782d98021e0146008782728021e02aa016c8014c1404005304f50014c14fc005304fd0014c13ec005304790014c139c0053006b0014c11d4005304bf0014c173c005305d10014c0094005300510014c10ec005304b50014c00a4010f000b0043c132c010f04db0043c1344010f05d70043c135c010f00850043c137c010f00110043c034c010f01610043c04c4010f04f30043c1754010f05d30043c0d6c010f035d0043c124c010f07470043c06f4010f01b50043c06bc010f00ff0043c014c010f001d0043c14ac010f048f0043c120c010f061b02714021609fa0085823a80216004a008580288021609ea0085827d8021609ce00858035802160016008582658021609b600858268802160bae0085826b8021602c2008580988021608f200858280802160a7e0085827980216010a008782568021e0dfe008780b58021e0302008780fd8021e014600878043802ce094e00b381ba802ce020200b38060813ba014701fb0051c0604014705010051c13d40147053f0051c002c014704f30051c16cc014705b10051c1394014704ed0051c0554014700c90051c064c014700ff0051c147403d5) (ReplayFast.packedGroup 3 0x93006bc12dc01af03190276402d60b5a00b5805a8138a018304fd0060c002c018304cb0060c136c018304d10060c175c018304d90060c135c018304f50060c13cc018305d50060c174c018300290060c0d74018301a90060c127c018304b70060c0644018301930060c13dc018304ed0060c0ebc018303090060c0edc018304ef0060c1a7c018300ed0054402160a020085827a802160a7e008580598021609320085805180216094a0085807f80216022e00858088802160b1a0085827380216004a0085827e802160016008582658021609b600858268802160bae0085826b8021609e6008582ea802160ba60085817080216010a00c1827180306094e00c1805a8030608fa00c181b88030606ea))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4f30042c1264010b04010042c0fe4010b03fd0042c028c010b058d0042c163c010b04a50042c03fc010b010b0042c0444010b01170042c06f4010b00850049c137c012701350049c00440127001f0049c121c012700c10049c129c012700b50049c13fc0127047d0049c0dd4012704ef0049c1dac012701a30049c02a4012707710049c127c0127) (ReplayFast.packedGroup 1 0x42c139c010b04f50042c02cc010b00250042c13f4010b000b0042c132c010b04db0042c1344010b05d70042c135c010b05010042c14fc010b))))
def a6 : List (Nat × Nat) := [(18,0x10107e03cc1e00e00640300100048), (20,0x7983781900be03881bc09e048), (40,0xf907983a01b00b8), (66,0x2020fc07983c01900c00508278100048), (67,0x1f80f307003201800bd04001c409001f), (89,0x3f01e60f00640120082031), (90,0x8f04041f20f307083201800bf05c8278090020), (93,0x2e010107c83cc1e00e106c0320170080028013c090030), (96,0x2e012e07983c01bc0dc06803201800be05e023010007d028012006000e)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4f7005ac0e94016b024b005ac18a4016b0577013a4024e09be0093827e8024e0b8a009382e68024e0f0e009382fe8024e03160093827b8024e09d600938199818aa010b04e50042c002c010b04cb0042c136c010b04d10042c175c010b04d90042c0094010b03c70042c015c010b02d10042c0fac010b04f50042c02cc010b04fd0042c135c010b05010042c17b4010b04d50042c170c010b05bf0042c115c010b03d70042c0144010b05030042c1a1c010b04b50042c053c010b07650042c0f7c010b07870042c0eac0e350057827a8015e0166005780128015e09fa005780058015e09960057826d8015e09a2005782eb8015e09b20057826b8015e0a020057829f8015e0bda0057826a8015e09ce005780428015e0126005782c68015e0b22005782528015e016a005780338015e00ae00d7802e8035e00c600d7826f8035e020a00d782728035e09c600d780de8035e0e5200d781558035e0b5a00d782d48035e07ee00d7827f8035e09d600d783b48035e03160786805ac024c016b04a5005ac1644016b058d005ac0214016b04e7005ac13d4016b00b3005ac0094016b04fd005ac002c016b04cb005ac136c016b04d1005ac175c016b04d9005ac135c016b0501005ac14fc016b04f3005ac03fc016b010b005ac0444016b01bd005ac035c016b04df005ac04d4016b0011005ac007c016b0487005ac0384016b04a7005ac02d401e304ff0078c11f401e303f30078c0dd401e304ef0078c1dac01e301a30078c1da4035100e1827e80386001600e182798038600f600e1824a80386055600e181fb8038607b600e180148038609ee00e180c8806a201af0501006bc13d401af053f006bc02cc01af0093006bc129401af00ff006bc06f401af0117006bc044401af0591006bc163401af0085006bc139c01af0025006bc13f401af000b006bc132c01af04db006bc134401af05d7006bc135c01af04f3006bc028c01af04a7006bc02d401af047d006bc0dc401af0375006bc13c401af04ef006bc006401af01a3006bc02a401af00a7006bc127c01af0081006bc037409d500a380058028e099600a3826d8028e0bda00a3826a8028e09e600a3803d8028e092a00a383948028e055600a381fb8028e07b600a380148028e09ee00a380c8817f2012700850049c139c012700250049c13d40127000b0049c132c012704db0049c17b4012704d50049c13cc012705d50049c173c012705bf0049c171c012700930051c019c0147005d0051c018c014704df0051c1394014704e30051c1ca4014705b30051c1614014705990051c0aac014705730051c0f6c0b79009380428024e09ce0093827a8024e0166009380128024e09fa009380058024e09960093826d8024e09a2009382eb8024e09b20093826b8024e0a020093829f8024e09e6009380498028e094e00a380808028e037a00a380518035e09be00d7809a8035e01ae00e1827f8038608fa00e181f98038606ea00e18277803860ed600e180d1803860ed201a88051c13d4014705010051c14fc014700b30051c024c014704a70051c0404014701bd0051c045c014701110051c139c014700250051c13f40147000b0051c132c014704db0051c1344014705d70051c135c014704f30051c028c01c307390070c11f401c303710070c0dd401c304f10070c13bc01c300190070c068c01c300a90070c029c01c3049f0070c127401c300810070c13ac01c300dd0070c164c01c303050070c08fc060d00dd82738037609fa00dd826c8037609ae00dd80058037609e600dd82ea803760ba600dd81ac80376092600dd8027803760bde00dd80c880376032600dd838d8037609ee00dd8125813b2014704fd0051c13d40147053f0051c002c014704f30051c0f5c014700510051c028c01bb014f006ec12dc01bb0191006ec064c01bb04f7006ec13b401bb024b006ec16c401bb0333006ec162c062d009380428024e09ce0093827a8024e0166009380128024e09fa009380058024e09960093826d8024e09a2009382eb8024e09b20093826b8024e0a020093829f8024e012600dd824580376026a00dd806b8037609fe00dd823e803760a5a00dd82618037607e600dd807f803760d3e00dd801480376037a00dd821280376035200dd8277803760ed200dd807581daa01af000b006bc132c01af04db006bc134401af05d7006bc135c01af04f5006bc115c01af03d7006bc02ec01af0503006bc06f401af00ef03324024e010a009382738024e09ea009380598024e004a0093827e8024e0016009382658024e09b6009382688024e0bae0093826c8024e09ae009382808024e0a7e009382798024e0b96009382e28024e0b8e009382e68024e09be009381e38024e012600d782c98035e0b6200d782768035e032600d7820e8035e014600d7827f8035e0e7200d7823e8035e0a5a00d782b18035e098600d781f98035e01fe00d7834f8035e005200d7808b8035e037a00d780fc8035e084a00d781de8035e076e00d783c38035e035200d782fe8035e03d600d782778035e031600d780938035e09ee00d782578035e01d600d782758035e075e00d780538035e0c5600d781348035e093a03048051c13f40147000b0051c132c014704db0051c1344014705d70051c135c014704f50051c115c014703d70051c0144014705030051c12d4014700ef0051c1e1c014701bd00804024e0016009382658024e09b6009382688024e0bae0093826c8024e004a009381e38024e010a009382738024e09ea009380598024e09fa0093826b8024e0a020093829f8024e0bda0093826a8024e09e60093803d8024e092a009383948024e012600a3827f8028e08fa00a382968028e098600a381f98028e01fe00a3834f8028e0ed200a380148028e037a00a381de8028e0f0207708049c13f40127000b0049c132c012704db0049c1344012705d70049c135c012704f50049c14fc012704570049c0f5c012700510049c140c012704b50049c053c012700ef0049c1c6c012701010049c06f40f0d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x85815b8021605720085807f8021609260085814d80216021e008580de8021609ca008580428024e0b62009382768024e0326009382fe8024e09ee009381d28024e0c520093813d8024e0aee009382718024e04ea009382888024e090e00488042c002c010b04f30042c015c010b04970042c132c010b04db0042c1344010b05d70042c1364010b04df0042c0964010b00250042c0b44010b03eb0042c0ae4010b029b0042c0a7c010b02b70042c135c010b04fd0042c00a4010b03c70042c13d4010b00b30042c1404010b05ed0042c1354010b04d30042c1754010b05d30042c172c010b05cd0042c0d74010b049f0042c0214012704ff0049c11f40127074b0049c0c3401270093005ac0644016b) (ReplayFast.packedGroup 2 0x2160016008582658021609b600858268802160bae0085826c8021600ae0085826f8021604b20085801280216078e008581688021607d60085824b8021609ea008580598021609fa0085826b802160a020085829f802160bda0085826a8021609a600858279802160b9a00858014802160ea6))))
def a7 : List (Nat × Nat) := [(43,0x10107e03cc1e00c80600278100048), (66,0x8083f01e60f0064030017c0b80400120040010), (81,0x17008083cc1c20c805f02f014009e04a024410007d038813c090030), (110,0x39e17008f03cc1e00c805e02a815209e04882000fa04801f00c004000e)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d70060c13ec018301610060c0094018305010060c13d40183053f0060c1754018305d10060c140c0183047b0060c03bc018304130060c0144018306ff0060c0a24018300850060c0604018301030060c149401830349027840216095a0085827d802160e06008580b78021602aa04e4802bc130c00af042b034f4009609ea002580058009609960025826d800960bda0025826a8009609e6002582df800960b8e0025802b80096010a002582c6800960b2200258060800960932002580128035e00e600d782728035e053600d783778035e056200d781598035e049e05bc8012c0304004b04990012c0214004b000b0012c132c004b04db0012c1344004b05d70012c1364004b0025006bc015c01af03eb006bc125c01af04f5006bc17b401af04d5006bc13cc01af05c1006bc171401af05bf006bc171c01af04df006bc0f1c01af0259006bc024c01af05bd006bc02d401af0377006bc0a9401af036f006bc11f401af0687006bc0af401af05ad006bc0eac01af048f006bc0a0c01af0577013a40306010a00c18252803060b1a00c1800580306099600c1826d8030609a200c182eb8030609b200c180128030600ae00c181f58030609ea00c180598030609fa00c1826b803060a0200c1829f8030609e600c182ea803060ba600c1807f80306021e00c1808b80306037a00c1806b80306018200f18070803c6094e00f181bb803c606e600f18152803c60a0600f18277803c606b200f180cf803c6002600f1824f802a201c3000b0070c132c01c304db0070c134401c305d70070c135c01c304fd0070c04d401c304970070c136401c304f50070c17b401c304d50070c134c01c304f30070c175401c305d30070c173401c300290070c0d6c01c3035d0070c06a401c3049f0070c064401c301930070c13dc01c304ed0070c0e9401c303090070c1d6c01c306290070c13bc01c3027f0070c004c01c304f10070c0394015100c1800580306099600c1826d8030609a200c182eb8030609b200c181f58030609fa00c1826b8030609e600c182ea803060ba600c1816380306080200c181668030607fa00c182728030609c600c1828880306018200e182538038606ee00e1815a8038606e600e182818038606b200e1827780386033e00e1824f80386002600a88060c13940183000b0060c132c018304db0060c1344018305d70060c135c018304fd0060c04d4018304f50060c14fc018304f30060c1754018305d30060c00a40183035b0060c0d74018301a90060c124c018301930060c0124018304ed0060c121c018303090060c030401c3001302774035e0a0200d7827a8035e0a7e00d780598035e010a00d782528035e01fe00d780878035e001600d782658035e09b600d782688035e0bae00d7826c8035e004a00d7802b8035e07d600d7824b8035e09fa00d7826b8035e0bda00d7826a8035e09e600d782e58035e0b8200d782e28035e0b9200d782df8035e0b8e00d7826f8035e05a200d781e38035e04b200d780498035e0b7a00d7805d8035e06ee00d781b98035e054a00d781b78035e0a0600d7823e8035e0d0e00d7815e8035e033e00d782d68035e075200d782478035e085200d781418035e0afa03be805dc002c017704cb005dc136c017705ed005dc1354017704df005dc024c01770497005dc13cc017705cd005dc0adc017702b9005dc124c0177029b005dc18a4017704e5005dc09ec01770577005dc138c01770275005dc14440177048700244021600ae0085827a802160016008582658021609b6008582f68021609aa00858279802160b7e008582e380216010a00bb824c802ee017600d780398035e00f200d782728035e09c600d782d98035e053600d783778035e0b0a00d781598035e0b7a00d7812780ac201770085005dc12640177000b005dc132c017704db005dc1344017705d7005dc136401770025005dc015c017703eb005dc13d4017705ed005dc1354017704f3005dc1744017705cf005dc16fc017705c7005dc137c017703c7005dc096401770093005dc16f4017700b5005dc0ddc0177047d005dc1a1c017704bf005dc0f5c017703ab005dc10ec01770275005dc09c40177023f00a7402d6093200b5824b802d6001600b58279802d60b9a00b5815b802d6057200b5814d802d60c5200b58272802d604f600b580378138a0127056b0049c15bc04e9008580058021609960085826d8021609a2008582eb8021609b2008580128021600ae008581f58021609ea008580598021609fa0085826b802160a020085829f8021609e6008580428024e026a00938049802d6016a00bb8253802ee06ee00bb8080802ee08fa00bb80de802ee07ae00ba805ac002c016b04cb005ac136c016b04d1005ac175c016b04d7005ac13f4016b0135005ac125c016b04d9005ac13d4016b053f005ac17b4016b04d5005ac134c016b04f3005ac1754016b05d3005ac1734016b0029005ac1d4c016b00ff005ac045c016b01bd005ac06a4016b0191005ac064c016b04f7005ac13b4016b03a5005ac16c4016b075b005ac0d6c016b035d005ac18a4016b049f005ac0c24016b027f005ac13bc016b04f1005ac004c016b00e500544024e0016009382658024e09b6009382688024e0bae0093826b8024e09fa009380428024e026a009382458024e09b2009380128024e00ae009381f58024e09ea009380598024e0a020093829f8024e09e6009381ff8024e059a009381fe8024e09c6009382958024e01fe009380858024e037a0093805d8024e08fa009382618024e06ee0093834f8024e00520093839a8024e0352009380c8813da010b000b0042c132c010b04db0042c1344010b05d70042c1364010b00250042c015c010b03eb0042c17b4010b04d50042c13cc010b05d10042c173c010b05c30042c16fc010b04df0042c0b44010b03c70042c0964010b00850049c0ddc0127047d0049c1a1c012704bf0049c0f5c012704af0049c1e04012703df0049c0eac0127043b0049c09d4012702710049c08fc029d) (ReplayFast.packedGroup 3 0x53f006bc17b401af04d3006bc13cc01af04e1006bc12f401af00ff006bc043c01af0111006bc045401af0181006bc07e401af0653006bc035c01e305950078c16cc01e304e50078c0ba401e301550078c1d3c01e304910078c08f401e3016d0078c05bc01e301eb0078c0a4c01e301270078c050401e301450078c156c01e3048f0078c151c01e300530078c04fc01e3003b02a44035e09ee00d780058035e099600d7826d8035e0bda00d7826a8035e09e600d782ea8035e0ba600d782e78035e00f600d781ad8035e06ba00d783948035e055200d781538035e093e00d781d78035e0b3200d7825b8035e062a00d7824d8035e013a04ec8060c002c018304cb0060c136c018304d10060c175c0183))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf182e7803c60b8a00f182e6803c600f600f181ad803c606ba00f18394803c6055200f18153803c6053a00f181d7803c604e600f182cc803c60be600f1818a803c6046a00f1824d81a2a01af0501006bc158c01af04f5006bc14b401af04e7006bc002c01af04cb006bc136c01af04d1006bc175c01af04d7006bc13ec01af0161006bc136401af) (ReplayFast.packedGroup 1 0xf18005803c6099600f1826d803c60bda00f1826a803c609a600f1827b803c6074a00f1826f803c609e600f182ea803c60ba6))))
def a8 : List (Nat × Nat) := [(18,0x8083f01e60f00640300100048), (43,0x8083fc1e60f106f032017c048), (66,0xb003cc1c00d9064028410007d02f013c090020), (73,0x34018a0a0048823810a010), (90,0x1e60de06402f813e08e0420120082021), (93,0x11c07983781a00c805f028013e08e02400f0040010), (96,0x2020fe07e03cc1c00c806002f81700a1040012004001f), (107,0x1f80f307003601a00ca064030017c0b8050827812208003c8120060020), (112,0xb804b81e60f006f03201800be05e028013e08003e8120060011), (120,0x1e60d0065032017c0bc05c02c014209e0470130090010)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11b82818046e08f6011b80778046e0b42011b80818046e09e2011b80888046e004e065a801fc138c007f058d001fc1754007f000b001fc13cc007f05d3001fc0d6c007f0493001fc132c007f04db001fc17b4007f04d5001fc137c007f007b001fc1ca4007f04fb001fc1294007f04d1001fc175c007f04d9001fc0f24007f04e7001fc135c007f04f5001fc14fc007f04e1001fc130c007f042b001fc1154007f0057001fc13fc007f03bb001fc051c007f003f008dc040c023700ff008dc197c023700e7008dc128c023704ef008dc13c402370273008dc19c40237059d008dc120c0237056b008dc15e40471003f80b0800fe0222003f80c0800fe03aa003f80b5800fe02de003f8093800fe029a003f8027800fe00a6003f807381c1a001b04df0006c139c001b00250006c002c001b04cb0006c136c001b04d10006c175c001b04d90006c1404001b04f50006c14fc001b04f30006c13a4001b04e10006c12f4001b000d001fc11b4007f045b001fc0ff4007f02dd001fc0b84007f04ff001fc140c007f04e5001fc138c007f052d001fc03bc007f0511001fc040c007f010f001fc0444007f0115001fc045c007f0119001fc07e4007f0211001fc00fc02370015008dc124c0237011b008fc0474023f034f008fc16c4023f0017008fc13b4023f00b70277404760016011d82658047609b6011d8268804760bae011d826b8047609ce011d82818047602ce011d827a8047601de011d8279804760baa011d82e9804760ba2011d83538047606b2011d82778047606f2011d824f804760032011d80d2804760c66011d802680476014a011d824780476093a0346808dc002c023704cb008dc136c023704d1008dc175c023704d7008dc139c02370503008dc059c023704f5008dc03bc0237052d008dc1364023704f3008dc1754023705d1008dc03cc0237034f008dc005c023704ef008dc0de402370019008dc069402370633008dc0134023700a7008dc123c0237049d01a34005e0016001782798005e0942001782118005e065e001781b68005e04b6001781938005e09e20017824e8005e03860017801380362002b05d7000ac135c002b0167000ac011c002b004f000ac196c002b014b000ac005c002b00150372403ce001600f38279803ce0baa00f382e9803ce0d4e00f381ac803ce09de00f3824f803ce003200f380d2802a2007f04e7001fc03bc007f0501001fc158c007f052d001fc1394007f04df001fc002c007f04cb001fc136c007f05d7001fc1364007f053f001fc13cc007f007b001fc16c4007f04ed001fc00fc01e704a30079c031401e700b70079c13ac01e704ef0079c108c01e7025b0079c19c401e7049d0079c0bbc01e704f10079c070c01e70027006c400fe0016003f8265800fe09b6003f82eb800fe09ae003f826c800fe09be003f8273800fe02ce003f806b800fe093e003f8276800fe0a02003f82f6800fe09aa003f8269800fe09d2003f8270800fe0b96003f82e2800fe097a003f82e6800fe000a003f80ca800fe09ee003f81d2800fe007e00f38243803ce04ca00f38135803ce048a00f3804f803ce0be600f38186803ce0a2600f38211803ce0ce200f38178813aa01af04e7006bc002c01af04f3006bc175401af05d3006bc0d5c01af0697006bc124c01af04ef006bc0064009d003f82f6800fe09aa003f8269800fe074a003f8254800fe0bae003f826c800fe0792003f826b800fe0b96003f82e2800fe097a003f82e6800fe093e003f8002800fe096e003f81d7800fe074e003f81dc800fe076e003f82f9800fe061a003f8197800fe0ce2003f82bc809ca000b05d70002c135c000b01670002c07ac000b009b0002c052c000b0005001fc00fc01af004f006bc196c01af001703724003609be000d827380036004a000d825d800360016000d82658003609b6000d8268800360bae000d826b800360a02000d827a800360a7e000d82f68003609a6000d827d8003602c2000d806b80036094e000d80798003601ea000d823d800360826000d8028800360dfe000d80428003605aa000d80bb800360302000d80fd8003609ca000d80818003602aa000d83a7800360a36000d828e8003603d6000d80f7800360c4e000d832780036096e000d82ad800360abe000d824380036012a000d808f80036001a011b80cc8065a01eb04a3007ac002c01eb04cb007ac136c01eb04d1007ac175c01eb04d7007ac13d401eb053f007ac13cc01eb0455007ac0dd401eb04ff007ac13bc01eb052d007ac02e401eb065f007ac02dc01eb04eb007ac060401eb04ed007ac194c01eb05b1007ac162c01eb04f7007ac105c01eb024b018b403ce094e00f38273803ce001600f38265803ce09b600f38268803ce0bae00f3826b803ce09f600f380b0803ce004a00f38280803ce09ea00f3829f803ce020200f38088803ce022e00f380c0803ce010a00f38078803ce08f600f382098014201e304d70078c139c01e304fb0078c058401e300850078c129c01e304d90078c002c01e304f30078c175401e305d30078c0dc401e303750078c13c401e304ef0078c006401e3004f0078c013401e304930078c123c01e300270078c138c01e3023d0078c0b5401e302930078c139401e305950078c055401e303590078c05b401e3049f0078c0494015100d780128035e001600d782658035e09b600d782688035e0bae00d7826c8035e09be00d781e48035e09ce00d7826b8035e0bda00d7826a8035e0b7e00d782e38035e018200d7822a8035e00ae00d7827f8035e0d1a00d781dd8035e076a00d7806b803c6094600f18078803ce095200f382de803ce0ad600f382b7809ca01e304a30078c137c01e304f50078c002c01e304cb0078c136c01e305ed0078c135401e304d30078c13cc01e305c50078c173401e304f70078c0e9401e300f10079c164c01e705950079c16cc01e705b10079c0ba401e704ed0079c124401e7023d0079c031401e702930079c09cc01e704eb0079c091401e706830079c15ec0be5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x11f81bc8047e004e011f83538047e09260622808dc13d40237053f008dc1294023704a7008dc040c02370117008dc0444023704e7008dc002c023704cb008dc136c023704d1008dc175c023704d7008dc05840237058d008dc13cc023705d5008dc174c02370371008dc0dd4023700f5008dc13c4023704ef008dc00640237004f008dc013402370493008dc009c02370359008dc138c0237049f008dc16a4023700ad008dc020409d5003f8006800fe094a003f82c6800fe09be003f8273800fe004a003f8005800fe0996003f826d800fe09a2003f82eb800fe09ae003f8280800fe09ea003f829f800fe09e6003f82ea800fe0ba6003f803d800fe06b6003f816a800fe0926003f8271800fe007e) (ReplayFast.packedGroup 2 0x3f8006800fe094a003f82c6800fe09be003f8273800fe004a003f8005800fe0996003f826d800fe09a2003f82eb800fe09ae003f8280800fe09ea003f829f800fe09e6003f827d800fe02c2003f801f8047e094e011f80818047e0222011f808d8047e08f6011f82d68047e0b42011f82718047e09e2))))
def a9 : List (Nat × Nat) := [(2,0x3801b60bf05f025811e08e03f015809e04001fc0fa07403901b007c03c01800b4054022010007c03a012), (6,0x8083f01e60c806002e014209e0400120040010), (10,0xe006d82fc11e08e027813808003f81f40e403e01e008804001f00e8068028012), (11,0x9b03cc1e20cf06402fc15e0aa04881fc0f204801f00e003e019), (31,0x8083f01e60e0064030014209e0400120040010), (107,0x23c0f3078833c1900be055027812205e027812007c020), (120,0x39e16009704781fe0f3070032017e0b8050827812208003e8120060020), (121,0x4b81e60c805e02680fe04f02400f806001f), (122,0x4041fe0f307883201800bf04882000fa06102400c404001f), (141,0x4041fe0f307883201800bf05c827812208003e8184090020), (142,0x12e08f03f81e60c806002fc1780b804f0268090020)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5ed0006c1354001b04f30006c1754001b05d10006c137c001b000d004ac025401eb046d007ac116c01eb04ff007ac140c01eb052d007ac158c01eb00ef007ac059c01eb0103007ac043c01eb0111007ac045401eb0117007ac07e401eb0211007ac03d4025f012f00a2c013c028b004d00a2c124c028b048f00a2c0474028b058d00a2c0d3c028b05b100a2c13b4028b014300a2c13bc028b037900a2c0694028b00b700a2c18cc028b034700a2c1274014d014381e48050e0b8a014382df8050e0b8e014382e68050e0942014382118050e065e0143812d8050e064e014380498050e04e2014381378050e0af2014382de8050e048a05f2808ec139c023b04f5008ec140c023b00ef008ec002c023b04cb008ec136c023b04d1008ec175c023b04d7008ec13cc023b00f3008ec0474028706a700a1c13bc0287037900a1c02e40287059d0275404be09ae012f8281804be02ce012f826c804be0016012f8279804be0032012f8095804be09de012f8100804be06da012f80e1813c201eb000b007ac132c01eb04db007ac175c01eb04d7007ac139c01eb0167007ac03bc01eb04d9007ac137c01eb03c9007ac140401eb053f007ac17b401eb04d5007ac13cc01eb00d7007ac03d4025f05b10097c13b4025f012f00a1c02dc028704ef00a1c096c02870093008d404be0016012f8279804be0996012f826d804be0bae012f826c804be09be012f81e4804be09ae012f8273804be02ce012f807a804be0b62012f8276804be0b66012f8272804be01ae012f824f804be0a02012f82f6804be09aa012f8269804be09d2012f8270804be097a012f8002804be032a012f827b804be074a012f808d804be09de012f800c804be034a00a8808dc0f24023705c5008dc173402370423008dc0cbc0237025b008dc19c40237030b008dc09bc0237057902f9403d609ce00f58005803d609e600f582ea803d60ba600f581ad803d6007e00f58249803d60912004e804ac0034012b04df004ac139c012b0025004ac002c012b04cb004ac136c012b04d1004ac175c012b04d7004ac1404012b04f5004ac14fc012b04f3004ac13ec012b0161004ac025401eb00f5008dc11ec02370413008dc04bc02370181008dc046c0287058d00a1c16cc0287005100a1c1394028704ad00a1c055402dd012f8253804be09ea012f8005804be09e6012f8081804be0cca012f8252804be0a4a012f8294804be0a56012f8251804be09e2012f8275804be09c6012f81b6804be046e012f8277804be0602012f805b804be0b1604ec808dc129c023704fb008dc002c023704cb008dc136c023704d1008dc175c023704d9008dc137c023703c9008dc139c023704bb008dc135c023704f5008dc17b4023704d5008dc060402370653008dc13dc0237011b0097c1684025f03790097c108c025f032f0097c096c025f05f7021c4046e0302011b808b8046e0222011b82538046e09ce011b80058046e0996011b826d8046e09a2011b82eb8046e09ae011b827d8046e02c2011b826c8046e00a2011b808e8046e095a011b82498046e02d6011b80938013a01eb04a7007ac139c01eb000b007ac132c01eb04db007ac134401eb05d7007ac135c01eb04fb007ac058401eb04f5007ac14fc01eb04f3007ac175401eb05d3007ac115401eb0371007ac0dd401eb00f5008dc046c025f068d0097c13c4025f04ef0097c0404025f00190097c0444025f01170097c013c025f004d0097c124c025f048f0097c009c025f04e30097c0a54025f02910097c1654025f02370097c0d64025f04eb0097c127c025f008100564025609ce009580058025609960095826d8025609a2009582eb8025609ae0095827d8025602c20095800680256004a0095826c802560a020095827a802560a7e0095827980256025e009582818025608f6009580778025608260095809d802560b1a009582d9802560b62009580288025609ca0095827680256095a009580aa8025602de009580bb802560302009580fd80256020600958332802560a360095828e802560c4e0095804a807aa027704e7009dc0584027704df009dc0f240277000b009dc132c027704db009dc17b4027704d5009dc134c027704f3009dc1754027705d3009dc1714027705cd009dc01ec0277035b009dc00fc02770493009dc0a7402770489009dc09540277004f009dc17cc02770179009dc0e9402770653027b404be09ce012f8005804be0996012f826d804be09a2012f82eb804be09ae012f827d804be02c2012f8006804be004a012f826c804be09be012f81e4804be0a02012f827a804be0a7e012f82f6804be09aa012f8279804be0b86012f82e2804be0b7e012f82e3804be0b9a012f822a804be00ae012f827f804be0d1a012f81dd804be076a012f8296804be0126012f82de804be007e012f82c6804be0b2a012f82d9804be0b62012f8272804be09da012f80aa804be07c2012f808f804be01fe012f8251804be018a012f8315813aa023f05bf008fc002c023f04cb008fc136c023f05ed008fc1354023f05c7008fc16f4023f04a9008fc1404023f0563008fc13ec023f05c5008fc1734023f0181008fc07e4023f016f008fc07ac023f0147008fc12dc023f04e3008fc0ebc023f028f008fc08cc023f024502f9400fe09be003f8005800fe0996003f826d800fe0bda003f826a800fe09e6003f82ea800fe0ba6003f82e5800fe0b9a003f803d800fe06b6003f81ae800fe0e52003f814e800fe093e003f8138800fe065e003f819b80c32001b04df0006c139c001b00250006c002c001b04cb0006c136c001b04d10006c175c001b04d70006c1404001b04f50006c14fc001b04f30006c13a4001b04e10006c12f4001b000d001fc1634007f04a5001fc00fc023f045b008fc0b74023f02e1008fc140c023f04e5008fc01ec023f04e3008fc03bc023f0511008fc040c023f010f008fc0444023f0117008fc0844023f0015008fc124c023f00f3008fc1a9c023f04ef008fc0de4023f00b9008fc167409d5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x12f8060804be09ca012f8175804be09da012f8248804be0c32012f8063804be000e012f82418008a01eb04e7007ac002c01eb04cb007ac136c01eb04d1007ac175c01eb04d7007ac004401eb048b007ac13d401eb04f3007ac175401eb05d3007ac116c01eb0455007ac015c01eb02e7007ac0b9401eb04ff007ac12c401eb05b3007ac14b401eb035b007ac0d7401eb0493007ac025401eb0111007ac03fc01eb065f007ac031c01eb04ef007ac0c2409d900958273802560baa009582e880256009e009580298025601ce009582478025609e2009582cf80d22001b04e70006c0094001b000b0006c132c001b04db0006c1344001b05d70006c1364001b04d70006c1404001b04f50006c14fc001b) (ReplayFast.packedGroup 2 0x12f8005804be0996012f826d804be09a2012f82eb804be09ae012f8273804be0a02012f827a804be0a7e012f8012804be001a012f807a804be0a06012f80b3804be01de012f8008804be0916012f8279804be0baa012f82e9804be0216012f8088804be009e012f8026804be0926012f8247804be06b6012f82c6804be0b2a012f82d9804be0b62))))
def a10 : List (Nat × Nat) := [(6,0x2020fc079832018009e0400120040010), (31,0x3cc1e20d006402f81780a004f0238090010), (74,0x8f03cc1900be04f02640bc048020808003400e), (122,0x2020ff07983c41900c005f028413c08002400f0040011), (141,0x3cc1e20cf05f02ec15e0ab0500244108010), (142,0x9704781fc0f3064030017e0bc04f0268090020), (143,0x14107e03cc1c00dc06c03401940c805c028012809104202000f205e02e0120078020), (151,0xa084041f80f3064030017c0a104f0200090020), (157,0xf3078833c1900be05e028013c08003e818409e04802080f8040010), (161,0x1e60f1067832018a0af0550280122010)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x49009ec001c09d9012f827a804be0a5a012f8272804be0a06012f8005804be0996012f826d804be09a2012f82eb804be09ae012f829f804be0bda012f8269804be09e6012f8274804be0baa012f82e9804be097a012f807a804be0b62012f8276804be018e012f8003804be0c92012f8020804be0926012f80ab804be06ae012f824f804be013e012f804d804be0a2a012f80f4804be0cf2012f80e0819d201eb000b007ac13cc01eb05d5007ac174c01eb035b007ac0d7401eb0493007ac127c01eb0649007ac13b401eb0309007ac13bc01eb00bf007ac069401eb0013005440306001600c182658030609b600c18268803060bae00c1826c80306004a00c180068030600ae00c1828180306007a00c1826b803060a0200c18279803060ba200c182e78030609f600c1823d8030602be00c1825f80306082600c1804680306010a043a801ec0034007b0497001ec002c007b04cb001ec136c007b04d1001ec175c007b04d7001ec1404007b04f5001ec14fc007b05ed001ec134c007b04f3001ec1384007b04bd001ec0b44007b02c9001ec0b0c007b04fb001ec138c007b06ff001ec1394007b0155001ec14ac007b0511001ec0304007b04a7001ec0ddc007b02b5001ec0dcc007b036f001ec040c007b0503001ec13bc007b04f1001ec043c007b010d001ec0604007b0211001ec057c007b01a5001ec011c007b064f001ec1984007b016f001ec080c007b054b001ec0774007b0549001ec04f4007900c18272803060a0200c1827d8030602aa00c1800680306004a00c1800580306099600c1826d8030609a200c182eb8030609b200c1827a803060a7e00c18279803060baa00c182e9803060ba200c182e78030600ae00c182818030608f600c1825f80306082600c1839980306087600c18278803060b1a00c180748030606b600c1808180306092600c180878011a00af03ed002b40036004a000d8005800360996000d826d8003609a2000d82eb8003609b2000d827a800360bda000d826a8003609e6000d82e0800360b8a000d82df800360b8e000d827380036001a00c1824c8030600ce00c180358030600ba00c180318030609be00c1827d8030609ca00c1827180306079200c18394803060b6600c182c280306055600c181fd803060f0200c181ed8030604aa00c182de803060ad600c1814b80306051e00c1824780306050a02808006c139c001b00250006c1404001b04f50006c14fc001b000b0006c13cc001b000d0060c030401eb012f007ac129c01eb00f500a5c00e40297010300a5c19940297052500a5c02fc029704f100a5c0db409dd00398005800e609960039826d800e609a2003982eb800e609ae00398273800e60a06003980b3800e6094e00398008800e609160039826c800e609ea0039829f800e60bda00398269800e609e600398274800e609c20039825e800e6021e00398085800e602220039808b800e6042200398027800e6009a00398249800e6023a003982d9800e60b6200398272800e609da0039801c8052e0076014b80638052e000e014b800f8052e0046014b80928052e0a0a014b82858052e0402014b82f88052e0aa2014b809c8052e0dd2014b82a48052e02ae0040807ac002c01eb04cb007ac136c01eb04d1007ac175c01eb04d7007ac13d401eb053f007ac13cc01eb045b007ac115401eb0375007ac13ec01eb04ff007ac13bc01eb0161007ac04cc01eb052d007ac03d40cbd012f8273804be09ea012f829f804be0baa012f82e8804be025e014b82818052e01de014b80a28052e0206014b83328052e094a014b82928052e0a52014b805f8052e09e2014b82758052e09de014b817780d2a028b000b00a2c132c028b04db00a2c1344028b05d700a2c135c028b04e700a2c140c028b016700a2c13d4028b00ef00a2c0044028b048b00a2c1364028b053f00a2c13cc028b05d500a2c174c028b010f00a2c042c028b011100a2c0454028b021100a2c013c028b049300a2c0d6c028b035700a2c16cc028b05b100a2c127c028b04e500a2c13b4028b00c700a2c001c028b001f00a2c027c028b009b00a2c0494028b051f00a2c080c028b01e90020404be0016012f8265804be09b6012f8268804be0bae012f826c804be09ae012f827a804be0a7e012f8279804be0856012f822d804be08aa012f802b804be09f6012f827f804be0962012f81dd804be0266012f8296804be01ea012f807f804be0cbe012f8251804be018e012f8277804be064a012f8184813b201eb04fb007ac002c01eb04cb007ac136c01eb04d1007ac175c01eb04d7007ac13d401eb04f3007ac042c01eb0181007ac194c01eb061d007ac05ac01eb04f7007ac12bc01eb0155007ac051c01eb04e5007ac138c01eb05b3007ac1bec01eb0585015540306001a00c18012803060a0200c1827a803060a7e00c180058030609e600c18060803d6094e00f5807a804be025e01458081805160cca0145829280516017e014582788051606da04ee8097c002c025f04cb0097c136c025f04d10097c175c025f04d70097c139c025f05030097c059c025f04a70097c0044025f048b0097c13d4025f04f30097c042c025f01110097c045c025f004f0097c0134025f04930097c123c025f011d0097c1634025f05950097c16cc025f05b10097c1394025f02e70097c0bac025f04ed0097c1244025f06190097c031c025f00070097c120c004500f58253803d609ce00f58005803d6099600f5826d803d609a200f582eb803d609ae00f58008803d6091600f5827a803d609e600f5822d803d608aa00f581ba803d609f600f58173803d605ca00f5827f803d609de00f580b0803d6026600f5824a803d60b6600f582c2803d60a5a00f5805f803d60cbe00f58333803d6021600f58088803d6095e00f5800f803d6009e00f58243803d6092602ac8060c0034018304e70060c0094018305010060c13d40183053f0060c03d4018305030060c03bc0183012f0060c040c018304a50060c14b4018300c100a2c11b409fd) (ReplayFast.packedGroup 3 0x4130060c0234018300510060c1d4c018306ff0060c0a24018301030060c03a4018303490278400de001600378265800de09b600378268800de0bae0037826c800de004a00378006800de00ae00378281800de007a0037826f800de0a020037827a800de0a7e003782ea800de0ba200378087800de021a0037808a800de022e003780c0800de042200378060800de08da00378163800de059a0037827f800de09ca00378271800de0a5a00378288800de025e00378076800de01d200378277800de09e20037809e800de0b1a003781a4800de069600378247800de05de0037801b8052e000204ea809ec1394027b000b009ec13cc027b05d5009ec174c027b035b009ec0d74027b0493009ec0c24027b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x14b80818052e01fe014b832f8052e01d2014b82518052e019a014b82778052e09e2014b82758052e0846014b81308052e05de06708060c00dc0183000b0060c132c018304db0060c1344018305d70060c1364018300250060c0034018300570060c140c0183003d0060c1404018304f50060c14fc018304f30060c1754018305d10060c11ec0183) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x378005800de09960037826d800de09a2003782eb800de09b200378280800de09ea0037829f800de00ae00378281800de006e00c180608052e08da014b827f8052e0a5a) (ReplayFast.packedGroup 0 0x37801e800de09be00378006800de004a))))))
def a11 : List (Nat × Nat) := [(6,0x8083f01e60c80600278100048), (27,0x2020fc07983201800be0508200090020), (28,0xa083f81e60c806002fc13c08003e8120040011), (30,0x2020fc07983201800a10488200090020), (43,0x10107f83cc1e20cf06402f813e048), (122,0x12e079832017c0bc04001fc09e04802080f80780380100074028011), (151,0x2fc12e09604701fc0f3064030017c09c04001f40f204801f0080028011), (158,0x8e03cc1900be05e02bc13804801e0080028011), (162,0xa083f81e60c806002f813c08003e8120040011)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5780498015e0b7a0057801b8015e09da0057805b8015e020a0057808b8015e00ae00c181ac803060b6600c182728030600ee00c180378030609f600c182718030607d600c1815e8030604f600c182f980306090a00c1812280306074e02408024c12640093000b0024c132c009304db0024c17b4009304d50024c13cc009301010024c1394009300770024c01cc009304fb0024c137c009303c50024c0fac009302590024c024c0169002380068008e004a002380058008e09960023826d8008e09a2002382eb8008e09b20023826b8008e0a020023827a8008e0a7e002382798008e0baa002382e98008e0092002382538008e06ee002381b98008e054a002381b78008e0a06002382778008e09e2002380d28008e0a4a002380818008e02160023808b8008e04220023801180306091600c1805f80306002600c1805480306093e00c181ac803060b6600c182d880306018200cd82728033609da00cd823680336000e00cd827f80336003e00cd80e180336024602008011c1404004704f50011c14fc004700490011c129c0047000d0011c002c004704f30011c0dbc004704f10011c1494004701030011c0844004701d50011c0464004701170011c0ddc004705030011c132c004704db0011c1344004705d70011c135c004703730011c13bc004701a50011c0a94004700230066c125c019b00250066c12ec019b04d90066c17b4019b04d50066c134c019b04e90066c1754019b05d30066c12f4019b05bf0066c171c019b04df0066c0f24019b02590066c024c019b05bd0066c00dc019b04ed0066c02dc019b00570066c0d64019b00c10066c11b4019b03eb0066c13fc019b02bd0066c158c019b01c30066c123c019b06750066c0364019b01cf0066c076c019b00810066c020c019b04b50066c1564019b018d0066c063c0aad00c180058030609e600c182d98030609ca00c182c6803060a0200c1827a803060a7e00c1802480306094e00c180068030606de00c18278803060a4a00c1808180306030200c181bb803060a0600c1801280306099600c1826d8030609a200c182eb8030609ae00c182e8803060b9e00c1827d8030608f600c180af80306097e00c1820980306087600c182568030602aa016e802bc002c00af04cb002bc136c00af05ed002bc137c00af0037002bc13bc00af05cb002bc173400af049f002bc0c3400af0609002bc091400af0081002bc1edc00af033b02754012600460049800680126004a004980058012609960049826d8012609a2004982eb8012609b2004982808012609ea0049829f8012600ae0049828180126009200c1806080336025e00cd80818033601fe00cd832f8033601d200cd825180336019a015d82778057609e2015d8275805760846015d81308057605de06708097c12940ea500c1800580306099600c1826d8030609a200c182eb8030609b200c1827a803060bda00c1826a8030609e600c182e2803060b7e00c182e3803060b9a00c1826f80306079200c1812c80306012600c182de80306006e00c1827680306007a00c182c6803060ea600c1807f80306094600c18062803060c5604ea8024c002c009304f30024c0034009301010024c1394009304cb0024c136c009304d10024c175c009304d90024c0094009300570024c140c009300230024c125c009304d70024c1404009304f50024c14fc009305d50024c17440093010f0024c0454009301170024c0604009302110024c03040093014b0024c13ec0093046d0024c0fac009304ff0024c05c40093058d0024c16c4009304ed0024c001c009300970024c03b4009300e90024c13bc009304f10024c0984009303490024c0ae40093027d0024c124c009304e30024c14440091009782728025e0016009782798025e02e2009782d88025e09da009780038025e09ea009780638025e0a06009782658025e09b6009782688025e0bae0097826b8025e0a7e009782f68025e09a6009782748025e0baa009782e98025e097a009780978025e02ba0097828f8025e0a9a009782848025e06ae0097804b805d609260175833c805d6008a017580e0805d603d2067480b8c139402e3050300b8c13d402e3053f00b8c002c02e304f300b8c175402e305d300b8c0d7402e3049f00b8c057402e300ed00b8c13bc02e3013d00b8c0c2402e3051f00b8c054409d9015d824f8057609ca015d8281805760016015d82658057609b6015d8268805760bae015d826b8057609ea015d829f8057609e6015d8097805760a3e015d80a88057609da015d81848057609de015d805f80576034a015d8009802a202a300c700a8c001c0c19014b80998052e02be014b80aa81872020305d50080c174c020305b30080c0a6c06b500c180c080306021e00c1801180306001a00c1801280306001600c182658030609b600c18268803060bae00c1826c803060a0200c1827a803060a7e00c182f68030609aa00c18279803060ba200c182e7803060b7e00c182e38030609be00c181e48030604b200c1804980306017600c182de80306096200c181f5803060d2600c1827d80306097e00c1820980306006e00c1801e803060b1a00c182d980306087600c1827280306095a00c180aa805ba007b04cb001ec136c007b05ed001ec1354007b03c9001ec0964007b0093001ec1754007b05d3001ec172c007b05cd001ec0d6c007b035d001ec0a7c007b049f001ec046c06190037819b800de049607b68011c0034004700250011c002c004704cb0011c136c004704d10011c175c004704d70011c1404004704f50011c14fc004704f30011c1754004705d30011c00f4004704df0011c00dc004704a70011c0ddc004702b50011c0dcc0047036f0011c140c004704ef0011c13c4004700bf0011c0694004700130011c04040047010b0011c045c004700a90011c029c0047049f0011c1274004700810011c0d64004704eb0011c1634004705930011c16cc004705b10011c1394004704ed0011c001c004700230060c120c018306830060c10cc0609) (ReplayFast.packedGroup 4 0x126001a0049827380126001600498279801260b5e0049803d8012609be0049816d801260722004982658012609b6004982f68012609aa00498394801260baa004982e98012606b60049824980126072a004982df801260b8e00498323801260d3a004982de80126004600498012801260a06004982e2801260b9a0049814e801260be60049827d8012608fe004980b180126009e004982448012604ee0049811980126046a0049837f80126029e00508012c117c004b04590012c1a340ded0023826f8008e09ce0023802a8008e0cb6002382448008e09f2002381e1809c2001b05010006c002c001b04cb0006c136c001b04f30006c1754001b05d30006c1344001b04f50006c175c001b053f0006c135c001b04d90006c0094001b000d0011c008c009300490060c129c018303770060c0dcc018302a50060c0dbc018305030060c13bc018304f10060c0694018305250060c015c018300730060c02fc018300130060c1394018301050060c16cc018301170060c0d640183049f00544015e09ea005780058015e09e6005782658015e09b6005782688015e0bae0057826c8015e0092005781b78015e09e2005782928015e06ee005782818015e09ae005781b98015e09de005780d28015e054a005782538015e09320057824b8015e0bda0057826a8015e0baa005782e98015e0b8a005782df8015e0b8e005782e68015e09be005781e48015e04b2))
def a12 : List (Nat × Nat) := [(6,0x4041f80f30640300100048), (17,0x23c0f306683201600a004f023009003e010006802c010), (18,0x4041fe0f306403041700a004e812003e017), (27,0x7141e60f106803341900ad050027c122010), (30,0x7983c419e0be05e02ec1580a004f8244074010), (36,0x4782020fc07983c01c00c805f027810004802080f8040010), (43,0x1e60f1064030013e08002400f0042010), (75,0x17e09704b02380fe07983201800be04e02000fa07902400f8040011), (128,0x1e60be05d827c13a03a), (151,0x3cc1900be04f8120082039), (165,0x16004001fc0fa061027808003a011), (168,0x96010407802d015009003a011), (184,0x17e09704b02380fe07983201800be05e027010007d03c8120040011)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x35b0012c124c004b04fd0012c0124004b04e70012c1404004b04cb0012c136c004b04fb0012c04dc004b002500bac140c02eb047f00bac058c02eb05a700bac015402eb04d700bac175c02eb04cf00bac02cc02eb017b00bac13bc02eb000f00bac068402e9017b8005805ee0996017b826d805ee09ae017b82eb805ee099e017b82ec805ee0b4e017b827d805ee02c6017b809b805ee09e6017b82d7805ee0baa017b82e9805ee06b6017b8249805ee06ba017b835a805ee0612017b82f0805ee09da017b80c0805ee037a017b80c9805ee02d6017b82ff805ee095a017b825a8014200ab0163002ac04dc00ab0011002ac067c02e9002580248009609f60025809b8009600160025827980096001a002582d7800960baa002582e98009606b6002582498009600f60025824a8009609ce002582808009609960025826d800960bda0025826a800960b7e002582e38009609860025822c8009609fe002583468009600420025826b8009609f2002582eb800960d3a002582ec800960bb600258267800960b7a002581c880096072a0025836980096004a005580888015600aa017b837c805ee001e017b8258805ee0d9a04ee8010c002c004304f30010c16bc004305d50010c174c0043035b0010c124c0043007b0010c12540043048b0010c139c004300110010c05840043004f0010c19f4004300590010c05e4004301470010c1874004304e30010c12bc0043067b0010c1614004304830010c0aac00430487001040356001600d5827980356001a00d582d7803560baa00d582e98035606b600d582498035600f600d5827e80356009200d58273803560a0200d582658035609b600d5817680356072e00d581c78035605ae00d5827d80356099e00d5827180356026e00d582eb8035609ae00d580088035602c200d5833e80356028e00d5827f8035608b200d5828180356033e01748024c139c0093000d0024c002c009304cb0024c136c009305ed0024c1354009304f30024c1714009305bf0024c171c009305cd0024c137c00930049006ac129c01ab0387006ac0dec01ab0383006ac0d7c01ab037f006ac0df401ab0361006ac133c01ab0503006ac13c401ab04ef006ac175c01ab04d7006ac136401ab0167006ac006401ab01a5006ac035402f7046f00bdc11cc02f703c900bdc13fc02f7068d00bdc070c02f7020100bdc082402f7004d00bdc123c02f7002700bdc138c02f7029100bdc15ac02f7023300bdc16f402f705f300bdc09440d6d00d5800680356009200d581bd803560a0600d580058035609e600d581b08035609de00d582658035609b600d581c380356099e00d582eb8035609ae00d580d28035609ce00d5800c8035602ce00d581af8035609e200d581be80356070600d582538035609be00d582808035609fa00d5806a805ee08e2017b827f805ee0ac6017b8293805ee0386017b8100805ee0412017b810b805ee009a017b8302805ee039e017b8247805ee004e017b8256805ee0316017b8271805ee0522017b811b813aa01ab04fd006ac003401ab0049006ac0dec01ab0503006ac002c01ab04f3006ac0d8401ab04ef006ac132c01ab04db006ac0e1c01ab04cf006ac175c01ab04d7006ac069401ab04e7006ac006401ab0167006ac0d7c01ab04f1006ac0df401ab0383006ac129c01ab04df006ac16bc01ab0501006ac175401ab05d3006ac13ec01ab047f006ac04c401ab0175006ac124c01ab0359006ac127c01ab017b006ac139401ab0155006ac187401ab0179006ac084c01ab017d006ac013401ab0201006ac03540149017b8005805ee0996017b826d805ee0bda017b826a805ee0e52015c80bac013c02eb067d00bac05e402eb01b500bac082402eb04ad00bac05b402eb020300bac014402eb01e900bac12d40359015d824a8057609f6015d8273805760ec2015d8157805760b0a015d82578057609c6015d830e80576004e015d80bc80132020b05d50082c174c020b01110082c045c020b02110082c0134020b004f0082c0804020b04930082c0354020b03590082c127c01490049826f8012600160049827980126001a004982d78012609960049826d801260bda0049826a801260baa004982e98012600f6004981ad8012606ba0049816d801260e520049814e80126019a0049802480416007e0105834e804160ad60105826c804160792026c801fc002c007f04f3001fc01ec007f05d5001fc174c007f035b001fc0a74007f04cb001fc136c007f05ed001fc1354007f04df001fc1ca4007f05c5001fc16fc007f05c7001fc1734007f05bd001fc17cc007f03cf001fc00fc020b0575013640126001a0049826f801260baa004980058012609e6004982d7801260ba6004981ae8012600f6004981ad80126053a00498066801260926004982658012609b6004982f68012609aa004983948012605b600498273801260a020049827e80126009201058267804160bae0105826b8041609b2010581d080416094a010582d2804160b46010582cd804160b4e010582718041609d6010582788041609fe010580c580416004e010582b18041601b2010580e9804160cb60105807b8041601f601058277804160d9a0105812d8041607620270806cc13fc01b301cb006cc073c01b30147006cc070c01b304fb006cc117c0a0500cd824f803360b9600cd82e680336066a00cd819580c32009304fd0024c002c009304f30024c0034009305af0024c01ec009305d50024c174c0093035b0024c0a74009304cb0024c136c009305ed0024c1354009304df0024c1ca4009302db0024c139c009305010024c1744009305c50024c16fc009305c70024c17340093053f0024c0e44009303950024c191c009300b30024c1a74009305bd0024c17cc009300c10024c13ec009300cd0024c012401b30111006cc1acc01b30109006cc13ac01b30525006cc13c401b302f301a5403360baa00cd82e88033601ce00cd80758033609e200cd82778033605ea034a8060c0f34018306310060c15d404e1) (ReplayFast.packedGroup 4 0x5c70012c01ec004b035b0012c0d74004b04930012c0a74004b00d50012c0094005b002d002cc039c00b300f7002cc03ec00b304cf002cc13bc00b30503002cc175c00b30309002cc117c00b30459002cc135c00b304d9002cc13b400b304fb002cc13fc00b30011002cc04d400b30161002cc1b3400b30543002cc064c00b300cb002cc158c00b30053002cc0ec400b303b5002cc1c5400b3041d002cc016402f7017900bdc06d402f704f700bdc1d0402f7001f00bdc12bc02f7048701d740096001a002580058009609e6002582d78009600f6002582ea800960ba6002581ad80096053a0025806a8009609260025827e80096009200258273800960a02002582658009609b6002582f68009609a6002582748009609c20025825e80096004a017b8238805ee08be017b827f805ee0a06017b82b1805ee0a4e017b80e1805ee02ea017b826b805ee0bae017b82ec805ee099e017b8369805ee0222017b80ea805ee0e42017b838e805ee039e017b8302805ee03b6017b80ee805ee030e017b82a5805ee0cae017b82ab805ee030a054880bac004402eb019f00bac059c02eb004f00bac0824040100d580058035609e600d582d780356099600d5826d803560bda00d5826a803560baa00d582e8803560b9e00d582e2803560b9a00d58278803560b3600d581a580356069200d582bd803560be600d582b8803560ae605988012c0354004b000b0012c13cc004b000d0012c16bc004b05d50012c174c004b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x48b0012c139c004b000b0012c13cc004b000d0012c16bc004b05010012c132c004b04db0012c17b4004b04d30012c1384004b05d50012c174c004b05cb0012c12f4004b) (ReplayFast.packedGroup 0 0x4b04fd0012c0124004b))))
def a13 : List (Nat × Nat) := [(16,0x7983601900c105f028013c08003c81840a004f02400f8040011), (18,0x2020fc07983c01900be04f0200090020), (31,0x3cc1e20c805f02f01600a004f0210090010), (36,0x10107e03cc19009e0400120040010), (42,0x1fc0f907983c01c00b804f02000fe07d038818409e03e010007c034011), (96,0xe106682c014009d048823010e010), (102,0x1e60c105882ac12208a), (106,0x3cc1900c105f0228090036), (108,0x17808083e01e60c806082000e806802400e006e019), (130,0x2820fe07982f01760ae04f02000fe06e02f00f8074037017808003e00e), (174,0x1f80f307003201780a004f027413408c04001780a004801f00dc04000e), (186,0x7f027810007f03b01c409e03e010007c034011)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x25827080096097a002582df800960b8e0025822c8009609fe002582b1800960a4e00258024800960c8e00258016800960d3a0025808780096004a005982de80166008a0059827c8016607860059824380152009302cf0024c125c009305ed0024c1354009304cf0024c0e84009305d70024c1694009305a30024c1364009302590024c1dec009303ed0024c120c0093056b0024c0adc00930577011c400b6016601088012c04c4004b01550012c1514004b010f0012c0604004b01f90012c1b8c004b061d0012c1974004b015b036e4003e0016000f82798003e001a000f82d78003e0996000f826d8003e09ce000f800780096004a002d8016801260686004982398012609f6004980358012600d20049803280126099e00498271801260bae004982d280126009204d88012c139c004b000b0012c13cc004b05af0012c1754004b05d30012c129c004b007b0012c0d6c004b029d0012c0354004b0025002cc03ec00b304fb002cc117c0a05002d827e800b6001e002d824c800b609ce002d8005800b609e6002d8006800b60b5e002d8280800b60996002d826d800b60bda002d826a800b60baa002d82e7800b60b7e002d82e3800b6005a005981c38016606f6005981af8016606fe005981be8016606c200598267801660a06005982788016609de005982eb8016603420059826b8016609b2005980b38016600b2005b80348016e00b6006180308028e018600a3809a8028e09f600a382728028e09c600a382388028e0b0a00a3827f8028e0b3200a380e18028e0ae600a381008028e0b7a00a3810a8028e07b600a383128028e055600a38126813b200b30503002cc139c00b30167002cc003c00b30499002cc002c00b304f3002cc003400b305af002cc140400b304cb002cc136c00b305ed002cc135400b305c5002cc16fc00b305c7002cc173400b304df002cc012400b304b3002cc11c400b303c7002cc13fc00b30563002cc149c00b301c3002cc080400b30217002cc073c00b30605002cc062c00b304ad002cc13ac00b30055002cc15bc00b305bd002cc18ac00b303ab002cc0eec0811005582e2801560b9a005581388015604da0055812a8015604a2005582b5817ca009304df0024c12640093000b0024c132c009304db0024c17b4009304d50024c13cc009305d50024c173c009305c30024c1714009305bf0024c1734009304fb0024c017c009300650024c1394009304e30024c1ca4009305850024c0aac009307610024c1664009304af0024c0a74009305730024c0f94009305f30024c0f0c009302550138400b6001e002d824c800b609ce002d8005800b609e6002d8006800b60b5e002d8265800b609b6002d82f6800b609aa002d82ea800b60ba6002d82e7800b60b96002d82e6800b600f6002d81ad800b606ba002d814e800b6093e002d80168012600ce004980308012609c6004982d2801260b0a004981d0801260b320049824d80126061e00498345801260652030c8016c0034005b04e70016c003c005b000b0016c13cc005b05af0016c01ec005b05d50016c174c005b035b0016c0a74005b00250016c13ec005b035d0016c1264005b04cb0016c136c005b05ed0016c1354005b05c50016c16fc005b05c70016c1734005b04df0016c1ca4005b00cd0016c00b4009304d70024c1a74009305bd0024c03040be5002d8006800b60016002d8279800b60b5e002d803d800b60baa002d82e9800b606b6002d814e800b606ba002d8066800b609ce002d8007800b6004a002d827d800b608be002d8281800b601aa002d8238800b609fe002d80e1800b60a4e002d8280800b60ac6002d827e800b60932002d80cf800b602ce002d8100800b6042a002d810b800b6039e002d80c5800b609d6002d82d1800b60742002d8059800b600c6002d8051800b60b0a04e28012c1754004b000b0012c13cc004b05af0012c174c004b035d0012c1264004b006b0012c01a4004b00650012c137c004b04e30012c0334004b05a501d04003e09ce000f80058003e09e6000f80068003e0b5e000f82ea8003e0ba6000f80128003e08ba000f82818003e001e002d8253800b601f6002d803d800b606b6002d814e80352001f000d0007c0094001f045d0007c140c001f04e70007c11cc001f04fb0007c058c001f05010007c11bc001f04ff0007c158c001f068d0007c0124001f000b0007c132c001f04db0007c13cc001f002d0007c0e1c001f035f0007c0d84001f04cf0007c13c4001f04ef0007c175c001f05270007c070c001f000f002ac135c00ab0133002ac069400ab0673002ac080400ab0147002ac082400ab0213002ac138c00ab004f002ac187400ab014b002ac124c00ab04af002ac1bb409c9002d8273800b60016002d8279800b60b5e002d8265800b609b6002d82ea800b60ba6002d803d800b606b6002d8249800b6053a002d806a800b60a4e002d8010800b609ae002d8350800b60bae002d82ec800b609de002d8267800b6001e002d805f800b6009e002d8088804220043000b0010c13cc004305af0010c1754004305d30010c0d6c004304930010c01ec004304e70010c0044004301330010c0084005b067d0016c0b5c005b01470271400960092002582738009600160025827980096001a002582d78009609960025826d8009609fa00258012800b6094e002d81c3800b606f6002d81af800b606c2002d8267800b60a06002d8278800b609de002d82eb800b60186002d80d0800b609ae002d80b3800b6005a005582388015609fe005580e18015602ea0055810080156092600558105803ca005b000d0016c0094005b037b0016c140c005b04e70016c002c005b04cb0016c136c005b03870016c133c005b05d70016c135c005b01670016c13f4005b00490016c04d4005b04f30016c0d84005b04ef0016c0684005b00c30016c0df4005b04a70016c16bc005b05010016c13ec005b047f0016c0154005b04930016c03cc005b020b0016c06ec005b017d0016c080c005b01a90016c07a40c39) (ReplayFast.packedGroup 3 0x5d50012c174c004b03630012c0d6c004b029f0012c0d74004b04df0012c0334004b02cf0012c1404004b01010012c1394004b05450012c124c004b04cb0012c136c004b05cd0012c13ec004b01550012c009400b3047f002cc169c00b303a1002cc191c00b30797002cc00b400b3069d002cc043c00b30629002cc011400b30047002cc094c00b30487002cc144400b30277002cc08cc09c5002580058009609e60025800780096001a002581b180096020200258272800960a020025827d8009602aa002582d7800960baa002582e98009606b60025814f8009606ba0025826f80096019a002581678009609fa0025806a800960a8a002582498009609960025826d800960bda0025826a8009609a6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x59827f801660a4e005981ae8016609be0059806680166059e0059828080166020200598272801660a8a005982498016609960059826d801660bda0059826a801660b7e005982e3801660b9a0059832380166005a0059834e80166021e005982de801660c52005981e68016604a606ca8012c0034004b000f0012c002c004b04f30012c16bc004b) (ReplayFast.packedGroup 1 0x166001a005980058016609e6005980078016606c6005982d7801660baa005982e98016606b60059814f8016601aa005980128016608e2))))
def a14 : List (Nat × Nat) := [(7,0x4041f80f30640278100048), (16,0x3cc1b00c806082f813c08003c81840bc04f02400f8040011), (18,0x4041f80f3078038019008002400f8040010), (22,0xa003f01e60f0064020009004101f00f0070020), (36,0x6d81fe0f3064030417c0bc058027c122040), (42,0xf3068033c18a0b00500244118010), (44,0x4041f80f3078032010004802080f8040010)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4b82728012e0a8a004b81ae8012e093e004b80598012e01d2004b80728012e0a06004b82778012e08b2004b81848012e09fe004b82768012e0ac6004b80c98012e000e004b80f58012e03ea009a8016c003c005b000b0016c13cc005b000d0016c16bc005b05d50016c174c005b03630016c0d6c005b029f0016c0d74005b04cb0016c136c005b02cf0016c0334005b002d0025c0e84009700490025c169c08fd002d8006800b6001e002d8005800b609e6002d82d7800b60baa002d82e9800b606c6002d81ad800b6053e002d81ae800b6019a002d8167800b60202002d8272800b60a02002d827d800b602aa002d8012800b609fa002d806a800b60a8a002d8249800b60996002d826d800b60b9a002d8323800b601d2002d8072800b60d3a002d8281800b609de002d8314800b608b2002d83a5800b604ae002d8184800b609fe002d8346800b609f2002d8276800b60ac6002d8098800b60326002d83be800b603d6002d82bb800b603e6002d83648011a004b04fd0012c0034004b000b0012c132c004b04db0012c13cc004b000f0012c0d8c004b05af0012c1754004b05d30012c0d6c004b029f0012c0354004b064d0012c1404004b01010012c1394004b05450012c124c004b05ed0012c134c004b04e10012c12f4004b00250016c0164005b04b30016c0b4c005b04710016c117c005b04ff0016c140c005b05270016c070c005b002d0025c133c009705d70025c135c009704d90025c04d40097019f0025c016c009703a10025c128c009700c30025c028c009706750025c0804009701dd0025c0594009701290025c012c01a306e30068c034401b30157006cc056401b301e9006cc152401b305ef006cc04fc01b301d9006cc1c740a8d004b82458012e09fa004b802580366036600d9800f803660c3e00d980d480366090e00d9800380366031600d9825b8036609da00d9831b813aa01a305630068c151401a306e30068c011c01a306dd0068c07fc0dcd00a3827e8028e001600a382658028e09b600a382678028e0bae00a3826b8028e033e00a3827f8028e038600a382938028e0a0200a382b18028e096600a382728028e0a8a00a382708028e097a00a381068028e042e00a383918028e014600d180ee803460a3200d18373803460e1e00da8061c140c018704fd0061c002c018704cb0061c136c018704cf0061c175c018704d70061c067c018701350061c1364018705010061c1394018705450061c1754018704f30061c16bc018705d30061c0d740187049f0061c0d6c018704930061c1444018700a30061c19d4018702010061c04a4018700c30068c011c01a3013d0068c07a401a304ef0068c17bc01a301bb00544030e091600c3827e8030e009600c380d98030e003a00c3800f8030e035200c380008030e090e00c380038030e096e00c382758030e0c6e04ec8051c13f4014705010051c1394014705450051c081c014702150051c1c8c014700470051c07a40351005b80068016e0016005b82798016e001e005b81b18016e0b5e005b82ea8016e0ba6005b81ad8016e053e005b806a8016e09fe005b82938016e0a02005b82b18016e09fa005b82d28016e0b46005b82718016e09d6005b80c58016e01a2005b806c8016e03b201a68016c0034005b00590016c117c005b05030016c002c005b04f30016c003c005b03630016c16bc005b05d50016c174c005b035b0016c0a7c005b00d50016c11c4005b04ff0016c070c005b05270016c1404005b05630016c13f4005b01010016c1394005b05450016c124c005b04cb0016c136c005b05ed0016c1354005b04d30016c13a4005b04bd0016c16fc005b05c70016c191c005b002d002dc1a7400b7010f002dc075400b70721002dc16f400b706e3002dc073400b701cf002dc1c7400b701db002dc12a400b7054b002dc061c00b70547002dc060c0aad005980128016609fa005980068016600160059827980166001e005981b1801660b5e005982ea801660ba6005981ad80166053e0059806a801660a02005980808016609ca005982a2801660926005982658016609b6005982f68016609a600598270801660b860059825e801660b7e0059827d8016602aa0059809b8016607c20059802c8016e00b600a382678028e0bae00a3826b8028e09b200a380308028e09c600a382d28028e059600a381d08028e005200a382818028e029600a380af8028e033e00a380bb8028e042600a380fd8028e0c8600a383718028e0d7200a381008028e03ba00a382918028e038a06dc8014c128c005304fd0014c14040053000b0014c13cc0053000f0014c0034005303630014c0404005304e50014c1514005305d50014c16bc005305d30014c0d740053049f0014c0d6c0053029f0014c172c005305cd0014c130c005304590014c0fb40053074b0014c1a7c005304ff0014c00a40147030d0051c0ecc014703b70051c158c014707170051c0c4c014703110051c0ebc09ed006180058018609e60061800780186001a006181b180186020200618272801860a020061827d8018602aa006182a2801860b5e006182ea801860ba6006181ad80186092600618288801860d72006180bb8018602d2006180a580186028e006182818018608b204fe802dc140400b7000b002dc13cc00b70363002dc040400b704e5002dc151400b7079700164016609f60059809b801660a02005980aa801660a8a005980058016609960059826d801660bda005982698016609c20059825e80166021e005980c08016603f200598371801660d720059830e801660cba00598291801660dba005982aa807ba004b000f0012c002c004b04f30012c0034004b05af0012c1754004b05d30012c0d8c004b035b0012c0a7c004b035d0012c125c004b04cb0012c136c004b05ed0012c1354004b04df0012c0b3c004b00cd0012c009400b30059002dc133c00b703a1002dc175c00b705a5002dc168c00b704d9002dc096400b7077b002dc0fac00b70483002dc15ac00b702b7002dc15dc0471) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2d82bb808e2005300250014c13f40053000d0014c002c005304f30014c003c005303630014c16bc005305d50014c174c0053035b0014c0a7c005300d50014c1404005301010014c1394005305450014c124c0053035d0014c132c005304db0014c170c005305bf0014c13ec005301550014c0f840053002d0014c137c005301370014c012c005304cf0014c175c005304d70014c1364005300610014c138c005305a50014c0b2c005303a10014c00a400b30503002cc052c00b300f9002cc05dc00b304ef002cc011400b30309002cc001c09d9004b827e8012e001a004b80058012e09e6004b80078012e06c6004b82d78012e0baa004b82e98012e06b6004b814f8012e01aa004b82808012e0202) (ReplayFast.packedGroup 2 0xb6092e002d8005800b609e6002d81b1800b605a6002d8265800b609b6002d8267800b60bae002d826c800b607d6002d815b800b60b5e002d82ea800b60ba6002d81ad800b6053e002d81ae800b60bda002d826a800b609be002d8066800b601be002d81e3800b60742002d83bd800b60126002d82d2800b60906))))
def a15 : List (Nat × Nat) := [(18,0x10107e03cc1e00c8040012007c020), (20,0x10107e03cc1e00e00640200090020), (22,0xf3070832018209f0470120080010), (48,0x8083f01e60e006402000a004f0240080032011)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4ef0014c127c005307550014c068c005300190014c19940053011700544003e09f6000f827e8003e09ce000f826f8003e0016000f82658003e09b6000f82688003e0bae000f826c8003e09ae000f827a8003e09e6000f80018003e0b6a000f82f68003e09aa000f82ea8003e0ba6000f82e88003e0b8a000f82e68003e00f6000f81ad8003e06ba000f83948003e0926000f814e8003e0eaa000f8007800a6004a00298073800a601de00298075800a609e200298281800a609de00298212800a604b60029834f800a6076200298138800a601260029813a800a60642002982f9800a60aee03448012c0584004b01310012c199c004b000d0012c12bc004b04b7038f4003e09ea000f827e8003e0016000f82798003e0baa000f80018003e0b6a000f82e98003e06ba000f83aa8003e06b6000f82498003e00f6000f82658003e09b6000f82688003e0bae000f826b8003e09ce000f80b08003e0262000f826c8003e05aa000f81548003e09c6000f838f8003e0a56000f825b8003e001a000f80778003e01d6000f82818003e09de000f82268003e0612000f827f8003e09da000f80a38003e0a76000f83008003e030200fe8006c0584001b01310006c1994001b01110006c06f4001b004f0006c04ac0351000380058000e09e6000382ea8000e0ba6000380068000e0b5e000380078000e06c6000380808000e06b6000381ae8000e09ca0003814f8000e00060025824c8009600920025826f80096004a002980148012e019a004b82398012e0742004b827d8012e0b4a004b80388138a009304990024c002c009304f30024c0d8c009301010024c1394009305af0024c1754009305d30024c0d6c009304cb0024c136c009305ed0024c1354009305cf0024c1734009300730024c01d40093006d0024c133c009304fb0024c138c009305d70024c1694009304d90024c0fac009300450024c15c40093057302cc40116092e004583148011604f6075a8016c127c005b05d50016c173c005b05cb0016c1734005b048d0016c147c005b05990016c0c3c005b068b0016c0ca4061900298001800a6093200298007800a6001600298279800a6001a002982d7800a60baa002982e9800a606c6002981ad800a6053e002981ae800a609960029826d800a609be00298066800a6004a00298267800a6074200298024800a60bae002982d3800a609b20029823f800a604b2002c8012c002c004b04f30012c16bc004b05d50012c174c004b03630012c0d6c004b029f0012c0d74004b04df0012c0334004b04990012c0404004b04e50012c132c004b04db0012c17b4004b04d50012c16fc004b05c70012c1734004b06470012c01dc004b006f0012c1a74004b04fb0012c138c004b05bd0012c18a4004b02330012c0f34004b025301374000e001a000380058000e09e6000380078000e06c6000382d78000e0baa000382e98000e06b60003814f8000e01aa000382808000e0202000382728000e0a8a000382498000e06ba000382658000e09b6000380128000e08ba000382398000e0a060003827d8000e02aa00038001800a601d20029807c800a6099e00298277800a60bae00298350800a606120029826c800a609da00298014801160296004580038011602ee00448014c002c005304f30014c0d8c005305af0014c137c005302cf001e4000e001a000380128000e08e60003827d8000e0686000380058000e09e6000380078000e06c6000382d78000e09960003826d8000e0052000380018012e099e004b82eb8012e09ae004b80998012e00c2004b82718012e0b4a004b816580e82000700290001c002c000704f30001c003c0007000d0001c0d8c000701010001c1394000705010001c0094000704730001c13ec000701550001c1174000705030001c16bc000705d50001c174c0007035b0001c0a7c000700d50001c11bc000704ff0001c070c000705270001c158c000705450001c124c000704cb0001c136c000704e90001c1384000704bd0001c1734000703910001c191c0007069d0001c18a4000704810001c012c000706a10001c13bc000700bf0001c04240007010f0001c0754000707a10001c1ae4000700450001c0734000701dd0001c000c00b3014103744012e09ca004b82808012e02aa004b827f8012e0ac6004b82a28012e09d2004b82708012e097a004b80998012e0e86004b80af8012e0ce6004b80bb8012e0c86004b80a08012e0d72004b80228012e03ba004b800181ba20053000d0014c00940053045d0014c140c0053000b0014c13cc0053000f0014c0d8c005305af0014c1754005305d30014c0d6c0053029f0014c03540053046f0014c13fc005301c30014c149c005305010014c158c005304730014c13ec005303430014c0404005304e50014c1514005304930014c132c005304db0014c137c005302cf0014c00a4009704cf0025c0e84009705d70025c1694009704d90025c138c009703c90025c0964009701470025c1b2c009701d100e6400a6001e00298006800a609be00298167800a6001600298279800a606c6002982d7800a60baa002982e9800a606b60029814f800a601aa00298012800a608de0029827f800a60a4e002981a1800a60a0200298080800a609ca002982a2800a6092600298265800a609b6002982f6800a609aa002982e2800a60b7e002982e3800a60b9a00298323800a60d3a002982de800a60c52002981e7800a6006e00298129800a60d9600298315800a609da00298087800a609d60029806280422004b000d0012c002c004b04f30012c003c004b03630012c16bc004b05d50012c174c004b035b0012c0a7c004b00d50012c1404004b01010012c1394004b05450012c0d74004b049f0012c132c004b04db0012c13f4004b00250014c00a40097045f0025c140c009700e90025c03e4009704cf0025c13bc009705d70025c0c24009704d70025c1364009704ed0025c067c009702610025c064c0097002d0025c04d4009700070025c032c009701a90025c06e40135) (ReplayFast.packedGroup 3 0x5980cf80166096e005980148016609260059802580166094600598064801660eaa00598276801660daa0059820c816f2009706650025c0444009701bd0025c013c0097012700d44003e09fa000f82738003e09be000f80058003e0996000f826d8003e09a2000f82eb8003e09b2000f826b8003e09ea000f82798003e0006000f82da8003e0bda000f826a8003e0b7e000f82e38003e09f6000f80078012e094e004b80148012e0926004b81a98012e004a004b82518012e019e004b80648012e09d6004b82768012e0b16004b836a8012e063e004b8125816f20053000b0014c132c005304db0014c1344005305d70014c135c005304f50014c13cc005305d50014c174c005306a70014c0d640053))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xf827a8003e09e6000f80018003e0b6a000f82f68003e09aa000f82df8003e0b8e000f827e8003e001e005982288016607ce00598281801660e3e005980778016602ce) (ReplayFast.packedGroup 0 0xf82738003e0016000f82658003e09b6000f82688003e0bae000f826c8003e09ae))))
def a16 : List (Nat × Nat) := [(1,0x2020fc0798320100048), (6,0x3c019e0c004f02000e206c030813c08203e018008003e01a), (7,0x2020f3078032018009e0400120040010), (18,0x1fa0f3078038019e0c005e0278100071030813c08203e018008003e01a), (20,0x3cc1900c005e026810007102400f804001f), (22,0xf306283041780b805882ac114015), (34,0x1bc0cf05f02ec1440a004f826c132084), (36,0x3cc1900c104f8120042011), (37,0x78033c18009e04001c40dc06c02f013c08203e018008003e01a)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4c30030c0fb400c304af0030c054c00c3069f0030c1cd409ed0053827e8014e0016005382658014e09b6005382688014e0bae0053826c8014e09ae0053827a8014e0bda0053826a8014e09e6005383a28014e011a075c8017c0094005f000b0017c13cc005f00030017c16d4005f05d50017c174c005f035b0017c129c00c100258007800960016002582658009609b600258268800960bae0025826b8009609ea00258001800960982002582798009609ce00258012800be0d46002f8233800be089e002f8257800be09f6002f8281800be0266002f80b0800be01de002f8352800be0cce002f805f813ba004b04e70012c003c004b000b0012c132c004b04db0012c1344004b05d70012c1364004b04d70012c13d4004b04f30012c000c004b05b50012c13f4004b00d30012c00a4004b04930012c0094005f04510017c0f9c005f05030017c1c7c005f00ef0017c059c005f019f0017c12dc0095002580058009609e600258001800960b6a002582738009609fa00258014800960926002580078009609960025826d8009609a2002582eb8009609ae0025809a8009609ea00258069800960022002582458009609b2002582ea800960ba60025827d8009602c200258012800be094e002f8077800be01d6002f81ae800be0a06002f8277800be089a002f8184800be09fe002f8276800be0a5a002f829d800be01fe002f8085800be0222002f80c0800be003a002f8029800be012a002f8300800be005e04e28014c002c005304f30014c1754005305d30014c0d6c005304a700144003e0016000f82658003e09b6000f82688003e0bae000f826c8003e09ae000f827a8003e09e6000f80018003e0b6a000f82608003e0b86000f82df8003e09be000f8007801b600de006d827d801b600da00718351801c608c200718227801c6095e0071827f801c60a06007180af801c600e200758249801d6054a0075814d801d609ca007581f1801d60a7a0075801e801d6059200758271801d60a22007580a3801d6008e007580bb805ba007b04df001ec0f24007b000b001ec132c007b04db001ec17b4007b04f3001ec00dc00790071827d801c6001600718265801c609b600718268801c60bae0071826b801c60a06007180af801c609ea00718296801c609be0071826c801c60792007182f6801c609e6007182ea801c60ba6007181ad801c60d4e00718253801c606de00718277801c609e2007180d2801c6038600718100801c6042200718109801c60206007180b6801c60a760071829e801c6025a00718276801c609ca0071827b801c6058600368037c137c00df02590037c125c00df000b0037c13cc00df05b50037c132c00df04db0037c17b400df04d50037c170400df05bf0037c171c00df05cd0037c12cc00df02d10037c0f9c00df04630037c0fac00df03c70037c102400df00930037c1c7c00df04ad0037c16f400df03d50037c0eb400df02750037c08cc00df028b0037c18a40579006d827e801b6001e006d8005801b60996006d826d801b609a2006d82eb801b609ae006d827a801b609e6006d8001801b60b6a006d82ea801b60ba6006d8036801be094e006f8080801be06ba006f8097801be09ca006f83aa801be0a7a006f807f801be00de00718281801c608ee00718074801c60eae04f08037c13d400df04fd0037c002c00df04f30037c175400df00030037c16d400df05d30037c01b400df04a70037c0d7400df07550037c003c00df012f0037c040400df04e50037c14f400df00ff0037c0d6c00df04cb0037c136c00df04d10037c175c00df04d90037c137c00df02590037c135c00df05ed0037c135400df05cd0037c130c00df044d0037c0fb400df04ff0037c1a7c00df073d0037c1cfc00df03b30037c024c0089006d8005801b60996006d826d801b609a2006d82eb801b609ae006d827e801b609f6006d8098801b6001e006d827a801b609e6006d8001801b60b6a006d8260801b60baa006d82e9801b60b9e006d8030801b6054a006d81ae801b60eaa006d8332801b6037a006d8036801be0a06006f80cf801be02be006f80d4801be0cce006f825b801be095e043e8036c13d400db04fd0036c002c00db04f30036c175400db00030036c16d400db05d30036c003c00db00610036c0a9400db035d0036c1d5400db06650036c0a6c00db04e50036c132c00db04db0036c134400db05d70036c136400db04df0036c096400db04d70036c17b400db04d50036c173400db04c30036c113400db03ed0036c13fc00db069f0036c1cf400db073f0036c0ecc00db009300224018609fa006180058018609960061826d8018609a2006182eb8018609ae0061827a8018609e600618001801860b6a006182ea801860ba6006181ad801860d4e006181ac8018606ee006181b78018609de0061824f801860eaa0061823b8018609e2006180d1801860cca006183a280186022e006182d580186015600618040813aa001f04df0007c002c001f04cb0007c136c001f04d10007c175c001f04d90007c135c001f04f50007c13cc001f00030007c16d4001f04c10007c17b4001f04d50007c170c001f05c50007c139c001f000f0030c1a8c00c3041f0030c118400c304670030c113c00c303c90030c12bc00c304ff0030c13ec00c305030030c14b400c300ef0030c016c00c304930030c018400db04a30036c01b400df00550037c1ca400df057f0151401b60926006d8257801b60b86006d82e2801b60b7e006d8154801b605d2006d8151801b607c6006d811e801b6048a006d8128809ca00c301610030c199400c306630030c044400c3012700274016e095e005b827a8016e0016005b82658016e09b6005b82f68016e09aa005b82798016e0b86005b82df8016e0d4e005b82778016e00b2005b82518016e016e005b805c8016e09da005b82758016e0b16005b818b8016e0e52005b812580f8a00b304f5002cc03bc00b3000b002cc132c00b304db002cc134400b305d7002cc135c00b30665002cc045c01e5) (ReplayFast.packedGroup 3 0x2f826d800be09a2002f82eb800be09ae002f827a800be09e6002f8001800be0b6a002f827e800be01a6002f809a800be005e005382288014e07ce005382318014e0a060053838f8014e09fe005380cf8014e096e005382968014e0352005380de8014e0cca0053807f8014e094e0053829e8014e020204e48017c003c005f000b0017c132c005f04db0017c1344005f05d70017c135c005f04fd0017c04d4005f04f50017c034c005f00250017c122c005f04d90017c000c005f05ed0017c134c005f04f30017c1384005f04bd0017c13ec005f002f0029c0a9400a7029b0029c04bc00a704e50029c14f400a700ff0029c042c00a701810029c06f400a700530030c13fc00c304770030c1d0400c3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x618281801860a5a006180998018602be0061830e8018603020061802980186054a0061814d8018606ba00618272801860a7a0061807f801860cbe006180638018609de00618184813b200a704f50029c002c00a704f30029c175400a705d30029c0d6c00a706a70029c129c00a704ef0029c02fc0cc9002f8012800be001e002f8005800be0996) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xf82ea8003e0ba6000f82688003e09ea000f82eb8003e09ae000f800780096004a002f8017801860d46006182308018608ce0061822780186095e0061827f8018609f6) (ReplayFast.packedGroup 0 0x3e0016000f82798003e0006000f82da8003e0982000f82658003e09b6))))))
def a17 : List (Nat × Nat) := [(7,0x4041e60c80600200090020), (20,0x1e60c806002f0134080038812004001f), (30,0x3cc1e20cf066832017c0bc050027c090010), (41,0x2800f3064030017809a0400120040011), (44,0x3cc1900c005e026810007f02400c004001f), (45,0x1e60ec07003741900c005e026812208003f812004001f), (55,0x10107e83cc1c20cf064027c090010)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2582c5800960b3a002582cc800960ae2002582de8009609520025837880096082e0025812580096076e0025802d80eba001f04df0007c002c001f04cb0007c136c001f04d10007c175c001f04d90007c0f24001f04d70007c139c001f04ef0007c0064001f04a70007c13d4001f053f0007c13ec001f01610007c000c001f04f30007c174c001f05d10007c1714001f05cd0007c130c001f04210007c0dc4001f044b0007c13c4001f03bb0007c1494001f01030007c0444001f01170007c0604001f004d0007c194c001f00270007c13dc001f04e30007c1bc4001f00ad0007c0204001f04eb0007c0cec001f05a90007c03c40c55000380058000e09e6000380018003e0b6a000f800780096004a00318235800c608d200318229800c608ca0031827d800c60a0600318346800c600ba00318273800c6009200318017800c200bb0499002ec002c00bb04f3002ec16d400bb04cb002ec136c00bb05ed002ec135400bb05bf002ec171c00bb0069002ec017c00bb0065002ec137c00bb04e5002ec138c00bb0729002ec19ec00bb0585002ec15ac00bb02ab002ec0f740b790025824c80096001600258279800960b6a002582658009609b6002582688009609ea002582eb8009609b2002580128017609ce005d80178017609f6005d81f38017600de005d80398017600f2005d82728017609c6005d814d801760b0a02b08017c1264005f000b0017c132c005f04db0017c17b4005f04d50017c13cc005f007f0017c01dc005f007d0017c137c005f04e50017c138c005f029b0017c1ca4005f05850159400960932002580058009609e6002582da8009609960025826d800960bda0025826a8009600ce002580358009600c60025802e8009609be0025827d8009609c6002582728009607ce002582c2800960e5202aa8007c002c001f04f30007c000c001f05b50007c132c001f04db0007c17b4001f04d50007c1754001f05d30007c003c004b046b0012c11a4004b04530012c1194004b04fb0012c13f4004b05030012c13fc004b00250017c0d8c005f01010017c0d6c005f035d0017c1394005f04930017c0a7c005f049f0017c0354005f002f0030c133c00c305d70030c135c00c300310030c018400e300f90038c13bc00e303090038c13b400e305410038c032c00e300070038c01c400eb04e3003ac169400eb02cb003ac0e8400eb002d003ac0ca400eb06b9003ac13ac00eb00a1003ac144c013d0071827d801c60a22007180a3801c60d72007180bb81dda00c304fb0030c140c00c3000b0030c132c00c304db0030c133c00c305d70030c135c00c3015f0030c13f400c3019f0030c04c400c304f30030c0d8c00c305b50030c175400c305d30030c0d6c00c3029f0030c035400c301c30030c177400c302290030c084c00c302150030c051c00c3016d0030c138c00c304af0030c169400c302cb0030c1c7c00c303a10030c12dc00c304a300d4400c6001600318265800c609b600318267800c60bae0031826c800c609ae0031827f800c609e6003181b1800c60baa003182e9800c606b60031814f800c601aa00318293800c6020200318272800c606ba0031827e800c60bda0031826a800c609be00318167800c6019a0031806f800c6074200318275800c60b4a003180c5800c2005f00030017c003c005f04530017c140c005f04650017c13fc005f000b0017c13cc005f00250017c0d8c005f05b50017c1754005f05d30017c0d6c005f029f0017c0354005f01c30017c149c005f04930017c0404005f04e50017c0d74005f046b0017c1a34005f04690017c13f4005f04fb0017c132c005f04db0017c17b4005f04d50017c134c005f05bf0017c171c005f05cd0017c0e5c005f03910017c0e54005f06470017c1d54005f053d0017c03a4005f069d0017c0424005f05bd0017c18a4005f010f0017c0754005f02110017c12a4005f071d0017c1774005f04f90017c097c005f002f0030c04dc00c306b90030c1d7c00c3048d0030c144400c3027b014a400be09be002f81e1800be0d86002f8243809c2004b00030012c003c004b046b0012c1194004b068d0012c13fc004b04530012c140c004b04690012c13f4004b04fb0012c002c004b04f30012c16d4004b04cb0012c136c004b04e70012c058c004b00250017c133c005f05d70017c135c005f002f0030c124c00c3006d0030c01ec00c300610038c0a7400e304df0038c035400e300fb0010401b60a06006d8273801b602c6006d8005801b609e6006d8253801b606be006d81b0801b609e2006d8277801b60386006d800c801b60bba006d81048013a00c3000b0030c132c00c304db0030c133c00c305d70030c135c00c304e70030c13ec00c304f30030c175400c305d30030c01ec00c3035d0030c0b6c00c3029d0030c035400c300cd0030c03ec00c301c30030c0e8400c302290030c169400c301470271400be0006002f8007800be08d2002f827e800be08a6002f8281800be0016002f8265800be09b6002f8012800be099e002f82eb800be09ae002f80cf800be08d6002f827d800be09ce002f80b1800be08ca002f8346800be0e72002f827f800be09e6002f82da800be0baa002f82e9800be06b6002f8353800be06b2002f8253800be0706002f81af800be06fe002f81be800be09de002f824f800be09e2002f800c800be0386002f82ee800be0452002f8104800be0416002f80a3800be009a002f8079800be014a002f8271800be091e002f805e800be093a002f814a800be09d6002f82cb80c1a004b04e70012c000c004b000f0012c1194004b04ff0012c11a4004b04fd0012c11ac004b04fb0012c002c004b04f30012c16d4004b04cb0012c136c004b05ed0012c1354004b05d50012c174c004b05bf0012c171c004b03970012c0e1c004b06470012c14b4004b007b0012c0d6c004b069d0012c1254004b029d0012c16f4004b00d50012c0f74004b071f0012c1064004b03ad0012c13b4004b02ab0012c14ec004b067f0012c04340e31) (ReplayFast.packedGroup 3 0xd833280036001a005b83338016e0422005b80f48080a006304e70018c002c006304cb0018c136c006304d10018c175c006304d90018c135c006304f50018c000c006304f30018c130c006306f30018c0dc4006303750018c129c006304f10018c13bc006305250018c0064006301030018c0444009d0025826f8009609ce002580058009609960025826d8009609a2002582eb8009609b20025826b8009609ea00258001800960bda0025826a8009609e6002582ea800960ba6002582e7800960b7e002582e38009606b6002583538009606b20025801480096094e0025827780096093e0025827e80096079200258007800960a06002581bc8009600b20025805b800960172002582768009609d6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4f002dc188c00b70019002dc049c00b7048f002dc009c00b704ef002dc05ac00b704f1002dc051c00b706ab002dc168409fd000d827a8003609ce000d8005800360996000d826d8003609a2000d82eb8003609ae000d827d8003602c2000d8280800360a7e000d8018800360a06000d80778003609b2000d827e800360166000d809880036033e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xb002dc132c00b704db002dc134400b705d7002dc135c00b704fb002dc058400b70031002dc140c00b700ef002dc136400b7052b002dc040c00b70111002dc060400b7) (ReplayFast.packedGroup 0 0xb704f5002dc139c00b7))))))
def a18 : List (Nat × Nat) := [(1,0x1010798320100048), (6,0x3f01e60f0070032018009e040012004001a), (7,0x3fc1e60f107003201800bf057027810007d02400a8040010), (18,0x7983801900c005e027813408003e8120040010), (23,0x79832017809f0308120082021), (24,0x3fc1e60c8060027810005e02400f004001a), (45,0x3cc1c00c8060027810004801e0080034019), (54,0x1fc0f3064030417e09e04001e40e2061027812004001a)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x53821a8014e09e2005381778014e096a005383558014e0b42040e8012c130c0dbd001b827a8006e0006001b82738006e003a001b83328006e0422001b80888006e001a001b80058006e0996001b826d8006e09a2001b82eb8006e09b2001b826b8006e09e6001b82ea8006e0ba6001b827e8006e0052001b82498006e0cb6001b800d800960a06002580b380096033e002580278009604020025802580096003200258370800960326002582778009609e200258276800960612002581b680d72003704e7000dc13f400370029000dc124c003704f5000dc000c0037001d000dc1994003701bd000dc045c00370111000dc14fc0037000d000dc002c003704cb000dc136c003704d1000dc175c003704d9000dc135c003704f3000dc130c003706f3000dc0fa400370371000dc0dd400370031000dc0d4c0037078f000dc13c4003704ef000dc006c004b00a70012c0374004b00810275400360006000d827380036003a000d8005800360996000d826d8003609a2000d82eb8003609ae000d82798003609f6000d8006800960982002582da80096001e002580c081baa003b000b000ec132c003b04db000ec1344003b05d7000ec1364003b04f5000ec129c003b00ef000ec1bcc0a05000f82ea8003e0016000f82658003e09b6000f82f68003e09aa000f82df8003e0b8e000f82608003e0006000f82798003e0b6a000f83628003e0b7a000f82b88003e0b9e000f82b98003e0b32000f82528003e0ba6000f83088003e09ea000f83328003e0206000f82518003e0a76000f82768003e082a000f836a8003e0eaa04fc8006c002c001b04cb0006c136c001b04d10006c175c001b04d70006c139c001b04fb0006c0584001b04f50006c13cc001b05010006c0034001f05b30007c16c4001f04e50007c13b4001f01550007c003c003b048b000ec04cc003b0011000ec031c003b0007000ec1874003b0173000f4003e09ce000f80068003e010e000f827e8003e0016000f82798003e0b62000f82768003e0996000f826d8003e09a2000f82eb8003e09b2000f827a8003e0bda000f826a8003e09be000f81e48003e003a000f80078009609460025805b8009600aa00258277800960ade002580a180096069e011a8007c0074001f04f50007c139c001f000f0012c140c004b00ef0012c13ec004b05010012c002c004b04f30012c0034004b05b30012c1394004b01550012c1654004b058d0012c132c004b04db0012c1344004b05d70012c135c004b01610012c1364004b00030012c1994004b06670012c0444004b01810012c049c004b004d0012c05bc004b048f0012c12b4004b07010012c051c004b029502714007609ea001d827380076001e001d82818007601de001d800680076010e001d827e800760016001d82658007609b6001d8268800760bae001d826c8007609be001d81e48007609e6001d82d88007609da001d82d9800760006001d82f68007609aa001d82e5800760b8e001d817480076047a001d800e8009609460025805b8009609de002582118009604b60025821b8009604e60025825b80096075a041a800ec002c003b04f3000ec0034003b05b3000ec0ba4003b0491000ec13ec003b0501000ec1394003b0155000ec1654003b058d000ec132c003b04db000ec1344003b05d7000ec135c003b04e7000ec0584003b04d9000ec13d4003b0665000ec199c003b0111000ec0604003b0127000ec0134003b0085000ec123c0525000f82738003e001a000f80438003e09fa000f80058003e0996000f826d8003e09a2000f82eb8003e09b2000f826f8003e0792000f82e18003e0b7e000f82798003e0b66000f827d8003e0a02000f82728003e02aa000f81f08003e0b62000f82768003e0b2a000f82c68003e09ea000f829f8003e09ae000f80b08003e0006000f82f68003e09aa000f82e98003e0ba2000f82618003e0de6000f81ba8003e0842000f800780076094e001d8277800760896001d8048800760776001d81da800760cca001d808880076022e001d80c08007601e2001d80b7800760126001d825680076023e07008006c13d4001b05010006c14fc001b000b0006c132c001b04db0006c1344001b05d70006c135c001b04e70006c13ec001b01610006c1364001b00250006c0044001b001d0006c124c001b00310006c003400a705030029c03bc00a7004f0029c1ab400a701110029c13bc00a700bf0332400760016001d82658007609b6001d8268800760bae001d826b8007609ce001d80088007609f6001d8099800760916001d80b08007609ea001d82f68007609a6001d82798007609d2001d8270800760baa001d82e980076097a001d81ad800760d4e001d802980076094e001d8277800760216001d8088800760302001d834080076017e001d800f80076009e001d80268007602da001d800e8016e0a0e005b82878016e0a16005b80a68016e0292005b82f88016e027205488012c13d4004b05010012c14fc004b000b0012c132c004b04db0012c1344004b05d70012c135c004b04e70012c13ec004b01610012c1364004b05ed0012c1354004b04f30012c170c004b05c10012c137c004b0025002dc124c00b70031002dc140c00b703ef002dc03bc00b7000d002dc0f2400b7005b002ec138c00bb005d002fc0d4c00bf005f0030c050c00c304ef0030c006400c3004f0030c044400c301790030c199400c306530030c128c00c300b70030c13dc00c300550030c092c09d9005f826f8017e0792005f82498017e0a02005f827d8017e0016005f82658017e09b6005f82f68017e09aa005f82e18017e0b82005f82e28017e0b92005f82df8017e0b8e005f816a8017e047a005f82728017e0546005f80aa8017e0ace005f82b48017e04a2005f82bf8017e0b06005f81f08017e0b7a005f834c8017e04e6005f82548017e077e005f821780eba00bb04df002ec002c00bb04cb002ec136c00bb04d1002ec175c00bb04d9002ec135c00bb04f5002ec13cc00bb007b002ec0b540275) (ReplayFast.packedGroup 3 0xb0029c132c00a704db0029c17b400a704d50029c13cc00a705d50029c174c00a705cf0029c16fc00a705c70029c0d6c00a706a70029c0de400a704ef0029c02dc00a700b90029c13b400a704eb0029c162c00a7059d0029c166400a705710029c16f400a7024b0029c105c062d001b80058006e0996001b826d8006e09a2001b82eb8006e09b2001b80068006e078e001b80018006e09ce001b800e8006e09ae001b827a8006e09e6001b82e48006e0b8e001b83328006e0222001b81088006e00360053825d8014e004a005382818014e02ce0053802c8014e09260053832d8014e009e005382478014e09120053800c8014e0256005382778014e0402005381978014e0846005383708014e0d36))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4d5000ac13a4002b04e1000ac170c002b05c5000ac12f4002b001b000ac128c002b00b3000ac0094002b0503000ac014c002b0493000ac0164002b04e5000ac0a8c002b057f000ac0154002b02e1000ac138c002b052b000ac1444002b0103000ac043c002b0111000ac08440029005981e38016605ba005983948015200a704a30029c13d400a7) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xb000ac132c002b04db000ac1344002b05d7000ac1364002b000d000ac137c002b03c7000ac13d4002b0501000ac14fc002b0003000ac139c002b001d000ac17b4002b) (ReplayFast.packedGroup 0 0x2b))))))
def a19 : List (Nat × Nat) := [(6,0x7983801900c004f0200090020), (7,0x14007e83cc1900c0040012007c020), (10,0x1f80f3064030017809e0400120040010), (14,0x4001e60c8060012007e01f), (18,0x2000ff07983c41c20cf), (44,0xf3070833c1900c50580274122010)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3c9000dc13d400370665000dc084400370181000dc045c003704f3000dc000c00370005000dc003400370503000dc135c003704fb000dc057c003705d5000dc174c003705cd000dc005c00370373000dc0a940037036f000dc13bc00370359000dc13c4003701a5000dc127c00370201000dc02ac003700a9000dc070c00370081000dc049c003704ff000dc13ac0037016b000dc10340037033b000dc16ac003704ad03444005e09be001780c08005e021e001780058005e09e6001780018005e09960017826d8005e09a2001782eb8005e09b2001780028005e001a001782818005e09ae0017827d8005e02be0017827a8005e0a7e001782ea8005e0ba6001780808005e06b6001782728005e0926001780aa8005e008e001780b68005e0a22001780968005e09c60017827b8005e0592003c800ac002c002b04f3000ac000c002b04cb000ac136c002b04d1000ac175c002b04d9000ac0014002b000d000ac140c002b04d7000ac13ec002b015f000ac13d4002b0501000ac14fc002b04fd000ac02cc002b0131000ac067c002b0015000bc129c002f0101000bc04bc002f04e5000bc03fc002f0155000bc060402d900158332800560cce001580de800560422001580d48005603d202028006c130c001b03770379400160016000582658001609b600058268800160bae0005826c800160006000582f68001609aa00058279800160b7e000582e38001609ce0005800e80016001a00058002800560982001582da80056001e00158392800560d8a0015808880056022e0015803d800560b7a001582b38005600220015801480056023a0015827e80056098606de8008c170c002305c50008c124c054500058006800160016000582658001609b600058268800160bae0005826c8001609ea00058001800160bda0005826a8001609e6000582df800160b8e00058002800460022001582518005601a60015805f80056018e001580598005609de0015827680056078a00158211800560b620015818480056086e0015836a80056082e05bc8008c0014002305010008c0034002300030008c139c0023001d0008c002c002304cb0008c136c002304d10008c175c002304d90008c13d4002306650008c0044002b0025000ac00e402890011827a8004600060011827380046003a00118332800460216001180058004609960011826d8004609a2001182eb8004609ae00118002800460022001582458005609e60015827e80056026a0015800f80056002a001782d98005e0b62001782728005e000e04ec800ac0014002b048b000ac13d4002b0003000ac139c002b001d000ac1994002b010b000ac002c002b04cb000ac136c002b04d1000ac175c002b04d7000ac0044002b04fd000ac04d4002b001f000ac121c002b01bd000ac0444002b0501000ac1364002b04f3000ac00a4002b0493000ac013c002b0167000ac17bc002b0503000ac12dc002b0193000ac1bcc002b0375000ac13b4002b0353000ac0c64002b031b000ac162c067d00058006800160016000582658001609b600058268800160bae0005826c8001609ea00058001800160bda0005826a8001609e6000582e5800160b8e0005826f80016078e0005800a800160b620005827680016000a001782518005e0166001780648005e016e001780628005e09de001782758005e08460017812d8005e0d36001780188005e086a0017825b8005e05fa0017820d8005e075a02728002c002c000b04f30002c0054000b05b30002c1394000b05b10002c1634000b04cb0002c136c000b04d10002c175c000b04d90002c0034000b04df0002c0f1c000b04f50002c1404000b053f0002c000c000b04e70002c0074000b04d70002c1754000b05d10002c1994000b010f0002c0434000b01110002c0454000b01170002c0464000b01f90002c0844000b001b0002c0094000b05030002c059c000b0005000bc127c002f00d7000bc005c006b04ef001ac0de4006b0019001ac0694006b00a7001ac18cc006b004d001ac1274006b048f01a34005e0016001782658005e09b6001782688005e0bae0017826c8005e004a001782818005e09be0017800e8005e09ea001782f68005e09aa001782798005e06da001780a18005e09e2001781708005e0a4a001782718005e002e00358288800d6004e00358380800d6095a00348002c13b4000b05010002c139c000b000b0002c132c000b04db0002c175c000b04d90002c135c000b00030002c13a4000b04e10002c12f4000b0005001dc12dc00770031001dc13bc00770019001dc069401510031825d800c6065e00318211810da000b009d0002c14840009001b827a8006e0006001b82738006e003a001b83328006e0422001b80fc8006e037a001b80888006e0016001b82798006e002a001b82d88006e09da001b82d98006e09ca001b82808006e0a7e001b80068006e0996001b826d8006e09a2001b82eb8006e09b2001b826b8006e0bda001b82698006e09d2001b82708006e0ba2001b825e8006e09fa001b80c98006e0bde001b83c38006e0ab2001b800d800c60a06003180cf800c6009600318100800c60406003180d4800c60076003182ae800c603b600318093800c60aae00318026800c6030a003180e4800c60dc2003182a8800c60a92003180e3800c602ae003182b2807aa0037000b000dc132c003704db000dc17b4003704d3000dc13f4003704d1000dc175c003704d7000dc13d400370003000dc139c0037001d000dc1994003701bd000dc13cc00370015000dc16c4003704ed000dc140400370193000dc1e1c00370559000dc1364003705ef000dc07e400370117000dc0434003705b3000dc13940037000d000dc137c003703c7000dc14fc003704e9000dc174c003704bd000dc130c003706f3000dc0fa400370371000dc0dd4003706db000dc00c40037078f000dc13c4003704ef000dc00ec003706d9000dc0064003700a7000dc12bc003700a9000dc020c003701ed000dc023c00370557000dc079c03c9) (ReplayFast.packedGroup 4 0x6e0016001b82798006e0006001b82658006e09b6001b82688006e0bae001b826c8006e000a001b80068006e0a06001b826b8006e09f6001b80af8006e09ea001b829f8006e092e001b82f68006e09aa001b800d800a6094e00298076800a6020200298097800a609de00298272800a601fe00298130800a602aa00298087800a6021a002980c0800a602da002980b7800a6029600298255800a6025a00298256800a609be0029800b800a600620029827b800a6065e002982c6800a60bee002983bc81c020037000b000dc13cc00370003000dc132c003704db000dc1344003705d7000dc136400370005000dc003400370503000dc135c003704fb000dc057c003704f5000dc1754003705d3000dc199400370117000dc06040037001b0014c04cc005306a90014c052c005304e50014c0a6c005306a70014c0d64005304ef0014c127c005300130014c06940151001b827a8006e0cca001b81088006e0302001b80058006e09e6001b80018006e0996001b826d8006e09a2001b82eb8006e09b2001b80028006e001a001b82818006e09ae001b827d8006e02be001b824b8006e09be001b800d800a60b1a002982ca800a60b6600298272800a602aa002983d3800a602da002980b7800a6092200298164800a6024a00298256800a6040200298380800a6052a002980e1800a604fa04f0800dc002c003704cb000dc136c003704d1000dc175c003704d9000dc137c0037))
def a20 : List (Nat × Nat) := [(2,0x3cc1900c004f0200090020), (6,0x2000ff079833c17609f), (8,0xf304f027013608a), (10,0xfc07983c01c00c80600200090020), (11,0x14107983c41c00c806002f817808003e8120040010), (13,0x1e60f1070032018008003e8120060020), (24,0x4001e20ec068033c15e091)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12d0003c0404000f04a7033340006000a000180058000609960001826d8000609a2000182eb8000609b20001827a8000600060001827980006002a0001800d80006078a000180008001e0946000780038004e017e001380638004e09de001382768004e06e6001382118004e04c20013818480c92000f03eb0003c12cc000f000b0003c132c000f04db0003c17b4000f04d50003c170c000f05bf0003c137c000f02d10003c0164000f04070003c0154000f04af0003c0eac07bd0001800d80006002a0001827a800060a020001829f80006000a0001801480006001600018279800060006000182658000609b600018268800060bae0001826c80006001a00018281800060baa000182e88000601fe000180878000602260001808a80006006a0001800380006094e000180748000601da000180808000609e200018277800060026000182c6800060b62000181a4800060696000182768000604fa0001824e8000605de000182718000609d6000180008007e0a26008a8009c13940027000b0009c13cc002705d50009c174c0027035d0009c04f40027049f0009c0c240027051f0009c054409d9000780018001e0016000782658001e09b6000782688001e0bae0007826c8001e000a0007827a8001e0a020007829f8001e002a0007800d8001e00520007807f8001e021e0007801a8001e0916000781088001e022e0007808a8001e021a000780858001e09e6000780068001e0a060007826b8001e0072000782d98001e0b62000782728001e09da000780038004e00760013804b8004e06e6001381b78004e09de001382788004e0026001f80d28007e0386001f800f800f602460200801dc002c007704f3001dc16cc007704e5001dc1634007705d1001dc173c007704ff001dc1c040077043d001dc12b4007703d3001dc1034007704e3001dc1e0c007700010275400e6000600398005800e609960039826d800e609a2003982eb800e609b200398002800e609ea00398280800e60a7e0039800a800e6003600398014800e601fe00398087800e6006a0039808b800e609e600398006800e60a060039826b800e60baa003982e9800e60072003b81b9800ee054a003b8277800ee06b2003b8009800ee034a003b824f802a200730003001cc002c007304cb001cc136c007304d1001cc175c007304d9001cc0014007304f5001cc14040073053f001cc00540073001b001cc043c00730035001cc084400730117001cc0454007303c5001cc0fac007304b3001cc00a4007304f3001cc003400730503001cc135c00730101001cc05c4007304e5001cc13fc007300f5001cc1444007304e3001cc0b34007303d30202400d6078a003581f5800d609660035824b800d6001600358265800d609b6003582f6800d609aa00358279800d60b86003582df800d609be0035812c800d605a200358203800d601260035805d800d6080a00358257800d60f02003581ef800d6075600358152800d60f6e0035813a800d6057a0035819d800d60906003582bb800d605160238800dc002c003704cb000dc136c003704d1000dc175c003704d9000dc001400370015000dc0fac003704f5000dc14040037053f000dc00a4003704f3000dc000c0037000d000dc140c003704d7000dc1754003705d3000dc13f4003700b3000dc03fc003701bd000dc005c003704df000dc1e5400370193000dc13b4003705b1000dc006c006b04a7001ac03b4006b035d001ac0c2409dd001b80058006e09e6001b827e8006e0a02001b80018006e09ea001b80598006e0996001b826d8006e09a2001b82eb8006e09b2001b80028006e002a001b81f58006e0a7e001b80148006e01fe001b80de8006e09ae001b800b8006e09be001b83ca8006e0326001b82768006e0b62001b808b8006e001a001b82818006e033e001b82ea8006e0ba6001b800d800d606e600358152800d609de003581ac800d600260035824f802a20037000b000dc13cc003704fd000dc140400370003000dc13d4003700b3000dc132c003704db000dc1344003705d7000dc136400370005000dc0054003703eb000dc14fc00370029000dc03fc003701bd000dc135c00370017000dc137c00370795000dc064c003704ed000dc16c400370117000dc003400370503000dc0404003700e1000dc1394003702cd000dc03d40037051102714005e07d6001782598005e0006001780058005e09960017826d8005e0bda0017826a8005e04b2001781e38005e05a2001782038005e0f0a0404800ac1404002b000b000ac13cc002b0003000ac132c002b04db000ac1344002b05d7000ac1364002b0005000ac0034002b0503000ac13d4002b0015000bc006c002f04a3000bc005c006b04a7001ac03a4006b00ed001ac13c4006b04ef001ac108c006b0261001ac1a6c006b0325001ac0bbc006b0309001ac13ac006b00c502764005e00360017827d8005e09ea0017829f8005e000a001780148005e0016001782798005e0006001782658005e09b6001782688005e0bae0017826c8005e001a001782818005e09ae001780818005e03020017800b800d602960035805f800d609ca00358277800d606e60100800bc13d4002f053f000bc0014002f0029000bc040c002f001b000bc128c002f000b000bc13cc002f0003000bc132c002f04db000bc1344002f05d7000bc1364002f000d000bc125c002f04d7000bc17b4002f04d5000bc137c002f0017001ac1634006b05b3001ac16c4006b04e5001ac13b4006b07a7001ac0314006b02c9001ac13ac006b023703bd400a6001600298279800a6094a00298292800a60ea6002981b7813c2002f001b000bc002c002f04f3000bc000c002f04cb000bc136c002f04d1000bc175c002f04d9000bc0014002f000d000bc140c002f04d7000bc13ec002f015f000bc13d4002f05d1000bc173c002f0211000bc005c005303730014c0dbc005304ef0014c13c4005301a50014c02e4005302010014c13ac005301c30014c13fc0053040d0014c16ac0879) (ReplayFast.packedGroup 3 0x782da8001e0d8a0007827b8001e0ba6000782e78001e0c220007825b8001e0c1e000782578001e09ea000780028001e0052000782658001e09b6000782688001e0bae0007826c8001e001a000782818001e092e0007826b8001e0bda0007826a8001e000e000981f5800260e4a00098272800260a7a0009807f80026021e000980de8002603aa000983c58002609be000983ca800260012001381e28004e0f6200408003c0004000f04c10003c000c000f000b0003c13cc000f05b50003c1b14000f04f70003c174c000f05cf0003c183c000f04af0003c132c000f04db0003c1344000f05d70003c1364000f00050003c0034000f05030003c135c000f04f50003c13ec000f07a50003c057c000f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x30004c002c001304f30004c16d4001306c50004c13dc001305d30004c173c0013060f0004c12bc001304cb0004c136c001304d10004c175c001304d90004c00140013000d0004c140c001304d70004c13ec001307a50004c057c0013012d0004c04040013061d0004c129c0013018100074001e0002000782608001e0006000780058001e09e6) (ReplayFast.packedGroup 0 0x1300010004c13040013))))
def a21 : List (Nat × Nat) := [(0,0x3f01e60c80600200090020), (3,0x3cc1900c00400120060020), (4,0x3cc1c00c80600200090020), (11,0xa083f01e60e1067832013e09104001c4090041), (20,0x1e60c804f8120082039)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x580028004e070a001381b28004e06be001381b08004e0a06001382788004e09de001380b18004e0a4a001380848004e0222001380c08004e03f2001381088004e0026001582728005602aa001580b68005602de0015825580056095a00158388800560ac6001580e18005603d60015810080056096e0015825c810da002700010009c137c0027033d0009c139c0027000b0009c13cc002705af0009c000c002704cb0009c136c002705ed0009c1354002704950009c1ca4002706fd0009c124c0027004f0009c1224002700190009c09c4002703c9027c4001e09be000780008001e0006000780058001e09e60007827e8001e000e001380048004e094e001380058004e09960013826d8004e099e001382eb8004e09ae001382738004e0002001382798004e0006001380048004e06c2001382778004e0032001381b28004e0a060013827d8004e0262001380b08004e0a02001382d78004e0026001582728005602aa001580b68005602f2001580be80056009e00158249803ca0027000b0009c132c002704db0009c133c002705d70009c135c002704e70009c0004002704f30009c000c002700090009c0d84002704ef0009c00640027035f0009c13c4002703650009c13ec002701310009c0584002705af0009c17b4002704d50009c1c9c002702db0009c1ca40027015d0009c13fc002704930036400260b5e000982ea800260ba6000981ad8002606ba0009803d800260b020009816d80026019a039c8003c139c000f000b0003c13cc000f00010003c16bc000f05d50003c174c000f00070004c129c001300e70004c0d6c0013035d0004c160401a9000782808001e0a7e000780008001e0c8e0007827e8001e09be0007827d8001e09ce000780058001e09e6000782d78001e0006000782658001e09b6000782f68001e09aa000782e58001e0b86000782e08001e0b8a000782e48001e0b9a000780028001e070a000781b28001e06be000781c08001e06c2000782818001e09e2000782778001e02c6000782928001e0342000781f78001e0212000782148001e0422000780828001e0402000782448001e0032000780e18001e09f2000783478001e0f12000781e18001e0c56014e8002c1404000b053f0002c137c000b04e70002c002c000b04f30002c0004000b05af0002c000c000b04cb0002c136c000b05ed0002c1354000b05d50002c174c000b05c30002c16fc000b035b0002c0d74000b007b0002c124c000b05810002c1254000b02db0002c1ca4000b00d50002c0334000b05250002c0e8c000b01090002c1644000b05a50002c0444000b02ab0002c138c000b04af0002c0f94000b00270011400060006000180058000609e6000182e9800060b9e000182688000609ea00018002800060002000782608001e0c2200078003800260012001380078004e018e001380698004e09da0013820a813f2001f04b30007c002c001f04cb0007c136c001f05d70007c1364001f04df0007c0f1c01f9) (ReplayFast.packedGroup 3 0x582658001609b6000582f68001609aa0005826f80016000e0005819e80016000a00158267800560012001582eb80056094e001581b28005606be001581b08005609ae0015826c800560a06001582788005609de001580b0800560032001581e480056002600158272800560a8a001580aa80056002a001b82718006e0b4a001b816f80e62002b04e5000ac139c002b0027000ac1944002b004d000ac124c002b00b100794004e05b60013839480152000b00070002c139c000b00010002c000c000b00050009c03bc002700eb0009c140c002706c70277400160a020005829f800160002000583238001609be0005800380016067a0005825d8001609f600058273800160006000580058001609e6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x15829280056021200158088800560302001580038005602c6001583118005602d60015824780056004e001582568005609c6001582d28005605ae001582c280a52000f05d30003c1744000f05c30003c1704000f05030003c1bcc000f04470003c12c407e10005827d800160a020005827380016001600058279800160002000582d7800160006) (ReplayFast.packedGroup 1 0x15827d8005609ce001580058005609e600158000800560b5e00158001800560baa001582e98005606b60015803d8005609260015814e8005601aa))))
def a22 : List (Nat × Nat) := [(0,0x1e60c80600200090020), (2,0x1f80f3070032013c08002400c0040010), (3,0x8003cc1c00c805f02780fc048), (4,0x100079830417c0bb04f024408003a), (7,0x1c008003f41e60e1064027c090010), (9,0x1e60d0067832018a0c10580274122010), (10,0xf3070032017c09e040014009004101f00f0060020)]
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
theorem routePg0 : ∀ i : Fin 57, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<992 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<57) : outRef i%2≠0 → outRef i/2<992 ∧ newAt (outRef i/2)=i := by
  have h := routePg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<57 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<57 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<57 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<57 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<57 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<57 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<57 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<57 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<57 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<57 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<57 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<57 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<57 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<57 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<57 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 32, newAt (960+i.val)<57 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<992) : newAt i<57 → wantedMask (newAt i)=get4 s23 i := by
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
        · have h := newPg15 ⟨i-960,by omega⟩
          rw [show 960+(i-960)=i by omega] at h
          exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg0 : ∀ i : Fin 57, outRef (0+i.val)%2=0 → outRef (0+i.val)/2<6136 ∧ wantedMask (0+i.val)=rootMask (outRef (0+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldEq (i : Nat) (hi : i<57) : outRef i%2=0 → outRef i/2<6136 ∧ wantedMask i=rootMask (outRef i/2) := by
  have h := oldPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.H1 := by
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
