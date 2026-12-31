import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2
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
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x59ed664591c20c085420f083823f1454244145c23d090166359181b512ac1c607c81f513646931a501941a3410a127c0ad14640e514340e203f81ad04201e804c023209180da062423408cc0d60614080079407d01f018005f417c000c004001413a04d407601cc0d303440d003380cd else 0x5a3567f13b49a814989d7147ccac148c9d40ec0a700ea03ab29b16bf5aa168c59f9667592821d0888220087c24c093c9cd092424a2aad6a75a2d67d5999649072400007401cd07e899a2ab419e2aa419c2a9968a59f1665592011825e014d27180b003bc9d103b89c803ac9c70e6063d) else (if page < 3 then 0x423d7225874f49221088622048882208f091cc07981e685dc194c6553b506571944e8c0cb03b80ef43b63b396d0089c22a08a4f843bd0f7d3de8e803bc16193b4815539e8e790540e7802600943948e5021e486e21c96d95b316c15aa968e5a0166919ac67119b869e2ad56cb5b016a9 else 0x3ff90005cdcfdc32eccbd32e8cbc32f96e65b496c75abd6945a1966e5948bfe2fdcbfd2fe8bf83ee10a23ee4fb5428cfb743150a1434cf532fa0be52fa8be62fb0be72fb4be94248beb42d10c63c4cafe2bfcb582d510812d590b24294a7d29f0a823b78a7f29f8eda41f8a812a00edc)) else (if page < 6 then (if page < 5 then 0x43ed0fc43f574c5d2d6e95b856d55b296b25a5d6893654d91363cd8e363103740e103a435103940ed0d540f10d65d297475ba16d45b256b15a5968835e4d7635ccd74408502240990c95ce1005355cd59356cd583568d5c5d196e75b7d6d35b216b05a5568759bccd83358cd1334ccd2 else 0x51612f952052fd4bdcb372d00b3c2ce4b3a2a74a6129a0a632994a6450ed42650f11f322f08c04b99263189062618b46284d3d2234d9934a1415367479c4cd4bc03760ddc37b486d210484d27849dc22d495528446b124c05a522a487521948611a146811d447400b90184dd53748dcf) else (if page < 7 then 0x55e50ac518145f519545d518945e579157155ccff44e6139a4e5539c4e58fdd4c353074c2d56b55095863db0f703dbd2cf55d4f2d3cc526f49b555b5568ebc3afd1fd47f153847e552d399d1c439b51c347015183804e0c3818e034fe139e359535f3260ca33274cc333194aa30052fa else (if page < 8 then 0x98c20a06a015a03e809b46251864615184542d50c5439602543550f580d510581160d45f517c45ed17a45e516b45a516745a14e453994e957014e553a14ea57e113b44e913944e15b558214c653294c553254cb445d0f843c50f443cd0f2432d58c57d54895219577522157b521d57a else 0x10b048c1d2c40c18143fb0d503530d483580d443500d1c3320be42ea0b643570b1829e0a2435509c8cb05448e45463918345bd14844fd1274475113440d0d743290b842a5096421d03d409d014400cfd93ee8f473bf4edf3a2cc393094b592ae8a8327709a4238065914b04e312743c0)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0x2581054257d050257904c411895d3a94ddc24fcc792eb891f2c6091229289041d287491d2074d1d1c7461cf07271c6c6f01b8474c1b00604180c601181c5fe17f45cd1690595160c60615c0543415848b414c48a413c489412c48d411448811f8ea411c0dd9119cc772eb44472c5c43a else 0x41250514121044410d042411d0403d3cf4e3d34f523d30f4b3a8cea23a84ea03a7ce963760dd73758ddd3750dd33710db131d8c7a31c8c543124bac2eacba92ebcba72e98b992e1cb7b2d80b162c54b142c64b132c48b092bd0ae82b40ac12924a482918a4b2910a4328e8a252795057) else (if page < 12 then 0x3f944853f44ee8058c16539d405a016c7902d2464f32b464c29d44e2268c4db33984dd2678c38137099d30d4c33267008e266008d265892624288fc23ec4da021c4d502184d311384020fbc3ee03480cf020807801b819903a80e1035408501ed7a95e917a0414904e41350584129055 else (if page < 13 then 0x53813474d714354d5535850c54b952d542e50a91bc50a14144d411b44965256477525c4764fd43f5d0853f59084446cc374435108441cefc2ae10b53be90b32769093276508e39909a141f4965424507c3be500f3be100d402ce8714a8fe73f884e13f4ce5f3f38493121d0121218fea else 0x2ced5454d20bd50dfc07115ec5fc17fc600180857a06d0ba529144ea2feca42291cba82ea8a6045c00ba06d91632698d90335515c3634bf4374115f3648cd41738ec04b8118f2fc8a8456855a4568d5e1582560651e95f2512d44d54f95e554a54114ed53b454f137c4c5d5a952114e1))) else (if page < 16 then (if page < 15 then 0x5e497915e3d78d5e3178a5e217875e197855dfd77e5df406000a84ad18ec49e2fcc867335cd4f02983c1333c3c2334021335dcb3f027409e2cf4cb74831410502d4e745dc9a74c5866f04140df03f4e0530911ff456d578299c4ae13a0f4a1e3c66122ac8aa08404af043d0f702d897d else 0x2a3c9af26044c613044b912e04b713084b612d04b505c817105c016f03000672f4cbd22d04a6a29a48f923e08f723d900441a506841a8fda3eecfe11df477c422508d41e50784020fcb3f282640fb03eb0fb50fa42bc03505a11063840dcd53794bc329d7ae5e7979c5e6d7995e5d795) else (if page < 17 then 0x2ab8be4376803a07008ba047003b503d19900e119600c115d3e4cc78466cca93338ccd25d878549d52f401343d200408f523d08f223c08ef23b88ed23b08eb23a08e3238800e0fa43e40f883e10f803da0f8c00b009c02600900230084020007c01e007401c005c0140048011006ca91 else (if page < 18 then 0x1c0a4090c864027caca029c00d02a42310aa00a504182120aa40080c4431207141c107101c300d00321c2403306bc1ac21d886c21e934921ed20d503520b06a41c221c52a312844e4128052d129519a1e10781219865e1e1865c1974d535024d54471c39e47bc02b49cc03922004e7 else 0x17b1)))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 1 then 0x119a058c01482af02fe02b418b81cb016a01dc0468023026a003c04e8071006e021c00c804704a6015408f80d90222090c040821b02b20b04035806711ea01244698021032e069c005801f00960a6400a806900ea24040ea8913120607041a0809b004e029c0588063021604e40fa826f0292005c00d802f else (if page < 2 then 0x3da02ec08781af0152027c167806f000a00ec026806d00ba0b7405e80b70126057c0f480f10586040c05c803906a2044c0848137002602cc061890f023a003400e81fd005a02940ab82ff121a084c47f8247048207fc0f1831b0466032405f8051023223ec008814b025e067c02b816b039a23f4048813b else 0x91f03a2241c48b83650082014c113826303020c1c06781f7045e05940b3800903a6023c0398265010602bc1858131035609740aa82e702da09340d2890b04b6070c47782570066016c01f822d039202241008909058a061412f802b000e00d40008003007a04b4012807b02b60b540628059))
  (v >>> (15*(i%64))) &&& 32767
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x2f40bd02100bd00d801302a403001e0074008401400800bd00200bd02f40730258080011402a02d804c02f4075005c01e00b00bd02f40b7025408701d806800bc08a025c0bd000005b023003d002c08500d001c006005d000402d0008015018c04900c805e00640ac022c0770220089 else 0x2f40bd02f40bd02f40bd02f406c02f40bd02f40bd02f40bd02f40bd02f40bd02f402802f40bd02f40bd02c40bd02f404e02f408101840bd013407101f806901c00370188009029803a02f407b002805a02f40bd01e803100300bd02f40bd01bc04102a803502f409200b80bd029c025) else (if page < 3 then 0xec0bd02f40bd02f40bd02f40bd02f409f01100bd02b40ae00f80bd01b80bd020c02301640a102f40bd02f40bd012000302f40bd02f40bd02f40bd0100006019003302f40a4011c08602f40bd02f40bd02f40bd00a405f02f404b02f40bd019802701f40bd001c06502f40bd01a80bd else 0x14805c02f40bd02c000502f40bd02f407f02f406d02f40bd01440bd02f40bd02f40bd02f401102ac0bb02f404300e009302f40bd026800e02f40bd02f40bd02f40bd02f40bd01f00bd028c0bd006809d02f40bd01180bd02f40bd006c0bd02f40bd02f40bd02f40bd02f408e02f40b3)) else (if page < 6 then (if page < 5 then 0x2f40bd02f40bd02f40bd02f40bd00100bd02f40bd02f40a802d00bd02340a2026c0bd02600bd00ac0bd02f409e02f40bd01500bd009805302f40bd02f40bd02f40bd013c0bd02bc09402f40bd02d40bd02f40bd02f40bd00900bd02f40bd01580bd02f40bd02f40bd02f40bd02f4091 else 0x1600bd02f40bd02f40bd02f40bd02f40bd02f40bd02800bd02f40bd02f407202f40bd02f408202f40bd01e40bd02f40bd02f408f01ac02202f40bd02f40bd02f40bd02f40bd00f00bd02f40bd02f40bd02f40bd02f40bd02f401602f40bd02f40bd02f40bd02f40bd02f40bd02f40bd) else (if page < 7 then 0x2f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40b802f40bd02f40bd02f40bd02f40bd02f406702f40bd02f40bd02f40bd02f400d02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd01400bd00e40bd02f40bd02f40bd02940bd02c80bd02f40bd else (if page < 8 then 0x2f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd else 0x2f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0x2f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd else 0x2f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd) else (if page < 12 then 0x2f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd else (if page < 13 then 0x2f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd else 0x2f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd))) else (if page < 16 then (if page < 15 then 0x2f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd else 0x2f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd) else (if page < 17 then 0x2f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd else (if page < 18 then 0x15404201280bd02f401f02f40bd02640bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd00740bd02f403f02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd else 0x2f40bd02f00bd02f40bd02e40bd00400bd0180057027009002e80bd003c012)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0x11f08ec7c2331f088c7813c03e010007c03401600747813c05e01f008003e01a00747813c05e01f008003e01600747813c05e01f007c0340160075f00f805c01f7c03e01b00bdf010807c01f7c04201f00bc201f00b803e100f806c01f1d08cc742231c04e00f004001d00d00500191c04e017007802000e80680291c04e017007802000e80680197403a015006dd010807401b7404201d00afe03b00f806ed80ec03e01bec03e01b005f601f00e806e3009801c008003201600a00223009802c00e004001900b00522c09602b00d8030017009001ab80dc03e017dc03e017003ee01f00c805fe01900b801e20090018008002200e00600222009002800c004001100700322009002800c004001100700228808402200da20110068026100f804401f3c05e01f007de01f007801ef00f803c0173c03e011007de01f008803fe011007801fe011007802ed00e803400b6807402200db402200d002f402200d002da01d006802ed0088034017d008803401708044012003001000480180090804401200500100048018009080440120050018004801800924052011004d20190088026900c802400b4804401200592029004801e48064012007a4032009003c9008802400f48044012007,0xe490e330e1d0e070da30d3f0cdb0c770c490c1b0bed0bbf0b920b650b4f0b390ad50a710a0d09df09b109830956092808fb08ce086a080607a207740747071a06ee068a062605c2059405660539050b04de04b104830456042a03fe03d103a40377034b031e02f102c5026101fd0199016b013e011100e400b60088005b002d0000) else (0x26e11f9b84766c07601f00e006e032013005a6c0b603b00f8070037019009adc0ee03700bdb81dc06e027b701b809c02f6e07701c80dedc07203700bdb80e406e027e20310178047880c405e029c405e029008e202f0168047101780b40532f096cbc2532f08fcbc23b2f08ccbc2232e05700f806002f015009801d2e05701b807c03001780a801d2e05701b807c030017809801d2e05701b807c02f015009801dbc05e027007ef01780ac01fbc05e02b013de02b013803f1017809c01fbc06202f015cb42532d08fcb423b2d08ccb42232c05600f006002d01500900192c05601b007803001680a80492c05601b007803001680a80192c05601b00780300168090019b405a025006ed01680ac04bac07602f015f602f015802f580ec05a02bec05a02b005f602f01680ae5211f94847652119948446500a801c00c00520260120022500a803400e00600290130093480a404e009c405e029013c9814c06601700a004e02200367017809c00f9c06e02f013ee02f013801f380bc052027bc052027003ee02f014809e100f80740230807c03a019,0xc9e0c880c720c0e0baa0b7b0b4c0b1d0aee0abf0a900a620a340a0709da09ad09970981096b0955093f092908c5086107fd0799076b073d070f06e206b506870671065b0645062f061905b5055104ed0489045b042d03ff03d203a40377034a0334031e030802f2028e022a01fc01cf016b013d010f00e200b40087005a002d0000)) else (if page < 3 then (0x3c81c40d2067af8546be109af03780fc06002f81680ac04efe05f027807ff817c0ae01fbe057027807ff817c0b601fbe05b027807eb80dc03e01800ba05a02a0132b80dc03001740b40540260073e81740aa01dfa05d02d8076b00d803001640ac0540240063c8164092019f205902a8067c81640aa049f205902b8066c815c092019a803400e00600288138098048a803400c00510270130090010e205102480478814409e011a204f02480478814409e049a784be9c0ce037014009e04a023003a9c0ce03701780a004f025003a9c0ce03701780a004f023003b3c0de05f027ef02f813c0979e06f028813f3c0be051027ef028813c08f7c0a204f025d2c213c40d2051024d9024811c013a40a2049023d9028812408f2408e045004e7027812408f940aa045002e2812408a005c5032812408b8a0550248117f80fc07601ffc07602f00ffe03b01b807e761379d84be7612d9d84a67611f9d8476761199d02e807c03c01d80c805401a9d02e80f403e01e00ec06401a9d02e80f403e01e00ec05401abb03d80ec0377607b01d80ae6e12f9b84b66e129,0xcbe0c900c7a0c640c000bd20ba40b760b480b1a0ab60a520a2409f6099209640936090808da08ac084807e407b60788075a072c071606b2064e05ea05bb058d055e052f050104d304bd048f04610433040503d703a9037b034c031d02ee02c0029302660250023a0224020e01f801e201cc0168010400a000710042002c00160000) else (0xf20770348167c81dc0ea059bb857eec0f603f01e00ee072033015bf81dc0ae037fe07703380dfc81dc0ae037f207703380dff81e40ee037b884eee212fb884b6e2129b8847ee211db88466e2111b803c010007103701b00d0030b803c00e206e03601a00a0030b803c010007103701b00a0030b803c010007103701a00a0030b803c010007103601a00a00308103881b40a30207103681a6040e206f028f103781a40a30207103781a7881bc0da0518103881bc0dbc40de06d034c081fc0e206fb703b80fc07003781a80cc04efe06f02780bf7819c09e02ffe06f03380bf781ac09e02ffe06f03580bf881bc09e02ffe07103780bf881bc0ce02ffe071037819f881bc0d602ffe07103781ae040fa071036db01d807c03801b40d40640265b01d807003681a80c804c0165b01d807c03681a80c804c0167d03881b405bc40da065016fd03881b40cbc40da06b016fd03881b40d70207903881a7c81a4092029e206902480a7c81c40d2029f20710348127c81a40ca029e206903280a7881a40ca049f20710348197c81a40ce029e206903380a7881a40ce049,0xccc0c9e0c700c5a0bf60bc80b9a0b6c0b3e0b100afa0ae40ace0ab80aa20a8c0a760a6009fc0998093408d0086c083d080e07df07b107820754072506f706c806640636060805da05ac057e0550052204f404c60498046a043b03d70373030f02e102b302850257022901fa01cc019e01700142011400e600b8008a005c002e0000))) else (if page < 6 then (if page < 5 then (0x8103e81e40e30207f03c81c6040fe07d038dfc2fb7f0bcdfc2777f09bdfc25f7f096dfc2537f08fdfc23b7e07f02000fe07a03b01b807d7e07f02000fe07a03b017807d7e07f02000fe07a037017807d7e07f02000fe076037017807d7e07f01fc0f4076037017807dfc0ee06f02fff03d81bc0bffc0f607702fff03d81dc0df0207f037817e040fe07702fc081fc0ee06f8103f81ec0bf0207f03d81befa179be85c6fa13bbe84befa12dbe84a6fa11fbe8476f80fc04001f40f407403600f2f80fc04001f40f407402e00f2f80fc03e81e80e806c02e00f2f80fc04001f40e806c02e00f3e81d40da05dfa07b0368176040fa07b02ec081f40f606dbd857ef40fa03f01f00f6072035016bd81ac0b603bfe07b02d80eff81ec0d603bfa07b02d80efe81ec0d603bfe07d03d80eef2171bc84eef2137bc84bef212dbc84a6f211fbc8476f2119bc03e010007903b01d00d0038bc03e010007903b01d00b0038bc03e00f207603a01a00b0038bc03e010007903b01a00b0038bc03e010007903a01a00b0038,0xc2c0bfd0bce0b9f0b890b730b5d0b470b310b1b0b050aef0ad90a750a1109ad094908e508b70889085b082d07fe07cf07a007710742072c0716070006ea06d406be06a80692062e05ca0566050204d404a604770448043203ce03a003720344031602e802ba02a4028e02780262024c02360220020a01f40190012c00c800640000) else (0x1e20c105882a7041620a9048f883041620adc105882b4123620ad0548246f01600ad055029011802cec05e02c015a0aa05200b3b01780b005682a811802cec05e02b41540a404600b3b01780b0056829011802cea05d02b81560a204500aae01600a90530290110028e805c02c01520a605200a3a01700a90530290110028e805c02c01520a604400a3a01700b00548290110028e905882a414fd20a905382979c16e0a9053db82a414e087e005082781380980480083801800a104f0270130020c10508264123b60bb04d822ee014009904b0250110018d805c026412c0940440063601700a004c8258110018d805c028013209404400636414209904ad0826412a089d9050826412f4209904b82575813c09804b824810c016d705b826412f6e09904b821f5013809804a8248108014c10588284123a00a004882381180880086802c012208e0460220021a00b0050024411c08c008688284122089a10488234113420910478226c412208f046d0824411e08dce057027811e08a043003b3c12208f045e682b412208dcd048823410b9a091046822f2815409a047023011600ac90548264113920a9048822724132091044d48264122089a9048822410b32091044821724132089043d48244112087c6053025811c088043801b10148094046022010a004c0040010207e03e01e00c0040c0040010207e03e01c00c0040c0040010207c03c01c00c0040,0x105510260ff70fc80f990f6a0f140ebe0e680e120dbc0d660d100cba0c640c0e0bb80b890b5a0b2b0afc0aa60a500a2109f2099c094608f0089a086b083c080d07de07880759072a06d406a5064f05f905a305740545051604e704b804620433040403d503a60350032102f202c3029402650236020701d80182012c00c800640000)) else (if page < 7 then (0x1e20ed0758337e81dc0ec075832815406af90748324153e20e906482a7e41e20e9054f483941920a9f90748394153d20e706482a7e41e20e9073fe83741aa0cdfd06e836c19bf00e006c83581a80c802c7c8364192099f906c8354133b20d50648267e41b20d704cec835c192099f606f03601ae0c604b015bc41a20cd048e88334192091d10678334123e20d106783374419e0cd064ff83bc1be0cfde068033c1940c6047013bb81bc0d0067832811c04eee06f034019e0c6047013b3c1960c7047fe83b41ba0cddc06803341940c40460133b01b80d0066832811804ceb066832c1179e0cd065822fac19e0cd065ed833c19a0cbd8068032418c0c40440123a01b00d00648310110048e7067831c10fae0cf063821f9c1ae0cf063e7832418e087d7067832418f9a0c504281179419a0c5042ea833418a045d5066831410b9a0c906282175419a0c9062e082f81780b805802800810006082f81780b80580102000c105f02f01700a00204001820be05c02c01400408083041620a1fa05f02f01760b2055026bec1760ab01dfb02f81700b7059029812d7c0b805b82c814c09601b7b02f81700b7059029806dec0be05c02dc16409601b7b82dc12e037f705b829c06f010788304163e00b105702b01500900187882c4152091,0xed10ea20e4c0e1d0dee0dbf0d900d610d320d030cd40ca50c4f0c200bf10bc20b930b640b0e0adf0ab00a810a520a2309f4099e094808f208c30894083e07e807b9078a075b072c06d606800651062205f305c4059505660537050804d904aa047b042503ce0377032002f0029a026b021501bf0169011300e400b50085002f0000) else (if page < 8 then (0x23c01f1a00d8b005c480261c00f0a0058083f81f80f807803801010107f03f01e00e00600202020fe07c03c01c00c00404041f80f807803801800808083e41e20c18083f41e20c18083f41f20c18083f41f20f18083fc1e20c18083fc1f20c18083fc1f20f18083fc1fa0c18083fc1fa0f18083fc1fa0f98003fc1f40f607702f80fd0007f83e81ec0de05f01fa000ff07d03b81bc0be03f4001fe0f6077037817c07eff07d03d81dc0de05f01fa000fd07d03d01d80bc03e4001fa0fa076037017807cfd07d03d01d80dc05e01f2000fd07a03b01b80bc03e7d83ac1b60bbff07d836c177fe0fb07582effc1f60eb06dfe83ec1b60bbfd07d83ac177fe0fd07d82effc1fa0fb075c001f20f607a03a01700788003e41ec0f406c02e00f10007c83d81d00d805c01e2000f907a03a01b00b803c7c83dc1d20d98083e41ee0f5ff07b835c16ffe0f707382dfe41ee0d705bfc83dc1ce0b7ff07c83dc16ff80f807a83c81c80d403a4001e20ee07603a01a0070f107703b01d00d005801c2000f107703b01a00b00384001e20ee07403401600708003c41d80e806802c00e1e00ef075039819c0ae0377f83c41de0cfff07883bc1d7fa0ed06682b7b41ca0cd056fe83b41ca0cdf1076833415bfa0f10768337b41d60cd056fe83b41d60cd,0xeea0ed50ec00eab0e960e810e6c0e150dbe0d670d100ce00cb00c800c500c200bf00bc00b900b600b300ad90a820a2b09d4097e092708d0087a082307f407c5079607670738070906da06ab065405fd05a6054f052004f004c1049204630434040503af0358030202ab025401fd01a701780149011a00eb00bc008d005e002f0000) else (0x380150060014004f80146060009f0027012606000e7002700c001c009f0026012606000c7002600c0018009ff038012007e0300043f01c009003e0180021f00e004801e00c0010f307002400c0010e004801cc0c0010f007002400e00600087003381200600270043801900900300120021c00ae048018005c010e005602400c002c0087002a01200600140043801460900300043801200600118043801380900300070021c00980480180030010e004982400c0010e00480180026010c505d82dc08a03b01bf14189c5022404103fe07ffd03efd81efe40f3ee077f503af981cfc40e3de06fed036f581afa40d3ce067e5032ef817f740bbb605bd902cea8157440a39a04dcb025e481271c08f66033b1018d680b6ac05752029a7013d2809684043320199700bca80564c02722011,0x97a093e090f08d30897085b081f07d6078d0744070806cc0683063a05f105a8055f051604da049e0455040c03d00394034b0335031f030902f402df02ca02b502a0028b02760261024c02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000))))) else (if page < 14 then (if page < 11 then (if page < 10 then (0x7f03800fc060011fe038014607c0307e03800f8060011fc03801460780307c03800f0060011f0028c0e6060f0070028c0e0060f007001c00c0023e0064028c0c0048e0060028c0c0040e00600180080023e005b028c0c0036e0057028c0c002ee0057018005c023e0056028c0c002ce00560180058023e0054028c0c0028e00540180050023fe07002700fc06000e7e038013807c0300073e01c009c03c0180039e60e004e0180039c009c0398180039e00e004e01c00c001ce006702700c004e00e70032013806002400738018009c0300100039c00ae04e018005c01ce005602700c002c00e70028c13806000e7002700c002300e7f038013007e0300063f01c009803e0180031f00e004c01e00c0018f307002600c0018e004c01cc0c0018f007002600e006000c70030013006002000638015c09803000b8031c00ac04c0180058018e005402600c002800c70028c13006000c7002600c002300c70027013006000e0063f81c009303f0183f81c007e030004ff01c009303e0183f01c007c030004fe01c009303c0183e01c0078030004f801260730307983800c0013f0070024c0e0060f007001c00c0013e0067018009c013e0064024c0c0048e00640180090013e0060024c0c0040e00600180080013e005b024c0c0036e0057024c0c002ee0057018005c013e0056024c0c002ce00560180058013,0xfc30f870f4b0f0f0ed30e970e680e2c0df00db40d780d3c0d000cc40c880c4c0c100bd40b980b4f0b060abd0a810a4509fc09b3096a092108d8088f0853081707ce0785073c070006c4067b063205e905a00557051b04df0496045a041e03e203a6036a032e02ff02d002940258021c01e001a40168012c00f000b40078003c0000) else (0x3f01c007c0398183e01e60e003c0183e01c00780398183f81e00e003f01c00c1f80f007001f00e0060f807803800f00700307983c01c00700307803800e60700307f038019c07e030013bf01c00ce03e018009df00e006701e00c004ef307003380c004ee006701cc0c004ef007003380e00600277f038019007e0300123f01c00c803e0180091f00e006401e00c0048e006401cc0c0048f007003200e00600247003381900600270123f81c00c003f0180081f80e006001f00c0040f807003000f00600207983801800600207003000e606002078038018007003001038019c0c00300138081c00c80600180090040fe07002d80fc06001b79838016c06001b78038016c07003000db801900b6030012006dc00c005b0180080036fe07002b80fc0600177e038015c07c03000bbe01c00ae03c018005de60e0057018005dc00ae039818005de00e005701c00c002ee006702b80c004e01770032015c06002400bb801800ae030010005dc00b6057018006c02efe07002b00fc0600167e038015807c03000b3e01c00ac03c0180059e60e00560180059c00ac0398180059e00e005601c00c002ce006702b00c004e01670032015806002400b3801800ac0300100059c00b6056018006c02ce005702b00c002e0167f038015007e03000a3f01c00a803e0180051f00e005401e00c0028f307002a00c0028e005401cc0c0028f007002a00e006001470033815006002700a3801900a80300120051c00ac0540180058028fe070028c0fc060,0x1156111a10de10a2105910100fc70f8b0f4f0f060ebd0e740e380dfc0db30d6a0d210cd80c9c0c530c0a0bc10b780b2f0af30ab70a6e0a2509dc09930957090e08c5087c083307ea07a10765072906e00697064e060505bc0573052a04e104a50469042003d7038e034502fc02b3026a022101d8019c0160011700ce0085003c0000)) else (if page < 12 then (0xb6057aa013b6055a503280d405a02701300974a065016809c04c025802a940ca035016809804b00551818c06602b0138090047a201900a804c02401140094406201500980480228013d01d8077d01d80b7c80e4033e4072037e406e019e406e029ea015ea0259402bd4073c80579012f5019e6015cc04bc80cfb01b80cf280b404b6809400b94052025a404a005b4052025cc0475808e7011ca023aa01d00af402a005aa01900ae402a005e806402b9804f6013b804ea0139c012007b802400f2803400b2802400ba009002c600b8c00f3003d801e6005b002f16381eec36cec2357ff03f01c007e03e0183f81f00e003f01e00c1f80f807001f00f0060fe07983800fc060fe07001f80e6060fc07983800f8060,0x8a0088c08780864080d07b6075f070806b1065a063a061a05f905d805b8059805840570055d054905360523050f04fc04e904d604b604950475045404340414040103ee03db03c803a703880367034803290316030402f202e002c002a10281026102430230021d020b01fa01e801d701bf01a7018f014600fd00b40078003c0000) else (if page < 13 then (0x6082f4177e80bc05c02c8148094f504afa82969412b7a095bd052de82ceec16e0b3e50568297941520a5a90528216b41520a5a7051ea826412b32095042d5823c1173608f045cb823c10f2608b8b043f50328157e81d40abf40ea065f207502af903a8197e81e40ebcc067ec0e7dc0e7d40e7ec0d604bde06b015fb03781af681ac097ec0da06bde067013f7037819f4819c04fbc0d2067da065022e90328097681a40cbac047ac0cf9c0cbec0b604bf605f02ddf02d812fd81740b77c0ba05bee057023df02b805fb817c0af7c0b2057ba05500af502e8156e815408b740b2055e6013b6013e605bae013e6057,0x76b0749070006eb06d606c106ac069706820660063e061c05fa05d805c305a1057f055d053b0519050404ef04ce04ad048c046b044a04290415040103ed03d903b80397037603550334031302f202d102b0028f026e024d02390225021101f001cf01ae018d016c014b012a010900e800c700a6008500640050003c002800140000) else (0x1d80c105682a411802ce28334193e80c105d82dc148094b802000e2068027812406002fd006682c01520a2050024812208e00860804401e009002f403601700b705802a413208801b80a00310106082600f00700300062020c104c01f80f006000c4041fe0c104c01e00c00188083fc18209803e0180031d00d805c02dc1520a004c822006e02800c5e01f00ec04001f00e805802800c80830415c078038018005d0106082a00f807803000a23c05e01f008003e01a00b5c010007103701a00a003080830415007803801800510106082a00fc07c03000a2020c105701f00f00600174041820ae03f01f00c002ef207502f816e0b205802a414c0a204b02200510007f83e81e40ee06a033c17c0b704901fb3c1920a604b023811008700347007802000e806802800c8003f41f40f407602ec0f92e03700f806002f015009afc07f03d01d80e206f02f00faf007903b01d00e205801c4001fe0fd07a03701780bb03e5f80fe07a03b01b80bc03eb801f40ea07103701740a003080838018007c03c01c00c00408003f41e80ec06e02ec0f97e04001fc0f407602f00faf008003c81d80d005801c7c83641920c00300100031d00d8066832418c08802454828013209604a02468812408a0430212e00f006782000e206c02f813c0612f07e02b010007d03d01b007803001680abd41ca0d5fd07a8357e41ea0d5f907a8397f41f20f5f7079f783ac157de0ed075f3831c14fde0e7053f7839c18fee0e9073f6839418be40ea0730390145be0db04dee836c137ee0d7063ef835c12fe40da06b0350125b60d7c105e82b7f417a0bb,0x1269122011fd11b4115010d31097100d0fb60f5f0f080eb10e270db80d610d0a0cb30c5c0c050bae0b570b000a6909de097b092408cd0876081207bb07570700069c063805e1058a053304dd0487043e04020391030602e402c202a0027e025c02470225020301e101bf019d017b0159011d00fb00d900b700950059004400220000)))) else (if page < 16 then (if page < 15 then (0x32f18df2e18d73718c71b17ef1a17e71817d6fd174efc1746fb173efa1736d315fed215f6d115eea9021000955010c08400300123809c02e00f007602000f80740291e04f017807c037010007c0340198c0260092038010006402c014b803c010007103601a009e030f3070032009003b010007ef00f804001e40ec07103280e2fc08003f81f40dc05e01f00ef901680ac02200e805402400a0035e02380f806e02000f807903b01c80c005a02b00f007002000e8068028012bc03e010007903b01740aa038bc01e40ec07203881800b405602400e003a01800a804af00f804001e40e805f02b80e25c11e05b82b80dc03e01b80c005e02000f806801d7c03f81f40f407902e00f3c419a0c105682a812202cac03f81f40e407102b00ec06002d011008003a01a00900300140068e01f40e405601e008804001d00d004801800a0037883341820ad05502300599e0b7027811406f700b00548298148088ff07903bc1c80cf0514001f20f607903a81b00a90514001fa0fa07c8370177fe0fd07703781820be05d81fa5c07103380f807603001780b404dfe0f206f835019e0929d01e807c03c01d80a80353c09001f00ec06002d010007c03a01600880380111801c00dc04001900a004400f5009001c00c0052026012008002200e0060022000c105f02f016e0a00206082f81780b804080c7401600a004882301110007f83f41ca0cd05e02ec0f9c50728336a01260288e02700fa05b01e00ec04001d00a47809e03e010007c034016af03780fc06002f81740ac04ebe02000fa07402d80f007601d8f01640ae03e010007c035fe0f9070030417c0bc04f02701300400104001c00c105f02f017009e04e02600800209e04e017007c03c01b808003e01d00d006401d1c04e01ec0b603c01000740291804c016004001900b0022000fd07883b81d00cf06681c28c06602b012008e0069601c40d803c01d80bc05a024,0x15e615ce15b6159e1586156e1556153e1526150e14f614de14c614ae1489144a13d91368130412a0124a11e61182111310200fbc0f0a0ea60e010daa0d540c7c0bd70b810b450afc0ab30a4f0a0509a2093108e8089107ed078906f2069b0652060905a50582056004ef0498043403d0037902ef026401cd0169011200ae00640000) else (0x9783a80f406e03601ac09402a9783980ec06e034019c08c0269483900e806c03401940880249783500e805c02c0154088014be81d007803801900900292f03a00f007003201200525a07401e00e006402400a4a40e803c01c00c8048014bf81d007803801900900291f03a00f007003201200523207401e00e006402400a4740e803c01c00c804801497822809402a00d003801800b96822809402a00d003801800b8f822809402a00d003801800b8e822809402a00d003801800b8f821808c02600b00380100078e821008802400a0030010005c6c5f905700bb1a17dc15c02ebf05cf05600b2fd1744150028bf05cf05400a2e916a4144022ba05a7051008ae71694144022b985a3051008b821b641c00da030016b8a1bac1c0060e086db0700183811bb41c0060dd46bf06d03580b4056db46af06b03500ac054db06c306b015ad415fc13801cb4c57d04e0073a01c541d40e6035019b961c5c1cc066e5c7050720193961c0c1c8064dd86c306d016b6d1ac41a8054db06af06a0152bf154c1240900090042bf1554124012af8553049004abd0248025d58e820f003875639683a80d55501140840050012a90228015d5c1e4072e28338081c50270103880bae202db88036eac72fd7c697d60689d5c687d2c66fd1065fd0c65d,0xedc0e780e140db00d4c0cf50c9e0c470bf00b990b420aeb0a940a3009cc0968090408a0083c080a07d807a607740742071006de06ac067a062e05fc05ca0598054c050004ce049c046a041e03ec03ba03880356032402f202a602740242021d01eb01b9017a01550130010d00ea00d400be00a80090007800600048003000180000)) else (if page < 17 then (0x3ab1cb419a0bc056829011803b01780afab1c0c1c806f032013c05fe40e0064030017c0ba05c0278138060020554042013c03e00f0025d02b007c03b01800b4054024010007403400ce0068030016009e04e024411c08c0104a015006801800a404c00897827812007202a014009e04901f00c004401f00e80680240110027903c41de0e4067828bc419e0cd054828814009204882127810007203881a00a804f02480ec06002f011008003e01a00900380099e0a2049024411e0848601300580100068028009fa0f9079838019a0c105d81f3880cf05d813fcc1c00be05c027813006001b7982701300950425e01f008003f81f40f204901c00def00f804001e40ec07402480e2f00f804001f40f207102c012407128054012407003001480980493a03f81f407c03c01d80bc05a01f00efe833415a0a304666830415a0a3048d201c80d406603200b00500250110013901a80cc06402d01580a80220097203501980c8022009002800c004bd81c80d4066032008aee07203501980c8022b681c80d4066032008abe07203501980c8022ae81c80d4066032008ab207203501980c8022a881c80d4066032008a9607203501980c8022a381c80d4066032008a4e07203501980c80228681c80d4066032008a1207203501980c8022e405a02b015004401200500180097b03901680ac05400957c0e405a02b01500255903901680ac0540095440e405a02b01500254b03901680ac05400949c0e405a02b01500255d03901680ac054009520190058028012808802400a003001302022009002800c004bd808802400a0030012de022009002800c004b6808802400a0030012be022009002800c004ae808802400a0030012b2022009002800c004a8808802400a003001296022009002800c004a3808802400a00300124e022009002800c0048b808802400a00300121a022009002800c00484808802400a00300128a022009002800c0049d83a80f406e03601ac09402a,0x1682160215a9151f14d3143c13bf1368128f124611d610f110a810510fee0fbe0f5b0f1f0eae0e4a0dd90d750cf70cbb0c7f0c020b930b240ada0a900a4609fc09b20968091e08d4088a084007f607ac073d06f306a9065f061505cb0581053704ba0470042603dc0392034802fe02b4026a022001d6018c014200f800ae00640000) else (if page < 18 then (0xbc04041f00e006082e013209404802200ec06001f00ec06e03001780b404c01f00d005c02000a0030012f215e07a03c81c00cd06482f01700ac04c825012008804001e40de06002700f807603701800b4054026012008003e01d008002800dc408083c81c00cd06082f81700b005602a414809c04c82400c004801f00ec06002f016808003e01d007f102020f207003341820be05c02c015c0ac054828413c09c048018009203e01d80c005e02000fde413c08003e81e40e403e01d80dc048022010007c03a012007002800d0107e83801820ac037818005e02cbc82000fa0790390158076038019009004401d009002800de40e406a0348124044012005001800901070030415809c04801d80cc06002480f807603801900c005e02d013809004001f00b004001e0068083801820ac04e02400c004901f00ec06e03001780b404c024010007c02000f8083e41c00c1048018007c03b01800bc05a02600f80740210107c038018209003b01d00c004901f00f0076037015009804801f00e80400140069784041c00c104e02400c004901b80c004001c0088038011f00b7057027810007903a012407c03701800bc054026010007c03400e8083e41c00c104801d00c003e01d80bc05a01f00e8042020e006082400f2075030015807c03c01d80c005e02a013006802000a0030012f00f8070024010007603a01a00c00370085e01f00e004802000ec0740340180070010bc82b007803001680a804001d00d0032b013807501e00c005a02a010007403400c9782b007803001680a804001d00d00325811c05600f006002d015008003a01a0064bc2020e006082dc13807a03401800b403e01b807c03801b00b80280097809d04782020e006082dc13c09c034018007c03c01d80dc05402000f807003400e0050012f00f8070027010007603401800aa03800e70030416e0ae0560278138080034018007c03b01b80c005e02c015009804001f00700280095c09e04e02400e404901f00ec06e030017809804402000f8074024011006440120049018008002200e0067141c00cd05f02e015c0a904f027012006002000f807601fe006783201740ac04f0270120060027812007c03b01800bc03fc00cd05f02e015c0ad0548278138090030010007601ff305e02e0148094e0066830017c0b805702a413c09c048018008003b00ff383241700b70548290111e40ed073033415a0a2e2039c17c0b8054829012c0889002800f006002000e806802801100700323e0ac04e00f006002d015008003a01a00670033417c0b805702a413c09c030010007603100ff903b81c80de067833418a0c105c02c015a0a9051024411d0107883801920c105c02c015c0a904401e40c003e01e00e006e03201700580293b06802c01380980488238078038010007403401900b7f03f01f00f107003341700b705802a413c09103f018009003e01e00e006402000f807403401600a4041c00cd06082e016e0b005702a413c09804882000e006002400f806e02f015008003e01a00c7c83341920b805b82c01520a204f026012409101f00dc04001f00d00640299e0cd06082f41700b00548264122084f803f81f40f204901f00ec06e02f016807c03bc00d006683001700b705802a4122060020008403e01df207003341800be05e02e01600ae05602a413c09c04881c00c004902000f807602000fc7813c07f02780f805e02000f806a7410007a03c41c00cd06002f00fe06002000f807602f016807c03bfc0b7057027810007f02780f806e02f015008003e01afe04f02000fe07602780f805e02000f806bc819a0be05d82e01600ad054824408003bf2077839c1c80b805802ac1520a405171417604001de682b4144092046821a020fc070030415809e04e01c00c004f01f00ec05e02c010007c023700b705802a4148099043f0435795501c00d404f024010806002f01500a003e01d80c004001f0088038010004d006682a41440a0049024411c08ce086af2aa04781c00d404f02100c005e02a00f807602000f8038009c10d5e0e006a01800be054027807ee80f404f01f00f007602a010007c034016,0x2ecc2d7e2bd52a872953286d27fc273d26c12580248023c122b421f52110205e1f5e1ed31e481dca1d401cc21c371b511a2a199f1879178717231664159914e814ac13fb13a5135c12f8126e11e3113f10810f810ecf0d8f0c5b0b690aec0a5509a4088b081a074106900606057c04ff04cf048603ad0357024801d800fd008a0000) else (0x5e82f015e09d04b01f00ac04001e40e406f030017c09c03e01e00ec07003001680a804801a,0x1270000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1153 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<6065 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank) i else 0x50000004000000004001000000000000100000000000000000010000000000102048001800040005901241004000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<6066 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<6066 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<6066 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<6066 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<6066 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<6066 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<6066 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<6066 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<6066 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<6066 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<6066 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<6066 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<6066 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<6066 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<6066 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<6066 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<6066 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<6066 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 1, refAt (1152+i.val)<6066 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1153) : refAt i<6066 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_9 : i<576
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
        · by_cases he7_8 : i<512
          · have h := seedPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
          · have h := seedPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
  · by_cases he9_14 : i<896
    · by_cases he9_11 : i<704
      · by_cases he9_10 : i<640
        · have h := seedPg9 ⟨i-576,by omega⟩
          rw [show 576+(i-576)=i by omega] at h
          exact h
        · have h := seedPg10 ⟨i-640,by omega⟩
          rw [show 640+(i-640)=i by omega] at h
          exact h
      · by_cases he11_12 : i<768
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
    · by_cases he14_16 : i<1024
      · by_cases he14_15 : i<960
        · have h := seedPg14 ⟨i-896,by omega⟩
          rw [show 896+(i-896)=i by omega] at h
          exact h
        · have h := seedPg15 ⟨i-960,by omega⟩
          rw [show 960+(i-960)=i by omega] at h
          exact h
      · by_cases he16_17 : i<1088
        · have h := seedPg16 ⟨i-1024,by omega⟩
          rw [show 1024+(i-1024)=i by omega] at h
          exact h
        · by_cases he17_18 : i<1152
          · have h := seedPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
          · have h := seedPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<6066, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1153) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<6066, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1153
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x481045ec112c117b0411045ec22f4121702e10485c0ba4121704330485c0dd4121703790485c103c121703070485c1a441217051f0485c242c121f090d0487c03dc121f01ef0487c07cc121f01f10487c01e4121f05290487c08fc121f03dd0487c149c121f064b0487c1c4c121f02390487c08ec121f01690487c06741099090d8292824360896090d8104824360c96090d82938243607ba090d847a824360a52090d80688243604e202668485c147c1217044b0485c083c121702150485c01dc121700d10485c10b4121704390485c23d4121701b30485c0fcc121703c101e74237e0a4a08df82f38237e0a3608df814c8237e098e08df82f68237e009e08df82908237e090208df82048237e089608df82088237e11be090b833b8242e11f6090b806a8242e01a6090b82078242e01e6090b807a8242e11ea090b81718242e00f2090b82938242e0866090b81078242e0c960208847dc179c11f705ed047dc013c11f70409047dc036c11f700dd047dc046c11f70215047dc01e411f70077047dc1cb411f70407047dc011c11f700f7047dc188411f702cd047dc109c11f70207047dc178411f7064b047dc1d8411f7042b03a84237e0bce08df82088237e05c208df81748237e086608df82078237e01aa08df806e8237e023608df810a8237e00f208df803b8237e0e5a08df80238237e01ee08df83108237e041208df835c8237e0c9e08df82138237e105601648469c112c11a707930469c1e4411a7078f0469c104411a705eb0469c028c11a708df0469c131411a704590469c133411a7002b0469c0a6411a708d3047dc19dc11f7040d047dc19ac11f70907047dc135c11f705e7047dc23ec1217040f0485c022c121700f30485c0234121700f50485c0b8c121704330485c0de4121703710485c1344121706910485c10d4121709090485c242c121b00510486c006c121b00790486c02fc016d090b826b8242e09a6090b823c8242e0986090b82f58242e11fe090b803c8242e00ea090b80298242e1096090b80108242e0426090b84678242e0d72090b8309821321213019f0484c1d5c12130213005a423fe017e08ff8107823fe004208ff83ab8212a11f7002b047dc028c11f705eb047dc112c11f705cd047dc035411f700dd047dc038411f70105047dc046c11f70215047dc008411f700b7047dc02d411f7001b047dc241411f708fb047fc136c11ff0053047f4241e0532090782048241e0f22090783c78241e0822090781bd8241e06ce06f2847fc134c11ff0479047fc130c11ff04d7047fc07bc11fd090581f18241607ba0905826882416034204d8847fc179c11ff0409047fc03ec11ff0407047fc011411ff0047047fc0b3411ff0831047fc109c11ff064f0103423ee09a608fb823c823ee098608fb8204823ee00f208fb803b823ee0e5a08fb8203823ee008a08fb8077823ee008e08fb807b823ee0c4208fb8166823ee106208fb8213823ee06ce08fb826b823ee0c9e02068469c00ac11a700a30469c17ac11a7044b0469c104411a702e10469c0ba411a704330469c0de411a7037b0469c103c11a704d10469c135c11a700d50469c179c11a700dd0469c038411a702150469c008411a708d3047dc014411f7001b047dc01e411f700b7047dc03dc11f705df01044234e042a08d3808d8234e020a08d3806e8234e0bce08d382f58234e089608d382e68234e11a208d380848234e00a608d38469823ee01f608fb80f7823ee09b608fb81ee823ee09b208fb80d081ab2004305c90010c0084016d08df80518237e0bd608df82258237e0f2208df83c78237e082208df80278237e11f608df847e8237e004608df800e8237e004a08df822d8237e08d608df82298237e08ca08df846f823fe053208ff833b823fe11fe09058207824160116090580768241601e6090580468241601ea090581718241600f2090581bc8241606f60905806e82416041e090582348241608de09058069824160eae090580d68212a11ff004f047fc028c11ff08eb047fc035411ff00dd047fc085411ff0079047fc011411ff00f7047f423f6116a08fd846b823f600f208fd80798035211bf004f046fc028c11bf05eb046fc112c11bf0411046fc119411bf0299046fc0b8411bf02e9046fc10cc11bf037b046fc103c11bf046f046fc035411bf00dd046fc085411bf08d7046fc01e411bf001d046fc009411bf0045046fc011c11bf00f7046fc238411bd08fb8027823ee014608fb82f5823ee089608fb83c9823ee0cfe08fb83c7823ee0b9a08fb83c8823ee082208fb8210823ee006608fb8017823ee005608fb8018823ee08ce08fb822e823ee08b608fb8235823ee08a608fb8232823ee06a608fb814c823ee11f608fd833b823f60cf208fd8206823f60cd608fd847e82416081e0905807682416011a0905807a82416019a09058171824161202090582198241606f2090581b88241606f6090584088241608d2090583488241608de090580ab824160dbe0905821a824160436090583ab8212a11fb045d047ec119c11fb004f047ec028c11fb05eb047ec173411fb08eb047ec11bc11fb05e7047ec240411fb08fd0482c1b2c120b00dd0482c0414120b011b0482c0854120b072d0482c1114120b09030482c1104120b00f70482c07bc120b06e10482c11cc120b042d0482c1ce4079d090382378240e0bce090382e68240e11fe00fa8480c16dc120300250480c2364120307f3005b423f611d608fd8237823f608ca08fd8233823f606a608fd8229823f608d608fd822d823f6009e08fd8051823f60bd608fd8225823f6084208fd8408823f6102e08fd80ab823f611fa090184808240e03de090380f88240e08e6090381f18240e07ba090382348240e08e2090380d68240e0342090384258240e016a090380c38240e03d201d48480c116c120304530480c2074120308170480c11bc120305e70480c11ac120300a30480c17ac1203044b0480c1734120308ff0480c03ec120300ff0480c040c1203011d0480c24040dc1) (ReplayFast.packedGroup 4 0x16ec22fc05bb08c7016ec1e4c05bb067f016ec1e4405bb078f016ec230c05bb08b3016ec108405bb031d016ec0c7c05bb044b016ec0b5c05bb08f9016ec234c05bb04c7016ec118405bb0521016ec120c05bb04e1016ec138c05bb051b016ec013c05bb002b016ec0a6405bb0907016ec149405bb05e7016ec237c05bb0413016ec041c05bb00a9016ec02ac05bb08bd016ec103405bb066b016ec19a405bb03c5016ec10cc05bb02dd01a0c0de40683037101a0c147c0683069101a0c0d04121700c90485c03cc1217008d0485c03d4121700790485c07941217020f0485c0774121702090485c1d5c121704370485c192c1217084500d140d060a4a034182f380d060bda0341802780d0609c60341824180d0608960341833780d0612160341848680d0608820341807b80d0603de0341818880d0600f20341829480d0605760341806e80d06047e034181ee80d0607820341835880d0601a20341829380d060682090f821c8243e0c96090f81be8243e086e023a81e2c0a64078b040901e2c19bc078b041101e2c0b8c078b06f301e2c0b64078b02db01e2c0d8c078b035f01e2c1ac4078b069101e2c1a1c078b03c50487c0b440629090b80278242e09c2090b82908242e0902090b82258242e041e090b810a8242e00f2090b80688242e008a090b847a8242e11ee0526845ec1494117b05e7045ec17b4117b004f045ec138c117b04e1045ec1484117b))
def a0 : List (Nat × Nat) := [(16,0x9602b007803001680a8022005), (366,0x1e40e006682f81700b005702a413c09c048018008003e01d80bc04001f), (1149,0x25e0f805c02dc13c09c04c825011008003c81c80c003e01d80dc05402000f807402400e), (1150,0x16e0ae056027813803e01e00dc06002f01680a804001f00e806801c00c), (1151,0x8f83e015808003c81d80e4071035019807803801800b40540220090044014006), (1152,0xac04e00f007003201800b40540240100074034005), (1153,0x2f013608083e01c00c105c026412809004401d80c003e01d80dc06002f016809803e01a008002800c004), (1154,0x10107f838018209c036818005a01c), (1155,0x7101f20c905c02c0152099), (1156,0xf805602000f2076038819407803801800b4054024), (1158,0x2f010107c03801820ae05601e80ec06803000f807003001780b004c00e)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5290468c01fc11a3007b0468c083c11a303e10468c1b3c11a3003d0468c149411a305e10468c0734041108cd800c8233607f608cd82f682336009e08cd806d8233601ba08cd806b82336023608cd83f3823360d9e08cd803c82336007a08cd839682336083e08cd8311823360c8208cd82dc82336008e08cd80a982336104e05f88410c00ac104304c70410c17b41043004f0410c1384104305210410c12041043044b0410c18b41043008b0410c03b4104300f30410c0234104300f50410c01e41043007f0410c03741043020f0410c034c104301b30410c06b4104305290410c0f84104305250410c1d5c1043084b0410c16dc1043001f0030418b60056062d8263818b60bda062d8027818b609c2062d8290818b60902062d82e6818b601aa062d806d818b601ba062d808d818b600f2062d803b818b60e5a062d8022818b601de062d8023818b60c42062d83a9818b60ec2062d8030818b6003e062d8466818b61062062d8307818b60fea062d8206818b60c5a082081e2c112c078b042101e2c17ac078b00a301e2c0f1411a304c30468c11e411a304d30468c116411a304d10468c00ac11a308d1047fc035411ff00d3047fc022c11ff00ed047fc03cc11ff008d047fc03d411ff01b3047fc06b411ff04db047fc0f7411ff03e1047fc241411ff04d9047fc135c11ff08df047fc014411ff001b047fc01e411ff00bf00594237e0c9608df82f58237e11fe08df803c8237e021208df811d8237e048608df81258237e004208df83ab8212a11a304590468c00ac11a304d10468c028c11a305eb0468c104411a300dd0468c035c11a300e10468c046c11a302150468c008411a308df0468c133411a308e70468c042411a300790468c01dc11a308d10481c010c120700450481c1884120703fb0481c006c120707e70481c12a41207003f0481c00f41207041f0481c1904120702990481c054c120700130481c04e40bf108e781388239e089608e784718239e07ba08e781f38239e09b608e7826b8239e03de08e780d98099a11c704d90471c06840d5908d182698234608f208d1826182346089608d182088234600f208d1803b823460e5a08d184688238e008608e380228238e01de08e380238238e01ee08e383108238e086608e382548238e106208e3814c8238e0dd208e382138238e06ce08e3826b8238e0c9e0206846fc07ac11bf00d7046fc134411bf0459046fc134c11bf0479046fc130c11bf044b046fc055411bf08e7046fc232411bf0003046fc006c03ab08df00eac1b7c03ab01d50471c06c4120108df80c48237e030208df84258237e120208df80d680762078b00a301e2c17ac078b05cd01e2c013c078b03c5046fc237c11c705bd0471c022c11c700ed0471c03cc11c7008d0471c234c11c708e30481c23f4120700790481c008c1207001d0481c02fc120700dd0481c11ac120704530481c11a4120700d30481c2404120701ad0481c02d4120705cb04254238e0b7a08e380278238e014608e382f58238e089608e382108238e006608e380178238e005608e380668238e08ce08e382358238e08a608e382328238e08d208e381a98238e102208e380ab8238e120208e380ec8238e03ca08e380f48238e03da08e3810d8238e0dc208e3805a8238e0e5a08e382ef8238e11c6090383108240e085a090382358240e08a6090382348240e12020903840b8240e0bd6090382378240e11de090384258240e0446090383a5805e21203019b0480c067c109508df81e28237e009e08df80518237e0bd608df84808237e11fa08df806a8237e004608df800e8237e004a08df806e8237e042a08df82328237e08d208df803c8237e008608df80228237e01ee08df822b8237e053208de8480c013c120300a30480c17ac1203044b0480c1734120304210480c00cc1203002f0480c00ac120300310480c119c1203045b0480c11ac120304530480c1194120304690480c23ac120303530480c11bc120305e70480c22f4120308d30480c2044120301570480c23e4120307570480c0d04120301050480c03ec120300430480c115c12030299046f423e608d208f98229823e608d608f9822d823e6014608f982f5823e6089608f980f7823e603e208f98239823e607ba08f98238823e6034208f98477823e6068208f98425823e6043e06ac8477c172c11df01870477c02d411df01e900ea4237e11d608df82378237e0bce08df82298237e08d608df822d8237e009e08df80518237e0bd608df82258237e0b9a08df83ab8237e068208df806d8237e020a08df808d8237e120608df807d8237e0e5a08df82028237e008e08df83b08237e0e1208df83a7820c211a705c90480422f6014608bd82f5822f6042608bd810a822f611b608bd8012822f6068208bd82e5822f6033e00b481e2c013c078b00a301e2c17ac078b044b01e2c1734078b03c5045ec16f4117b008b045ec03b4117b00f3045ec0234117b00f5045ec22f411a708fd0469c01e411a700230469c007411a700250469c037411a7046b0469c114c11a704690469c034c11a701b30469c06b411a704730469c212c11a703e10469c172c11a709090237422f60b7a08bd8225822f6005e08bd8015822f6019a08bd8235822f608a608bd8234822f611de08bd82ef822f60b9608bd82e4822f611c608bd8425822f608de08bd80cd822f6031e08bd842d822f6043601dc81e2c013c078b00a301e2c17ac078b044b01e2c0f14117b08fd045ec0354117b0023045ec0074117b0025045ec0374117b08eb045ec01e4117b046f045ec0114117b0047045ec238411c903c5802780f16014603c582f580f16089603c5801780f16005603c5801880f1608b603c5823580f1608a603c5823480f1611d603c5847680f1608de03c582eb80f160bba03c582ef80f160b9603c582e480f16031e03c581a080f1601b603c5808d80f16042a03c583b080f160e5a03c5842d80f16040203c5830e80f1603e603c580af820c2068300a301a0c1b2c0683073101a0c06b41095) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x903807b8240e0b6e0903800f8240e0e820903845b8240e041a090380e68243211ff08f5047fc149c11ff01b3047fc14a411ff03e1047fc149411ff064b047fc179c11ff01b1047fc17b411ff04e1047fc148411ff0481047fc112c11ff020f047fc08fc11ff023b047fc08e411ff0713047fc067411ff01c5047fc05a411ff090d047fc07cc109908d18325823460bce08d1803c8234600ee08d1802282346008e08d1807b82346085a08d1840b82346109608d1838a823460eae08d18125808e2104304610410c00ac104304c70410c17b41043004f0410c1484104304810410c112c104308210468c006411a308cd0468c035411a300d30468c03b411a300f30468c03d411a301b30468c01e411a3) (ReplayFast.packedGroup 2 0x120704e10481c1484120704810481c112c120705250481c2434120707570481c05fc109508f58230823d6005608f582f6823d6009e08f58270823d60a4208f58240823d6089608f5847a8240e036a090380d88240e0366090382938240e0a52090381f08240e0a4a090382f38240e11fe0903803c8240e11a2090380228240e008e))))
def a1 : List (Nat × Nat) := [(234,0x5c01e008003901c40a004901800bc05a022009002800c004), (416,0x4b80e407103200f807603001780b404c022009002800c004), (482,0x8083c01c00cd06082ec1700b705702b01520a004f027012006001f00ec06e03001780b404001f), (790,0x1c00c105b82b815809e04e02000c003e01d80dc06002f01600a8050026010007c02200a), (1040,0x2020e006082dc15c0ac04f0270120071030013007c03b01b80c005e02c01500a004001f), (1118,0x17905601c80e203e01d80c005e02d013008804001d00d0048014006), (1126,0x25e09e04801c80e204c01f00ec06e030015008003e01d009004401c00b), (1128,0x4781f80f805b827810007e03e81e80f207203881a80cc06002700f8078037011008003e01a0090038014004), (1129,0x56027007803801900c005a02a0100074034005), (1135,0xfc07c02ec15809e04001f40f207603901c40d806a03300f807603801800b4054022010007c02c0120088038014006), (1137,0x25e0fc07002b013808003d01c40c003c01800b405401c), (1139,0x12f08083801820ac04e01e80e206001f00f006e03001780b405401c), (1143,0x7802b010007903881b00ca05001e00c005a02a), (1146,0x8083801820b705702b013c09003d01c40de06a03000f807603701800bc058026010007c03a00a), (1148,0x10107803801820ac04801e40ee06002800f807603701800bc05a026008002800c004), (1151,0x8f84041c00c105702b00f407103781a80c003e01d80dc06002f016009803a00e), (1152,0xe4071036819805a022009002800c004), (1153,0x2f010107c03801820ae05601e80ec071035018007c03801800bc058026007002800c004)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x91b821a81a42119f05eb0467c028c119f00d50467c0384119f00210467c0854119f011b0467c0414119f01eb0467c09c4119f00dd0467c1e3c119f05cd0467c1e4c119f07910467c246c119f05ad0467c0424119f004f0467c014c119f04c30467c134c119f08e30467c240c119f08cf0490c110c124306a30490c247c124304db0490c099c124304410490c07d4124303b50490c24041243043300ee4247e088e091f81dc8247e0d8a091f81a380f32119f078f0467c135c119f08cf048fc1124123f01ef01334233e0f1e08cf826b8233e0bce08cf82238233e0f2608cf826d8233e0e3e08cf81dc8233e119e091f807d8247e00ea091f82208247e085a03d48467c1e3c119f04d70467c179c119f04c50467c134c119f04c30467c1e44119f04070467c011c119f00f70467c20c4119f08cf048fc063c123f017f048fc1334123f0901048fc244c123f0299048fc02d4123f0435048fc1034123f08b903484246e0bd6091b80518246e0042091b803c8246e00ee091b83968246e0b56091b80778246e008e091b807b8246e085a091b83238246e088a091b848c8246e0986091b84818246e1236091f848e8247e043a091f826c8247e0e6a091f83518247e068e03cc848ec136c123b03a101ea4246e0c8e091b83108246e0986091b84188246e102e091b82168246e09ae091b84678246e0eae091b80bf8246e1096091b84808246e0446091b80ec8246e02a60178848cc008c11f90821810a8208602360821806e8208601b6082182f58208608b60821822c8208608d6082182298208608d2082180278208611ea0821803c8208600ee0821839682086008a0821807782086008e0821807b82086088a08218310820860ea608218418820860ec2082180b4820860c1e0821830582086085608218238820860d8e0821839a811ba038700a300e1c17ac0387079300e1c1e440387078f00e1c00cc0387002f00e1c00ac0387003100e1c119c0387045d00e1c116c0387045900e1c11ac0387045300e1c11a40387004f00e1c23d4038701c30410c103c104300ed0410c03cc1043008d0410c0334104309010410c208412330911048cc11bc12330915048cc044c12330119048cc244c123300b5048cc10d4123305dd048cc1d841233042b048cc245c123303a1048cc0e8c12330473048cc1a441233027b048cc1a9412330471048cc0e240d79091783c88245e0f26091783378245e06220917816181cda1223045d0488c09fc1223027d0488c11c4122304730488c0ee41223071f0488c2444122f0739048bc0e9c07ad0821822d820860bd60821805182086009e0821847a8208608d2082182358208608a60821848082086102e082184088208608ce0821821082086026e082180f28208603d2082180f6820860436082183708208612260821805a820860e5a0821848a82086085a08218310820860446082182ef8208608de082183a5805e2026f01d9009bc0774026f0423009bc04dc02ad01c382f58070e014601c3822c8070e009e01c3847a8070e08ce01c383378070e0b9a01c384108070e03860917806e8245e020a0917808d8245e0e5a091782228245e122a091782378245e0bce091784878245e04fa091784888245e01f6091782398245e05b6091781d38245e080e0310848ac028c122b004f048ac17ac122b072d048ac1114122b0351048ac2154122b0471048ac1cd4122b06a3048ac0d1c07990911822a8244608ba0911813f8244604fa091182388244608e60911838f824460e7209118348824460da6091181c0824460d52091181b680f22120701b10481c06b4122501c3822a8070e08a601c382358070e08b601c3822e8070e014601c382f58070e0d9601c383988070e068201c3821c8070e0386090380d68240e085e090382398240e12260903808c8240e0e5a090382228240e06a2090381eb8240e0da6090382378240e074e0903813f8240e0d22090382388240e0702090383548240e06da03c88410c11641043004f0410c116c1043046b0410c114c104308bd0410c17ac104300a30410c23d4104304670410c1084104309030410c046c1043072d0410c1114104308210488c2444122b0351048ac2154122b0471048ac1cd4122b06a3048ac0d1c07990351823980d460742035181eb80d4606a203d48489c212c122709010489c172c01690911822282446020a0911806e8244601b60911822c82446009e091182298244608d60911822d824460b9a09118237824460bce091184878244601f60911809882446008e09118113824460ea609118418824460e9e07608487c1104121f00f70487c07bc121f06e10487c11cc121f042d01ea404c603d601318408804c60eae01318425804c60862013180bf804c60dbe01318101804c60ffa01318211804c6026201568410c028c104304390410c06c4104301b30410c06b41041090380518240e0d96090383988240e0872090380d98240e035a0820847ac16dc11eb0025047ac172411eb06cf047ac02f4016d082182398208608a6082182358208608b6082182f582086109608218480820860b960821805a82086017e0821808c820860e5a082182228208607a6082181eb82086085a08218220820860742082183708208608de0821807781d5a078b02ff01e2c1044078b042101e2c112c078b031701e2c0f14104304c70410c1184104304810410c1484104304e10410c147c1043004f0410c17b41043002b0410c208411eb0107047ac02a411eb00ab047ac23d4120700c90481c022c120700ed0481c03cc1207008d0481c03d4120700790481c01fc1207020f0481c09ac1207090b0481c0f84120705250481c1d5c1207084b0481c16dc1207001f0030423d608c208f58015823d60bda08f58027823d609c208f58290823d6090208f58225823d611ea090380688240e01b60903806e8240e04e20903810a8240e00f2090380228240e01de090380238240e01ee090384858240e07ba090381f08240e0a4e090384818243e003e07408485c099c0a51) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6a500c0c0d9c0303069100c0c13340303043500c0c05540303091300c0c060403b5092183c9824860f1e092182f38248604fe0921813e8248609b20921826d82486123e092181dc824860cf60921821f8248612420923807d8248e00ea092382208248e085a03d48490c1e3c124305e70490c134c124304c30490c1024124307910490c101c124300470490c03dc124308310490c1b1c124304270490c057c124302cd0490c0a640999091b80518246e0bd6091b803c8246e00ee091b83968246e1232091b82d58246e085a091b83238246e088a091b83108246e049e091b82618246e098a091b848e8246e09b6091b840e8246e09ae091b81ea8246e04fe091b81d38246e09b2091b81148246e0e3e) (ReplayFast.packedGroup 2 0x60609ae018180108060609860181840f80606098a018183c8806060f26018183378060609b601818142806060742018180d0806060302092381888248e122e092382038248e07820923803a8248e085a091c80c0c135c030304c500c0c134c030304c300c0c0084030302db00c0c0b7c030303b500c0c0ec40303))))
def a2 : List (Nat × Nat) := [(152,0x2f012f07c02000f207603901c40dc06a03001380980380180098044012008002800c004), (155,0xb805401e008003881b80d80600270130060010), (192,0x1c40b804b023c10007903c01c00be05c02c41580a9050827813809904081f80f0071037018008003e01e00c005a02a010007c0380120088038014006), (225,0xe204001e40f0070033417c0bc05c02b01520a104e026412006001f00ec06002f016808003e00f), (424,0x4001f40f9070033c17c0b704801f80c0010), (482,0x2020e006683041760b805b82c415c0ac054827813809003000f807603701800bc04001f), (1040,0x25e10007803801760b7056027813809003000f807603701800b405402000f804001c00a), (1127,0x38810007903c01c00cd05f02f01700ae05602a413c09c04c82000e206001f00ec06002f016809804001f0088038014006), (1146,0xac01e00c005a02a0100074034005), (1153,0x4b015807203881bc07803001780b4054022009002800c004), (1157,0x5f81fc0e005602000f4076037018007c02c), (1159,0x8f04001f40e005f02dc12007903b818007c037010007c034010), (1160,0x4001e40e0067833417c0bc05d82dc12008103c81c40c0010), (1161,0x4b015807203881a80cc03c01800b4054022009002800c004), (1162,0x4e82000f9070033c19a0be05e02ec16e09003000f807602f016807c03a010), (1163,0x1c408003e41ec0f207502f81700a90530288142099), (1164,0x16e0ae056027813803e01e00dc06002f01680a804001f00e806802200e), (1165,0x4e823c100079038019a0be05e02ec16e0ae0560278138081038818007c03b01b80c005e02d010007c034011007002800c004), (1166,0x4001f40f9070037817c0b704e01f80c001c), (1167,0x4001fe0fd07a03341780bb), (1168,0x38817809b04782000e006682f81780b8054827813809904081e40e206002d00f8064026010007c038012007002800c004)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x62d8337818b61216062d8224818b60b5a062d8221818b60742062d8188818b607aa062d816d818b605be062d81e0818b6076a062d835281a420b5b048102d6c13840b5b081902d6c147c0b5b052102d6c14940b5b01c302d6c212c0b5b017f02d6c07740b5b020902d6c10dc0b5b064b00d140d9600560365827180d9609c20365824180d960a420365824080d96098e0365821c80d96036a036580d880d9603660365828e80d960a52036580c080d96085a0365839780d9600ee0365803f80d96041e036580cb80d961096036580e880d960a4a036580e180d9604fe0365829380d960d52091e80e8c110c03a303a100e8c1a9c03a3036501d94070e0eae052480cbc16dc032f001f0030406060cde018181e98060607a2018181e0806060786018181d480606074e01818348806060d0e01818335806060d5601818331819f2026b002b009ac131c026b05ed009ac013c026b04e1009ac1484026b0481009ac0354026b062d009ac036c026b00dd009ac046c026b0215009ac01e4026b0077009ac1cb4026b00ef009ac011c026b00f7009ac10b4026b0621009ac1114026b024f009ac1d4c026b0529009ac1d84026b0061009ac0f54026b001f009ac0e84026b0831009ac1494026b064f009ac182c0d8d012f845f804be118e012f83c9804be0cfe012f8459804be1186012f83c7804be0f22012f816e804be078a012f818d804be0e1a012f817f804be0842012f80e1804be032e012f809a804be009e012f8028804be0986012f8097806060116018180768060601e6018180468060601ea0180809ac22cc026b08c3009ac231c026b078f009ac1e44026b08bf009ac0b74026b02ff009ac1e4c026b067f009ac0f14026b070d009ac0c6c026b01c3009ac065c026b00a3009ac17ac026b0409009ac1044026b0421009ac0744026b0459009ac04d40b5b001b02d6c04e40b5b00d502d6c034c0b5b00f302d6c01e40b5b007b02d6c02fc0b5b003d02d6c07240165013981fd804e60b26013982cb804e601ae0139808d804e60fce0139801e804e611920139801f804e60e5a0139820f804e60c4601398320804e602a6013981fc804e60bf20139809c8004a026b01d1009ac130c026b08b3009ac230c026b08c7009ac1e3c026b0791009ac22fc026b02dd009ac0bfc026b0793009ac19fc026b03c5009ac1c34026b031b009ac070c026b0197009ac04bc026b008b009ac03cc026b008d009a40746116601d1846180746118e01d183c7807460f2201d1845f8074605ba01d1817f807460f2601d1833f80746078a01d1838680746063601d180e180746032e01d18051807460bd601d1847e80746123201d1800e8074608b601d1809780746011601d1807980746011a013480cbc028c032f05eb00cbc11a4032f04d100cbc008c032f004f047e406060146018182f5806060f26018183c8806060f1e0181809a806060b5a0181808480606009e018180298060609a60181822c806060302019780698065e01ba019780f58065e01c20197803a8065e0042019782168065e1226019784078065e12020197821a8065e0ffe0197820f8065e0bee019780bb8065e02a6019780e88065e03b2019780ed8065e032e04d680c0c134c030300a300c0c17ac0303079300c0c10e4030301b300c0c06b4030304db00c0c094c030300bf00c0c01d40303042d00c0c07440303073300c0c06040e6f04d7039bc09fc09b1025380108240a030304db00c0c134c0303079300c0c07440303073300c0c135c030304d900c0c068411bd01358051804d60bd60135803c804d6017e0135806e804d6022a01358069804d60e5a013580d6804d60c8e0135809a8060608f20181822c8060600420902809ac2464026b08f5009ac114c1225012f8459804be1186012f8463804be117e012f83c9804be0cfe012f816e804be05fe012f83c7804be0f22012f81e2804be0e1a012f818d804be0386012f8051804be0bd6012f806a804be1042012f8097804d609a201358027804d6004608fc8097c22cc025f08c30097c231c025f078f0097c1e44025f07930097c22fc025f02dd0097c0bfc025f03c50097c028c025f067f0097c1c34025f031b0097c070c025f00d50097c2084025f01050097c0384025f00d70097c0374025f05eb0097c1734025f012f009ac0114026b0079009ac01d4026b0109009ac013c026b042d009ac11ec026b0181009ac04d404a704d70129c074404a7027b0129c094c0e6f0177039bc05d40e6f04d9039bc03ec0e6f04cf039bc1a8c0e6f05d7039bc1c040e6f0437039bc074c0e6f06bd039bc00ec0e6f036b039bc0db40e6f0003039bc1a1c0e6f04cd039bc0cb40e6f02bd039bc0e940e6f036101ae40746098a01d1823d807460f2601d183c88074609b601d1848e80746074201d181e080746078601d1839b8074606ca01d181b081a1a026b027f009ac04d409b1018180828060604e2018183378060611c60181809a8060609ae0181835180606123e0181826d80606036601818133806060882018181da8060607660181816f8060605860310809ac179c026b00fb009ac1104026b01ef009ac136c026b03b901ea404be1166012f8461804be0bd6012f8051804be118e012f845f804be0f26012f833f804be05ba012f817f804be0f1e012f83c8804be078a012f8386804be0636012f80e1804be01aa012f8070804be1042012f8010804be042a012f808d804be020a012f80f5804be01ae012f8138804be01ba012f8204804be0b9a012f8208804be119e012f848d804be0b5a012f8084804be009e012f8029804be0986012f8269804be100a012f8481804be1242012f826b804be0302012f813d804be09b2012f8351804be00de012f803a804be04a6012f80ba804be01f6012f8418804be0bae012f82ec804be0bb6012f8212804be0e02012f821b804be03a6012f8480804be03a2012f835e804be0076012f8218804be0ffa012f8215804be07f2012f8009804be025e0135809a81fe200df00f70037c01bc0d85) (ReplayFast.packedGroup 3 0x27b0163c2274058f01710163c149c058f051d0163c1d4c058f08310163c1a8c058f07610163c1094058f060f0163c10ac058f07f50163c1cd4058f03c70163c1034058f03bb0163c0ef4058f03890163c19f4058f06870163c1a44058f02c701aec0cc406bb03a501ae41aae0a4a06ab827181aae0f2206ab83c981aae0cde06ab829481aae074206ab818881aae07aa06ab816d81aae05be06ab81e081aae076a06ab835281a420d4f042d0353c131c0d4f05ed0353c138c0d4f04e10353c120c0d4f05210353c12040d4f027d0353c09fc0d4f05290353c06040d4f05270353c1c7c0d4f091f0353c1ce40d4f043f0353c14740d4f06c70353c05bc0d4f07530353c20c40d4f060b03b0418b609c6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5ed0163c013c058f051f0163c138c058f04e10163c120c058f05210163c1204058f07910163c1e4c058f066f0163c1e3c058f05cd0163c1084058f04070163c03bc058f00470163c03dc058f03650163c0344058f00db0163c0374058f02710163c07ac058f02150163c065c058f00770163c10b4058f062d0163c1a9c058f05250163c1aac058f) (ReplayFast.packedGroup 0 0x58f002b0163c131c058f))))
def a3 : List (Nat × Nat) := [(55,0x2fc0b703f81e80dc03e01b807c036017), (151,0x1e40e006682f81700ae0548278138090030010007c03b01780b404001f), (154,0x100070030417c0b705702b013c09c038818007c03b01b80c005e02c01500a004c02000f8044014006), (156,0x12f04801c409803e01e00ec06002a0140080034018008803801800b), (192,0x4001fe0f2077037817c0bc05d82e016e0a9051026412407e), (203,0x8e027007802000e8068022005), (225,0x5e01f00e005602000ec071032818007002c), (232,0x4001fe0f906a82e016e099), (297,0x4b015807203881bc07803001780b40540220090044014006), (355,0xe204001e40f0070033417c0bc05c02c415c0ac054828413c09c04c81e80d406001f00ec06002f016009804001f00b8044014006), (434,0x2000f2070033417c0bc05d82e016e0ac054827813809903b01c40de06a03000f807803801780b004001f00d0044014006), (726,0x2f017007c03c01c00ac04001d80dc06a0300130070030016002800c004)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x698237801a6034200698325801a6026a0069805f801a6042600698121801a600e6006983ab801a6046a00698216801a60e960069842181c5200af00a3002bc17ac00af044b002bc173400af00d5002bc037400af0271002bc07ac00af00e1002bc041400af0215002bc091400af00570034c020c00d308e70034c111400d301090034c01a4039b004500e6c01cc039b042d00e6c01b4039b003900e6c2414039b01a100e6c136c039b04d900e6c0964039b03e700e6c03ec039b05e7026b401b60872006d80d9801b609b6006d81f0801b6079e006d826b801b60882006d82f3803ea00d300830034c134c00d304790034c130c00d300210034c112c00d309030034c00e400d309050034c068400d309010034c136c00d304d90034c07d400d303e70034c098400d304d70034c01ac00d305e7007d400e601660039801c8076200af00a3002bc17ac00af044b002bc173400af0459002bc23ac00af046f002bc179c00af0067002bc015c00d300450034c03ec00d301ef0034c11cc00d303dd0034c11c400d301a10034c192c00d302350034c01640165005784758015e08de005782f38015e01020057822b8015e009e005780518015e0bd6005782258015e08160057802b801a6080e00698023801a601ee00698470801a610b600698103801a608ca00698213801a6053202ca8033c009400cf05c9005b400d60146003582f5800d60896003582e6800d6006a006780368019e0066006780188019e00d2006780338073608b201cd802b8073601da01cd80468073601ea01cd806680736058201cd81ee8073607c201cd80e6811ba058304530160c11ac0583045b0160c17ac058304730160c09840583026f0160c09d40583072d0160c088c058309130160c0094058305c9005b4073608a601cd822d8073608e201cd80d0807360c9601cd80e680b06026e02c1840880b060b6e02c1801280b060b9202c183f9802ca039b01e900e6c0924039b00b300e6c01640469005780518015e0bd6005782258015e0b9a005784758015e08de005782f38015e00ae01cd807080736020a01cd81228073601f601cd80f78073608e601cd81ee8073608e201cd80d0807360c9601cd811a8073600b200b2802bc179c00af0453002bc11ac00af045b002bc028c00af05eb002bc112c00af05cd002bc1cc400af06cb002bc06cc00af01ad002bc11cc00af03dd002bc11c400af01a1002bc192c00af0135002bc040c00af0243002bc03ec00af0713002bc08d400af01f3002bc015c039b016900e6c2134039b05cb03f9404d6120601358012802ca025f08bf0097c231c025f07930097c19fc025f07910097c1e3c025f08c30097c22cc025f04210097c0b74025f02ff0097c0f14025f070d0097c0c6c025f012f009ac131c026b0461009ac1204026b0521009ac120c026b04e3009ac147c026b004f009ac17b4026b002b009ac04d4039b00a900e6c0064039b08cd00e6c034c039b00d500e6c10e4039b01b500e6c06cc039b00ed00e6c03cc039b00f500e6c1474039b052900e6c01e4039b018100e6c01fc039b007b00e6c083c039b072f00e6c1b3c039b003d00e6c0744039b05e100e6c0734058301cf0160c08240a4901358230804d6005601358263804d60bda01358027804d605fe0135828f804d609c601358270804d60a4201358240804d60f1e013583c8804d60f26013581e2804d60cde0135833f804d60b9a01358210804d6026a02c1820780b06011602c1807680b0601e602c1804680b0601ea02c1803c80b0600fe02c1803d80b0601ba02c180f280b06041e02c1813580b06032e02c1816380b0601a602c1820980b06020e02c1805580b06109602c1821780b0606ba02c182d680b060c5a02c1813d80b060d8602c1829380b0602e202c180ba80b060d4602c1841880b060ea602c1832a80b060ec202c183f680b06085602c1820680b060e6a02c1833e80b06077602c1816081a26058a0689845c81a420c5b04e30316c120c0c5b07910316c1e4c0c5b066f0316c14a40c5b03a10316c07440c5b03110316c245c0c5b02bd0316c0f040c5b06870316c0c540c5b068f01ea416b6085e05ad8271816b6090605ad8230816b6081205ad83c8816b60f2605ad8337816b60f1e05ad8292816b604fa05ad80c3816b60c9a05ad813f816b60a5205ad8102816b60a4e05ad8213816b6123e05ad81dc816b60cf605ad8354816b6062a05ad81b2816b6030205ad81ea816b60e7205ad8184816b60a3a05ad8166816b602a605ad81fc800ea06cb079101b2c1e4c06cb066f01b2c1a3c06cb068701b2c1a2406cb03a9018840d7609c6035d824180d760f22035d83c980d760cde035d848580d760b5a035d822480d760742035d80e880d76122e035d818880d760782035d815e80d76062a035d81ea80d760d1e06868163c06b406c901358015804d6098e013582f6804d6009e0135817f804d60a3e01358271804d609c201358241804d60a4201358240804d60f260135833f804d60f1e013582e6804d60f220135809a80b1e008a02c7803c80b1e01ba02c7807f80b1e047e02c7806a80b1e01a202c7808380b1e015602c7821c80b1e036a02c780d880b1e036602c7828e80b1e0a5202c780c080b1e0e5e02c7821280b1e03a202c7829280b1e0bce02c7807d80b1e088202c780f980b1e07ae02c781dc80b1e0a4e02c7832580b1e04fe02c7838980b1e047602c780ce82132026b002b009ac131c026b05ed009ac013c026b02ff009ac147c026b04e3009ac1384026b0483009ac1484026b0481009ac1e4c026b067f009ac1e3c026b05cd009ac1e44026b0411009ac04d4058f01070163c02ac058f02c701aec01e406bb007f01aec037406bb00ff01aec08fc06bb019701aec034406bb043901aec06d406bb01b101aec06cc06bb051d01aec212c06bb052901aec060406bb072f01aec109406bb01d101aec149406bb05e701aec193406bb00fb01aec110406bb01f301aec0f5c06bb083101aec0ee406bb052701aec09fc0e25) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xed0034c03cc00d3008d0034c03d400d3006900b5c020c02d7047900b5c134c02d7016b00e6c034c039b01eb00e6c0384039b002100e6c24040071016b8269805ae08f2016b8225805ae0366016b80d6805ae04a6016b826d805ae0426016b8121805ae07ba016b81f0805ae120a016b826c805ae09ae016b83ab805ae0c96016b811a805ae0476016b8420805ae0856016b830e805ae0e9e016a8034c028c00d305eb0034c116400d3046b0034c114c00d3004f0034c01a4039b00d300e6c0384039b011b00e6c019c039b072d00e6c244c039b021f00e6c088c039b047100e6c0f7408e500698229801a608d600698225801a6036a006980d9801a6035a00698239801a607ba006981f0801a608e2) (ReplayFast.packedGroup 2 0x5780518015e0bd6005782258015e0b9a0057822c8015e11d60057800e8015e08de005780598015e0bce005780d08015e08e2005781ee8015e08e6005780d98015e03de0057807d8015e00d60260801ac028c006b05eb001ac112c006b0035002bc015c00d305bd0034c022c00d3))))
def a4 : List (Nat × Nat) := [(26,0x2020f0070030417c0bb05c02dc15c0ac0548278138090038818009803e01d80dc06002f016808403e00a), (28,0x2e012c07802b010007103701b007803001680a8042011), (43,0x2fc13609604041c00c1056027012007103000f807603701800bc05a026010807c02000b), (51,0x9602b007803001680a803a005), (54,0x26c10107d03801bc0c105f02700e206f03000f806e0320178098038016), (151,0xf2070033417c0b805702a413c09c048018008003e01d80bc04001f), (154,0x9602b00e407103781b007803001780b405402200e8048014006), (434,0x3880ff079037c1a80be05c0298136092)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1cd018bc01e4062f072b018bc01fc062f007b018bc03fc062f03f9018bc065c062f06cf018bc2324062f00fb018bc16c4062f05a7018bc2014002501cd822580736099201cd828a8073608c601cd801180736010601cd82f680736009e01cd829a8073609ca01cd824280736008a01cd802380736039a031783a180c5e08920317818b80d7604ce035d813480d7604d6035d836780d7600ba035d803b80d760c360752818bc1324062f0515018bc118c062f0023018bc14d4062f04e5018bc1214062f01af018bc0c5c06bb05dd01aec16dc06bb006901aec240406bb0213005840c5e09920317828a80c5e08c60317801180c5e00c20317845b80c5e00c60317805e80c5e041a031780e480c5e007e0317803480c5e0b4200b08160c112c058304c90160c1454058300230160c020c058305ed0160c013c058305350160c1394058304850160c1734058300290160c0b04062f02c7018bc1124062f02dd018bc05d4062f0171018bc1d0c062f0753018bc14ec062f06d9018bc0184062f03e7018bc03f4062f020d018bc09a4062f00fb018bc1d5c062f0267018bc103c062f0637018bc20dc012102dd837080b7604d606ba8163c112c058f053d0163c1b5c058f01cd0163c0f74058f03e10163c0684058f05390163c192c058f023b0163c08fc058f024b0163c1d2c0dc102c1801480b06089602c1826480b060a2a02c1801180b06010602c182f680b06009e02c1829a80b0609ca02c1824280b06008e02c1803880b06039a02c183a180b060d7602c1829d80b060db202c1813480b0604ee02c181f380b06032e02c1836780b060eae02c182f080b06109602c180bf80822039b044b00e6c14d4039b04e500e6c1214039b053d00e6c1b5c039b03dd00e6c0f84039b01a100e6c1d04039b053900e6c08f4039b064b011d401ae0896006b8264801ae0a2a006b8011801ae0106006b82f6801ae009e006b8208801ae116a006b846c801ae11b6006b80b5801ae00d601cd80138073600f201cd803b80736080e01cd802180736008e01cd807b80736096601cd80cf807360e5a01cd831080736039a02c1810e80b060a7602c1836c80b0607ce02c1842d80b06040e02c1810480b060a5e02c1821380b06086602c1814c80b060de602c1818b80b2a039b051500e6c236c039b044b00e6c14d4039b048500e6c14f4039b06d700e6c0f84039b01a100e6c14e4039b00b300e6c216c039b00bd00e6c1d340d9d019f80898067e023208d48035c145400d7004f0035c17b400d700830035c008c00d7012f0035c236c00d708f50035c112c00d705350035c139400d704850035c173400d7019f0035c01e400d700450035c011c00d700f70035c03cc00d700570035c01ac039b053b00e6c1b64039b06d700e6c0f74039b03e700e6c099c039b075700e6c0824039b022300e6c05fc1095019f80418067e0a2a019f80118067e11b6019f847a8067e0896019f829a8067e09ca019f82428067e0052019f84058067e039a019f80cf80b06081e02c1807980b06012202c1837080b060c6602c1812e80b06088602c181f080b060db202c1829e80b0602ea0056812ec08240a71019f82428067e09ca019f829a8067e0a2a019f80e68067e00d6019e80e6c03dc039b06e100e6c1854039b005700e6c1b64039b01ef036b4067e0a2a019f80d58067e033e00fa80d5c03f403570103046a4067e0a2a019f80978067e0896019f829a8067e09ca019f82428067e008e019f80388067e00ae019f829d8067e0dae019f81ee80982025f02690097c09bc11a9006b828a801ae0a6a006b8272801ae090a006b8097801aa02d705d700b5c176402d700b700b5c02f400c1012f807b804be0dc2012f812e804be0c2a012f802b81b5a00d705150035c236c00d708f50035c14d400d704e50035c121400d700690035c068400d700570035c02cc00d700470035c040c01f500698225801a60a6a00698272801a6090a0069829d801a60db20069836b801a607ce006980d5801a6035e006983ab8212a00af01a1002bc1d0400af00bd00594006e118e001b83c98006e0f22001b83c78006e1186001b845f8006e1166001b82108006e0036005780978015e09aa005782368015e0a46005780278015e0bda005780158015e004600578051823f20037067f000dc102c0037031f000dc0c6c003702ff000dc00d40037001b002bc11a400af00830268400d6098e0035804181182003705eb000dc028c00370035000dc1674003703fb000dc01440037002f000dc015c003700ed000dc03cc0037008d000dc03d400370069000dc020c0037001b0035c134c00d7006b00b5c034c02d700dd00b5c038402d707e700b5c239c02d7007300b5c02cc02d7041f00b5c188c02d7064100b5c241402d7019f00b5c136c02d7083b00b5c05dc0bf1006b8269801ae07f6006b82ce801ae0146006b82f5801ae0896006b80da801ae0366006b80d6801ae09b6006b81f0801ae120a006b826b801ae0166006b808c801ae0426006b83f2801ae0e5a006b83ab801ae083e006b8311801ae107605f88034c00bc00d300510034c0fec00d3059d0034c028c00d305eb0034c116400d3046b0034c007400d300690035c034c00d700dd0035c038400d7011b0035c1f9c00d700730035c02cc00d7072d0035c107c00d706230035c190400d701a10035c067c00d704450035c20ec00d708490035c17e400d701770114401a6003a00698235801a607f6006982ce801a60146006982f5801a60896006980da801a60366006980d6801a608e6006981ee801a607c200698238801a608de006980d0801a60c9600698059801a6042600698121801a60fca006983ab801a60e260069820f801a6107605f8802bc00bc00af00a3002bc17ac00af044b002bc173400af00d5002bc09c400af00e1002bc041400af00570034c020c00d3001b0034c02cc00d300b70034c241400d301a10034c175c00d304db0034c136400d301b30034c0f9c00d304d70034c07bc00d300fb0034c01ac04c1) (ReplayFast.packedGroup 3 0x6b8231801ae0046006b8041801ae0bda006b8027801ae0822006b8225801ae00d601cd808380736014e01cd805280736039a02c182ec80b060bb602c182f380b0600c202c1829c80b060db202c1811e80b0607ce02c180d0808ea039b04c900e6c1454039b046300e6c008c039b008300e6c17b4039b004f00e6c0734058300f70160c0b04058f00290163c01e4058f007f0163c02fc058f06cf0163c1774058f00b10163c0684058f06d90163c07bc0dad02c182f680b06009e02c1828a80b060a6a02c1827280b06090a02c1816380b0603de02c180fb80b060e8606d880e6c1324039b051500e6c118c039b002300e6c020c039b05ed00e6c013c039b04e500e6c1214039b05cd00e6c0b04039b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5782428015e008e005780388015e00ae02c1829d80b06039a02c1822480b06044a02c1811180b060ea602c1803080b06017a02c1805980b06122602c1821b80b06035e02c1836680b0604c202c1835180b0604fa053880e6c14ec039b048700e6c14dc039b04e700e6c14f4039b091f00e6c1c7c039b06a900e6c1ce40da5006b8264801ae0a2a) (ReplayFast.packedGroup 1 0x15e0992005780278015e0bda0057828a8015e033e005783968015e088a005780978015e11ea0057829a8015e09ca))))
def a5 : List (Nat × Nat) := [(13,0x38019a0be05c02b815209e04e02400c004001f00ec05e01f), (26,0x7002b013809003000b004201f), (43,0x4001c00cf06682f81780bb05b82b815809c03b01c40c003e01d80dc06002e015008003e0170078030014006), (52,0x5e02020e006082b80f807603881bc0c0038017002800c004), (53,0x8083801820bb05c02dc15c0ac0548278138090038818007c03b01b80c005c01f), (151,0x2fe0ac01e00c005a02a010007403400c), (181,0x2b013803c01c80c005a02a010007403400c), (207,0x2760ac01e00c005a02a010007403400c), (213,0x26e0ac01e00c005a02a010007403400c), (230,0x2000fa070033c19a0be05e02ec16e0ae03f01f00c002e), (302,0x5e01f00e005702000ec074034018007002e), (366,0x10007f03d01d80bc03e010007c034016)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x515002bc118c00af0023002bc020c00af0535002bc139400af0485002bc011400af00ef002bc011c00af00f7002bc015c02ab053b00aac078c02ab017100aac1d4c02ab006100aac22dc02ab00bd00aac083402ab026900aac0554035f052f00d7c06bc05330539014cc1a8c0533037b014cc0d9c075d01af8224806be088601af813e806be04ce01af83ab806be035e029980e480a661096029982e4802c203c7007700f1c09ac03c706c90361405fe0992017f828a805fe08c6017f8011805fe0106017f80bf8078e00f201e3803f8078e00f601e3805f8078e0d9e01e3801e8078e0bba01e380a98078e016201e382988078e034201aa80bfc132402ff051500bfc118c02ff002300bfc020c02ff053500bfc139402ff048500bfc011402ff004700bfc015c02ff01ab00bfc14c402ff015300bfc00f402ff08b700bfc018c02ff007b00bfc1d4c02ff005d00bfc186c00ed00918264802460a2a00918011802460106009182f680246009e0091829a8024609ca00918242802460f22009183c9802460cde0091833f802460f1e00918016802460052009182988024602fe0091814c8024605820091829d802460256009181638024602ea00908095c1104025701ef0095c14e4025706a30095c0ed4025703b30095c0b7c025702c3018840246090a009182728024609920091829a802460a2a0091804180246004600918014802460f1e009183c8802460f260091833f80246009e009182f68024602fe00918016802460a620091814c8024605820091829d80246090e0091829b802460b9a009181638024602e2009183a98024600c20091805e802460122012b82eb804ae0bce012b8058804ae0a72012b821b804ae0d46012b8366804ae0d7a012b81de804ae06da012b8343804ae074a012b81b080eca012302690048c0834012300fd0048c14ec012305150048c14d4012304870048c14dc012304e70048c1394012304850048c1e4c012307910048c1e3c012304110048c03ec0123040f0048c0c5c012305390048c1a8c012300910095c18dc025706330095c04ac03c7043700f1c1b3403c706bd00f1c0eec03c703bd00f1c0db403c7091700f1c0e940d0d012b80f1804ae017a012b821d804ae0a2a012b8208804ae0162012b80ed804ae081a012b80aa804ae0df6012b8297804ae058a012b81bd80b920123040f0048c02440257080b0095c2094025708370095c0fd4025706f50095c17240257012b03ee40c5e081e0317822480c5e08860317813e80c5e0eae0317813380c5e0c6e0317841b80242058f004f0163c1b84058f01cd0163c0b74058f026b0163c071c0d8502c1802780b06034202c183a180b0602ea01cc814cc17b40533004f014cc145405330535014cc121c05330537014cc139c053304e5014cc12140533053d014cc06ac053301a1014cc015c053301cd014cc10b405330613014cc060405330739014cc0a64058305e70160c185404c90299829c80a6607420299835280a6606e603b48132c111c04cb064b0132c09fc04cb023b0132c092c0d8d01cd82f680736009e01cd8370807360dce01cd805f807360bba00b080bfc00b402ff053100bfc00a402ff04c900bfc145402ff002300bfc020c02ff053500bfc139402ff048500bfc03bc02ff004700bfc03dc02ff007100bfc015c02ff053b00bfc06ac02ff017f00e6c14e4039b06a300e6c073404cb06c903614073604d201cd8137807360d9e01cd802e807360bba01cd821580736016201cd821b81af202ff044900bfc110c02ff027d00bfc099402ff026900bfc09dc02ff019700bfc1b3c02ff075700bfc178402ff084b00bfc05fc041101ab829d806ae0a7a01ab81dc8073200af0447002bc068400af0741002bc02f400af023d002bc02c400af05df002bc172400af0237002bc05a400af016704184009e0812002782648009e0a2a002782318009e0046002780418009e0bda002780278009e08220027847a8009e116a0027846c8009e11b6002780b58009e033e002783968009e088a0027802b8009e0b2e00278013806ae00f201ab803b806ae008e01ab807b806ae085a01ab8310806ae03560299812780a66043a0299811180a660a760299814c80b060a7202c1839a80b060d4602c181a380f3205330409014cc118c05330535014cc1324053304e5014cc121405330411014cc110c05330209014cc1d5c0533085b014cc05fc0533052f014cc1d3405330833014cc0a64058300610160c004c05830063001f406ae081201ab821d806ae0a2a01ab829a806ae090e01ab829b806ae09ce01ab8242806ae0cde01ab829e806ae030201ab81ea806ae087201ab81d4806ae074201ab81d3806ae0a7201ab80d580b060a7602c180e680b06123e02c181c980b060d5202c1834f80b06070202c1834380b06062a02c1834680f2a035708db00d5c06840357027f00d5c02cc0357085b00d5c02f40357074d03674015e0992005780278015e0bda0057828a8015e08c6005780418015e0046005780cf8015e0e5a0057845a8015e11ea0057829a8015e09ca005782428015e00ae01ab803c806ae00ee01ab8022806ae008e01ab8310806ae100a01ab83a9806ae00c201ab845b806ae00c601ab80aa806ae007e01ab81fc8004a00af04c9002bc013c00af05ed002bc145400af0083002bc008c00af019f002bc1cb400af08b5002bc23d400af04e5002bc121400af002d002bc00a400af0817002bc015c035700f700d5c1b840357042d00d5c18540357062100d5c096402f1005782428015e0a2a005782648015e0bda005780278015e11ea005782728015e102e005784058015e0a62005780cf8015e0e5a005782228015e0356005780b58015e11b60057846c8015e116a005782e68015e00ae02c1837080b0601f602c1831080b06081e02c1804880b060c6602c1816080b1e049e02c7810e80b1e04ba02c7829d80b1e0e6a02c7835180b1e068e03cc8160c10b40583053d0160c05e4058303d50160c184c058303a10160c1b1c0a71) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1b83c98006e0b9a001b833f8006e0036002782428009e09ca002782648009e0a6a002782318009e0a2a002780278009e0bda002780418009e004600278013804ae0a66012b817f804ae063a012b818f804ae0896012b8372804ae07d6012b81f1804ae07d2012b816b804ae0bce012b829e804ae0a76012b80f7804ae043a012b8325804ae00ae012b8052804ae0052012b8048804ae0d9e012b802e804ae0b72012b80b3804ae015a012b803c804ae05ba012b803d804ae02ea012b80bb804ae007a012b8464804ae1052012b821180562015b00450056c011c0e8100918204802460bce009182088024600c60091810680246007e0091810480246040e009181fc8024608660091821381bca005300230014c020c005300290048c01ac012302dd0048c05d4012301710048c1d04012307530048c08f4012307e90048c02b40475006b8023801ae00e2006b83a0801ae04d206ba802bc17b400af019f03964009e0036002782648009e11860027828a8009e08c6002780118009e0106002782f68009e009e002784638009e0f22002783c98009e0cde0027845f8009e0cfe002783c78009e1166002780358009e063a002783868009e0636002780138015e020e005780538015e014a005780488015e02fe005782248015e00ae012b803c804ae00fe012b803d804ae017e012b8135804ae0d9e012b801e804ae0bba012b8058804ae0342012b80e9804ae0392012b829d804ae02560266802bc132400af) (ReplayFast.packedGroup 0 0x6e1186001b845f8006e1166001b82108006e118e001b83c78006e0f22))))
def a6 : List (Nat × Nat) := [(13,0x1c00cd05f02e015c0a904f027012006002000f807601f), (20,0x3f010007f03e81e80ec07403900f807803801b80c805a02b011007c03a01a009004401e00a), (43,0x2b00f403e01d80c005a02a010007403400c), (53,0x4001fc0fa07a03b01c807c03c01b808804001f00e806802e0120078030014006), (72,0x23a0f805c02dc1600a904c824010007903b01d006e030010004401c00c), (86,0x23807d03900f006e022010007c03a01a00b804801800a), (191,0x100070033417c0bc05d82dc15c0ac04f027012007e03d01c40c003e01e00dc06002e00f806801c00a), (213,0x100070033c19a0be05e02ec16e0ae03f01f00c002e), (230,0x5601b00bc03e01d80c005a02000f807402c00c), (241,0x2780fe07a03b01c40bc03e010007c03400e), (306,0x7d03d01e40ec0710360160078038), (352,0x15807f03e81c80e203e01d80c005a022010007c03a0160090030014006)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x310016c00b4044f00550113c1b84044f042d0113c020c044f03d50113c0e840aa501ed8222807b60c8e01ed82ab807b6091601ed8275807b6091a01ed82a8807b6004e01ed8418807b604fe01ed8212807b60aa601ed8397807b6074203d480e9c0bf403a7067f018e4029e087600a780188029e006600a781ff8029e003a00a7820a8029e0bda00a780278029e014600a7847a8029e024200a782008029e084200a782258029e014e01d383968074e03da01d3808c8074e023601d381238074e02aa01d380e98089e044e029982a780a6609d60299824580a6610220299848180a66026e0299836580a66011a09008113c0444044f07950113c1e4c044f02fd0113c06bc044f04090113c16c4044f05e50113c1d74044f08ad0113c0d5c044f035902ac4074e006601d383ca8074e0f2601d383c88074e006201d3820a8074e0b5601d380218074e01e601d383658074e035e01d382a78074e09d6090280d7c0bf4035f067f00d7c0c7c035f02d300d7c1bac0981015582238055603420155811d805560bbe07008053c112c014f00330053c1e54014f07910053c00c4014f001d0053c013c014f01210053c1004014f04210053c191c014f00a700aac13b402ab055100aac13ac02ab048b00aac155c02ab054b00aac040c02ab055500aac0f6402ab055300aac179c02ab012b00aac02e40161012b82f3804ae082a012b82f6804ae0146012b847a804ae1022012b821d804ae01ee012b8079804ae117a012b83ab804ae0682012b80f5804ae01c2012b8481804ae026e012b80cd804c2020704150081c17b40207004f0081c028c020708f50081c2044020704450081c191c0207044b0081c10ec020701210081c111c020701a10081c08840207021f0081c0fb40207002d0081c009c020703a10081c011c020706e10081c10b4020703cf0081c10e4020707390081c04dc0207042f0081c07ac0207084b0081c02340d9500a780198029e0f2a00a783c98029e0f2200a780188029e003a00a782008029e082200a782108029e05fa00a7833f8029e063e00a781698029e004600a780538040e01e20103805d8040e09f6010381ee813fa01e304a50078c0f74094100bb8222802ee0c8e00bb8225802ee087600bb8018802ee006600bb820a802ee0bda00bb8027802ee014600bb847a802ee102200bb840e802ee017200bb8114802ee035a00bb80cd802ee026e00bb80f4802ee0e0200bb82eb802ee087600bb8222802ee0c8e00bb8018802ee082a00bb82f6802ee009e00bb8051802ee11ea00bb840e802ee045200bb80cd802ee102200bb8225802ee006600bb80d6802ee026e00bb80f0802ee100a00bb8058802ee0dde00bb82d8802ee0eba00bb8026802ee07f20014805cc191c01730415005cc17b40173004f005cc028c017308f5005cc048401730621005cc089c017306e1005cc02fc017300dd005cc240c01730913005cc02340d9500b18221802c6006200b1820a802c60bda00b18027802c6014600b1847a802c6103a00b1840b802c6102200b18222802c60c8e00b1821d802c6006600b18090802c6045200b180d6802c6033600b1809b802c6005a00b1802a802c603d200b18370802c60e0200b18216802c60bbe00b183a5805e2014f04210053c1004014f001d0053c00cc014f00310053c008c014f06470053c0ffc014f03fd0053c1734014f00a30053c1054014f05ed0053c013c014f01210053c0684014f02210053c029c016300f10058c02c4017300a5005cc16ec017304ff005cc12ac017300b5005cc0f84017305b1005cc1fcc0173064b027b402c605fa00b18225802c6080200b182d4802c6094a00b1823a802c6092600b181f0802c606ae00b1824e802c6056600b181fc802c6052e00b18026802c6091e00b18105802c602c608588053c0684014f00330053c0ffc014f001d0053c0ff4014f04150053c1004014f04210053c029c016300a50058c16ec016305bd0058c12ac016300b50058c179401630103007d4029e05fa00a782258029e080200a782d48029e094a00a7823a8029e092600a781f08029e0bca00a781ab8029e093a00a781598029e0c9600a781fc8029e052e00a780268029e091e00a781058216a014b01a10052c112c014b043b0052c00c4014b00330052c1054014b08f50052c2044014b00270052c00b4014b06e10052c1c44014b00550052c020c014b06ef0052c16c4014b05e50052c012c014b00bb0052c0784014b0903009b4020e0886008382f38020e0c96074a802ac204400ab043b002ac105400ab021b002ac084c00ab0903009b400b61022002d821d800b6082a002d805f800b603ca002d8481804da004f04470013c20c4004f07530013c05a4004f06530013c017c004f023d011a4008e0c8e002382258008e082a002382f68008e009e002380518008e11ea002380908008e0b56002380218008e01de0023807b8008e01e6002382558008e0dde002382608008e117a002382218008e0dd6002383ab8008e043e002381a08008e1096002380d8804c2003708b3000dc230c0037001b0011c0154004701210011c048c0047011f0011c1214004704e50011c139c004705370011c1324004704870011c14d4004704630011c14540047053d0011c1e3c004705ed0011c1e64004700830011c008c004f044d0013c113c004f07950013c1e5c004f071d0013c1bf4004f078d0013c0cac004f03270013c00b4004f07390013c14bc004f08c90013c0544004f01270013c0494004f01290013c018c004f00b90013c22dc004f07b30013c1d94004f005d0013c2354004f05dd0013c1f14004f07a50013c104c004f00a70013c0294004f00b10013c1eb4004f07690013c10dc004f07890013c1f34004f07830013c1dbc004f077f0013c1f64004f07db0013c1df4004f07710013c1e04004f07cf0013c1e1c004f076b0013c1eac004f07a70013c163c004f079d0013c1f0c004f033f0013c1ec4004f079f0013c0df4004f03bf0013c0edc004f07c90013c059c0a75) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x11500f6c046403db011b00f6c240c03db06cb00f6c03cc03db008d00f6c1b8403db091300f6c240403db043500f6c200403db041f00f6c187c0bed002d8019800b60a96002d82ab800b6091a002d82a8800b609da002d83ca800b60f26002d83c8800b60842002d8222800b6044e002d82a9800b6005a01ed82aa807b60d0201ed848f807b60e3e01ed8354807b60e7206d28016c00cc005b054b0016c1e54005b07910016c00c4005b04150016c17b4005b004f0016c028c005b08f50016c0484005b01a10016c0884005b027f0016c00b403d9022781d08089e03a20227839780f52005b00470016c0684005b04450016c191c005b05570016c122c005b04eb0016c00cc005b07950016c1e44005b) (ReplayFast.packedGroup 2 0x14f00330053c1e54014f07930053c1e44014f00310053c0ffc014f001d0053c0ff4014f04150053c17b4014f004f0053c028c014f08f50053c0484014f04010053c1084014f00a700f6c074c03db04ed00f6c123403db04eb00f6c122c03db054b00f6c203c03db035700f6c221c03db02d500f6c00b403db054f00f6c1cb403db))))
def a7 : List (Nat × Nat) := [(13,0xe006682f81700ae0548278138090030010007601f), (17,0x4041c00c105b82600fc07b038818009c04c01d80dc06002f016808003e01d00b8040014006), (19,0x4e02000fa07203601680ac03c011008003a01a009002800c004), (22,0x80038019a0c005f02e013809903f01ec0e206002000ec06e03001780b404001f00e804001e00a), (42,0x5e410007203881b00c004e02600f006002f01680a8044012008002800c004), (65,0x5e010007d03c817c0ae037), (82,0x80830413809803f01f40e4071030016809803e01e00dc06002f01680a804402000f8074034016009004001e00a), (83,0x1c00cd05f02e015209e04e02440fc071030010007603701800bc05a02000f807401e00d), (88,0x2000fc07c03d81e40e206002d013007603801800bc05a022010007c03a016009004001e00a), (92,0x3d81c40b603b01b80c005e02d011008003e01d00b0048014006), (93,0x80830413007e03e01ec0e206002600ec06e03001780b4050022010007c03a016009004001e00a), (120,0x4041c00c103f01f00c0013), (129,0x2020ff079038019e0c005f02dc14409c03f01f40f6071030013809803b01b80c005e02d011008003e01d0090040014006), (149,0x7c02dc10007903901c40c004e02600f807603701800bc05a02201000740340170090040014006), (170,0x2f812c04001f40f407101e00ec05e02d), (215,0x101070030417c0bb05c02a412207e03e0180080018), (233,0x80030417c0bb05c02a4122040), (275,0x8003fc1f40f9079033c17c0b805b826412407e)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x23817e8008e0cfe0023818f8008e05a60023805d8008e004600a5816180296059e00a580f680296102e00a58370802960b6200a58216802960c4200a580308029602f200a58032802960e22004a8011c17b4004700a30011c1734004704150011c013c004708d90011c05ac004700bb0011c00c40047002f0011c00cc004701210011c015c004700230052c02bc014b00b90052402ee082a00bb82dd802ee095600bb805b802ee0b6207f28057c1054015f05a90057c03c4015f00610057c0684015f00bd005940296005e00a5832380296014600a582f680296009e00a5809080296014a00ba8053c1734014f08b30053c1054014f05ed0053c013c014f00a30053c23d4014f01210053c006c014f04210053c0074014f00a70057c0abc015f00af01b9c091c06e7089101b9c074c06e7079101b9c153406e7066f01b9c0d6c06e7037301bec1cb406fb011501bec046c06fb007901bec03cc01a9037382a680dce06020373824580dce09d6037382a780dce062e0373820a80dce088a037381b980df600f2037d805f80df601ba037d806a80df601a6037d804680df60872037d831e80df61096037d81cc80df60b96037d821b802d206e7030101b9c155c06e7055101b9c13b406e7041101b9c101c06e7004301b9c03cc06e704b501b9c035406e7029301b9c037406e7007701b9c10b406e703d301b9c0f5406e7038f01b9c0c1c0da9024782f68091e009e024780908091e0f26024780878091e0f2a024783cb8091e022a0247808d8091e00ee024780a28034a015f01210057c013c015f00a30057c0c5c015f001d0057c1734015f04150057c17b4015f08f50057c112c015f03730057c153c015f04eb0057c122c015f05570057c1534015f03010057c0f6c015f03df0057c1554015f05530057c179c015f064b0057c0df4015f00af0123c0884048f07130123c091c0e59037d82a980df60bce037d820880df6008e037d80f980df600f2037d806e80df6041e037d806a80df610b6037d810480df6081e037d82a480df60866037d814b80b8a015f001d0057c20c4015f07530057c009c015f01690057c02bc06fb07e9002f40dce02420373802780dce01460373818b80dce0b9a0373820a80dce0bda0373847a80dce08020373820880dce05fa0373816180dce058a0373840280dce059e0373803c80dce00fa0373806e80dce022a0373806a80dce021e0373844880dce0cfe037383c880dce063e0373807680dce05a6037380f680dce0b620373802680dce0eba037381fc80052059f02fd0167c101c059f00430167c07b4059f02930167c0b4c059f031f0167c19d4059d02af809080abe009e02af805180abe062e02af82e680abe082a02af82f680abe11ea02af818d80abe021e02af839680abe112202af832380abe088a02af83c880abe055e037380e980dce09d60373824580dce0aae037381ae80dce00f20373803b80dce008e0373807780dce01ee0373807980dce085a0373831080dce1062037383a980dce01aa0373845e80dce07aa0373806d80dce0742037383b080dce0aa60373830580dce0c1e06c68157c0484055f00a30157c17b4055f004f0157c1734055f031b0157c043c055f08910157c1e44055f072d0157c191c055f03170157c1054055f08f50157c0abc06e704eb01b9c122c06e7055701b9c0d7406e7007901b9c01dc06e7004701b9c03bc06e700f701b9c03cc06e7062101b9c20c406e7075301b9c035406e708bd01b9c036c06e7076101b9c05a406e7060b01b9c183c06e7055501b9c1b1c06e703d902a940d76082a035d805f80d7601ba035d84818034a06370115018dc046c06370079018dc0354063700d3018dc03cc063701b5018dc1e540f2102af817e80abe089602af809080abe009e02af805180abe062e02af82e680abe082a02af82f680abe11ea02af820880abe0c8e02af815780c6e036a031b806980c6e01ba031b808d80c6e00f2031b803b80c6e021e031b82d580c6e0086031b802380c6e0c42031b833f80c6e035e031b818f80c6e0342031b816980c6e095600268157c0484055f004f0157c028c055f03170157c1004055f07950157c1e44055f07930157c0abc0637067f018dc0b4c063d0317802280c5e01160317803c80c5e01ba00d48157c191c055f044b0157c1054055f05ed0157c013c055f00a30157c23d4055f01210157c008c055f00790157c01f4055f00bf0157c0374055f020f0157c0354055f00d30157c16f4055f00ed0157c0234055f00f50157c06b4055f09030157c16a4055f04a50157c11d4055f004d0157c1d74055f03e10157c0fe4055f00150157c1274055f075704194029e003a00a781fe8029e082a00a782f68029e009e00a780518029e11ea00a780908029e07fe00a780198029e006200a783ca8029e0f2600a7805380abe05fe02af817e80abe0cfe02af818f80abe05a602af838680a6605fe029983ca80a660f260299833f80a6605fa0299818f80a6605a6029982f680a66009e0299820080a6608220299816180a66058a0299814c80abe100a02af839680abe022202af80f680abe0b6202af82f280abe008602af845680abe009a02af83ae80abe055e0014817fc152c05ff054d017fc0d5c05ff0301043a40a660f2a029983c980a660f22029982e680a6605fa0299833f80a66063e0299816980a6603da029982f280a6600860299814c80bfe058e02ff82c580bfe07d205788163c0f74058f03e302bb40a66058a0299816180a660c8e029982f680a66009e0299810f80a62058b04f10162c0f8c09fd02c3825280b0e07c60494814cc111c053301ed014cc16c4053302fd014cc112c053302990161c15e4058703eb0161c22ac058705890161c23c40587075d0161c058c0587064b0161c082c04010299817e80a6608960299820080a6607c2029981f180a660aea029982b280a660c96029981ab80a660566029981fc80a66052e0299802680a660ab60299810580a6611e2029980b18080203db04b700f6c0f8c0981) (ReplayFast.packedGroup 3 0x23800d8008e0802002382108008e004600af8276802be0aa200af8246802be0a9600af8052802be053200af82a6802be053e00af814e802be060200af8436802be0d6200af816a802be055a00af8445802be057600af816c802be0da200af8339802be113e05488052c00cc014b054b0052c155c014b048b0052c13ac014b05510052c13b4014b044b0052c00c4014b002f0052c191c014b004f0052c0484014b01030052c1554014b03d90052c154c014b012b0052c02e40161002380188008e005e002380198008e0242002380518008e0bda002380278008e0b9a0023820a8008e033e002380878008e1122002383c88008e00ae002380b58008e11b20023845a8008e11ea002382008008e0822))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8b50016c00b4015f04b50057c16c4015f00430057c1d7c015f00610057c02e4015f042d0057c0194015f01790057c1c440095002384598008e082a002380908008e014e002382f68008e009e002380518008e0b9a002380cf8008e021e002384488008e0f220023847e8008e0062002380178008e0066002381ff8008e00ae002380b58008e11ea) (ReplayFast.packedGroup 1 0x5b002f0016c00c4005b04150016c17b4005b004f0016c028c005b08f50016c13ac005b048b0016c205c005b00330016c0484005b00570016c05ac005b))))
def a8 : List (Nat × Nat) := [(17,0x4041c00cd05f02e015c0a904f02700fc06002000ec06e02f016808003e01d), (22,0x4001c00cd06002f817009e04e01f80e206002000ec06e03001780b404001f00e804001e00c), (82,0x4041c00c005f02dc13807e03d81c40c004c02000ec07003701800bc05a02000f807402000f), (83,0x38019a0be05c02b815209e04e01f80c004001d80dc05e02d010007c03a00d), (246,0x80838018209803f01c00c0018), (291,0xba057027808003b01900c005e02a010007c03a00e), (353,0x4041c00c103f01c00c0013), (354,0x4041c00c103f01c00c0023), (355,0x4041fe0e006081f00e0060), (359,0x2020e006082f81700a904881f80e006002000dc03e017), (383,0x1c00cd06002a413c09c04882381180700300138080020), (395,0x57027807c03701800bc05402000f806801c007), (397,0x2760ae04f01c408003e01b80c005e02a010007c03400e), (430,0x8f82b80e407101f00f006002f01680a8044012007002800c004)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x791008cc0074023303fd008cc008c02330449008cc013c02330121008cc006c02330411008cc10840233044b008cc226402330119012dc096c068f04ed01a3c1234068f054f01a3c122c068f054b01a3c0bfc068f054d01a3c0d5c068f086901a3c0c04068f066901a3c0a44068f072101a3c0ba4068f02e101a3c0b54068f040f01a3c0ddc068f066101a3c0354068f08fb02a94096e0842025b84598096e0036025b80118096e003a025b805c8096e0232025b80518096e0b9a025b81238096e1122025b83c88096e0242025b80278096e062e025b82f68096e0802025b82088096e05fa025b833f8096e063e025b81698096e03d2025b812d80d1e0e5a0347802180d1e022a0078808cc0484023300a3008cc173402330247008cc224402330791008cc11240233004f008cc112c02330899008cc0c5c02330415008cc17b4023308f5008cc10040233043b008cc0c6c023301b3008cc1cb402330855008cc034c02330647008cc111402330225008cc036c023300dd008cc07ac02330079008cc16ac02330043008cc011c0233011901a3c13ac068f03ef01a3c0fc4068f081101a3c1d4c068f06a301a3c1a04068f013701a3c1d84068f043701a3c10ac0791011982d580466089601198448804660f22011982008046605fa0119833f80466063e011981698046609560119825f8046607ce01198095812f20173001d005cc0ff401730023005cc22cc01730415005cc17b40173004f005cc028c017308f5005cc04840173001b005cc100401730421005cc0ffc01730033005cc00c401730795005cc1e4401730793005cc02e4023301d3008cc153c023304eb008cc122c023302ff008cc203c023301b3008cc0abc0233072d008cc04540233011901a3c046c068f06cb01a3c03cc068f008d01a3c1b84068f091301a3c2404068f017101a3c10d4068f080101a3c107c0bed02af824580abe09d602af82a780abe006602af83ca80abe0f2602af801880abe082a02af82f680abe009e02af805180abe11ea02af809080abe084202af822280abe043a02af811180abe0aaa02af815780d1e060e034782a980d1e0bce0347813e802c2060f06810183c1a8c060f07350183c0d1c079902af810e80abe0aaa02af811280abe088a02af80d980abe091602af827580abe0a9e02af801980abe0f2a02af83c980abe0f2202af801880abe0bda02af809080abe008e02af807980abe005a02af83a980abe0d9602af813e80abe01b602af82a980abe0ec202af821581cd201730033005cc1e5401730793005cc1e4401730031005cc0ffc0173001d005cc0ff401730023005cc1124017300a3005cc17b40173004f005cc04840173001b005cc1004017308b3005cc10840173044b005cc02e4055f054f0157c13ac055f048b0157c0bfc055f043b0157c06cc055f03ef0157c0fc4055f002d0157c1a8c055f06810157c0444055f072d0157c09d4055f011b0157c099c055f00f5036540446088e011180d98044608760111820a804460bda011180278044601460111847a8044610220111809080446088a0111811180446016201118053804460bb201118076804460e620111806d8044603d6011183b080446026e0111821580446086e03c8805cc112c01730033005cc1e5401730793005cc1e4401730031005cc0ffc0173001d005cc008c017300a3005cc17b40173004f005cc04840173001b005cc1004017308b3005cc104401730421005cc0bf40173067f005cc0c7c017302d3005cc02e4022301e90088c1cb4022301110157c09d4055f01fd0157c096c055f05b10157c1794055f08ad0157c1d74055f035b0157c0d640ab5025b812d802ea053305b1000a4096e05fa025b82258096e0146025b80278096e0242025b825b8096e1152025b83788096e07d608a280fec01c403fb00f7035d407a6043a01e98057807a6017601e98081807a601b201e98278807a607d204fa8081c1254020703e9025040366008600d982d880366044600d9810e80366044a00d98323803660b9a00d9820a803660bda00d9802780366014600d9847a80366024200d9840280366102a00d9800a8036600ca00d9806c8040e0ec20103805e8040e0856010380468040e02da010384258040e0caa010382e581faa002b004d000ac1d74002b03f9000a402f60d9600bd812d802f604ae00bd8370802f601fe00fa805dc12fc017703e9025b402e6089600b98018802e6006600b981ff802e6089200b9820a802e60bda00b98027802e6014600b9847a802e6024200b980d9802e6005a00b9805c802ee0e5a00bb813a802ee023600bb8133802ee01ea06ca805cc06cc0173044b005cc0074017303fd005cc1734017300a3005cc17b401730401005cc108401730647005cc087401730223005cc02bc017300b9005dc02c4017705bb005dc16f4017704ab005dc13ec017706cb005dc16c4017703e7005dc036401770105005dc1fd4017704f7005dc012c017701fd007d402e6015e00b9817e802e6089600b98200802e60b5200b9823a802e6092600b98250802e606ae00b981f3802e6056600b9824e802e607f200b9814b802e603de00b98026802e6091e00b98105802e6031e00b980b18080a016301b30058c1734016300a30058c029c016306250058c0234016301f50058c0d0401630105007d402be0bce00af82f2802be097a00af81f3812fa014f08110053c10ec014f04150053c244c014f09010053c07a4026d002d8224800b600e2002d807b800b601e6002d8130800b604e206ca8011c1734004700a30011c1054004705ed0011c013c004701210011c006c004704010011c22cc004704110011c029c0047019f0011c015c0047010f0011c1114004708910011c1e440047066f0011c23f4004703ff0011c00cc004700230016c074c005b04ed0016c1544005b048d0016c155c005b054b0016c0d5c005b002d0057c1534015f02ff0057c0c04015f03910057c1bdc015f03d70057c0e64015f02ad0057c0c1c015f03090057c0dfc0da9) (ReplayFast.packedGroup 3 0x11983c8804660232013180e9804c602620347812d80d1e0aaa0347842a80d1e022a0347808d80d1e00f2034780798035204b7001b012dc074c04b7054d012dc0c0404b7035b012dc154404b70681012dc0e1404b7089f012dc0e5404b7037902a4404c6091601318275804c60a9e01318051804c60b9a01318123804c61122013183c8804c6024201318027804c6062e0131820a804c60bda0131847a804c608420131818d804c60366013181ae804c60e5a0131842a804c601a60131844e804c600f20131803b804c6088a01318111804c60aaa0131810a804c601de0131807b804c601e601318127804c6060e013180988154a023308b3008cc028c023305cd008cc02e402330247008cc22440233))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1b3008cc00b4023306cb008cc103c023305bd008cc03d4023300b1008cc16a40233048b008cc128402330061008cc0bf4023303e7008cc1fa40233049d008cc103402330209008cc10cc05cd00b98011802e60b9a00b98051802e6082a00b982f6802e6009e00b98090802e6003600b98200802e6116600b9800e802e6017201198123804661122) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4f008cc028c02330057008cc088c02330647008cc17b40233019f008cc21540233016b008cc236c023308d9008cc235c023305cd008cc23d402330401008cc10440233) (ReplayFast.packedGroup 0 0x8cc112c02330031008cc00bc02330795008cc1e4402330415008cc04840233))))))
def a9 : List (Nat × Nat) := [(10,0x8c0420130038014008003201600a004000c004), (17,0x1c00cd05f02e015c0a904f02700fc06002000ec06e02f016808003e01d), (22,0x5b82000fe06e01f00dc06002f015007c02e00f), (83,0x2000e407103701a80cc060027013007803001680a8044012008002800c004), (87,0x80838018209803e0180072037), (88,0x2000fe07203881a80c004e02600f807803b01c00dc06002f016808802c012008002800c004), (92,0x1c00cd05f02e015c0a904f02700c004001d80dc05e02d010007c03a00d), (93,0x80838018209803e01c00c0018), (94,0x4b80fe07b01f00e006e03201800bc054026010007c034016), (108,0x13809803f81ec0c004c01d80e006e03001780b4050022010007c03a0190090040014006), (129,0x4041c00c103e01c00c0013), (136,0x3f41e80bc05b827010007f03d81c80e2060027013007603701800bc05a022010007c03a0160090040014006), (140,0x2020e005c02a413809103f81c40c004e026010007603701800bc05a02000f807401e00c), (244,0x2020e0060827013007f03d81c00c004c01d80dc06002f01680a004001f00e8040014006), (254,0x2fc0b704001fc0f403e01b807c02e00f), (301,0x4001fa0e006682f81760b805702b015209e04e01c00c004001f00ec04001f), (332,0x8c0420130038014008003a01900b004000c004), (343,0x100070033418009c03f81ec0e206002000ec06e03001780b404001f00e804001e00a), (387,0x4001fa0fa07c833417607c)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10b80908042e1166010b81858042e1122010b80e98042e0216034383c880d0e08960343822480d0e113a034380df80d0e112e0343806e80d0e01ea00d08185c1734061702fd0185c013c061701210185c1e4c061702470185c11340617044f0185c1e5c061706fd0185c104c0617032b0185c0c2c0687066701a1c1a0c068702a1017a40c2e06ae030b817e80c2e0802030b824180c2e09c6030b828d80c2e10d2030b837b80c2e05a6030b825880c2e0b62030b82f280c2e0086030b803c80c2e00fa075c8085c006c021702fd0085c0bdc021700230085c043c021705ed0085c013c021701210085c22cc021708910085c074c0217067f0085c042c061707910185c1024061705b10185c1794061700430185c1c2c061700790185c01fc0617007d0185c0374061706cf0185c01340617004b0185c1d74061703fd0185c0fe40617059f0185c182c061702ff0185c1204061705210185c120c061704e10185c138c0617051b0185c14a4061702e70185c229c061703dd0185c06d4061705250185c149c061700d30185c03440617015d0185c1c64061700a90185c022c106102f7800d80bde004602f7808780bde0bda02f7802780bde024202f7845980bde0f2a02f783c780bde0f2602f7812d80bde05fa02f7833f80bde021602f7820480bde0b6202f782f280bde008602f7838580bde00f202f7821580bde00fe02f7803e80bde01ba02f7836780bde009a02f7802580bde0eba02f781fe80bde07f202f7821380bde05fe02f7829180bde090602f7827180bde0a3a02f781ab80bde05ee0290817fc199c05ff02f5017fc1cec05ff0413017fc103c01a902f7821080bde090602f7827180bde0a3a02f7828d80bde10d202f7819180bde068a02f781a480ce2021f05ed0087c013c021f01210087c1044021f03ff0087c00cc021f07950087c1e3c021f07910087c1e4c021f025b0087c0bf4021f067f0087c042c021f031f0087c1024021f05b10087c1794021f00430087c043c05ef0523017bc120c05ef04e3017bc147405ef0357017bc0a4405ef03fd017bc0a7c05ef029d017bc0ab405ef0061017bc1b9c05ef06b1017bc019405ef042d017bc0b6405ef075d017bc0b8c05ef02e9017bc146c05ef0371017bc19ac05ef032f017bc1a4405ef033d01a740a4606ae0291802180a460bca029182d880a460812029182f680a46009e0291820080a4608420291815980a4607f20291814880bde051602f7802680bde0d6202f7803280bde00fa02f7819f80bde0ec202f783af80bde085602f7821680bde068a02f781a180bde069a02f781a780bde0d2602f7834e80bde0d2e06908087c0a84021d02e7829480b9e07c6051e812dc154404b70519012dc0bdc1129010f817e8043e0f2a010f83c98043e0cfe010f818f8043e05a6010f82008043e0cce010f844a8043e0ad2010f84608043e06ae010f842f8043e052202b28085c0bf40217067f0085c0c7c021702d30085c12c4021704bb044a4008e009e002380908008e0036002384598008e08420023820a8008e0146002380118042e0f1e010b82268042e089e010b83ca8042e0f2e010b838e8042e1122010b81938042e0066010b81ab8042e048e010b82e98042e0ba2010b82d78042e0b82010b83248042e0832010b843b8042e07fa010b816a8042e04b6010b805c8042e03d2010b82038042e021e010b829f8042e0a8a010b82748042e0912010b82a38042e0a86010b817e8042e0e5e010b839c8042e0732010b81e88042e072e010b81bf8042e0d2a0690805cc04840173004f005cc028c017302d5005cc00cc017305ed005cc06d4017300b90085c034c021700db0085c03740217011b0085c1d84021700770085c042c05cf042b0173c187405cf022f0173c183405cf01730173c208c02d902d5801980b56113a02d580df80b5601ba00d2812dc112c04b70023012dc1e3c04b70891012dc013c04b708b3012dc105404b70121012dc028c04b70795012dc00cc04b70247012dc174404b70877012dc0ff404b70419012dc192404b705c1012dc16bc04b705d3012dc006c04b70797012dc0d5c04b7044d012dc108404b700b9012dc07a404b70407012dc043c04b70131029f407a6006601e98051807a60bda01e98027807a6024201e98440807a6023200788098c151c026303e302a14046601460119820a804660bda011980908046600fe0119805f8046601ba011983b080466016a0119806a8046601a60119821b804660c72011983178046604620119831b80466108a01a68087c1e3c021f071d0087c028c021f04150087c17b4021f01210087c1084021f030f0087c0c2c021f06650087c103c021f02db0087c1a84021f00d50087c1a44021f00db0087c0384021f033d0087c1d84021f00b50087c10ac021f043701a1402e6006600b98051802e60bda00b98027802e6024200b9821d802e6036a00b98069802e601b600b9806e802e603d600b9808d802e60ec200b9838b802e600ee00b98357802e6021600b9830e802e60c1a00b9830b802e6033600b98118802e6088a00b98417808a2004700a30011c1054004705ed0011c013c004701210011c006c004704010011c22cc004705cd0011c008c017300b90087c22d4021f019f0087c015c021f089d0087c043c02330855008cc1e5402330791008cc23f40233002f008cc0464026301d30098c0abc0263025b02aa404660062011980178046607fe0119809080466009e011982f680466082a0119805180466116a0119844e804660f2a011983c880466033e0119842a804660b9a011980878046600ae011980b58046611b60119846c804660802011982108046608960119808c804c6026201e98276807a6091a01e982a5807a60aaa01e9835f807a60a9a01e9817f807a606ae01e981f2807a603de01e9842d807a6060201e9814f807a6053a01e9837b807a60a9201e98358807a605aa01e98156807a6057601e9816c81b42026304010098c1044026302fd0098c19fc026301e90098c0b4c063d) (ReplayFast.packedGroup 3 0x72f0186c0e7c061b03ab0186c0c2c061b02d502a340c2e05b6030c8047c0d5c011f03270047c0cac011f02fd0047c17b4011f004f0047c0484011f04010047c1084011f05230047c1204011f05210047c120c011f04e10047c138c011f051b0047c1e64011f08690047c04a4011f01250047c049c011f078d0047c1bdc011f07650047c1ecc011f02d30047c1e94011f04b10047c1da4011f05b10047c1f34011f07d70047c1ddc011f077d0047c1e04011f07870047c1eac011f08830047c163c011f00770047c1f0c011f007f0047c0374011f087d0047c1b3c011f00d30047c0344011f00a90047c02ac011f08670047c201c011f008f041a4042e05ee010b800d8042e0046010b80878042e009e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7970047c1c74011f06fd0047c2244011f032b0047c0c9c011f008f0151c199c054706830151c0a84054708510151c1bfc0547031d0151c0c7c054702f50151c0e0c0547038d0151c0b4c054704130151c0bac054708610151c091c054706590151c0a8c057308bb015cc174c057305d5015cc106405730893015cc0ae4061b08b10186c19f4061b) (ReplayFast.packedGroup 1 0x11f02f70047c006c011f00230047c043c011f004f0047c0484011f08b30047c0bf4011f010b0047c1e3c011f044d0047c113c011f))))
def a10 : List (Nat × Nat) := [(17,0x70033417c0b805702a413c09c030010007602f016808003e01d), (71,0x7003341820be05c02b815209e04e018008003b017808003e01d), (92,0x6782e815c09e04e01c80e2060027813008a03b01800bc05a02000f8074028012), (140,0x47c15c09c03d81c80e004c02280ec06002f016809004402000f807402800e), (152,0x8083801820b603f01c00c0036), (244,0x5d02b813c09c03901c009e04c02280ec06002f016809004402000f807402c014), (301,0x7003341800be05d82e0152091030010007602c), (328,0x79033c19a0b0054828813c09c049024411c08c02700f8076037010007c03a019), (362,0x2b813c07f02780f806002f015008003e01a), (371,0x8083801820ac03f01c00c002c), (383,0x25c0bc05c02c015c0ad054823011003e01800bc05800e), (389,0x7b039c17c0b805b82c8152036)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6cb0096c03d4025b02670096c09bc025b027900aa4042e09b6010b82548042e0bca010b82e68042e098e010b82258042e09a6010b823c8042e0986010b826b8042e03de010b8085804b609a2012d81f4804b609b2012d810e804b610ba012d813b804b6042e012d8133804b6019a00fa8085c058c021701ef0085c1794021700a30085c17ac0217018f0085c080c0217020b0085c01540217075d0085c066c021705b30058402ce006200b38017802ce07fe00b38267802ce06ae00b38448802ce0f1e00b38265802ce011e00b38169802ce095200b382f2802ce09aa00b3817e802ce112a00b38263802ce014600b382f5802ce03a600b38225802ce0f2200b3833f802ce098a00b3823d802ce09a600b3823c802ce098600b38090802ce080200b38208802ce084200b38482802ce0e1e00b381ee802ce07c600b3826b802ce09b200b38268802ce0c9600b3802a802ce00b200b38266802ce052e00b38159802ce07fa00b3814f802ce053a00b380598042e0d62010b805f8042e0486010b816c8042e065e010b811d8042e05c6010b80848042e06ea010b83af8042e0e72010b821680d2a00b30163042c4015604260055802a801660b9200b48011c006c004708b30011c008c00b3040b002cc020400b3010f002cc01cc00b30059012d401ce0aa2007383c9801ce0dfa087a802cc028c00b30081002cc102c00b3010f002cc12d400b3048d002cc154400b304ed002cc042c00b305ed002cc013c00b30121002cc224400b3078f002cc1e4400b30287002cc152c00b300590039c112400e701770039c06fc00e700d30039c037400e702710039c07ac00e7011b0039c01cc025b072d0096c2154025b04070096c03dc025b04450096c1554025b06b30096c0984025b06810096c19ec025b044b0096c0524025b089b0096c0c1c029d005982058016601020059808780166050e005982a5801661122005983c8801660cde0059805180166082a0059825a80166091a005982a88016609da00598085801660bda00598027801660242005982ab80166025a00598450801660602005982a680166036a005980698016601ba005980f58016601c20059808d80166048a00598151801660e5a0059844380166088a005980a3801660526005982a980166029e00598144801660aaa005980d08016604fe005983258016601660059802c808d2029f054d00a7c1524029f014f015440a4e0886029381d080a4e07aa0293821680a4e00e60293820380a4e0d660293818880a4e0cf60293816f80ed2028f010f00a3c152c028f079100a3c1e3c028f04b500a3c0a4c028f048d00a3c1544028f04ed00a3c1044028f044b00a3c051c054b05490152c0a24054b03ed0152c0dec054b06b7037440a260f220289833780a260d02028980a480a260cb60289815280a260cbe0289832e80c520293044700a4c0a4c029306b300a4c0b2c0293067700a4c19ec0293066300a4c0d7c029308b900a4c1a1c0293036b00a4c0f240293038100a4c0e240d21014782a68051e029e02888096c043c025b05570096c152c025b08910096c1e44025b066f0096c1e3c025b00a30096c1054025b04b50096c122c025b04eb0096c153c025b048d0096c13b4025b010b0096c17b4025b004f0096c0484025b04230096c0d6c025b03590096c1534025b05490096c06d4025b00d30096c0374025b01eb0096c0384025b011b0096c0534025b00670096c1cb4025b04450096c0a24025b02a90096c0e84025b03d50096c10b4025b00730096c0524025b01470096c101c025b00450096c1904025b012d015cc0c44057306b3015cc244c057302d9015cc0fec05730661035840aa60a9a02a980da80aa60a9202a9825a80aa6052602a982a980aa6031e02a9837c80aa603b602a9813f80aa6086e02a982aa80aa60d9a02a9833d80aa60d5202a9835980aa6059202a9815e80aa6084e03688144c15340513044b0144c1b7c051301d90144c063c051301a10144c154c051303d902aa40a1e1122028783c880a1e0cde028783c780a1e01460287820a80a1e01020287820580a1e021e0287825a80a1e05260287824680a1e09da0287808580a1e0bda0287809080a1e06ae0287845080a1e0602028782a680a1e0512028780d980a1e01a60287807080a1e02360287803380a1e10aa028782aa80a1e0d020287815180a1e110e0287843480a1e0cd20287833080a1e050e02a9835980aa6059202a9833e80aa6064602a9819280aa6057a02a9821380aa60d4603688151c0854054700e10151c10540547010f0151c12d4054702930151c1234054704ed0151c1044054703fd0151c0a7c0547029d0151c02dc054706b10151c1034054705d70151c177c054702bb0151c0b64054702e50151c0c44054702cb0151c10cc054703ad0151c1104054704270151c08140aa5028981ab80a260cde0289808780a26096a0289814980a26091a028982a880a2609da028982ab80a2605460289844380a26053e0289814e80a260d62028981fb80a2605760289816c80a2606220289836880a26051202a9835980aa6059602a9834580aa6074202a9833180aa6084e03688151c0a4c054702a90151c21a4054703f50151c19a4054706610151c0a1c054706b30151c0c94054703290151c0c24054702bd0151c1cbc054707390151c0f3c054703c303434043e0802010f817e8043e063e010f80478043e0f26010f82268043e089e010f83cb8043e0656010f81ab8043e114a010f823b8043e095a010f843481bda021704110085c0ffc021700330085c00c4021707950085c1e44021707930085c19bc0217008f0085c13b40217048d0085c152c021704b50085c0d5c021702930085c221c0217029f0085c0a74021706b10085c0aec021702d90085c0c44021706d10085c0a24021706b30085c0b2c0217068b0085c19dc021706630085c109c021702e50085c0eb406d1008f817e8023e0cfe031e8011c006c004700230047c023c021705510085c096c021707930085c1bf410f5) (ReplayFast.packedGroup 3 0xb38169802ce095200b38021802ce09aa00b3817e802ce112a00b38263802ce014600b382f5802ce03a600b38225802ce0f2200b38262802ce08f600b38090802ce080200b38208802ce084200b381ff802ce005e00b38018802ce016600b7826d802de025a00b7826b802de021600b780f7802de099a00b7814b802de056600b781fe802de053e00b7814e802de0d6200b7816c802de065e00b78171802de05d200b781b8802de06ea00b781bc802de081a00b78348802de09a200b7805b8051e067a014780d98051e04de014781a78051e085a02608096c136c025b04c70096c028c025b05eb0096c112c025b03e70096c0fac025b04d90096c1344025b01a10096c0874025b01b30096c1ab4025b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4d70085c1364021704d10085c192c021700b70085c1334021702970085c02fc021700b50085c10340217073b0085c103c021700d50085c0374021708e70085c042400f100bf805f8042e0486010b803c8042e0212023a805bc0164016f020b005bc084c016f075d005bc1774016900b38267802ce06ae00b38448802ce0f1e00b38265802ce011e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2d30085c12a4021700430085c1794021704c70085c028c021705eb0085c074c0217044b0085c19fc021702fd0085c0484021709050085c1c3c021703dd0085c0f8c0217) (ReplayFast.packedGroup 0 0x21708910085c1e3c021704cb0085c023c0217))))))
def a11 : List (Nat × Nat) := [(17,0x1c00cd05f02e015c0a904f02700c004001d80bc03e01d), (42,0x5e415808003901c40d8060027013007803001780b40540220090040014006), (44,0x17807c02000fa0790388124070019), (57,0x1c00cd06002f81740b804f02700c0040), (71,0x6082f81760b80548280122040), (89,0x38019a0be05d82e015209e04e02440c004e02000ec06002f010007c03800f), (91,0xf8056026010007d03c81c40d804901e00e006002d0150080032016), (95,0x4b41f80bb04f02000fa07403600f807803b010007c02c00e), (133,0x7f838017c0bb05c02b81580a904f027012206002000ec06002f010007c03800e), (135,0x38019a0c105f02e01520a00488180080018), (150,0x4041fc0f9070030416e0ac04e018007c03b01b80c005e01c)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5c30011c0354004700df042b4006e0146001b820a8006e009e001b82f68006e11ea001b82e68006e0cfe001b80908006e0842001b80178006e0056001b80188006e08b6001b822f8006e08d6001b82298006e08ce001b82328006e0bc6001b80428006e0b86001b842b8006e11da001b80508006e0182001b806f8006e0202001b808b8006e0422001b805a8006e0d96001b83968006e122a001b821b8006e0c72001b84818006e088a001b82378006e11e2001b84878006e01f6001b80238006e00360023810e8008e049a002382388008e0d9a0023821f8237200370445000dc10e400370639000dc10dc0037045b000dc114c0037081b000dc206400370467000dc11540037046b000dc11b400370473000dc0704003706d3000dc189400370425000dc069c0037022104184001e0036000780038008e0a5a002382648008e004600258205800960102010e8011c001c004705370011c14d4004707990011c1e340047001b0011c14b4004702fd0011c121c004704c90011c139c004704e50011c1214004704010011c22cc004700230012c1e4c004b044d0012c113c004b07950012c1e5c004b071d0012c1bf4004b032b0012c0c9c004b03570012c14bc004b08690012c0494004b01270012c04a4004b06f70012c1ecc004b07650012c0b4c004b07c50012c1e94004b04b30012c1eb4004b07690012c1e24004b07cd0012c1e0c004b076f0012c1dfc004b07d90012c1f6c004b077d0012c1dc4004b07810012c1f3c004b07870012c1dac004b08830012c1e9c004b08790012c0094008301230020c047c0083053d0020c14ac008307390020c1cbc008300530020c22c400830041028a4014e0e5e0053839c8014e0da6005381e88014e074e005381d48014e0d22005381df81a1a0083053d0020c112c008303e10020c1b5c008303e30020c14e4008305330020c17a40083018f0020c0164008301a10020c086c0eb5002583c980096089a0025822780096024a002583d5800960b62002583e2800960252002582f680096009e0025820080096110a0025803f8009600fa0025808a8009600c2002581fe800960566002581fc800960516002583b1800960082002583ae800960e0e002582e78009602b600258086800960f7e00258384800960d0a07c88011c001c004704c90011c17b40047004f0011c006c0047052d0011c0bf4004705350011c121c004705370011c139c004704e50011c1214004708b30011c1084004708910011c023c004701d30011c22540047078f0011c1e44004702d30011c112c004705150011c047c004705cd0011c12cc004705b10011c1794004700430011c008c004b07170012c01fc004b007d0012c03fc004b01e50012c1d84004b00610012c1d74004b004b0012c0134004b001d0012c009400a7052f0029c0fe400a708a70029c14e400a708af0029c057400a705330029c014c00eb061d003ac059c00eb016f003ac1b5c00eb01ef016e4014e0c16005382158014e1062005384118014e0b4e005380b68014e01f6005380d08014e03fe075a8011c12cc004700430011c1794004704c90011c16c40047011f0011c17b40047004f0011c121c004704e70011c1084004705310011c0d5c004700230029c0ffc00a702a70029c0aac00a708690029c01e400a7070b0029c01f400a7042b0029c1d7400a7004b0029c14bc00a704270029c0c8c00a703390029c0d240689002382988008e06ae002382598008e0086002382f28008e0992002382d88008e023e002382f68008e009e002382438008e0a6e002382738008e0822002381488008e07fa0023814f8008e053a002381568008e0dce002383678008e0d62002382168008e00ca0023816c8008e0eba0023839d8008e05c6002382978008e0cd6002381b88008e065e002383488008e067a034e8003c006c000f04010003c008c000f04cb0003c11ec000f04c50003c0bf4000f00070029c102c00a7008f0029c1e4c00a7044d0029c113c00a707970029c0cac00a703570029c21a40ded000780118001e09aa000782698001e0f32000783c68001e098a0007823d8001e09960007823c8001e0986000780908001e0036000784598001e000e005383c98014e089a005382278014e0f2a0053838e8014e0dfa005381958014e064e005380198014e099a005380928014e024e005380948014e0f66005383b28014e0f8a005383d28014e0f5a005383dc8014e0f12005383e78014e0f06005383b88014e0efe005383bb8014e0ef2005383be8014e0ee6005383c08014e0fa2005383c38014e0f76005383d58014e1106005383d38014e0b1e005384428014e0f860053806e8014e10fa005383d88014e01a6005380518014e098e005383338014e0d0600538150821fa000f001b0003c008c000f04cb0003c0bf4000f04d50003c0484000f08b30003c2244000f008f0003c2254000f078f0003c0b4c000f04c70003c12a4000f00a30003c010c000f00070029c00cc00a7010b0029c136c00a701770029c06fc00a700750029c037401a5000784488001e0f1e000780118001e0036000782658001e011e000781698001e0952000780218001e09aa0007817e8001e112a000782638001e0146000783c88001e03a6000782628001e0242000784598001e0822000782678001e06ae000780598001e02160007826d8001e025a000780038014e099a0053814b8014e00a2005382688014e06f2005381708014e05c6005383358014e05b6005383488014e10de005381bf80e6a00a304c70028c028c00a305eb0028c048400a301b30028c034c00a300dd0028c239c00a30109003c4001e09ae000780f78001e0952000780218001e0bca000782258001e09a60007823c8001e0986000780908001e02c6000780a38001e09a2000781f48001e09b20007842e8001e0416000781078001e0eba000783838001e00f20007803a8001e0b66000782da8001e000e005180298014600a2014980ba820c2028f01b300a3c063c028f00d300a3c08540d71) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2380178008e0b9a002383c88008e0bda002380278008e0242002382258008e11d6002382378008e0046002582398009603de002580128010608d2004181f48010608e20041842a80106043a0041813a80106023a004180fe803ea004b00a30012c1054004b05ed0012c23d4004b078f0012c1734004b07910012c2424004b012b0012c0d04004b0105007d4008e08de002382258008e010a002382f18008e08a6002382358008e08b6002380518008e082a002382f68008e11ea002381ee8008e07c6002382388008e08d20023847c8008e0c960023845e8008e03220208800dc028c00370415000dc17b40037004f000dc04840037001b0011c24640047045f0011c1194004705e30011c02140047) (ReplayFast.packedGroup 2 0x4b046f0012c10ec004b045b0012c114c004b08130012c11ac004b05ed0012c192c004b08f30012c2374004b02070012c10cc004b04270012c0e74004b01650012c10dc004b05fb00134008e0b86002383c78008e010a002382f18008e0056002382298008e08d60023822d8008e0062))))
def a12 : List (Nat × Nat) := [(3,0x70033417c0b805702a413c09c030010007601f), (13,0x1c00cd064030417c0bb05b82b815009e04e02400c004e01d80dc06002f016808003e01d), (17,0x3881010700304120060028013809803b01800bc05a029010007c03a00f), (18,0x2000f807883b81c00d004e024010007d03b01800ac04801d80e00640240100074034018008002800c004), (40,0x8083801820bb05702b013c09c03f81c40c003b01b80c005e02000f807002c00e), (41,0x4001fe0f2072035019e0be05b828812407e)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x46900a3c064c028f00b500a3c06cc028f011f00a3c1b2c028f010700a3c02ac028f012300a3c0524028f027b00a34052608860149822a8052608da0149823880526071a01498183805260d460149835e80526077a014981b6805260d0e014981d28052606c203b280a3c064c028f078f00a3c178c028f05cd00a3c1e44028f05ed00a3c013c028f010b00a3c16dc028f05c500a3c0094028f085700a3c027c028f01e700a3c1d84028f023300ee4042e0892010b82f18042e100e010b84338042e02160147804b8051e0bba014782e38051e00c2014784258051e01fa014781348051e03ea014780fe803ea024704490091c117c024705e30091c11bc0247027d0091c07bc024702670091c09b4024702770091c025c024705df046e4047e01b6011f806f8047e012e011f82ee8047e0b8a011f80308047e100e0866805ac117c016b0193005ac1e3c016b0085005ac178c016b0453005ac11ac016b045b005ac11b4016b05cd005ac1e44016b05ed005ac013c016b0121005ac1084016b0109005ac044c016b046f005ac02d4023f0911008fc192c023f00ab008fc0094023f0807008fc219c023f0081008fc025c023f05dd008fc171c023f0061008fc212c023f020d008fc07c411b9011382398044e08aa011382368044e08ba011382218044e06a2011380e88044e0742011381e18044e00a6011383438044e0d4a011381b080eca016b0791005ac0424016b045f005ac064c016b046d005ac1084016b046f005ac24440169010982398042608aa010982368042608ba0109823880426123e0109838f804260d520052805ac11bc016b0473005ac1e3c016b045f005ac0214016b05e3005ac1154016b0453005ac11ac016b045b005ac11b4016b05cd005ac1e44016b05ed005ac013c016b0121005ac192c016b0025005ac201c016b0867005ac0204016b0097005ac1774016b0061005ac036c016b0113005ac0834016b06cb005ac1cb4016b08dd005ac10e4016b01f3003a4008e0f1e002380158008e08be002380428008e0bc6002382298008e08d60023822d8008e0062002380178008e0b9a002383c88008e0bda002380278008e0242002382258008e004600b58239802d6016a0109808380426015601098065804260212011f82db8047e0b8a011f80128047e10ae011f804f8047e04da011f83b08047e04c6011f81338047e0856011f83078047e0c36011f830a8047e03ea011f84118047e109a011f8328805b2021304730084c112c0213045f0084c178c021304530084c11ac0213045b0084c201c021308670084c0424023f03e7008fc0fac023f0471008fc11a4023f0193008fc042c023f0097008fc1774023f05c7008fc0184023f084b008fc03f4023f0269008fc07d4023f01fd007d4042e013e010b81368042e0e82010b80fb8099a021304730084c178c0213046f0084c0654021301ef0084c099c021302690084c09dc021306cf0084c178411b900b58015802d60bda00b58027802d6024200b5805a8042607ce010981f58042608e20109823480426043a010980d9804260e5a0109808d81b2a016b044b005ac00ac016b078f005ac1734016b0791005ac17b4016b004f005ac0484016b046f005ac07bc016b00b3005ac11c4016b03e9005ac11a4016b01b3005ac1b2c016b002d005ac041401f500b3842e802ce043a00b3810c81cb20047044b0011c00ac0047045f0011c0214004705e30011c114c0047046b0011c116c004700310011c00bc004705cd0011c17b40047004f0011c0484004703e10011c0f740047046f0011c11c4004701950011c192c004700250011c201c004700230059c219c016700ab0059c0204016700970059c1774016705c70059c01840167084b0059c0834016701f1046e4020608de008183258020608a6008182358020608b60081804f8020601420081810880206015a008183a08020611ba0081830a81b82004b05b70012c1714004b07f1042b4008e07ba002382388008e07c2002382378008e0c96002381f18008e08d2002382258008e08be002382f18008e08a6002382358008e08b6002382f68008e009e002384038008e10ce00238011800960bba002580308009600fe0025810680096047a0025842c800960e26002583888009602be08308011c0f74004704710011c0f840047046f0011c192c0047045f0011c178c004704530011c11ac0047045b0011c17b40047004f0011c215c004708e90011c027c004701f303a04006e000e001b800d8008e01ca002380718117a003700a3000dc105400370891000dc1e440037078f000dc17b40037004f000dc048400370007000dc23d40037001b0011c1074004700230012c2464004b08fd0012c0c5c004b045b0012c117c004b04530012c0074004b08050012c178c004b00850012c170c004b00170012c0354004b00df004c4008e083a002380518008e082a002380278008e0bda0023847a8008e1122002383c88008e0f1e0023833f8008e0242002382108008e005e002380158008e00620023822d8008e08be002382298008e08ce002384028008e10220023840c8008e0bc6002380428008e0b86002381a98008e02ae0023801180096063a002581818009608760025800b800960132002580608009601be0025808b8009604220025805a800960d960025839680096122a0025821b800960c720025823780096004a0081842a80206034e0081812b80206049a008180c6802060c9a08dc8012c1154004b046d0012c1e44004b04730012c0e44004b00410012c11c4004b022d00124005e07f20016803ac111400eb0221003ac1b4c00eb042504184009608e6002583c7800960bda002580278009600ea00258012802060882008181eb8020607a20081822280206085a0081839680206022a06e08012c11bc004b064b0012c1734004b004f0012c0094010300fb0040c03fc010302170040c1c44040d007583c7801d60b9a007583c8801d6009e00758023801d601ee00248020c0ee40083091f0020c1aa40da5) (ReplayFast.packedGroup 3 0x147833f8051e0842014782398051e029e0147818e8051e0212014780898051e05f6014782378051e08d2014784888051e0c96014780c88051e028e015b82db8056e0b8a015b83f88025a029f045f00a7c178c029f044b00a7c0f84029f03dd00a7c0f8c029f046f00a7c11c4029f046900a7c192c029f019100a7c051c029f05b700a7c1714029f07f1004b4051e08be014782f18051e08a60147822d8051e100a014784038051e002e014784338051e010208728011c22440047078f0011c00ac0047045f0011c0214004705e30011c1184004704530011c11ac0047045b0011c00c40047002f0011c1e440047067f0011c17b40047004f0011c0484004704210011c008c028f031d00a3c0bec028f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x14f82308053e08a6014f82358053e08b6014f80188053e005e014f83c78053e0b9a014f83c88053e0bda014f80278053e0242014f82378053e07e6014f80f78053e023a014f83968053e0826014f80658053e0e7e014f81338053e07fa014f81398053e00d600fa808ec09d4023b011d00a7c07f401f50147822f8051e0bc6014782308051e08da) (ReplayFast.packedGroup 0 0x53e043a014f82238053e0896014f82248053e0056))))
def a13 : List (Nat × Nat) := [(11,0x420090018008002400c004), (13,0x7003341820be05d82e015c09e04e02400c004e02000ec05e02d010007c03a018), (17,0x1c00cf066830417c0bb05c02a0138099048018009204001d80c005e02c010007c03a00f), (18,0x2a00e804901e00e0064030014809803a005), (32,0x10007f83f41e40ee067833417c0bc05d82dc12407e), (58,0x4001fe0f2077033c17c0b704901f80fa07b0390158076022009002800c004), (64,0x9483e01c009004001f40d006001f00f0070037010007c03a01a0080030014006), (89,0xf804001fc0fa07902480f807803b01c00dc05401a), (90,0x7102000e0067833417c0bc05d82e015009c04c82400fc071030012407603001780b004001f00e8040014006), (132,0x100070033c19a0be05e02ec16e09003f01f00c0010), (133,0x2dc15009c04001fc0fa07a03901b80d406802600f807803701900c0058029013008804001f00e8068024010007802800c004), (137,0x10007c838019e0be05d82e016e09904801f80c0010), (142,0x13b05b82000fe07a03b00f8070037019009803e00f), (143,0x4bc15009c034013007803801800b0052026011008003a01a0090040014006), (145,0x3e01c00a804801fc0f407103701a00c003e01b80c004c010), (163,0x1c00cf066830417c0bb05c02dc15009904801f80c004802000f807803701900c0058026010007c03a01a00c0040014006), (164,0x10007c838019a0bb05c02dc15a09904801f00c0010), (167,0x7102020f8070033418209003f81f40c003b01c00bc058026010007c03a00f)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x850012c178c004b04610012c1e44004b067f0012c17b4004b004f0012c0484004b00250059c164c016700a90059c0354016700db0059c0374016700df0059c046c016702150059c01e4016700770059c1cb4016700470059c03dc016704450059c1884016700b3005ac0c74016b02fb005ac11a4016b00b500a3c0874028f024f00a3c11c4028f014900a3c0e34028f06cd00a3c11bc028f043f00a3c0644041100b58216802d608ce00b5822f802d6022600b580bc802d608de00b580bd802d6032200b5800b821ca016706210059c114c0167046b0059c17b40167004f0059c112c016700b3005ac0874016b0471005ac0fa4016b03e7005ac11a4016b046f005ac1d34016b0761005ac10ac0ea100b38216802ce08be00b38239802ce02f200b381f0802ce07c600b380bd802ce08de00b38234802ce002e00b380c8821ca004b00090012c1194004b08910012c1e3c004b00070012c117c004b00850012c178c004b04610012c114c004b045b0012c1734004b07910012c19fc004b05ed0012c013c004b01210012c1084004b01470012c1124004b00250059c0c74016702fb0059c11a4016701b30059c0344016700dd0059c09c40167011f0059c01e4016701910059c03dc0167046f0059c05240167027b0059c087404cd002582248009608be0025804280096009e0025809080096089600258012802ce07ce00b381f5802ce08e200b38234802ce043a00b380d9802ce01a200b3806e802ce04e200b3803c802ce01ee02668012c1124004b045f0012c0214004b05e30012c1184004b04550012c114c004b046b0012c116c004b045d0012c19fc004b004f0012c0484004b04210012c11bc004b01ef0012c0094016704130059c041c016700810059c11c4016703e90059c11a4016701b30059c064402450081822580206088e008183258020607e6008181c38020605f60081839f8020605e600818447802060cee0081820680206051a0081815d80206059a0081847b80206084e02068012c114c004b045f0012c116c004b05ed0012c0354004b011b0012c047c004b072d0012c0644004b021d0012c11a4004b03e90238400261122000983c780026000e0009822f80026010a000982308002608aa0009822e80026009e0009809080026010200098209800260152000980128002607ee00098004802ce008a00b38447802ce00f200b3839f802ce014200b38234802ce032608728040c1e3c0103045f0040c0214010305e30040c1e440103067f0040c17b40103004f0040c0484010300d50040c036c010300dd0040c037c0103011b0040c01dc010308570040c1cb4010305dd0040c177c010307610040c02cc010300b50040c093c0103021d0040c0524010100b58084802d6022600b58117802d611ca046e8059c04840167044b0059c0204016703e10059c0f9c016704730059c087408e1008183c8802060f1e00818472811ba004b08910012c1e3c004b00070012c117c004b00850012c178c004b04610012c114c004b045b0012c19fc004b05ed0012c013c004b01210012c1084004b00250040c0c74010302fb0040c11a4010300b3005a400960f1e0025822f80096010a002582f18009608a60025822d800960bda002580278009602420025821080096004a00818239802060166008182348020607d6008181f480206010204708059c064c016701b30059c047c01a1008182238020608e6008182258020608c2008182298020608d60081822d802060bda008180278020608de008181f98020610ba0081805980206070e0081817d8020611ee0081820980206081a02f28012c112c004b078f0012c117c004b00850012c178c004b04530012c11ac004b045b0012c1734004b07910012c17b4004b004f0012c0484004b03e10012c0f74004b03e30012c11bc004b04710012c11a4004b01950012c192c004b011f0012c0094010308e50040c0344010308070040c02ac010301b10040c219c0103084b0040c020402af05c7042b4008e1122002383c78008e0b9a002383c88008e0cfe002382f68008e009e002380908008e0842002380178008e0056002380188008e08b60023822f8008e08a6002382338008e08c2002382f18008e010a002380118055e08ca015780a38055e02ae0167818e8059e05f6016782348059e0366016780b38066e0292019b82378066e0322019b808f8066e0246019b808381b2a02cf002b00b3c11a402cf01b300b3c112402cf078f00b3c117c02cf008500b3c178c02cf045300b3c11ac02cf045b00b3c00c402cf002f00b3c173402cf079100b3c17b402cf004f00b3c048402cf027b00b3c087402cf015b00b3c02ac02cf010b00b3c16dc02cf05c500b3c057c02cf043300b3c064402cf046f00b3c0d9c02cf03af00b3c0ec402cf043f00b3c110402cf07ef01334055e0f1e015780158055e08be015780428055e0bc6015782298055e08b6015780188055e005e015782f68055e009e015780908055e0842015780ab8059e08e2016781f48059e07ce016782348059e08de016780c88059e03660167808f8059e02460167808381b2a02af044b00abc00ac02af046700abc119402af035300abc1e3c02af045f00abc021402af05e300abc118402af045500abc114c02af046b00abc116c02af046d00abc117402af003100abc00bc02af03ff00abc173402af079100abc17b402af004f00abc048402af042100abc087402af014f00abc0d9c02af03eb00abc11a402af01b300abc056c02af041300abc02ac02af010b00abc0fd402af05b700abc171402af015f00abc10cc02af018b00abc060c02af083d00abc055c02cf016300b3c0fe402cf009900b3c027c02cf01e700b3c1fc402cf06c103b04058e06a60163835a8058e066e016381978058e065a016381908058e0d62016384478058e0d0e0163819f8058e05a2029a80afc17b402bf009700afc027c02bf01e700afc1fc402bf076100afc08cc03b9010b80858057e0316015f80c18212a02b7072d00adc046c0d95) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4670004c1184001305e30004c0214001300090012c1194004b0025005ac0fdc016b0317005ac0114016b088f005ac104c016b0107005ac01e4016b073f005ac0284016b00dd005ac03fc016b020f005ac08fc016b0469005ac0344016b00fb005ac10e4016b01b3005ac1104016b0473005ac02cc016b0109005ac044c016b03d1005ac11bc016b072f005ac2444016b0191005ac192c016b01f3005ac1094016b0363005ac0804016b0713005ac20ac02c900b38230802ce08be00b38225802ce07c200b381ee802ce08de00b38238802ce032200b38325802ce012e00b3811d802ce081a00b3821b80bba004b001b0012c001c004b00230012c119c004b00090012c2244004b078f0012c117c004b) (ReplayFast.packedGroup 2 0x25832580096088e002583c8800960f1e002584258009611a2002580ce80096047e023a8004c001c0013001b0004c008c001308910004c1e3c001305cd0004c1e440013067f0004c17b40013004f0004c04840013045d0004c11b40013045f0004c11ac001304530004c11540013))))
def a14 : List (Nat × Nat) := [(4,0x1c00cd06082f81760b80570278138099048018009c04001d80c005e02000f8074030010), (17,0x1c00cd06082f81760b80540270132090030013808003b01800bc05802000f807403000f), (18,0x1c407c027810007e03e81e80f207203881a80cc06002700f8078022010007c034012007002800c004), (64,0x2020fe07c038019a0c906082f01700b705682a814409e04c82480fa07903b01c807c03b01c00dc058022010007c03a0180090038014006), (89,0xbe04a02020ff07003041780aa054024011807a038818007803801800b004c010), (133,0x2dc15009c04001fc0fa07a03901c40dc06a02600f807803701900c0058029013008804001f00e8068024010007802800c004), (173,0xf406e01f00f007603001780a804c01a), (175,0x3c015009c04001f40e206e03400ec07003201800a404c024010007c03a014), (177,0x7903a01b00cf06683241760ad055028812408e044021009000a)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xff007d4080e0242020380278080e0bda020380428080e043a020380ff8080e0156020382df8080e08260203821d8080e0bc6020380058080e0842020384088080e0406020b82928082e0af6020b82b58082e09f2020b82be8082e070e020b839f8082e06aa020b81798082e07fa020b82068082e0cda020b84658082e10de020b80ac8082e0736020b801e8082e0866020b804d8025a040708190101c10ec040704490101c0214040705e30101c1084040701ef0101c0804040704330101c0634040702030105c03440417027101334080e08760203821c8080e0376020384258080e0a42020382b38080e070e020381aa80e6a0403064b0100c111c040302090100c08440403024b0100c025c0403023b0100c171c0403043700d2407fe01aa01ff808d81cb20337078f00cdc178c0337008500cdc002c0337044b00cdc17b40337012100cdc0324033705bf00cdc041c033700a900cdc02ac0337019b00ffc0f8403ff03e700ffc0fac03ff04a500ffc160c03ff058b00ffc15e403ff01c900ffc212c03ff018300ffc06c403ff00d100ffc037c03ff00b500ffc177c012d019b83c78066e010a019b80648066e0156019b80548066e0b7e019b82f18066e0016019b82258066e033601ff8078807fe03ee01ff80fa807fe0b0e01ff81ee8162203ef02c700fbc162c03ef03e902bc407d6102e01f583c7807d6010a01f582f1807d6024201f580c8807d603ee01f580d8807d601a201f5806e807d601be01f580fa807fe0bbe009680fbc07dc03ff064300ffc1934109501f7840b807de0f1e01f782f1807de03ea01f78050807de041e01f7804b807de041201f782e3807de0c8a084a80fac1e3c03eb05e300fac1e4403eb05ed00fac013c03eb007900fac01dc03eb004700fac03dc03eb042d00fac082403eb071500fac083403eb021100fac1d8403eb05dd004b4066e0f1e019b80428066e0192019b80558066e0152019b80838066e0b7e019b82f18066e0016019b82258066e0bda019b80908066e033601f5824e807d60af601f582c4807d607c601f582ba807d6039201f58425807d6030601f580d8807d601a201f5806f807d6016a01f582ef8025a0337078f00cdc0214033700c900cdc02a4033705bf00cdc112c0337004f00cdc04840337064b00cdc066c03eb00d100fac037403eb00b500fac16ac00f1000b800f8002e001601f582e281c9a0393044700e4c062c039305c700e4c06740393065100e4c025c03930241011d4066e088e019b821c8066e0f1e019b80428066e0192019b80558066e0152019b80838066e0b7e019b82f18066e0896019b82e68066e0bda019b80278066e0c96019b80cd80726058601c980d380726103201c9840d80726038201c983128072603e201c9831880726041201c9812580726047601c9821b80692034f05b700d3c1714034f07e900cb4066e0c96019b83c78066e010a019b80648066e0156019b82df8066e0bc6019b82e68066e0bda019b80278066e0242019b80d88066e0322019b80cd8069e0b5601a782d48069e0bfa01a783018069e0c1201a7803c8069e0fda01a780508069e041e01a782e38069e10e601a781008069e107e01a780088069e084e016480cdc192c0337044700cdc1e3c033700c900cdc02a40337010700cdc16fc033705ed00cdc013c0337012100cdc00940337060100cdc19140337020900cdc08340337020f00cdc092c0337019700cdc01dc0337023900cdc205c0337042d038a403260bda00c9802780326024200c9806a8032601b600c9806e80326023600c980cb8032600f200c9803b803260e5a00c982d580326008e00c98216803260c4200c9832380326088a00c980bc80326045600c98416803260b7200c98367803260ec200c9800c8032602d200c9840b803260c520228801fc112c007f0791001fc1e3c007f05ed001fc013c007f0121001fc1084007f003f0064c03cc0193008d0064c03d4019300ed0064c01e40193007f0064c0374019301150064c09ac019301970064c05ec019304490064c0654019301070064c032404cd01958069806560e5a019580d980656043a019582848065607d2051080bdc08fc02f7020f00bdc037402f7050b00bdc137402f7047f00bdc112c02f705ed00bdc1b6c02f7051300bdc0f8c02f703e100bdc142402f7050f00bdc1d5c02f7064b00bdc1c4c02f7015700bdc212c02f7083b00bdc0fec02f700a900bdc006402f707e300b3c107c0bf1015780558055e035a00d2801fc141c007f044b001fc1e44007f078f001fc19fc007f004f001fc0484007f0421001fc051c007f0449001fc00fc02af044300abc1b7402af06e300abc06cc02af021d00abc034402af00dd00abc09c402af007900abc03dc04cd003f8285800fe08fe003f8225800fe0bda003f8027800fe0242003f8287800fe02ae003f8054800fe0032003f806a800fe01b6003f806b800fe00c2003f801f8059e080a016781fc823ea02af050f00abc07bc02af05e700abc140c02af050b00abc137402af047f00abc112c02af012100abc052402af00d100abc035402af043900abc06cc02af041300abc142402af038700abc0bec02af035500abc0fa402af02f300abc0e6c02af051100abc103402af043300abc192c02af08f701044052603de014982f3805260bda014980278052601b60149806e80526042a014980cb8052600f20149803b80526008e014980b8805261062014983a9805260e9e076080a3c142c028f04dd00a3c11fc028f044b00a3c1e3c028f012100a3c1b6c028f051300a3c0f8c028f03e100a3c1424028f050f00a3c0094028f00a900a3c233401a90025832580096088e002583c7800960bda002580278009602420025805a8009601a20025806a800960c7e002580d880096020e002580128051e0b6e0147800f8051e032e0147845b8051e047a014780e4808ea016b05ed005ac013c016b00db005ac0374016b0245005ac065c016b0079005ac01dc016b0713005ac205c016b0047005ac10b402f1) (ReplayFast.packedGroup 3 0x24382e38090e0346024384258090e030601dc8119c04840467004f0119c1734046705e30119c02140467020b0119c112c046701ef0119c084c0467022f0119c08b4046702330121c13c4048703e9027d408ce02420233810d808ce029202338055808ce01a2023380dd8212a045b018d0116408be0afe022f81f4815c2045b05c70116c1934045b00970116c08440411021b82f68086e009e021b80908086e01aa021b80ff8086e0c8e01488109c06cc042701910109c0344042700df0109c0854042700970109c177c0411020380908080e009e020382e68080e0bc6020380428080e0416020382248080e0896020382238080e07e6020381828080a041705ab0105c1274041700790105c07bc0417))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x20380058080e0896020382f68080e084202038101808ce04660243827b8090e0a4a024382bd8090e0b0e0243840c8090e071a024381f48090e0aea024380d98090e01a20243806d8090e01ba024381388090e03d60243803c8090e00ee024380238090e01ee024380b88090e04ce024383a98090e1062024381118090e00be024383078090e0fea) (ReplayFast.packedGroup 0 0x80e0242020380278080e0b9a020382f18080e010a020381058080e0892))))
def a15 : List (Nat × Nat) := [(5,0x2a012003801800a404c02000e804401c005), (18,0xe203e01760ae04f027012008003f01f40f2072038818009c03b01800bc04c022010007c03a0120088038014006), (31,0x38810107003341820bb05c02b815009e04e026412006002700ec06002f01600a004001f00e804401c006), (90,0x12f04f027010007e03e81d00c004e01f00ec06e022010007c03a0120088038014006), (100,0x15c09e04e01f80c004e01d80dc06002f015009804001f00e804401c006), (163,0x1c408083801820bb05702a013c09c04801f80c004e02600ec06002f014009804001f00e804401c006), (164,0x9783e013c09c04001fc0f207201f00ec06e022010007c03a0120088038014006), (171,0x12e05701c40d603e01d80c005e00e), (179,0x29406a02d013809804b), (189,0x8f84041c00c105702a00fc076033018009c04c01f00ec07003001780a003a01a008803800c004), (202,0x27412e08083801820ae05401fc0c003e01e00ec06002f01500a003400e), (205,0x38810107003041760ae054027813809003f018009c04c01d80c005e02c014808003e01d00c004401c006), (211,0x2700e803c01c00c805202000e8068022005), (228,0x2a010007d03d01c40ca03c01c00c0052026), (250,0x3880f805702a013c09c04001f80f2071035018009c03b01800bc052022010007c03a012007002800c004), (251,0x4041c00c103f01f00e0060), (255,0x2b80f403e01e00ec06002f015009803400e), (256,0x2d80f805402000fa07a03c81d80e006a034013007803801800b0052026), (257,0x8083e01c00cd06082f016e0ae054027813809003f818009c03b01b80c005e02c014808003e01d0088038014006), (261,0x3e01c009e03f818007c03801b80c804c02000f806802600e), (265,0x3e015c0a804001fc0f207603880f807003001780a404c00e), (269,0x1f00ae04f027010007f03c80ec06e03001780a804c022010007c03a0120088038014006), (278,0x1f00a804001e40ec06501c00c0052026), (279,0x4041c00c103e01cc0e0060)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1cf80e7809be05f6026f8291809be0906026f828e809be0a52026f80208149a039f057900e7c15dc039f056500e7c15cc039f04970020405b60a4a016d817d815d2016b0085005ac0324016b00ab005ac02a4016b05bf005ac178c016b05ed005ac0484016b064b005ac02d402db00d100b6c10e402db01c100b6c07c402db063101004026e1122009b83c78026e010a009b80648026e0156009b80838026e0b7e009b82098026e0bc6009b83c88026e0bda009b80278026e0242009b82108026e0876009b81818026e0136016d82d5805b60b52016d82fe805b60c0e016d8304805b60806016d8252805b60932016d8249805b6093a016d803c805b60322016d803f805b60142016d806e805b6047e016d8367805b600be016d804b805b601a2016d81fe805b60856016d8206805b60bbe016d82e3805b60872016d80d8805b605de016d8420805b60082016d821b805b602da01cf813f808ea01370891004dc1e3c01370085004dc0324013700a9004dc041c013705bf004dc178c0137000b004dc1e44013705ed004dc013c01370121004dc108401370817004dc207c0137026f004dc09cc01370285004dc0644013701c7004dc034401370439004dc026c039f043d00e7c15fc039f058300e7c126c039f004102b34071e0bc601c7806d8071e01ba01c7806f8071e00f201c7803b8071e012e01c780238071e085a01c782ee8071e0e2a005e804dc0644013705bf004dc02a401370085004dc178c0137000b004dc200c013700ab004dc1734013705ed004dc06c4013701c7004dc073c0137084b004dc10bc013705c7004dc193401370097004dc026c050f07f10143c1fec050f003b0143c16e4050f04510143c00440bdd02738042809ce0192027382df809ce0152027382f1809ce00160273840b809ce0156027382e6809ce0bda02738027809ce024202738223809ce04fe027380d4809ce0af6027380e5809ce01a20273806d809ce01ba02738122809ce00f20273803b809ce008e02738216809ce02f20273838a809ce0e32027382f0808da039701a900e5c111c0397000b00e5c06c4039701cf00e5c072c04e7084b0139c171c04e706510139c025c04e7009b0139c090404e707f10139c00f404e7005b011b409be0f1e026f8042809be0192026f8055809be0152026f8083809be0b7e026f83c8809be03ea026f82bd809be0ad6026f824f809be09f2026f82be809be0b12026f812f809be0b0e026f848f809be0e3e026f83548014a04bf0085012fc032404bf00ab012fc02a404bf05bf012fc178c04bf05ed012fc048404bf01c9012fc212c04bf0183012fc06c404bf00d1012fc037c04bf00b5012fc177c012d0025801f800960f22002583c7800960cfe002582f680096009e002580908009608fe0025826e800960a16002582818009605f60025828480096004a025f82248097e0366025f81368097e01a2025f83a48097e01a6025f807a8097e00fe025f81358097e020e025f80548097e04be026f8133809be02ea026f80b8809be04f6026f813e809be0ea6026f8288809be0a1e026f802f809be071a026f8351809be085603c68136c142c04db04dd0136c11fc04db05ed0136c013c04db01210136c108404db00db0136c037404db02150136c065c04db00790136c01dc04db00470136c03bc04db00f70136c05c404db01390136c1d4c04db08310136c017c04db042b0136c183c04db01690136c182c04db05110136c1b1c04db038d0136c0f1c04db06a30287404e60bda01398054804e6003201388012c141c004b050b0012c1374004b047f0012c137c004b050d0012c1c6c004b07910012c1e3c004b05ed0012c013c004b01210012c1084004b05130012c095c004b02630012c143c004b00250136c179c04db027f0136c192c04db00f30136c023404db00f50136c01e404db007f0136c037404db020f0136c08fc04db01970136c055c04db07570136c1c4c04db083b0136c212c04db01670136c0fec04db00a90136c00640fc5026382218098e044e026381d08098e03a2026381e18098e00a6026383438098e0d4a026381b080eca004b078f0012c0324004b00a90012c142c004b04dd0012c11fc004b050f0012c09fc0049025782898095e09be025782868095e0e36025782888095e123e0257838f8095e0d520052801fc1e44007f078f001fc19fc007f05ed001fc013c007f0121001fc1084007f044b001fc00fc04af05e3012bc021404af000b012bc066c04af0203012bc0f9c04af03eb012bc093404af01dd012bc02a404af00d5012bc07fc04af0647012bc087404af08cd02bb409360b56024d824a8093600f2024d80d98093601ba00d080eec1e3c03bb008500eec178c03bb05cd00eec17b403bb004f00eec048403bb042100eec093403bb052700eec160403bb04fb00eec13f403bb057f00eec15dc03bb081900eec06cc03bb00d100eec08cc03bb00db00eec037403bb01eb00eec089403bb022300eec01e403bb004700eec1d4c03bb083100eec017c03bb060f00eec1fd403bb05c700eec212c03bb043100eec060c03bb08bb00eec068c03b9024d83c780936010a024d82f1809360b9a024d82f680936009e024d809080936043a024d80ff809360b7e024d8055809360466024d80d9809360376024d82b8809361096024d82e3809360ca2024d812180936012e024d842b809360132024d8315809360ab6024d81fc809360476024d81b380936047e024d83fb8093600f2024d820280936080e02cc8121c1734048705ed0121c013c048700a10121c0904048707f10121c01e4048707130121c011c0ea502338224808ce0f22023383c7808ce01a20233806e808ce04e20233803c808ce01ee02668101c0214040705e30101c1734040705ed0101c013c040701210101c10840407020b0101c080c046703fb0119c02a4046700190119c0354046701ff0119c1f9c046700db0119c0374046706470119c0894046702230119c1b3c046700790119c059c046705b90119c011c104d) (ReplayFast.packedGroup 3 0x16582f1805960b9a016582f680596009e016580908059608420165840980596102e0165840c805961036016581378059601a20165821c805960382016580e7805960c4a016580f8805960c6201658223805960c96016580d2805960482016580508059601fe0165810780596047e016584398059601f60165810280596046e0165800880596008e016582138059602d2016480d2c10dc034902418223809060bc6024182f680906009e0241803c8090600ee0241802380906085a024180bc809060e2a0241811b80906047a02418120809ce0e32027382ee8025a04df08170137c037404df01c70137c01e404df00770137c063404df01850137c011c04df042d0137c212c04df060500bc4073e0cfe))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x85004dc178c0137000b004dc1e440137067f004dc026c02cb016500e0c1254038302fb02404059602da016580428059601920165805580596015201658083805960b7e) (ReplayFast.packedGroup 0 0x165821e805960b060165827a805960936016581318159a01370891004dc1e3c0137))))
def a16 : List (Nat × Nat) := [(18,0xe2038019a0c105f02ec1700b105702a013c09c04c82400c004e01d80c005e02c014008003e01d00c004401c006), (31,0x38810107003341820bb05c02b815009e04e026412006002700ec06002f016008003e01d00c004401c006), (77,0x10007c038019a0c105f02ec1620ae054027813809003f018009c04001d80c005e02c014808003e01d00c004401c006), (90,0x16e0b603e015c0a804f027010007e03e81e80f2070030013809803b01b80c005e02c014808003e01d009004401c006), (156,0x9782400e204c01f00ec06002f014008003a01a00c004401c00b), (178,0x8003e41c00be05d82e016e09903f01cc0c004e), (182,0x7c03801820b103c01c00c002c), (210,0x5b00e006d035019009802c), (227,0xaf04bc15009e04e01f80d006002700f807803701800a404c02000f807403400e), (229,0x54024010207d03d01c80e206f03500f007003201800bc052026011008003a0120088038014006), (238,0x1c407e03e41e00e006682e015c0a804f027013208003f818007603001780b005202000f8074030012007002800c004), (257,0x4041f00e006683041780b705702a013c09c04801fc0c004e01d80dc06002f01600a404001f00e804401c006), (281,0x71015c09e04001fc0f406e01f00c005e026010007c03400e), (288,0x57823c0a804f02700fc07d03d01d00d8068030013807c03b01b80c0052026010007c03a00e), (289,0x4a413c08003e81d00e403e01d80e006e024011008003e01d0090038014006), (294,0x3c01c00ae04f01fc0c003e01800bc04c02000f806802600e), (299,0x100070033c19a0be05e02ec16e0a803f01f00c0028), (303,0xae054027813808003f01f40f4072038818009c03b01b80c005e029010007c03a012008803800c004), (305,0x10007f83e41e40cf05f02ec1700b7051026412407e), (310,0x25e10007003341780b705682a013c09c04801fc0e206001d80dc06002f014008003e01d00c004401c006), (311,0x12f054027813807e03c81a80c004e01f00f006e030014809804402000f8074034012007002800c004)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f818e800fe05e2003f8225800fe0db6003f81f0800fe07ba003f821b800fe0a1e003f8325808ea004b00090012c001c004b001b0012c008c004b067f0012c2244004b003f0012c0c74004b0025002ec026c00bb01c7002ec0174036f049500dbc0bec0901005d8448801760cfe005d801f80176038e005d8126801760f1e005d8042801760bda005d8027801760242005d821080176036e005d81fd801760152005d800c8017601aa005d80ff801760fce005d806d8017601ba005d8112801760446005d802e806ee0d9e01bb803c806ee02ce01bb8308806ee008e082680dbc1084036f089100dbc1e3c036f008500dbc178c036f000b00dbc19fc036f003f00dbc071c036f01cf00dbc110c036f018500dbc0934036f05ed00dbc013c036f012100dbc207c036f01b700ddc0344037700db00ddc03740377007900ddc01dc0377004700ddc05c40377075300ddc20c40377076100ddc05a40377028100ddc08cc0377044500ddc0c1c037701dd00ddc0bec0a4d01b78210806de0f1e01b78042806de0bc601b78005806de0cfe01b7801f806de038e01b780e7806de030a01b78126806de024201b7821c806de036e01bb80dd8081610960205821780816040a020b817d8082e0a3a020b81aa8082e04160237810e80562041704e30105c148c041705270105c1c14041703070105c0dbc041703bb0348405660b8e015982f180566001601598408805660b9a015982f680566088e015983288056604160159803d8056601420159811f805660fda0159842b80566012e015980ac808de0c560237801e808de00b602368105c1944041705c70105c178c041705ed0105c013c041700790105c01dc041700470105c05c4041702550105c009c041702430105c18ac012d02058217808160886020583c880816060602058279808160ae60205824b80816040a020b82bb8082e071a020b81838082e0d46020b81dd8082e077a020b81e38082e0d22020b81b68082e0746020b83438082e06c203b28102c171c040b078f0102c0214040b05e30102c1734040b05ed0102c013c040b01210102c111c040b06510102c0774040b02510102c0954040b00770102c0284040b00ff0102c1fb4040b08570102c0264040b00fb0102c1014040b055b0102c0fe4040b04070102c0d9c059901cf80c28073e049a01cf80428073e0bc601cf82e68073e0bda01cf80278073e024201cf81058073e02da01cf80a48073e07f601cf80548073e003201cf806a8073e03fe01cf83f38073e01b601cf806e8073e044a01cf81118073e00c201cf803c8073e02ce01cf82dc8073e008e082680c2c1384030b02fb02784052603de01498042805260bc6014982e6805260bda01498027805260242014980e78052601a20149806d8052601ba0149810a8052602920185803c8061600ee0185812780616008e018580b88061603fe01858418806160ea601858055806160c9e0185802f806160fea01858305806160b8e0185810280616030a084a80e7c06dc039f01bb00e7c073c1095024d82908093605f6057080e7c0634039f05c700e7c08b4039f009700e7c0954039f00a1003b4071e0f1e01c780428071e0bc601c780058071e0f2201c782f68071e009e01c780908071e084201c7821d8071e036601c781268071e060601c780688071e01ba01c7803c8071e00ee01c780238071e02e201c780648071e04e601c780e78071e04fa01c780e3809ee0b7e027b827d809ee03fe027b822280c1a038f01b300e3c0344038f00df00e3c07ac038f00db00e3c17b4038f01c7013dc07fc04f70413013dc02ac04f5027d8221809f6087a027d82bf809f60936027d81c6809f6060e027d8351809f6077a027d81e3809f606da027d8343809f6074a027d81b080eca04f7043b013dc070404f70753013dc025c04f70873013dc1b3c04f7040d013dc00dc04f703fd013dc076c04f7043701774073e0f1e01cf80428073e024201cf80d98073e01a201cf806f8073e0bc601cf812f8073a04e705ed0139c013c04e701210139c02a404e701ff0139c191c1199025f82dd8097e09ee025f80c88025a039f004f00e7c1e3c039f008500e7c0324039f012100e7c06cc039f00d100e7c0374039f007700e7c05c4039f007900e7c011c039f00df00e7c07ac039f00db00e7c10ec039f024d00e7c178c039f05ed00e7c071c039f01ff00e7c08cc039f041300e7c02ac039f027d00e7c15ec039f058700e7c0704039f075300e7c0e34039f009700e7c1b3c039f040d00e7c0ff405dd01c7821d8071e0bda01c783238071e044601c781278071e038201c783a98071e03ae01c784398071e006e06ce8064c06cc019301210064c09ec0193021d01194026e000e009b84488026e0036009b80118026e0012009b833f8026e007e009b818e8026e004a009b83c88026e0f1e009b804d80326019201c780e38073e05f601cf82918073e090601cf82718073e0a3a01cf8131814a2038f057900e3c13cc038f056500e3c15cc038f0497013140326038e00c9821d803260192030280e3c100c038f04a500e3c1264038f047d00e3c098c092500c980b280326088600c9804280326019201c780558071e015201c780838071e0b7e01c782f18071e001601c7833f8071e0bda01c780278071e024201c7840b8071e038201c780e38073e01a201cf821c8073e036201cf84258073e085e01cf82e38073e012e01cf804f8073e014201cf803c8073e00ee01cf80238073e085a01cf80bc8073e0e2a01cf82148073e00ba01cf81fe8073e039601cf80e78097e10ca025f83998097e071a025f81838097e0d46025f84298097e094e025f81dd8097e078e025f83488097e06da025f81d18097e0d0e025f81b080eca039f058b00e7c15b4039f058100e7c128c039f04fd01314072e010a01cb80908072e009e01cb82f68072e019201cb82df8072e015201cb82f18072e001601cb840b8072e015601cb80e08072e038e01cb80688072e0b9a01cb80e58097a0383018300e0c062c1095) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xfb0099c0264026708730099c1f7c0267003b0099c1914026706350099c171c0267041b0099c18640267013300dbc20e40be5009b821c8026e0b9a009b833f8026e0bda009b838d8026e0a1a009b826f8026e0a16009b82838026e0a06009b84478026e0e7e009b82848026e0366009b80d88026e0a26009b802e8026e04ae009b81318026e0082009b82878026e0bce009b83258026e04fe009b807d8026e0e26009b811c8026e0476009b80f98026e02d2009b80ce8213200bb0513002ec142c00bb05cd002ec17b400bb044b002ec1b6c00bb03e1002ec0f7400bb050f002ec179c00bb064b002ec03ec00bb0713002ec08e400bb023b002ec07cc00bb0169002ec06741099003f8289800fe0a06) (ReplayFast.packedGroup 2 0x13001b0004c22440013078f0004c1734001307910004c013c001301210004c001c001300230004c0024004b0025004dc16640137059b004dc0fdc0137008b004dc0c5c01370045004dc104c01370107004dc02ac01370079004dc01ec013700a1004dc0374013700ff004dc08fc013700d1004dc026c026705e30099c00040267))))
def a17 : List (Nat × Nat) := [(4,0xe0066830417c0bb05c02b813c09c04c82400c004e02000ec06002f010007c03a018), (31,0x17c070030417c0bc05c02c01540a804601f80f406002000f0058028), (46,0x17c09b04041c00c105401f80f407103501980c003e01d80dc050026011007402c012), (100,0x3880ae04f01fc0fa07101d80c005e026010007c03400e), (164,0x3e015c0a804f02700fe07903900ec06e03001780a404402000f8074024011007002800c004), (172,0x1a00a804f027012007f03e81e80e407003781940c004e02600f807603701800a404c022010007c03a0120088038014006), (194,0x3801820b10380180058023), (224,0xe407103501a4052022009002800c004), (229,0x5702a013c09c04801f80fa07a03901c40c004e01d80dc06002f014808003e01d009004401c006), (294,0x3801820b103981c00c002c), (303,0x4a01f00e005401c40c003801800a404c023), (313,0x25e0ae04f02400e204c01d80dc06002f013008003e01d009004401c00b)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7f0009c01f4002700dd0009c0794002703050009c006c002701970009c1b3c002707290009c0134002705090009c1c3c002700190009c00dc002701b50009c1b7c002701570009c143c002700d10009c18cc00270187042540026000e00098448800260f1e000983c880026000a000980198002608be00098025800260cfe00098027800260242000982108002600120013818e8004e05f6001382848004e036a00138009800ae0116002b8022800ae01a2002b806e81c5a0027045f0009c1424002701530009c06d4002700330009c012c002704150009c142c002704dd0009c11fc002705ed0009c013c002701210009c00ac002700f30009c0234002700f50009c1c5c0027007f0009c01ec002700dd0009c0794002701970009c00ec0027003d0009c055c002700d30009c0fe4002703fd0009c0064002704130009c041c002708050009c212c00270013004dc0624013706f9004dc076c01370437004dc06a4013702ef004dc144401370679004dc247c01370513004dc05dc03c5004b82f68012e009e004b80908012e0a06004b8051824620057045f0015c142c005704dd0015c11fc005700330015c17b40057004f0015c0484005704210015c10ec005701b50015c0c0c005700d10015c036c005700dd0015c0854005701390015c09b4005701970015c1c5c005700770015c144c005700470015c03bc005700f70015c05bc005707530015c20c4005707610015c182c0057060f0015c10ac005701690015c1b1c005705110015c143c005706a30362400260066000983c8800260f1e0009802780026024200098225800260036000981f1800260012002b8284800ae0116002b8022800ae036a002b8068800ae01ba0716800dc00cc00370791000dc1e3c00370121000dc144c00370897000dc06fc003702d5000dc03d40037010701194002608960009822f800260a160009826e8002608fe00098019800260bda00098027800260242000981f18002607c200098284800260a1e000980da8002602a6000982f3800260012001b83a48006e01a2001b80ab8006e01a6001b803f8006e041e001b80468006e01ea001b80548006e032e001b83ab8212a001305ed0004c036c001300d70004c07ac001301390004c065c0013003b0004c1b7c001308050004c0fe40013018f0009400161122000583c7800160b9a000583c8800160cfe000582f680016009e0005809080016000e0005821080016001200058204800160b62000582f28001600860005816b800160e1a0005818f8001608960005820b80016060a0005818180016082a0005800d80016010a00058002800ae005e002b80158012e0062004b80258026e08b6009b82358026e08a6009b82348026e0366009b804d8030e07ce00c382388030e043a00c380ad8030e015600c380858030e001a00c382e28030e013200c3804e80132013701b3004dc114c0137045b004dc0214013705ed004dc11bc01370191004dc047c01370123004dc041c0d95000582d8800160812000582f680016009e000580908001600f20005803f8001600fa0005806e800160d9e000580268001601aa0005800780016001a000580028026e0b7e009b80548026e08a6009b84038219a009708910025c1e3c009700850025c112c009700430025c1794009705b10025c1024009705cd0025c19fc009705ed0025c013c009701210025c00bc0097002b0025c00c40097045b0025c11ac009704530025c11a4009704730025c1c3c009703dd0025c11bc009704710025c06440097064b0025c024c009705c50025c201c009708670025c1b9c009700610025c01940097020d0025c08f40097004b004dc1d2c01370713004dc05841061009383f88025a004705c50011c171c1095001b82258006e0f1e001b80218006e0bca001b82d88006e0f22001b82f68006e009e001b80908006e08be001b82848006e0056001b803c8006e00fa001b806e8006e022a001b81358006e0e52001b800d8008e0892002380d98008e032a002380688008e020e0023807a8099a0037045f000dc013c003705ed000dc01fc00370197000dc00ac00370791000dc1e3c00370121000dc051c0037008d000dc03d402f500098448800260f22000983c7800260cfe00098027800260242000980038002608420009800d8002600120023816b8008e08ae002382578008e0e1a0023818f8008e0056002380738008e010a002382258008e060a0023825b8008e0046009380d98024e0192009381198024e097e009380838024e07ce0093818b8080a0047078f0011c12bc004700850011c115c004700e70011c00ac0047004f0011c0484004706ef0011c066c004701910011c0114004700010011c01e4004700a1043940026003600098448800260f22000983c7800260cfe000982f680026009e0009809080026000e000980048008e082e002383918008e063a002380118024e0136009380748024e012600c380738030e0bc600c382348030e08ba00c3822d8030e08d600c382298030e08aa00c382338030e08c200c381f18030e07d600c381f48030e06aa00c381c38030e08e600c382378030e08e200c380f78030e043a00c383258030e004a00c381338030e04d600c381388030e04ee00c3803c8030e019e00c3842e8030e008a00c382098030e015200c3804081192013705ed004dc013c01370121004dc11fc013704dd004dc142c0137045f004dc141c01370503004dc03ac01370509004dc1b74013703e3004dc0fac013703e9004dc0d5401370387004dc179c01370513004dc1444013701ef004dc08740137064b004dc009401370267004dc09a40137026b004dc09d401370279004dc065c01370079004dc1cb401370747004dc1c4c01370047004dc02a401370169004dc011410610025820b80096087200258061800960736002583968009608660025810c808220047078f0011c03140047002b0011c117c004700e90011c178c004704690011c0f8c004703eb0011c0fa4004704730011c053c08e1) (ReplayFast.packedGroup 3 0x2b810a800ae113a002b838b800ae00ee002b82d5800ae008e002b807b800ae02de002b8009800ae0016002b80a9800ae04e6002b80eb800ae03b2002b80c8800ae0036002b81f0800ae07ce002b827f800ae0b06002b82c5800ae033201c0800dc17b400370589000dc097c0037057b000dc0f7400370831000dc1d4c00370587000dc05a40ec1001382258004e08e6001381f08004e07ba001382378004e08e2001380c88004e0c9602088004c0014001300330004c22440013078f0004c19fc001305ed0004c013c001301210004c001c0013047f0004c13740013050b0004c117c001300090009c1024002705b10009c1794002700430009c0b5c0027070d0009c1c5c0027031f0009c112c0027))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4b80b78012e0286004b81168012e109a004b84258012e0b72004b80b48012e07f6004b80548012e0032004b83f081d82006f044b001bc11a4006f03e3001bc0fac006f0473001bc11bc006f01ef044b400ae0896002b8042800ae0bc6002b8019800ae009e002b8090800ae0876002b80da800ae01a2002b806d800ae01ba002b80f5800ae01be) (ReplayFast.packedGroup 1 0x4b80dc8012e037a004b80428012e0bc6004b80198012e0bda004b80278012e0242004b838b8012e00ee004b80238012e01ee))))
def a18 : List (Nat × Nat) := [(2,0x1c00cd06082f81760b80570278138090030013808003b017808003e01d), (4,0x38019a0c105f02ec1700ae04f027012006002000ec06002f014008003e01d), (9,0xbc04041c00c104801f80ec07103000e0052010), (13,0x25011c08083e01c00c105402700fc07803881800b405601d80e0060029013008003e01d009002800c004), (17,0x7203501980520250110048014006), (18,0x1f00f1076034010007a03c81d80e807003780f807803b01c00c405e01a), (21,0x2020e006082dc15c0a804f0270120071030013c09803b01b80c005e029010007c03a006), (27,0x4041c00c104f02400e006002780f806e02f010007c034010), (37,0x11e07c02dc15009e04e02000fa07903901bc09e03b01b80c005e029011008003e01d009004400c004), (73,0x2a00e806801e00e00640300148098048014)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x383e98000e0f06000383bb8000e0efe000383be8000e0ef2000383c08000e0faa000383c38000e0f9e000384418000e0ed6000383d38000e1112000383ce8000e00060005832b81d8a0003004f0000c0484000300070000c22440003067f0000c1e3c000300050000c0004001304170004c1c8c0013031d0004c0024005700e70015c03a4006d0009822f8002601d600098284800260dba000981f1800260a26000980f78225a000308910000c0014000308630000c00cc000307910000c1e3c0003067f0000c17b40003004f0000c0484000300070000c1084000300090000c178c000300850000c00ac0003031d0000c1c34000304090000c048c000300010070c034401c300db0070c037401c302150070c227401c307170070c01dc01c305ab0070c101c01c300450070c011c01c300f70070c10b401c3016f0070c03840267000b0099c04ec02670133009ec0bec027b014b009ec0934027b0185009ec14a4027b0753009ec026c027b0761009ec149c027b042b009ec0e14027b03b901e5404ce1122013383c8804ce0ae201338278804ce0af2013380a3804ce02660574809dc035c027703fb009dc02a402770019009dc1f9c0277013b001e404ce0bda0133840f804ce1062013383a9804ce013601338327804ce0ec201338141804ce0c1602068070c0384026700df0099c17b40267045b0099c11a4026702fb0099c1184026700a30099c170c026708d70099c019c026708570099c02640267001d0099c2014002d00018042800060bc6000180198000602420001821c80006037e000180de800060372000180998000605f6000180a1800060016000180a580006049a000180c2800060a4600018271800060a52000180a68000600f6000180508000601ba0001806a800060152000180a78000607ee00018022800060002013d801d804f6027a07de80a7c1204029f018500a7c0934029f084b00a7c008c029f009700a7c215c029f043300a7c0634029f051b00a7c05b4029f036700a7c0e840761014d8019805360bda014d8027805360242014d838b8053600ee014d82d580536008a014d82168053607a6014d81e880536088a014d81e080536074e014d80ff805360d22014d805480536085e084a80a5c17b40297004f00a5c0484029700a3048c4050e0bda014380278050e0242014382398050e08c2014380518050e01aa014380ff8050e01ba014382228050e00ee0143821680f4a026701b90099c06f4026701bf0099c10e4026700850099c178c026700330099c013c026701210099c11a4026704950099c13cc026705730099c125c026705710099c13c4026703030099c15e40267000b0099c1e64026707a30099c1054026707a10099c1d9c026707cb0099c1db4026707750099c1dec026707850099c1e2c026701430099c01ec0267013300a5c0fdc0297004500a5c00040297003b00a5c04f40fbd0143838b8050e00ee014380238050e085a014380b78050e07a6014381e88050e0782014381e18050e074e014381d48050e0f6e014383e381f02026704f10099c15c4026704950099c0284026700dd0099c0354026700a90099c212c026700230099c025c026708570099c10cc0267018d0099c156c0267016d0099c0d9c026703a101d84048e1122012383c78048e010a012382f18048e10c6012380198048e0f22012380278048e0242012380038048e08420123821d8048e036a012381818048e01a20123820a8048e01b60123806e8048e01ae012380f58048e01be012380a68048e042a0123844e8048e0e2e0123803b8048e0b56012382038048e008a012380238048e01ee012382168048e02de01238091804ce0016013380a9804ce04e60133801d804ce0022013380998050e0286014b82218052e028e014b827f8052e0b06014b840f8052e0136028480a3c0e84019d0143812f8050e103e014380a18051e050a014782bd8026a0287081900a1c10ec0287019100a1c09fc0287009700a1c076c028705c700a1c10dc0287013900a1c189c03450133821d804ce03ae013380ec804ce0306013380998050e02720143827f8050e074200ce809cc20340273080f009cc1c0c0273014b009cc107c0273063b02fa404ce0322013380c1804ce04be013382bd804ce101a013380e0804ce0e060133831d8052a0247043b0091c17b40247045d0091c11b4024704730091c033c024703a70091c0e84024708bb0091c11bc024700c30091c06440247027f0091c025c024704710091c1774024703b90091c1d840247042b01e54033e0cde00cf81e88033e062200cf81ea8033e0d3200cf81e080e4a0187046f0061c0644018700970061c177c0411002b83c7800ae010a002b8019800ae0f22002b8027800ae0242002b8225800ae018a002b80158030e07ee00c380228030e0e2e00c3803d8030e01ba00c380688030e036a00c3801b8030e000200c3801d8030e027a07de8015c112c005700850015c178c005700330015c17b40057004f0015c04840057002b0061c00dc0187000b0061c07dc018702c30061c0b14018700c30067c0f8c019f03eb0067c160c019f05890067c192c019f004b0067c0344019f00db0067c0374019f00d70067c0914019f07170067c01dc019f07130067c011c019f009b0067c0fec019f00a90067c0064019f07e70067c04ec007900c5801980316024200c580df8031605aa00c58083808ca018704f10061c15c4018704950061c178c018700330061c0214018701210061c013c018700370061c002c0187044b0061c17b4018701f70061c15e4018703e10061c15d40187064b0061c012c018700d10061c036c018700dd0061c035c018702450061c1c5c018700770061c1c4c018700470061c026c018703fb0061c02a4018700190061c1f9c0187013b001e4026e0bda009b83a98026e1062009b80b481d82009700850025c178c009700330025c0484009701bd0025c06e40097004b004dc0284013700dd004dc0354013700a9004dc212c01370023004dc0634012d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8968015c00cc005704950015c15c40057055b0015c0544005700110015c04940057003b0015c21c40057007b0015c034400570145003b40026010a000982f18002600660009821d80026036a000980a98002601a20009806e8002603d600098082800260e2e000980ec8002603ae0009807c800260b5600098022800260c5e000980c1800260c8a084a8002c112c000b00330002c0484000b046b0002c114c000b00370002c1194000b01930002c0494000b012904354000e0e36000382868000e09be0003823f8000e0a160003822f8000e0a0a000383cc8000e02a2000380928000e0252000380938000e0f1a000383b28000e0f66000383d28000e0f8a000383b48000e0f5a000383e68000e0f12) (ReplayFast.packedGroup 2 0x58042800160bc60005839e800160b9a0005801980016009e000580908001608960005800280026001600098004800de005600378182800de07c6003781f5800de07d200378446800de0d06003781c3800de0e7e00378179800de07fa00378206800de0e4e00378008800de0ac6003782af800de03de))))
def a19 : List (Nat × Nat) := [(0,0xe0066830417c0bb05c02b813c09c048018008003b017808003e01d), (1,0xe407003501900c50540278120084030013c08a03e01d80c0050022010007c01c00a), (2,0x80838019e0cd06403141820ae05502a013c09c04801a80c004f02280ec06e03001780b0052022010007c03a00a), (21,0x78038019e0c806282b813c090038018009e04501f00c005e029013008804001f00e8068022004), (37,0xf805b82b815009e04e02000fa07903901bc09e03b01b80c005e029011008003e01d009004400c004), (77,0x47013807d03901680ac03b011008003e01d009002800c004), (97,0x5e02500f807002a012008003b01c40c003801800a404c010), (98,0x3880bb057027810007f02780ec06002f013008003e01a), (103,0x2000ff07b03c01bc0ce05f02ec1700b705702580fc06e), (156,0x14e06701b80da06602d01580a004f0260120044012007002800c004), (157,0x12f048017c09e03b01800bc04001d00d004401c00b), (165,0x2dc15c0ac04f027007603701800bc05a02000f807402200e)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x77d0004c1e04001307870004c1634001300050004c1a44001307b50004c10bc001305910004c212c001307c30004c0fd40013058f0004c1ebc001306b10004c17fc0013033303de4001606ae000583c9800160f2200058337800160802000581d3800160d360005819a80016066200058188800160d620005815f80016051e0005814f8001605a602b48001c00c40007002f0001c0ffc0007050f0001c141c000703570001c142c000704dd0001c11fc000704010001c013c000701210001c1084000706e10001c1d7c0007012b0001c12bc000705030001c0b4c000702a10001c0be405610001802780006024200018003800060002000383c98000e0f2a0003800180016082e000580028002601c6000980738002601d2000982308002608d20009834180026063a000983918002607c6000981f48002608e6000982388002602ee000980df80026113a0009813581d52000b04170002c0484000b045f0002c0394000b00eb0002c140c000b05090002c1a0c000b031d0002c1c8c000b03e30002c0fa4000b05130002c1444000b01770002c06fc000b089d0002c09ac0ea9000380008000e0f26000383ca8000e0066000382268000e089e000381938000e06560003837e8000e0e3a000383cb8000e0bda000380278000e0242000380038000e0842000380028000e0006000980048003e007a000f800c8003e001e0037801d800de009200378068800de01a600378207800de010e00378051800de01520037801b8018e00f6006380088018e118a006382ad8018e0d060063817d80c72006f0717001bc01dc006f0407001bc04fc006f001f001bc00dc00c704090031c1c3400c706710031c1a0c00c7030f028b4012600660049809080126037e004980a28012600ee0049803d801260022004982a0801260eb200498277801260922004980298158a00770033001dc17b40077004f001dc04840077043b001dc06d400770153001dc055c007700d1001dc034c0077001f001dc021c00770089001dc02a40077002b001dc102400770037001dc01ec007701e5001dc00440077003b0024c15740093048f0024c02540093084b0024c18bc03b50037838b800de00ee003782d5800de080e003780b9800de101200488015c0b5c0057070d0015c0c640057068301814003e0032000f80198003e0bda000f80278003e0242000f82258003e006e000f80158003e010e000f806b8003e01a6000f80518003e0152000f80078018e00f6006381358018e0022006382ad8018e00c600e181f18038602ee05628008c054400230011001d4018e0896006382ad8018e07c6006381f48018e0ac6006383aa81582001f00330007c17b4001f004f0007c0484001f089d0007c1c5c001f00770007c0b0c001f01f70007c0b9c001f04070007c05cc001f016f0007c04fc001f06830007c007c001f08090007c0124001f04090007c003c00c702d70031c00ec00c7031f0031c018c01c3024d004d4035e006600d780df8035e028a00d780a08035e00ee00d7803d8035e007600d780088035e0ab600d781f18158a005700330015c00ac01a10019801980066009e001980908006601ba0019800c8035e027e00768015c00cc005701bf0015c0514005701410015c01dc0057001f0015c01ec0057002b006bc00ec01af03e3006bc00440ac5003d83c9800f60f2a003d8019800f60b7e003d82e08091a006f0153001bc06d4006f043b001bc00cc006f0121001bc0064006f00d1001bc034c006f0087001bc02a4006f0037001ec01ec007b01e5001ec00ec007b009500eb400de009e003782f6800de02a60037800f800de0e2e0037803b800de02e60036800fc16dc003f001f045b400de080e003782d5800de0876003782f6800de100600378404800de0092003782d8800de001e0037801d800de00c6003780ef800de0ec2003780eb800de0c1a003780c5800de032605f0800cc00cc003305ed000cc013c00330121000cc036c003300dd000cc035c00330197000cc1c5c00330077000cc00ec003305ab000cc101c003305a5000cc05cc0033013b000cc003c003308090024400260066000980908002608ba000982368002608b6000982358002608a60009822a8002608ca000983cc80026024a0009809480026024e000983c6800260eca000983d9800260f52000983b5800260f9e000983b8800260eee000983be800260f02000983c3800260f5600098441800260b1e0009803b800260f860009806e8002610fa000980688002601a60009804380026011200098054800260156084a8001c1e4c000707950001c00cc0007044f0001c1134000705ed0001c013c000701210001c13740007045f0001c1414000700030004c0544001300a90004c0064001302470004c174c116d00058000800160f26000583ca8001600660005822680016089e000581938001606560005837e800160e3a000583cb800160bda0005802780016024200058003800160842000582e6800160e7a00058123800160826000582df8001601460005805480016015600058001800160bc60005804280016000a00098004800de00160037801b800f60056003d801e8038601a200e1806d8038601ba00e1808280386023600e1844e803860e2e00e1803b8038601f200e18086803860b5600e1802280386008e00e180b7803860c8a00e1822280386103a00e1804d808a2007b0033001ec1e4c007b06fd001ec0484007b0145001ec0504007b0077001ec01ec007b003b001ec00f401c300110070c0ff401c3073f0462400de010a003782f1800de0b9a00378019800de0bda00378027800de0242003780da800de02a600378068800de01ba0037806b800de020a0037808d800de113a0037803b800de00760037807c800de021a00378216800de002200378220800de088a003781ea8158a001300850004c178c001300330004c114c001304650004c1184001306830004c0c74001302fb0004c11a4001301b50004c064c001300d10004c03740013011f0004c01140e2d) (ReplayFast.packedGroup 3 0x5ed0007c013c001f07410007c026c001f07530007c168c0fd900098003800260a1e000982858002609ba0009823f800260f2a000983c9800260cfe000983c8800260f1e00098000800260802000982f680026009e00098090800260842000980048003e00f2000f80218003e008a000f82578003e05a6000f818f8003e05f2000f82818003e0146000f80958003e003a08fc8004c141c001303570004c14340013050b0004c1e64001304dd0004c11fc001304df0004c1c6c001307910004c1e3c001303ff0004c00bc001300310004c000c0013042d0004c01c40013034d0004c0d2c0013033b0004c0cf40013033f0004c1e7c0013079b0004c1e94001307690004c1f34001307d30004c1ddc0013))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4010019c003c006700470019c07cc0067074b0019c216c006702070019c1d5c006705050019c05740067084b0019c12bc006703f50019c16dc006702d30019c0a54006708690019c1b9c006703fd015a4006601fe00198325800660bce001982e6800660242001980178006600620019806680066001e001980238006603e600fa8007c01fc001f) (ReplayFast.packedGroup 1 0x19c17b40067050f0019c192c0067023f0019c1c4c0067020f0019c179c0067050b0019c13740067047f0019c137c0067071b0019c17340067))))
def a20 : List (Nat × Nat) := [(0,0x7003341820be05c02b813c09c048018008003b017808003e01d), (1,0x4781f00e0066830416e0a804f0244100071030017809c03b01b80c005e028010007c03a00f), (2,0xe203fc1ce0cf066831c1820be05c028813c0920488238114016), (4,0x23c0ff07c03b81c00cd06082f81700ae04f027010007103501980c004e02000ec06002f014008003e01d), (7,0x11f04e01f40e807202d0158076038019008804001f00e8048014006), (8,0x110048013c092030014808002200e), (12,0x8f82700fa07903901bc0b403b01b80bc04402000f807402400f), (15,0x12005001e00c004001d00d004401c005), (21,0x4001e00e006082f81700ae05402781380980480100060020), (25,0x8f83e01c00d0067830415009c04882000fa07103501980c003e01d80dc05002000f8074014006), (30,0x2e815c09e02000ec06002f011808003e01d)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x658042801960bc600658225801960f260065833f801960802006582f680196008a0065801b801960dd6006582bf8019605a60065809580196063e0065817c8149a008b03e10022c06c4008b01ad0022c1bb4008b057b0022c0b4c008b00230022c0c7c008b02f90022c1494008b00490022c0704008b09030022c0304012d003780c8800de0c9600378104800de04220037810c800de012e00378396800de0c8e00228004c1e4c0013067f0004c1e440013031d0004c0adc0e49000380008000e000e000382838000e06ae000383ca8000e0f260003833f8000e0f1e000382f68000e009e000380908000e000600098284800260dba000981828002607c6000981f4800260bce0009818f800260a26000982888002605a60009825780026008600098004800de022a00378456800de07fe00788004c0874001305ed0004c013c001301210004c21540013072d0004c140c0013041303a24000e0896000383ca8000e0f260003833f8000e0f22000383c78000e0002000382f68000e0242000380038000e001200038001800de01ba0037811f800de04d60037801b8011601a2004580698011601ea0045820980116020e00458051801160a06004581508011605f20045801f8011608920266801bc09ac006f01e5001bc01fc006f043b001bc112c006f0507001bc0d5c006f050b001bc1374006f047f001bc1e54006f0793001bc19fc006f078f001bc1004006f05ed001bc013c006f0121001bc1084006f03ff001bc00bc006f0031001bc0074006f0449001bc00cc006f0171001bc01c4006f0175001bc1d4c006f0065001bc1b3c006f0761001bc104c006f0107001bc028c006f03fd001bc099c006f0503001bc07bc006f02f9001bc0bc4006f06e3001bc10dc006f0169001bc20a4026d00338224800ce0896003383aa800ce04c2003380f781b8a003b0031000ec00bc003b023f000ec0454003b00ff000ec112c003b050b000ec1374003b047f000ec1734003b05ed000ec013c003b0121000ec144c003b06db000ec0f84003b050f000ec179c003b064b000ec1c4c003b000f000ec011c003b01f3000ec03ec003b00c7000ec0234003b072d000ec087c0065000380048000e000e000382858000e09ba0003823f8000e0f2a000383c98000e0cfe000383c88000e0f1e000380008000e0bda000380278000e0242000380018007600f2001d803b800760e92001d802180076008a001d80238007601e6001d80778007601ee001d806d80076042a001d82578007605a6001d818f8007605f2001d8281800760146001d80248007611ae001d80ad80076003a00378310800de0ea600378418800de0136003783b0800de0c1e00378371800de0c1606c68001c10ec0007044b0001c141c000703570001c142c000704dd0001c11fc000704df0001c1434000707950001c1e4c0007067f0001c1e3c000705cd0001c1004000705ed0001c013c000701210001c1084000703ff0001c00bc000700310001c000c006f00370043c01c4010f01750043c05c4010f07530043c0194010f04130043c028c010f00ab0043c140c010f02a10043c0be4010f02f10043c0c7c010f02b30043c0bd4010f04370043c0e34010f08bb0043c0b4c010f03f90043c1034010f05110043c10c4010f04af0043c1794010f004d0043c0784010f07eb0043c04dc010f0651041e40196089200658225801960f2a006583c8801960f1e006582f68019600ba006580468019601ea006580768019600f60065811180196043a006580328021e088606e2803dc112400f7072d003dc09d404cd0065821d801960896006582838019606ae006582858019609ba0065823f801960f2a006583c9801960cfe00658200801960bda00658210801960a1e006581f980196088e00658031801960092006582818019605420065817c80196071a0065817680196063e006581598019605e20065833c8019605a6006581fc801960626006581e480196095e00658026801960856006580328017a00c700a70031c201c00c7084b0031c219c00c707570031c083400c1005d82e68017602b6005d836580176043a005d812c80176020a005d8371801760bce00fa801bc1e4c006f067f001bc1e44006f078f001bc0484006f06e1001bc1d7c006f002d001bc12bc006f00a3001bc0b4c006f0503001bc0be4063d000380188000e005e000381ff8000e0876000382258000e0a0e000382858000e09ba0003823f8000e09be000382868000e0e36000383c98000e0cfe000383c88000e0f1e000382008000e0bda000380278000e0242000382108000e0a260003836d8000e07c2000381ee8000e0a1e00038001800de0c9600378216800de00e200378002800de085e0037801b801760076005d80468017600b6005d80d0801760092005d8053801761022005d810f80176026e005d8124808ea00b70503002dc0a8400b702f9002dc19b400b7038b017640126082a08f4801dc10b40077064b001dc179c007705cd001dc056c007706cb001dc08840077021f001dc041400770215001dc03ec0077074b001dc07c40077084300bc400de082600378051800de0a0600378150800de05f2003781c580bc2000b03570002c1ce4000b034d0002c0d2c000b033d0002c0cfc000b000503484002608960009800080026000e000982838002606ae000982858002609ba0009823f800260f2a000983c7800260b9a000983c8800260bda0009802780026024200098210800260872000980d980026035a000980d8800260a260009836d8002607c2000981ee800260a1e000982f3800260c9600098004800de01ba0037807f800de041e0037811f800de0e260037800c800de006e003b8019800ee0b26003b81fd800ee0152003b806a800ee01ea003b8104800ee0eae003b80e2800ee1076003b811a800ee02ce003b83f1800ee003a003b802d800ee0fda003b82068213a006f04dd001bc11fc006f0793001bc1e3c006f004f001bc0484006f008b001bc0c5c006f0045001bc041c00b9) (ReplayFast.packedGroup 3 0x6450038c110400e300230038c0f3c00e300970038c111400e301170396401960196006580d880196035a0065801880196005e006583ca801960f1e00658042801960bc6006583c9801960cfe006582f680196009e00658090801960b56006580218019600ca0071827f801c60b0600718260801c6004600718169801c6063e0071817c801c60a5200718024801c61206007180e0801c6018200968032c1e5400cb078f0032c1e4400cb00f70032c021400cb05e30032c002400cb044b0032c0f8400cb03dd0032c019400e3025f0038c13dc00e304fb0038c084400e301910038c192c0411006583ca801960012006581ee8019607c2006583c7801960f220065807b801960b56006580d880196035a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x793003cc19fc00f3049d003cc15ac00f3057b003cc127c00f304f9003cc15f400f30045003cc001400f30023003cc102400f305b1003cc10bc00f3084b003cc003400f30099003cc0274009900778216801de032200778325801de00e2007782d4801de0c0600778303801de0c1200778049801de02f2007782e38210a00e301910038c00dc00e3) (ReplayFast.packedGroup 1 0xf30795003cc002400f303e1003cc06c400f301ad003cc1e3c00f30085003cc178c00f3))))
def a21 : List (Nat × Nat) := [(1,0x4041c00cd06082f81700ae04f02700c004e02000ec06002f014008003e01d), (2,0x1c407f83c81c80de06783341820be05c028813c092048823809c016), (4,0x7102000c105f02e0122040), (14,0x8f84041c00d0067830415009c04881f80e206001d80dc05e028010007c03a00f), (25,0xbf04041820a803f81b80c005e01f00ec06e028), (27,0x1f00a804001f40f207603881a80cc03e01e00ec07003001500a404c02200d0048014006), (29,0x1f008003f01f40f207203701900c005f02700f807803b01b80c005e02a0130088034016), (34,0x10107f83801820be05e02e015009103c01c40de06002000f007003001780a8052026011008003a01a00c0048014006), (36,0x1e00c005a02a0100074034005), (45,0x1ca0e006683041780a80488180058028), (46,0x2020c105401fc0dc06002f80f807803b01b80c005e02a0140098034016), (49,0x3e013808003c81d80e407103701a80cc060027013007803801800a804402000e8068028012008002800c004), (50,0x1c00c105f02e015009103f01c40de060027013008003b01800bc05202000f807402e00f), (56,0x1fe0f8077037817c0a804001f80fa07903881a80cc03e01e00ec07003001500a404c02200d0048014006), (59,0x7f83e01dc0be05402000fc07d03c81c40d4066030017c09c03e01e00ec07003201800a80520260110068014006), (60,0xff070037819a0c105f02e015009e04882380f0071037818009c04001e00c005e02a014808804001d00d0058014006), (61,0x10007f03d01d80dc03e01e00ec05401a)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5f82008017e0242005f82d48017e0926005f80788017e093a005f81ab8017e0322005f80af8017e081a005f82e18017e0902005f81508017e05f2005f81598017e05ea005f81fc8017e0826005f84398017e01be06ca8026c178c009b06430026c1914009b057b0026c06440075004583ca801160012004581f080116001a004582108011600860045801880116005e004581ff801160f1e00458042801160bc6004582e680116009e0045809080116008a004d83708013600fa004d80508013601ba004d807f801360d96004d807d801360146004d805580136009a005f80c88017e03e2005f80118025a009b07950026c1004009b056b0026c1494009b009f0026c0d5c009b02a10026c0be4009b04090026c16c4009b02b30026c0fe40099004581ee8011607c20045801880116005e004581ff801160f1e00458042801160896004583c9801160cfe004582e6801160802004582f68011602420045821080116085a0045800d80116082600458083801160146004580558011600be0045800c801160ada004582518011609fa004582c0801160a4e004580028011605420045817c80116071602f0800cc178c003301c90023400360842000d8021800360062000d8017800360f2a000d83c780036010a000d82f1800360b9a000d82f680036009e000d809080036035a000d80d8800360116000d803f800360142000d807f8003601f6000d832280036001a0019827f80066094a0019801180066012e0019804c800660382001982cf800660b6e00608006c1084001b00430006c1e54001b078f0006c0214001b05cd0006c178c001b01210006c022c001b00ff0006c03ec001b06450006c0284001b01b10006c06b4001b00310006c00bc001b00090006c1e4c001b067f0006c1004001b03e10006c0f74001b00790006c097c001b00190006c008c001b000d0022c025c008b019102c34006604be001982d4800660b2a0019824e800660dce001980c880066012e001982e1800660b8e0019841a8219a001b00cb0006c013c001b01210006c17b4001b01150006c1cb4001b02210006c178c001b00850006c0284001b03e10006c097c001b01b10006c06b4001b00310006c00bc001b00230006c0064001b00970006c0264001b00450006c00340381004380328010a00bf0793002fc19fc00bf056b002fc127c00bf04f9002fc15f400bf0525002fc001400bf02a1002fc0be400bf038b01784011e0bc6004780c88011e0c960047801d8011e03e2004780118011e1096004782db8024a007700fb001dc085c0411001b82168006e0876001b80188006e005e001b80428006e0bc6001b82258006e0b9a001b82f68006e009e001b80908006e02b6001b83658006e0c8e001b82228006e0c42001b806d8006e03d6001b806f8006e020a001b807d8006e0c2a001b80bc8006e0456001b80be8006e026e001b831c8006e0452001b80ce8006e0462001b801d8006e00be001b824e8006e0b6e001a8021c10ec008700310021c00bc008707950021c1e3c008700850021c178c008700090021c112c008707930021c19fc008704010021c17b40087004f0021c0484008705ab0021c010c008f0047004ac13fc012b0583004ac1304012b02d3004ac0c7c012b02f9004ac14a4012b00a3004ac170c012b0049004ac1b2c012b0811004ac07ac012b00df004ac04dc012b0097004ac060c1201004783ca8011e0f1e004780428011e0bc6004780048011e0242004781f08011e008e009582df8025604be0095806f81b2a008f07950023c0024008f03dd0023c0f84008f078f0023c1e44008f00f70023c011c012b0043004ac16ac012b0031004ac00bc012b05e3004ac112c012b0793004ac19fc012b05cd004ac1004012b00950060c028c0183009f0060c02a40183009d0060c12e4018305210060c0b4c018302f9018f402a6001200a981ee802a60f2600a9833f802a60dd600a98293802a605a600a9817c80c7a013f0009004fc1e4c013f067f004fc1bbc013f0525004fc0b4c013f02f9018f402760bda009d80c8802760c96009d810480276041a009d81258027611e6009d8389802760b8a009a804ac16ac012b0031004ac00bc012b0085004ac178c012b05ed004ac013c012b0121004ac056c012b06cb004ac191c012b00db004ac037c012b008d004ac161c012b0191004ac04ac023d008d832380236008e008d82d5802360bc6008d82f680236009e008d811080236015a008d804d802360b3e008d82e280262011700310045c00bc011707950045c1e3c011700850045c178c011700090045c1734011705ed0045c013c011701210045c1084011701ad0045c06c4011700cb0045c0194011706e10045c10b4011700790045c13fc011704a50045c160c011700230045c021c011700fb0045c1854011700890045c162c011703e70045c1624011701910045c025c011701170045c1cb4011704450045c1884011702290045c08ac02f10089830a802260882008982c18022609fe008982168022608760089822580226088e008981f9802260886008980fc8022603f6008984238022602f20089831080722010f00fd0043c0404010f00970043c0264010f01c10043c167c010f05b70030401e6085a00798210801e600ca00798065801e60872007983ca801e60f1e00798042801e60bc600798004801e60b9a007982f6801e6009e00798090801e607c20079803c8021e04be008780808021e022e0087807d8021e0e5a008782208021e088a03ce803cc1e5400f30009003cc0f7400f303e1003cc10b400f30421003cc019400f300cb003cc06c400f301ad003cc10e400f30031003cc00bc00f303ff003cc1e3c00f30085003cc178c00f3044b003cc173400f305ed003cc013c00f30121003cc01e4010f01910043c01dc010f00f10043c15b4010f04a30043c13f4010f057f0043c1604010f00050043c008c010f042f0043c025c010f084b0043c210c010f009f0043c0404010f05b70043c1d84010f00fb0043c07cc0e29) (ReplayFast.packedGroup 3 0x4f82f18013e0b9a004f82f68013e009e005f80908017e02b6005f83658017e043e005f81108017e01b6005f806e8017e01be005f80828017e0dc2005f807d8017e0112005f830a8017e0306005f804d8017e0b8a0096800dc13fc0037043b000dc112c00370401000dc1084003703f3000dc006c00bf0413002fc028c00bf0529002fc0a8400bf02f9002fc0e3405e1001b80428006e009e001b80908006e0d96001b800d8017e01ba06e08022c0034008b04210022c010c008b03ff0022c1e54008b078f0022c0214008b05e30022c0024008b044b0022c1e4c008b067f0022c1734008b01210022c0f84008b004d0022c017c008b00450030c16fc00c3025f0030c037c0d95005f821d8017e0896))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x501000dc160c00370357000dc006c005f03e70017c162c005f002f0018c104c006301070018c028c006300ab0018c0724006305290018c0a84006302f90018c0bc4006302b30018c0bd4006304370018c22ec006303f90018c1034006304310018c02640063083d0018c079c026d002f82c1800be094a002f827f800be0062002f80178013e010a) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x78f0006c0214001b05e30006c0024001b044b0006c1e4c001b067f0006c1004001b05ed0006c1084001b00430006c003400370045000dc13fc0037056f000dc16140037) (ReplayFast.packedGroup 0 0x6c10ec001b03ff0006c1e54001b))))))
def a22 : List (Nat × Nat) := [(6,0x1c00cd06082f81700a804f027012207e038818009c04001d80c005e029010007c03a00f), (12,0x1f00a804001f40f407903901c40d403e01e00dc064030014809804401d00b0048014006), (29,0x7c02000f207603a01a007c03801b80c804c016), (35,0x1f00a804001f40f207203881a80c803e01e00dc064030014809804401d00b0048014006), (38,0x7c0380100073038818007c03701900a404c016), (67,0x4dc15009c03901c40d403c01c00c0052026012008804001d00d0048014006), (68,0x2020fe07002a00fc07d03b81c40d4066030017c09c03c01c00c0052026), (70,0x25011c05402700fa07b01d80dc060029013008804001f00e805c014006), (78,0x7c027010007d03c81d80e407102b00ec070032014808804001f00e8048014006), (79,0x1c407c03801820be05c02440fc0780300100058018), (84,0xe203fc1c00c105f02e012207c0300100058018)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := ReplayFast.packedGroup 0 0x2f8292800be0542002f817c800be071a02f0800dc064400370097000dc177c0411
def a23 : List (Nat × Nat) := [(13,0xbc04a01f00a804001e40ec07101c00c0052026), (23,0x3f41f00e006683041780aa04881e00c002c)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1170 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1170 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 61, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1170 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<189) : outRef i%2≠0 → outRef i/2<1170 ∧ newAt (outRef i/2)=i := by
  by_cases he0_1 : i<64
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<189 → wantedMask (newAt (0+i.val))=get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<189 → wantedMask (newAt (64+i.val))=get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<189 → wantedMask (newAt (128+i.val))=get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<189 → wantedMask (newAt (192+i.val))=get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<189 → wantedMask (newAt (256+i.val))=get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<189 → wantedMask (newAt (320+i.val))=get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<189 → wantedMask (newAt (384+i.val))=get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<189 → wantedMask (newAt (448+i.val))=get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<189 → wantedMask (newAt (512+i.val))=get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<189 → wantedMask (newAt (576+i.val))=get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<189 → wantedMask (newAt (640+i.val))=get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<189 → wantedMask (newAt (704+i.val))=get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<189 → wantedMask (newAt (768+i.val))=get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<189 → wantedMask (newAt (832+i.val))=get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<189 → wantedMask (newAt (896+i.val))=get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<189 → wantedMask (newAt (960+i.val))=get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<189 → wantedMask (newAt (1024+i.val))=get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<189 → wantedMask (newAt (1088+i.val))=get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 18, newAt (1152+i.val)<189 → wantedMask (newAt (1152+i.val))=get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1170) : newAt i<189 → wantedMask (newAt i)=get4 s24 i := by
  by_cases he0_9 : i<576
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
        · by_cases he7_8 : i<512
          · have h := newPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
          · have h := newPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
  · by_cases he9_14 : i<896
    · by_cases he9_11 : i<704
      · by_cases he9_10 : i<640
        · have h := newPg9 ⟨i-576,by omega⟩
          rw [show 576+(i-576)=i by omega] at h
          exact h
        · have h := newPg10 ⟨i-640,by omega⟩
          rw [show 640+(i-640)=i by omega] at h
          exact h
      · by_cases he11_12 : i<768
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
    · by_cases he14_16 : i<1024
      · by_cases he14_15 : i<960
        · have h := newPg14 ⟨i-896,by omega⟩
          rw [show 896+(i-896)=i by omega] at h
          exact h
        · have h := newPg15 ⟨i-960,by omega⟩
          rw [show 960+(i-960)=i by omega] at h
          exact h
      · by_cases he16_17 : i<1088
        · have h := newPg16 ⟨i-1024,by omega⟩
          rw [show 1024+(i-1024)=i by omega] at h
          exact h
        · by_cases he17_18 : i<1152
          · have h := newPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
          · have h := newPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg0 : ∀ i : Fin 64, outRef (0+i.val)%2=0 → outRef (0+i.val)/2<6066 ∧ wantedMask (0+i.val)=rootMask (outRef (0+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg1 : ∀ i : Fin 64, outRef (64+i.val)%2=0 → outRef (64+i.val)/2<6066 ∧ wantedMask (64+i.val)=rootMask (outRef (64+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg2 : ∀ i : Fin 61, outRef (128+i.val)%2=0 → outRef (128+i.val)/2<6066 ∧ wantedMask (128+i.val)=rootMask (outRef (128+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldEq (i : Nat) (hi : i<189) : outRef i%2=0 → outRef i/2<6066 ∧ wantedMask i=rootMask (outRef i/2) := by
  by_cases he0_1 : i<64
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.H1 := by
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
