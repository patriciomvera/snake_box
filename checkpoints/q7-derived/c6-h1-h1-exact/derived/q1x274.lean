import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2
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
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x400a7e29f4822100c6c70fc481b5ee97a308f855a09382460908293164c28b0a5c7285e8851807a41d607687221ca81b11c90723047c50c0480125057454116640f9162811404702a802c029b03c40ee06a41a60a1c282088803a086420d020c19f0668003057c14f01ec07803880df else (if page < 2 then 0x392c7312dd4b7460297ff5fa17cc5e9c5631590a5e15bc5a52a3459e2a30da52a28c2b2caccc52cb8c263094b275ff97e75f2d7bd5e997890974a5a09982620a842a42a0c29e5f997bc5e941eb28981f307bca442db8b6f06ecb6b06e4b692da17c95e9013028781330318a870408a80 else 0x3f4108b3f4d03f0adc2b60ad182c410c1f707e01fa089822a0890f5b089cff13d601c13fccfd705b016b05b8f7e3d800a63d780a53d740a43d5cf55608581960318015fa97ce5f017a95e309353384ccc36a0913331cdad332cda7606180b60017e95f346fe2d2c7342de072f2dccb77)) else (if page < 4 then 0x3368cd33370cd4337509c33651ad336d1d1478cc3930d8c3d4138c38412919a30f0c3b41311cf6188adf2ce8b392cfcfe32cf0b3b3f7d1972cf8b3d3f851aa25f50bf43010c2414492524a108f24a909124ad09224a483020b504520d4831439082e197c6e41b846e01b8c41f1089042 else (if page < 5 then 0x3a40e8f3a3514a622188560c581360217f05f557c74498e7a39d8e7539cd1e449a0e583968e573964e5b62118306079812601d7ef5eb9792375cdd43744dd044391c243b4db436d8db836d4db736e582f607581160197ee5f4d7c55eb4cf533b4cf333c0cee43190c743251bd3354cd2 else 0x20208094eed48652153b9537c71b4e394db4e314d71a9c6ab4d44582160d31550843d50f583da0f6133d4f853e04ed42004ed93b04b5937a4de537806141434d5d34a4d193454b2d2fc4becf1d460521b3c7d1833c8d21c487525f6229889621983260a182060518095fc57d65f20e97))) else (if page < 9 then (if page < 7 then 0x5790f3957955e1578d51957f551c57f9516587d51857f14d53904e3d38e54923664d9336f8dc136ecdc03710cfd33e943750ad42f50a158b50c8cae32ccc0a3070c0f3030b5f2d70b5d4e655a64e54b192c88b1c2c7cb1e4d7ca7129c931f505d41c52dd41350788f023e88f823d8810 else (if page < 8 then 0x5809606580560757ad6d447b11e847751da571d5c9566d59d567d1a44639178450514054896bf5b0512753f5500540d6b1533d4d15a2968c510943e50e943d5b0d3dc41e507a41f50a142ad0394f413cf598539f3f08fc73f153664c9566b59a965954a0f053c44f0b3ce8f375788f38 else 0x479d1d547151b1468114d44e111443f50eb43310023e40eb03a28de7346cce030f8b7d2d00a92293898024b48361ce45ab15484270ae022d071417404380ab4ad12b14abd64459156485919649592d647593164d5d312a84a917404a452904a3d28d5ced623589962749712584969259)) else (if page < 10 then 0x141c50514084fd45ac4f645a04f545904f413e10181388fa9136ceda13484c432904b812acbe5129449d125ca0712347e311dc4660f403cd0ec83b10ec03b60ebc3a40e6838f0e003460ce83330ed42f60b7c3b30b1cf163954da9593cf4a4ae52ae4a55269498124748f5233488d1f5 else (if page < 11 then 0x40649f53ea89ee3b6c9e5275c9ca26f4be626dc9ae2c089a923bc8ec239c8dd23588bd227088f21fc86e21748491ffc7fc1fdc7ed1f847e01f787e61f207bc1ec07ab1e7078e1df87761db07651f9474c1a8c6a01a706911a186851a0c669198064d192462b185060a18045e117245c0 else 0x3618d8235e4d703594d5c34f0cad32a8ca63270c943224c7d3170c4d3010c012fecbf02f90be32f84be72f7cbd32f48bc62ef4bb02eacb9e2e30b172c54b122c28b012c00afe2c0cafc2be0af12bc0ae92b70ad22b38ac02accaa22a6ca1a2860a15284116d281916928151652810a08)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x3900e10374089021007f01f407a01d048e03f80f5027008e63b18db635926c494124c482d207480d167458d16245b915d45a915c459915b4569071416d05a40c5022405d016404d01a40490033ea0fa73e94f933b64ed83b5cedc3b58ec63af4eb338d4e3238b8e253874e123824d8b else (if page < 14 then 0x169d0f843d50f31538f664394f64153cf6313c912313c50f6438d0df0600183031c062018cc32209cc31393082a30b4e4a2cd4b343698b323688551293454a3a2454d2924de52920ddd34b8d290280a460278a420274a4026bc9a12678092150846d1168459068019e066c19703f40fb else 0x53255fb532159457e947a55b948858415f1559d563558554f553554c521d2e0520d481514944c4e693924e4137e4ded3174c012fd4b8545b4c753044b990e946790e8467523b48b52272ded1d247411ce2a44a8f46aca4a3da8f69466ca4b3da11984658a0946707381cd512044785aa)) else (if page < 16 then 0x6dccc133080c04aec5f8495cafd33acc2f156ccf12bfc6b24a212861ab4a5b3a50cef193818433981f204a8e5450452ba33a0e8b3f456e25c856e15d215f65d197455d1173359ed665552955b5cd97285c7d7185a8148c523544951dd7005bb14715b816dc4b1d62c58795be5875612 else (if page < 17 then 0x62ed8ba62e58b162b18a762880360950e8c1afc50b3f2936e0f74e3f0f4960c39c5589506cce958a0dd53390e4f4a8c91702dc24a07216433ef86e633354c64bd963536c554929714481c1118c155146f28756b92c848285030512092081a370947836c055e4958cc3289cc0e5a0841b else 0x2c90b234758f1220dc99a266523e445517e46010cd43c50ef43c918a46a1190446d11a44610dc436d03b115d1c647311cd02f4fcb49792254898f155904ecf586800057e0d9e4ab129463a98e1637d8da63618d763558d363458d063398cd63318cb63258c8631d8c6630d8c263058bd))) else (if page < 21 then (if page < 19 then 0x52012775581194464ca1c207951b4dd443d0068997264498f2618985006045411484511138440112802d00b002b00a40270098021007801d006c0252d64b502d68b5329b4a6529bca3428d4a2b28c070d14d452f14c052a14a4528149c52e14c452314ac52401cce6a3470b6532dcc1d else (if page < 20 then 0x10bca583be8e4833941f01650294097023c099425209042e92f80a501c040ba1bb0b29267c296158855c183ca571584702002809514780b926800122958a5409c00041e3cefc00d428e02cc034368c28d03a0c27156435f00500152d0401128954c3078947c394d31b04d833b4b050a5 else 0x1ba024b1bf499d1160273247056905ecb4415b442e1a00b8f04d035e1b2c2473908efb0968e9615b0255308cc29337cc2815a825902f0a5d294456b4cecb284e905e309a026e08d116c30242691554be809bd16008e067c1a28c222cb142a6370cbd2890b1d09c898143fca232964efd)) else (if page < 22 then 0xd04a4f0cb8da40ba02d51f445e2098441807d0251145c2391a1026d0d003ad1f7d01023f4bad2e40ce7105cef939d091233000931ba8313165cdac4624b452d089821b040b62c6d3304a582400a606c62e353a30e8cc0802d0cf40a64706272d0592610ac102ec43f1f902562f70e78 else (if page < 23 then 0x241ccbb32e890832f090a32fccfc2430cbe24255754538c005bb9053415527a332890b5304dd645416d72414904415114f3918dc839e49063b44a5309ad1a509b026a3080b663084ce208c022e0f9c3250f8837e338d1a34054264098c22f2f88b8e2955014100441302b8cd80980314 else 0x18ed)))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 1 then 0x3e04c4018801101b6008c02c813301660474004802b00fa044c0cd8191025a046402680750222048c06e812701460204062803f007201e4033802d00c61e8406a8433073e020c00180010162008401480850076081407d80e101fe042403980130096030c0358037002e013c00e80df00ca00340128033 else 0xd400a802700b601c40308051012e02dc05080c70016012407e803d026a0c6c1a780050182006c02f810101c60224097839d0156006403b80d9001e001c350805d00a603e4094802f)
  (v >>> (15*(i%64))) &&& 32767
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x19c033019c022012402c0034062019c06700240670084003007c0610144044018c039019c067010c060001802d002c05a019c067019c0670090058004c0230020066000003d010002000d0015019000100e801600fc005014804a001c065003003c011c002016c03501180540064018 else (if page < 2 then 0x3c0590044042019c067019c067019c067019c067019c067013c010001002900ec048019c01d019c067019c067019c06701700250028053019c067019c067017806700dc017019c067012c067019c067009c05d019c067019c067017c067019c067019c067019c04e019c0140068026 else 0x19c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c05700e003e013402f019c04100a006700a8067019c036019c02e019c06700c802b019c067019c00e019c067019c050)) else (if page < 4 then 0x19c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c06700c4067019c067019c030019c067019c067019c067019c067 else (if page < 5 then 0x19c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c012019c067 else 0x19c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067))) else (if page < 9 then (if page < 7 then 0x19c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c0670154067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c0670158067019c067019c067019c067019c067019c067019c067 else (if page < 8 then 0x19c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067006c04c019c067019c067019c067019c067019c067019c067019c067 else 0x19c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c0670070067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067)) else (if page < 10 then 0x19c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067 else (if page < 11 then 0x19c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067 else 0x19c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x19c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067 else (if page < 14 then 0x19c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c045019c067019c067019c067019c067019c067019c067019c067019c067 else 0x19c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067)) else (if page < 16 then 0x19c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c01e019c067019c067019c067019c067019c067019c067019c067019c067 else (if page < 17 then 0x19c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067 else 0x19c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067))) else (if page < 21 then (if page < 19 then 0x19c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067 else (if page < 20 then 0x19c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067 else 0x19c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067)) else (if page < 22 then 0x19c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067 else (if page < 23 then 0x19c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067 else 0x19c067)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then (0x37014809c00f9c05e029013ee02f014809f0810404201d8202100f80460808403e0198403e019008c1010807c03b1f08ec7c2331e04f00f804001f00d005801d1e04f017807c02000f806802d1e04f017807c02000f806801d1e04f017807c02000f805801d1e04f017807c01f00d005801d7c03e01b007df00f806c02ff00d805c01f7c04201f007df010807c0371d08cc7013805c01e008003a01a00a47013805c01e008003a01a00647013805c01e007403401400647013805c01e008003a0140064201f00e806ed80ec03e01bec03e01b005db00f8074037d807c03a01b8c026007002000c80580280088c02600b0038010006402c0148c02600b003800c80580280088c02600b0038010006402c008b201900b8026c806402e015ae03700f805f700f805c00fb807c0320178802400a003000880380180088802400a0030010004401c008de04f017803e1c08e027007802000f005001a780bc03e00f9e02f007801ef00f803c00f3c05e00f005de01f007802e780bc02200fbc03e011007ed02680b401b0c046013003801000680280093405a01d006cd016804401b3402200d002cd01680340173402200d005c2011004800c004001200600249014806401348064022009a4032009002d20110048016900c802400f48044012007,0xef20ec50e970e6a0e3c0e0e0de00db30d850d6f0d590cf50c910c2d0bc90b650b370b090add0aaf0a810a6b0a0709a3093f08db08ae08800853082507f80794073006cc0668063a060c05de05b10584052004bc048e042a03fc03ce03a103730346031802eb02bd0259022b01fd01cf01a10173010f00e100b40087005a002d0000) else (if page < 2 then (0x2ec0f603d01ddd80f407601bbb01e80ec057ec07a03b015cdc25f37096cdc2533708fcdc2333603b00f8070037019009802d3605b00f8070037019009802d3605b01d807c03801b80c804d3605b01d807c03801b80c802d6e07701b805edc0ee037013db80dc04e017b701f80dc04f6e07701c80dedc072037013f102080c405bc406202d014f102080c405fc406202f014f101880bc05b0406202f016e202f01680a65e12d9784a65e11f9784765e1199784465c0ae01f00c005e02a013003a5c0ae03700f806002f015009a5c0ae03700f806002f015003a5c0ae03700f806002f013003b780bc04e00fde02f015803f780bc056027bc056027007cb42532d08ecb42332c05600f006002d01500900192c05601b007803001680a80492c05601b007803001680a80192c05601b00780300168090019b405a02b012fe03b01780af580ec05e02bec05e02b005eb01d80b4057d80b405600bd602f01680afb01780b40572908fca42332805400e006002901300900112805401a007003001480980492805401a0070030014809001126053019806c02e013808800d9c06e02f013ee02f013801f380dc052027,0xd620d330d040cd50ca70c910c7b0c650c4f0c390bd50b710b0d0aa90a7a0a4b0a1c09ed09be098f09610933090508d708a9087b084e08380822080c07f607e007ca07660702069e063a060c05de05b00583056d0557054104dd0479041503b103830356032802fb02cd02a002720245022f021901b5015100ed0089005b002e0000) else (0xe20510268127881840a204fe205102781278814409e04dcf037813c01f9e05f027803f3c0a204f007d34283c40da051026d3019805c028013409404400653019806c028013409404400653019806c02e01340940440066d026811401b740a204d006d1026811401b740a204d022d1026812c01b740a204d025d1026812c08bac09a04b005eb02d8134097c40d2051024d9024811401344092045004d1024811c013640a2049023e2819409a045ca04d0228017140aa04d022d5026811400b940aa04d022e2812408a005c5032812408b8a05502481168213ba084de8212fa084b682129a0847e8211da0846682111a0020008203e01e00e0060020a0030010004101f00f0070030fe03f01d80bff80fc076037fc07603700ffe03b01b80bff810407e0378203f01d80be080fc0760379d84de7612f9d84b6761299d847e740ba01f00f0076032015006a740ba03d00f807803b01900aaec0f603b00ddd81ec07602bbb01d80ac037ec076033015dd80fc07602b,0xb9c0b6e0b400b120ae40ab50a860a570a410a1309af094b08e708b9088b085d082f080107d307a507770749071b06ed06bf069106630634060605d705a9057b054c051d04ee04d804c204ac04960480046a0454043e042803c403600332030402d702aa027c024e0220020a01f401de01c801b2014e00ea00bb008c005d002f0000))) else (if page < 4 then (0xfe06f03380bf781ac09e02ffe06f03580bf881bc09e02ffe07103780bff81c40de04fe206f03380bff81c40de067e206f03580bff81c40de06b8103e81c40dbf40da065016f1036813405bf40e206d016fd03881b409bc40da065016f1036819409bf40e206d032fd03681ac05bc40da06b016f103681ac09bf40e206d035da42a36807401e00d20660320120051e40d2049014f10348124053e40e2069014f903881a4093e40d2065014f10348194053c40d2065024f903881a40cbe40d2067014f1034819c053c40d2067024f903881a40cf0206102c8087081740b2051c205f02c81470817c0ba051af03780fc06002f81680ac04efe05f027807ff817c0ae01ffe05f02b813ff817c0b601ffe05f02d813ff81840be01ffe06102f813f0817c0b601ffa05d0268076e815409a01dfa05d02a8137e81840ba01dc205d02a8077e81840ba055ba05b0268076b00d803c01800b20560240063c81840b2019f205902a8067081640aa019f205902b806788144092011e20510268047881840a204d,0xc0c0bde0bb00b820b540b260af80aca0a9c0a6e0a400a1109e309b509870959092b08fd08cf08a10873084508170801079d076f0741071306e506b70689065b062d05ff05d105a305750546051804ea04bc0458042a03fc03ce03a003720344031602e802ba028c025e0230020201d401a60142011400e600b8008a005c002e0000) else (if page < 5 then (0x17e07f02000fe07a037017807d7e07f02000fe076037017807d7e07f01fc0f4076037017807dfc0f607702fdf42f37d0b8df42837d097df425b7d094df423f7d08edf01f808003e81e80e806c02e5f01f808003e81e80e806c01e5f01f808003e81e80e805c01e5f01f808003e81e80d805c01e5f01f808003e81d00d805c01e7d03d81d40db0207f03e81eff81ec0b603bfe07b03580efe81ec0b603bfa07b03580eff81f40f603bbc85c6f2141bc84def212fbc84b6f2129bc8466f2111bc03e010007903b01d00d0038bc03e010007903b01d00b0038bc03e010007903b01a00b0038bc03e010007903a01a00b0038f20750348167c81dc0ea069bb03d80fc07803b81c80cc056ee06702b80dff81dc0ae037fe07703380dfc81dc0ae037f207703380dff81e40ee037b88506e2137b884bee212db884a6e211fb88476e2119b803c010007103701b00d0030b803c00e206e03601a00a0030b803c010007103701b00a0030b803c010007103701a00a0030b803c010007103601a00a0030e206d0348147881bc0d2051e206f0368147881bc0da069fe06f02780bf7819c09e02f,0xd0d0ca90c450be10bb30b9d0b870b710b5b0b450b2f0b190b030a9f0a3b09d70973090f08e108b208840856082807fa07cc07b607a0078a0774075e07480732071c06b8065405f0058c055e053004cc049e04700442041403e603b803a2038c03760360034a0334031e030802a4024001dc0178011400e600b8008a005c002e0000) else (0xdc05e02741340940460073701780a004e825011801cdd04e825411bba0a104e82577413a09b04ace826c12a08dbf05d827c137b409e04e026c12408a00d5d827c13608bdb05d82741377609d04d822eec13e09d04ddc028013209604a0220031b00b8050026412808800c6c826412a089d604f026012e092043005b5816c09804b824810c016b704f825c10f820b10508247401400910470230110010d0058024411c08c0440043401600a00488238118010d0058028012208e04400428412208d044e7827c12208faf04f824411f620ad04882373015809c046822810800ccd056824411b5a09d0488236b412208d042e6824411a08bad04882341173a091046822f2815409a047023011600ac80540260112086042002324152099044e482a4122089c904c8244113520990488226a4122089042e48244112087a9048822410f020790388106040f2071030c081f40f20718103f81c40830207f0388186040fe079020c081fc0f20718103f81f40e30207f03e81e6fe17dbf85e6fe171bf8506fe13bbf84defe12fbf84b6fe129bf847efe11dbf03f810007f03d01d80dc03e,0xd040cae0c580c290bfa0bcb0b9c0b6d0b170ae80ab90a8a0a5b0a0509af0980092a08d408a50876082007ca0774071e06ef06c006910662060c05dd05ae057f0550052104f2049c0446041703e803b9038a035b032c02fd02ce029f02700241021201e301b4018501560140012a011400fe00e800d200bc00a60090007a00640000)))) else (if page < 9 then (if page < 7 then (0x80830417a0b1c105f82c40830106082fc163820bf05c82c70417e0bd058ff82fc17609fff05f82ec16ffe0c105f827ffc1820bf05be082fc16e09fff06082fc177820bf05d827f0417e0bb05bfd02f81780bb05902a8135f40be05e02ec1640aa01d7d02f81780bb0590268075f40bc05d82c815409a01d7b02f81700b7059029812dec0be05c02dc1640a601b7b02f81700b7059025806dee0b704b80dfdc16e0a701bdb829c12e037bf05b829c06fee0b905b80dfc01800b105702b0150030f006002c415c0a804800c3c41820b1048e082c4152091c105882b4123620ad0548247041620ad054e082c415e091be05802bc1540a604700bbb817c0b005782a811c02ebc05802b41540a404600b3b01780b005682a814802cec05e02c015a0aa04600b3b01780ad055029011802cea05d02b81580ab05100aba815c0ac055828811402aea05d02b01560a204500abac1760ab045f582ec15a0abbb05682ac117700b005482981480880147402e01600a90530290051d00b805482981480880147402e01600a90530220051d00b805802a41480880147482a414e089e605702a014e0a2043009b9816c0a8053828810c026b7054829c10f820a104c82470414209d048e0828413a099a104e8264123820a104f8246f814009f04d025811c01ede05f028013e09a04b007b7817c0a004f826811c01ede05f028013e096047007b701780a004e826812801c,0x105410240ff50fc50f960f670f380f090eda0eab0e7c0e4d0e1e0def0d990d430ced0c970c410beb0b950b660b370b080ad90aaa0a5409fe09cf09a009710942091308e4088e083807e2078c073606e0068a063405de05af0580055104fb04a5044f03f903a30374031e02c80299026a023b020c01dd01ae0158010200ac00560000) else (if page < 8 then (0xff07b835c16ffe0f707382dfe41ee0d705bff83e41ee0b7f107683a4163e20ef0768347f81e00ef075039815c06ef007783a81cc0ce05701bbf01e00ed075039015806cf007683a81c80cc05601b3f41da0e5056fe83b41d60adf90748324153f20e907282a7e41d20e7054fb03b81d00e706302980cde80ec07403941880a40324001c20dc06c0340140060fe070037c1b40d6067017bf81c00df06d035813c05eff06f833c13ffe0df06b833ffc1be0db067f003741b40d406602700b9fa0dd0668277f41ba0d504efe83841ba09dfd070837419bf20d90648267e41b20d504cfc83641aa0c9f906c835c193e20e10688247841a20cd048e8833c192091d10678334123fe0ef06f833fb81bc0d0067832818c08ede068033c1940c6047013bb81a00cf065031811c04eee06f034019e0ca047013bbc19e08f027ef833c19604fec06e034019a0ca0460133b419a0c5046ee833418a08ded06e833418bd60cf065822f601a00c90630310110048e806c03401920c60440123a01b00d00648310110048d906483141139e0c9063821f9c19e0c9063eb833c1920c7e506a832418b0006082f81780b805802830417c0bc05c02c014004080030417c0bc05c02c00810006082f81780b80500102020c10588107041720b1020c041820b9058e082f4162041,0xf200ef10ec20e930e640e350e060db00d5a0d040cae0c7f0c500c210bf20bc30b6d0b170ac00a6a0a1409e509b609870931090208d308a408750846081707e807b9078a075b072c06fd06ce0678062205cc05760547051804c2049304640435040603b0035a030402d502a602770248021901c2016c011500be008e005f002f0000) else (0x1da06deb035f481a79c0cfca065df02fee8177640b3ae057d502ae881472c0978e047bf01fde80f6e407362031af017d680b6ac05752029a7013d28096840433e01f9d00ecd806e5c02f2a01591008c7803e3401b1600b89004c3801e1400b0107f03f01f00f00700202020fe07e03c01c00c00404041f80f807803801800808083c41c20c18083e41c20c18083e41e20c18083f41c20c18083f41e20c18083f41f20c18083fc1c20c18083fc1f20c18083fc1fa0c18083fc1fa0f98003fc1f40f607702f80fdfe0fa07b03b81bc0be03f4041fe0fb077c001fa0fa07a03b017807c8003f41f40f406e02f00f90007e83e81d80dc05e01f3f41f40f4076037017807c8083f41ea0edff07d836c177fe0fb07582effc1fa0fb05dc001f20f607a03a0170078f907b03d01d00d805c01e2000f907b03a01b00b803c4001f20f40740360170078,0xa290a1409ff09ea09d509c009ab09960981096c09570942092d0918090308ee08d908c408af089a08850870085b08460831081c080707f207dd07c807b3079e07890774075f074a073506de06870630060005d005a005700540051004e004b00480045003f903a30373031c02c5026e021801e801b9018a015b010400ae00570000))) else (if page < 10 then (0x3f81e607e009fe03cc0f8013f807981e0027e60f0038004ff81c009303f0183f81c007e030004ff01c009303e0183f01c007c030004fe01c009303c0183e01c0078030004fcc1c0060009f003301260600267003300c004c009f003201260600247003200c0048009f003001260600207003000c0040009f982d806c013f8057024c0f002ef305700b8027e60ac016004f8015809303000b380158060016004fcc150028009f002a00c0028009f0024c0c0023f304f0078027c009c0498180039c009c0300070027c00980300060027fc0f304801f8021f80f304801f0021fc0e004801f80c0010fc07002400f80600087c03801200780300043cc1c009003000438012007303000438019c0900300138021c00cc0480180098010e006402400c004800870030012006002000438015809003000b0021e60a804800a0021c00a80480180050010e005182400c0010e004e02400c001c00870026012006000c00438012609003000438012006000980433c18a0c102781140839e0c505d813c08a03bc505d82dc08a03b01bf14189c5022404103fe07ffd03efd81efe40f3ee077f503af981cfc40e3de06f,0xd560d270cf80cc90c9a0c5e0c220be60baa0b6e0b320b030ac70a8b0a4f0a1309d7099b096c0930090108d20896085a082b07ef07c007910755071906dd06a10665061c05d3058a054e051204c90480043703ee03a50369032002e4029b0252021601da0191014800ff00e900d300bd00a80093007e00690054003f002a00150000) else (if page < 11 then (0xe0066028c0c004ce00660180098023e0064028c0c0048e00640180090023e0060028c0c0040e00600180080023f305b00d8047e60ae017008fcc15802c011f002b01460600167002b00c002c011f982a0050023e0054028c0c0028e00540180050023fe07982780fc01efc07982780f801ef807982780f001ef307802780e001ef307002780c001ef3066027809801ef305d027807401ef305b027806c01ef3057027805c01ef3056027805801ef3054027805001ef304f008c03dfc0f304e01f8039f80f304e01f0039f00f304e01e0039e60f004e01c0039fc0e004e01f80c001cfc07002700f806000e7c03801380780300073cc1c009c03000738019809c0300130039c00c804e018009001ce006002700c004000e7982e813803a00e7982d813803600e7982b813802e00e7982b013802c00e7002b01380600160073cc15009c01400738015009c03000a0039c00a304e0180039e609e04e0078039fc0f304c01f8031f80f304c01f0031f00f304c01e0031e60f004c01c0031fc0e004c01f80c0018fc07002600f806000c7c03801300780300063801980980300130031c00c804c0180090018e006002600c004000c7982e813003a00c7982b813002e00c7002b01300600160063cc15009801400638015009803000a0031e609e04c0078031e609c04c0070031c009c04c0180038018,0xf9c0f600f240ee80eac0e700e340e050dd60da70d6b0d2f0d000cc40c880c4c0c100bd40b980b5c0b200ae40aa80a6c0a3009f409c50989094d091108d5088c084307fa07be0775072c06e306a7066b062f05f305aa056e052504e904ad0471043503f903bd0374032b02e202990250020701cb018f0146010a00c1008500490000) else (0x3f01e60b603e00dbe01e60b603c00dbcc1e00b603800dbcc1c00b603000dbcc19c0b602700dbcc1980b602600dbcc1740b601d00dbf81e60ae03f00bbf01e60ae03e00bbe01e60ae03c00bbcc1e00ae03800bbcc1c00ae03000bbcc19c0ae02700bbcc1980ae02600bbcc1740ae01d00bbcc16c0ae01b00bbf81e60ac03f00b3f01e60ac03e00b3e01e60ac03c00b3cc1e00ac03800b3f81c00ac03f0180059f80e005601f00c002cf807002b00f00600167983801580600167002b00e606001670033815806002700b3cc1980ac02600b3801980ac0300130059c00c8056018009002ce006002b00c00400167982e815803a0167982d81580360167982b815802e0167f03cc15007e0147e03cc15007c0147c03cc1500780147983c01500700147f038015007e03000a3f01c00a803e0180051f00e005401e00c0028f307002a00c0028e005401cc0c0028f306702a009c028e006702a00c004e01479833015004c01470033015006002600a3801900a80300120051c00c00540180080028f305d02a0074028f305b02a006c028f305702a005c028f305602a0058028e005602a00c002c0147f03cc0fc023fc07981f0047f00f303c008fcc1e0070011ff038014607e0307f03800fc060011fe038014607c0307e03800f8060011fc03801460780307c03800f0060011f983800c0023,0xf820f460f0a0ece0e920e560e1a0dde0da20d660d2a0cee0cb20c760c3a0bfe0bc20b860b4a0b0e0ad20a890a4009f709bb097f093608fa08b10868081f07e307a7076b072f06f306b7067b063205e905a00564052804ec04a30467041e03d5038c0350031402d8029c0253022401f501c60197015b011f00e300a7006b002f0000))))) else (if page < 18 then (if page < 15 then (if page < 13 then (0x27004801ee009003f802400f1401a005a803400b1401200594012005a802400ba009002c60138c00f3003c600598017b51d5f611abf4c1a17f81f80f303f01f3f81f00f303f01e3f01f00f303e01e3f81e60f003f01c3f01e60f003e01c3e01e60f003c01c3f81f80e003f01f00c1fc0f807001f80f0060fc07c03800f80780307f03cc1c007e0307f03800fc0730307e03cc1c007c0307e03800f80730307c03cc1c00780307c03800f00730307983c01c00700307c03cc19c0780277f038019c07e030013bf01c00ce03e018009df80f306601f0099e60f006601c0099fc0e006601f80c004cfc07003300f80600267c03801980780300133cc1c00cc03001338019807303001338019c0cc0300138099fc0e006401f80c0048fc07003200f80600247003200e60600247003301900600260123f81c00c003f0180081f80e006001f00c0040f807003000f00600207983801800600207003000e60600207003381800600270103801980c00300130081c00c80600180090040fe07982e80fc03afc07982e80f803af807982e80f003af307802e80e003af307002e80c003af306702e809c03af306602e809803afe07982d80fc036,0xdae0d8e0d6f0d510d300d110cf00cd00cb10c930c800c6d0c5b0c480c360c1e0c060bee0bb20b760b3a0afe0ac20a860a3d09f409ab096f093308f708bb087f0843080707cb0782073906fd06c10678062f05e605aa056e052504dc04930457040e03c5037c033302f702bb0272022901e001a40168012c00f000b40078003c0000) else (if page < 14 then (0x15c08e017ee05f02bf702c815ef81640af5408a015ea055022f502e8156e815408b640aa015b2055022db009f302dd7009db02bdb02ad702ad2819405a027013009600aa503280d405a027012c01546063015809c048023801a8806402a0130090045002510188054026012008a004fa03d016fa02d00ec101e80b7e80f4077e80ec03be80ec05b0407a03bf2039014c101c80a7c80e406fc80dc05304072037ea015ea0259402bd407be8057d012f501cf2025f4073d4067d80dc0679404a005ca02d012da025002e5014809690128016d0148096b011ce023940475402a005e806402bb009dc0275009cb006802eb006802f600d005f80340171c02e0079c02e007,0x81107f007cf07ae078d076c074b072a070906e806c706b3069f068b06770663064f05f805a1054a04f3049c047b045b043a041903f903d903b803970376035503350314030002ec02d902c502b2029f028b0278026502510231021001ef01cf01ae018e016e015b01480135011400f500e300d100bf009e007e005f004100200000) else (0x304172099f905c82dee416e099b905b82a7041720b7f405e02e01640a404a7a82969412b7a0b9bb05b82cf9415a0a5e50548296b41520a5ab051d3828e94147aa09d04ace825410baa09904ace826412b3609395049e582ac1179609b045d5826c1175608d045cd82341174e097043d3822410f2e089043e2825410b46093a3043c5821e8c10bf40ea055fa075032f903a8157c81d40cbf40f2075f6073ea073de06b015fb03781afd81b40d7bc0da06bee067013e9033809fb81a40cf9408a025ea065022ed0328117a81b40cba40ca025d2065022f50348197681a40cb94047cc0cbec0b601bb604b00dfb02f816fd81740b7dc0ae017,0x7ba0798077607540732071006c706b2069d0688066606440622060005eb05d605c1059f057d055b05390524050f04ed04cb04a9048704650443042103ff03dd03c803b3039e0389036803470326030502e402d002bc029b027a02590238021701f601d501b40193017201510130010f00ee00cd00b900a500840063004200210000))) else (if page < 16 then (0x4b815c06e01f00c005e026005dc0100071034013c092030017dc0100071034018409e030017c580ac01e00c005c024006bb051027c1360860427403601700b7054828013208801b80a00310007c83d81e80c905c01e2020c105401f00f00600145c00f207103701a00c20500185f00fa07a03a01c40c203c016c780bc03e010007c034016b802000e206e03401400610106082a00fc07c03000a3601820b804e82641100188003f41f40f407602ec0f90007e83e81e80dc05d81f2e014009d04c82581100189701b807c03001780a804d7e03f81e80ec071037018407d7004001c40d806802800c3e41b20c90600180080018a501bc0b404e025802ae008003881b80d804f02680c25803c01d80c005e02d01480325e0a804c016007003001480980400190046082ec08203ba9050026412c094048d102481140860425c01e00cf04001c40d805f02780c2fc0fe04001fc0ec071030813c07dc50268127f41ea0d5fd07a8397e41ea0d5fd07c83d7cc167f60f3f7079fa83cfec1da0ebef073831fa41ca0c5f207503981c80a2f3051f983afcc1cfe60e5e7072ee836c197aa0c504aec835412be40da06b0350125e6093f306df9835f54127e60d5db06af203501980c80628213f41820bdfd05e82eef41760adc105e82efe41820b9,0xee30e7f0e1b0db70d600d170c8d0c360bdf0b7b0b170ac00a690a1209bc0965090e08b8086107fd07a60750070606a2063e05b30584053b04ff048e041d03fa03d803b603940372035d03480333031e02fc02da02b8027c02670252023d0228021301f101cf01ad0171015c01470132011d010800f300aa00880066004400220000) else (if page < 17 then (0xb4c57fb4857daf85559244578ac42f85c3f3fc879755010c0840030012dc15c09e02f010406e030017808003e00ebf02000fe07a03b013c07d1e04f017807c037010007c0340198c0260092038010006402c014f30640123cc13c09c04d822bcc1a00cf06282c01400910460043cc17c0bb04f8274075a00c5050024411c0850087c83cc1d00d805c7e03c010007d03d01d00e206e03601a00a003cf307803a41900a88003841bc0cd05002741237007802000e206c034013c061fa0f307603701797807c02000f20760388194071f80f004001f40e8071037018409a03c0185f810007f03e81b80bc03e01dc001fe0f306782f80fd7e04001fc0fa07102780f807601fe405a02b008803a015009002800d2e08f02dc15c06e01f00dc06002f010007c03400e8801c409a02f010004401c00c8003e41e60d8060c001e60cd06402f00f8048be04700fe07d03080ec04001d00d5f80fe07d03d01c40bc03e017c001c20c105f02f0160099e606b032018e0868003fc1e60ee05f6782dc09e04501bff83c81de0e4067828a5c07103380f807603001780b404dfe0f206f835019e0929d01e807c03c01d80a8035d00e0606a0326002000f207602c010407c03c01c0080032016fc0700374198093f805401e40ec07403401600700300148098049fc0f007783a81cc0cea804980a2740ba03f816c07c03c01d80c803bb80bc04e824c12318030815c07003701000640293c09c02e00f8078037010007c03a01a00c803bf810007f03e81d80c205c01d808003e01de106082f816e0b001bd54049e082dc0820378f01780b603e01d808003e016f907b03941b00c905c01e2e008003881b00c204f01800be5807103600f007602f0168093b01820ad0548230059c506683270010007103601a009a04101f00f0070011,0x14a4148c1474145c1444142c141413fd13be133412dd126c120811e611aa113a10f1109b105f0fc80f8c0f350ed10e950e310da70d430cf90c880c190b740b100ad30a7c0a0b09a70950091408d7089b085207e107980741070f0678063c05a5055c053a04c9048d04290392030802bf02a70278021401be015a00f600ad008a0000) else (0x17e8ba20a80145f82e782a00512f89260ee07601b80d9970c660c00205d02d2828813c02200f5d02d38288045738b4a0a20114bf08003e81ec08003d01db821b641c00da030016b821b6c1c0060e046ed07001836d1abc1ac0d402b0153751b041ac056db46b106b015b6c1b0c1ac056e5c70307303900cc064e58717073019b8b1bb41c8064e086db06d016b811b641b405add46c106d016b6c1abc1a8054d8469906a0153571a1419804cafc555049004b9683c01d407003575639683a80d5cbc1d406aaa808a043002800da18cb60c802476b07c01e3b51d041e4072eae0f203971419c040e28338181c50270103880bae200eb880b6e200dbb583f80fddac1f807ceac72fe046dbdd46c3d80699d60689d5c687d2c66fd1065fd0c65dd0865bcbc637cb8635cb4633cdc631c6c5fbc685f9c645f7c605f5bf05d1bec5cfbe85cdb985a5,0xa2909f709c50979094708fb08c90897083e07f207c0078e0742071006de06ac0660062e05fc05ca059805660534050204d0049e045f042d040803c9039703720340031b02f802d502b2029c02860270025a0235021001f801e001c801b0019801800168015001380120010800f000d800c000a80090007800600048003000180000)))) else (if page < 21 then (if page < 19 then (0x1e60c504e026012b0007e83cc1c00bb04e01f3cc18a0ac05402978283cc0c9d58e060f30324a015004901c00c00520260124e80fe07d01f00f007602f016807c03bfe0f3078833c17c09fea06d033019608ae406a03301900b405602a0088025c80d4066032008802400a0030012ee07203501980c8022ac81c80d4066032008a9607203501980c80228681c80d4066032008a1207203501980c8022e405a02b015004401200500180097703901680ac0540095b40e405a02b01500256903901680ac0540095640e405a02b01500250903901680ac0540095140e405a02b01500256d01100480140060025a404401200500180095f011004801400600256404401200500180094b011004801400600251c044012005001800927011004801400600245c04401200500180090f011004801400600242404401200500180094501100480140060025f41d407a03701b00d604a0154bc1d407a03701b00d604a0155fc1d407a03701b00d604a0155041d407a03701b00d604a0155e41cc07603701a00ce0460134bc1cc07603701a00ce0460135fc1cc07603701a00ce0460135e41c807403601a00ca0440125f41c807403601a00ca0440124a41c807403601a00ca0440125041c807403601a00ca0440124a41b407a02f01700b604a00d4bc1a807402e01600aa04400a5e40e803c01c00c8048014be81d007803801900900293b03a00f007003201200526e07401e00e006402400a4bc0e803c01c00c80480149681d007803801900900297103a00f00700320120052fe07401e00e006402400a4640e803c01c00c8048014a081d007803801900900291d03a00f00700320120052fe084022009002800c0040017ca1cf82f817803e01e73c37305c02c8070032dc815402ac685f705700bafc173c15802c,0x1489144d13f613ba1395136312ff1281123811fc118d111e10d4108a10400ff60fac0f3d0ef30ea90e5f0e150dcb0d810d370ced0ca30c590c0f0bc50b7b0b310ae70a9d0a5309ef098b092708c3085f07fb0797073306cf066b060705a3053f04e80491043a03e3038c033502de0287023001d90182011e00d30088006400320000) else (if page < 20 then (0x1fc0f207203881b80d006402f01500a003e01d80c0044012bf83e015008003c81d80e203801800a404d820be05e02e015a0990488102f808003e81d00e206b01e00ee000fa07a03a01c40dc06c03400f00615006801e00e006002d01500a404c00cbf02dc10007f03700f806e02100f805edc10007f03700ec07003701800bc054026010007c03a00fae05401a007c03b01c00c005e02d014809801d6e0ae054027813808003e81d00e403b01b80c005e02d014808804001f00e804801d5c0a804001fc0f207101f00dc06002f014803a020e006082ec1620ae05402780fe07103000ec06e02f01600a404201f00e803a6c11e04f01fc0f603e01c00dc06402600f806802c00e8083801820b103f81b80c005e01f00f007603701780b005402600d0042020e006082b00f807803000b25812805401c40de03c01d80e006002f01680a404df808003e81e80e806c01f00f007602a00d72035019805a0250110048014006e202b813c08003f813c07602f010007c0352c03e81c407803b01780b40532808083801820a803e01c40c003801800a404c023b704001fc0fa07601d80e006e02f016809803e01d007c001fc0f407603700f8070037019009802dfc0dc03b01c00dc06002f015009804001f00e805bf01c00c105f02f017009103e018008002c00c5e02500f805402000f207603880e00600290137c02000f207603a01a007c03801b80c804c0168003f81e80ec06e01f00f007602a00d7c027010007903b01c80e206e03501980c004e02600f0070030015008804001d00d00500240100050018009e00c005a02a0100074034005a803a01a007803801900c00520260120053901a80cc029012808802400a0034a01f00e005401c40c003801800a404c023e407103501a4052022009002800c004f805402000f207603280e00600290135402000fa07a038819407803801800a404d2e05701c40d603e01d80c005e00e84012003001000480180090107f03e41c00c105b82b013806001f00ec06e03001780730417c0bb05c02a414009102046021009801c00a004001d00c80580200060025f816e08003f81e807c03700f805c01f3809803f81ec0c004c01d80e006e03001780b4050022010007c03a01900900400140068c0420130038014008003201600a004000c00480838018209803e0180072037b704001fc0dc03e01b80c005e02a00f805c01f5c09e01f00dc06002f015008003e01a007001ef812c04001f40f407101e00ec05e02d8003f81e80ec05e01f008003e01a00b5c02a00f004001c40dc06c03001380980300084b015807203881a80cc03c01800b4054022009002800c004e4071036819805a022009002800c004f005602000f207103601940a003c01800b40552e03901c40c803e01d80c005e02d013008802400a0030013e015808003c81d80e206501e00e006002d0150093880f906482e01600a904cd602700ea03c01800b405402000e8068019e60bc05c0290129c505d8100077700b705802a4148099043ca015006801800a404c008b883401580a8050024411c06801e00e006002d01500a40219e0a2049024411e084e2033c17604f,0x23cd23102285222221be214120c420461f881ef11de51d4e1c4e1b9c1ab61a5219ad192318b4182917c51720166f15e5154214ab1413137c12ff11a5114410ba104b0fc00f440ec70e3d0dcc0d750cb60c530bbb0b3d0a24098c0928089107fa077c06ff066705a8052c049503d6033202db0251021501e5018f0138007900300000) else (0x71026c11e02b80e004c02000f806b880fe05702000fe07a03700c005e02000f806801d6e08003f81e80dc03e01e00ec06e03001780a8035730144022af80920097102fa0ae04001fc0f406e01f00c005e00ebf02000fe07d037017807601f8003f81e80dc06701f00dc06402900b5a410007d03d01c80e206e03601ac0b4056027013007803b01500480157f04001f40f406c01e00c005a02a8003f81e80e206e036019c07c03801b80c80600168003f81f40e4071035815809803b01800bc04c01f0094041c00c104c01f00f006000c7803801820be05e02e015c0ac05402400f8078030010006002c9402a006e03001680a404c0088083801820bb054024010007f03e01c40c003b01b80c005e010e204d80fe067017807c0337e08f02ec13c08003f81b80bc03e01d807c02c00ef305f02f01760aa01d6082f81700a904e8244081c409703c81c80e006082f81780b805702a410007f03e01c40c004001800bc05801f0075f810007f03981b807dc409b01fc0ce03e01c00bc02dc409702b810007f03d01b806002f010007c01dc404001fc0fa07101f00c005e02db882000fa07a03880ec05e02deac71707503980e206f017cb00e206501d80bc05b5c079037019c07c03701900c005e02a00b4b815c06e01b80c005e02900f803bab1c0c1c80a804001c80e206e03601a80cc03801800a404c022009002800d0007d03a01c40dc06b01f00ec06002f0137d03881b807c03b01800bc05a02901371034819c07c03b01c00dc06002f016805b241520a20490228113c405401f40f207101c00bc05a029c104e826813208ce204001fe0fa07002f815c0a804f026012008003f01e40e807103000bc04001f00c7c02dc15c0ac04001e40e206c03280f807803b01c00dc06002f016803aec15c08003e81d00e206e03601a007c03b01800bc01d5c090037014007c03701800bc05202000c804401d00079838017c09e03f0183b01780ad05182300595c08003e81c40dc05001f00ec06002f016803a300f907b03a017009803c01d407002000c805afc03801580600165702000fa07403881ac07c03b01800bc01d0107003040fc07c03c0183a01700b005702a414809002800f806002f015008002200ee407002600d406603201800317401c00980300062000f207103701b00ca03b01800bc05b760a804001fc0f207101d80dc06002f014f283241700b00548247761abe000fa07403881ac0d003c01d80c005f7809402a010007f03c81a00ce04902280c0052024e705c02c01520a404400a2b810007f03701a40ce05e01f00c005e00ef007203501a40cc06402400a00457807c02000f20760340163e015008003c81d00a204902280c0052024a804001e40e805102481140600290134001820be05e02e0122040,0x1f871f161e711dcd1da81d831cf81c941c171b311ac01a1c196b1907183c17d8170c16b5161015c715711457140d13a9131112a0123c11e31199110f109e0fa90f1f0ea30e1a0dd10d600d240c170b320a8109dd0986093d08a6080e07cf074506ee063005cd058e05110487043e042603a9030402ae022401b5015e00d400570000))) else (if page < 22 then (0x1c00c105f02f01700ac03f01f00c00400160042a00e206c03400f007603801800bc05a02901370030417c0bc05c02a00fc07c0300100050010f807002a00c003901bf0030417c0bc05c02b415008003e81d00d806002681000780280100068032010e006082f81780b8054018008002c0140060021c408003e41e40e0060828413207e0300138039c00cc06082e015c09604801c40c003e01800bc04c023010007c0315c08003881b80d805001f00c005e0260075c010007103701ac09a030008cb00d803c01800b405400cbb05702000fa07903701b007c03b01800bc03600e8e027009a03c0100074034014b804401c00cc06082a413008003881b80d4066032018006002f010004401ddc0e006f030417c0bb04c01f80f806000c4b81d00e005c02c015c0a903701a80cc06403000f8076030017803b801820be05e02e015209003f01f00c004001600438012006a03301900c001080838018209c03f01f00c001ce006601a80cc0640300133e01c00cc06082b815209004001e00e206e03000f806002f013008003fc00cc06082f81780b805481f80f80600260100059700b602000f807103701a80d006401800b2e008003881b80d004d0185c0100071034019409a030008e082f81760b80548264122040be02000fa0740360170079c4070033415c080038818006001fe203e01c00c005402000fe071030010006002fa804c00e00600290130080032016002f101c00b904001f80e4071037018008203c01800bc05402000f806b8817c0b804b82580ae04001f80fa071030013809804101e00c005e02d00f80438814107002e410007103000c003e017bf02000fe07a038819c07c037eac70303501980c97c09602000fa07a03880f006002d0154b00e206501e00c005a02afc07203781a80cc06402700b8045c408f017808201f00d0067901680ac02200c805402400a0037c83241700a90530290110028b805682a414c0a40488223fc1f80fa07803b81c00de06002f810007ee204e823c07e03e01a80cc06401e00a804401f00d005801dc409d04d80e603c01c00a804c01f007f1023c0ff07b03b80fc07b010007c033c00ac03901c40de06403000bc059b80bc04e826412208ce203e81ec0ee070035012409003f018009c010ec05e02b415209104600b28207403901940b405602600f0070032016008804001d00d004802000a0035c010007503881b80ca030e205f826c08003f81b80ce038017807c01f6e08003f81b80d603e01e00ec06e030017806a5c06e01f00c005e023fc07783901c007e03e018009df80f807b03501980c805a0115e01f00e005402000ec07103281800700289402a00e407103501980ca03801800a404c022009002800df80f807b03501680ac0540095d0070028813806000e7102820ae03d80c005e02000f803b901c00ac03501980c80600165f010007d03d01c40ca03c,0x20c1202a1f931efc1eb31db41d1d1c851bad1b231abf1a6819c41960186d17e3170a1666161015ac1556147113cd134212eb1287122411cd115c10c410470f6e0e6e0df00d8c0d4d0ccf0c780c090bb20b430ae00a8a0a00094108c3084507d5078c06f4069e05ab055404c9043203e803850323029801d90177012b00ba00570000) else (if page < 23 then (0x1c409d04b81c00cc05702b415207103681ac0c004c01e00c005e01fb804b81e40e006603001700ae05602a414808003c81c40dc06d032018007c03b01b80c005f2e070033015807103701b40c806002600f807603701800bf880ff07c038015c0a904001f80e206c0320180078030017807e5c12c07c03a01c00cc05c02b815207803881b80d8060028812007c03c01d80c005fc409704601e40e8070033015c0a905302900e206e03301900c0051024010406002f00fcb81e40f007403801800b805702b01520a403701980c806001f00ec06002ff007403001700ae05602a414c0a401871025c0e8070033015c0a905201c40dc066032018009804801800bc03f2e07e03a01c00cc05c02b81520a403e01c40dc060028812007c03b01800bf880f807002b815208003f01c40de06001e00c005e01ff2075039016e0a9053f4037583901c006a03301900c1c408003f41e80ec07003301700ad05201f0059ba8d320d7e203fc1f00f607803b81d80e006002b415208003f01f00d4066032018009dc00ce03501980c80600277f83f41f40f407903b01be0cf05e02e01640a403e4b01c00a905281c40de06c032018007803b017c401d00e005c02a414c0a403501980c8060028010406002f00ffe83541780b805902901337807c02000f207303400e3cc1c006a03301900c1bb0d320da06b0353881780ac04d81f008003c81d80d006002400e004c01fe205e027413607f83f41f00f2070037c19e09104001f80f807903901a80d006603201800b404801e00e005402600fff83f01f00f607803b81c00c005f02ec10007e03e01a80cc064030013ba01bac1cc0e003501980c8060be02000fa06c02d813407803bbe05e02000ff07c03b817c08003f01f40f206c03400f00717c07f83e01ec0ee070030017c08003f01f40e206501e7101c00ae04001f80e206002000f006002f00ffc83d81e00e006002f81760b805701f80f806e0300103ab1c0c1760ae05402000fa07103701b00c804d01f00f007603801800bc052026eac70305702000e206e03601900a003e01d80dc06002f0077b03b81d00e7067832416e0a90335b82b810007903881b80ca04d01f00dc06002f0077e83e01c00c005d82dc15c0a904882000fc071037818009a04001f00ec06e030017803be016e0ae04001e40e206e034013407c03c01d80dc06002f016f5638183f41e40bc05802b41480a203200ec05e02c015de025c12c07c02dc15c08003c81c40dc06c03400f807803b01b80c005e02dfd07d03e01dc0e4070033c1800be05e02e016408003f01c40ca06002681240800380187101f20e807003241800b005702a413c08003881b80d8060026810007c030017804001dc407c83801800b005702a413c08003881b80d8064030013408003e01800bc04c0100077101f20e8070033c1920c005802a414409e0490244021c407c838019e0c005702a413c08e04001f40e206e030013408003e01e00c005e0260087101f20e006783241800b0054827812208e0087003001600a904702300e206002881340800108003c81d80e206e0328134070030eac705035019a020e006603040fc07c03001338015c0a804001c40d806a03201800a003e01b80c005e0280077c038016e0ae05602a010007903881bc0d806001f00f007603701800bc05000ee005d82b815009004001f40e206a033018007c03b01c00dc06002f008003a020e006082b00fc07c03000b38015807103781900c002f0165402000e20650280134070030014809b880f907803801980c105702a00fc07c0300133880f8070030415c0a804001f80f8079038818009803001780a404001f008f5638183e010007903b01c40de04d01c00c005e011a803901a80cc06402680e006002901300880400120088038014006eac70303881bc0c802fae04001c40dc06802680f806002f013003b880f0070030415c0ad054027813009003f01f00c004e02000c0040010,0x2ca52bcc2aa529e6291a280d26f326002583249d23aa22f822af224921b1218c209920431f9f1f071e3b1de51d8e1d451d061c541adf19fa19941930187117bf17271676157414b31443139f128611bb110710140efb0de10cc70c150afb0a6309cc095c092a08c607fb06fc060a05a6054304c6042e033b029401bc017000e60000) else (0x7101f00e005c02dc15c0ad054829010007903881b80da064030010407803801b80c005e01f,0x1270000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1473 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<6381 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank) i else 0x100000000000000000000000000000000000000000000000000100000100000000018062100000000102026011000000021181800080000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<6382 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<6382 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<6382 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<6382 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<6382 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<6382 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<6382 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<6382 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<6382 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<6382 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<6382 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<6382 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<6382 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<6382 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<6382 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<6382 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<6382 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<6382 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<6382 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<6382 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<6382 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<6382 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<6382 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 1, refAt (1472+i.val)<6382 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1473) : refAt i<6382 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_12 : i<768
  · by_cases he0_6 : i<384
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
      · by_cases he3_4 : i<256
        · have h := seedPg3 ⟨i-192,by omega⟩
          rw [show 192+(i-192)=i by omega] at h
          exact h
        · by_cases he4_5 : i<320
          · have h := seedPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
          · have h := seedPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
    · by_cases he6_9 : i<576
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
      · by_cases he9_10 : i<640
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
  · by_cases he12_18 : i<1152
    · by_cases he12_15 : i<960
      · by_cases he12_13 : i<832
        · have h := seedPg12 ⟨i-768,by omega⟩
          rw [show 768+(i-768)=i by omega] at h
          exact h
        · by_cases he13_14 : i<896
          · have h := seedPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
          · have h := seedPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
      · by_cases he15_16 : i<1024
        · have h := seedPg15 ⟨i-960,by omega⟩
          rw [show 960+(i-960)=i by omega] at h
          exact h
        · by_cases he16_17 : i<1088
          · have h := seedPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · have h := seedPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
    · by_cases he18_21 : i<1344
      · by_cases he18_19 : i<1216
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<6382, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1473) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<6382, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1473
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x58501cfc13b4073f04ef01cfc2304073f0a7701cfc21f4073f08f301cfc2214073f088b01cfc224c073f089901cfc197c073f08a501cfc0e74073f08a701cfc2d8c073f08e701cfc1b84073f06e501cfc234c073f078d046b40e7616ce039d83d082d22001b043d0006c00cc001b0035000640d3e1162034f832780d3e0726034f803d80d3e1682034f835f80d3e116a034f809080d3e1166034f840780d3e024e034f809980d3e0396034f804580d3e08a6034e81c9c07bc072701f301c9c2d4c0727056501c9c207c072705ad01c9c159c072704cf01c9c29dc072708bf01c9c21f407270b0501c9c23cc072708eb01c9c23f407270a1301c9c2234072708a101c9c226c1129034f80f780d3e03e6034f85a980d3e1592034f856c80d3e03f2034f85af80d3e0902034f832780d3e1162034f85a080d3e0d7e034f845a80d3e0242034f845980d3e101e034f809380d3e04e6034f812680d3e044a034f809d80d3e0272034f809980d3e0262034f845b80d3e089e034f824180d3e0fb2034f840080d3e16aa034f823580d3e02fe034f856e80d3e117e034f858280d3e11d6034f850980d3e1142034f844d80d3e112a034f844680d3e110e034f847a80d3e0726034f81b980d3e118e034f821980d3e0ef6034f81a780e76157e039d85a580e761436039d820480e7600ea039d820d80e7608ea039d843780e76101a039d805a82d3207270b5501c9c2d4c0727058b01c9c13dc0727058d01c9c13d4072708af01c9c16d40727062701c9c29dc072708c101c9c022c0727098701c9c27340727087d01c9c1aec0727043d01c9c08ac072708f301c9c08e40727088501c9c11c40727088b01c9c224c0727089901c9c197c072708a501c9c0e4c073b039f01cec0e740f5b07ad04b3c2d9c12cf0b63047340e4e0726096781ca8259e169208e68467c2b2c119f0b470467c066412d908c784588231e0c9e08c780f78231e03e608c785a98231e168208c7835f8231e116a08c780908231e116608c784078231e024e08c781268231e16aa08c7845f8231e160a08c784758231e142608c784508231e113608c7844a8231e111a08c7847a8231e116e08c7809a8231e118e08cf83c28233e159208cf856c8233e100208cf856e8233e044a08cf83ec8233e02fe08cf82408233e04e608cf82418233e06e608cf82198233a11eb0699047ac01ec11eb081f047ac159c11eb04cf047ac23f411eb0a77047ac23cc10f908cf80f78233e03e608cf85a98233e116208cf85a08233e0d7e08cf845a8233e024208cf84598233e101e08cf80938233e049a08cf85aa8233e117e08cf85828233e11d608cf85098233e114208cf844d8233e112a08cf84468233e110e08cf80fc8233e0c9e08cf809c8233e026608cf82418233e119e08f58244823d6139a08f585a7823d60aca09668467c22dc119f08b30467c0dcc119f08b10467c1afc119f08b50467c0484119f080f0467c049c119f024d0467c2d54119f0b5f0467c1204119f01390467c04c4119f044f0467c2d2c119f04090467c106c119f04750467c233c11eb069b047ac02d411eb0105047ac259c11eb0063047ac0394169d08cf823a8233e116208cf835f8233e116a08cf80908233e116608cf84078233e024e08cf81268233e16aa08cf85a98233e027608cf809c8233e026e08cf80998233e026208cf845b8233e0eda08cf805f8233e169a08cf80108233e004a08cf83758233e009608cf85598233e143608cf85ab8233e105a08cf82668233e103e08cf84e08022a0867048f0219c10cc168908c785648231e03e608c780f78231e15b208c784588231e116a08c780908231e116608c785518231e012608c784038231e15d608c7834b8231e0d3a08c783518231e002208c782678231e162e08c780128266a0c9f08b10327c2d040c9f06bf0327c22d40c9f01210327c22cc0c9f080f0327c049c0c9f024d0327c08940c9f01370327c04d40c9f0ac90327c22dc0c9f07790327c2dac0c9f064f0463c2924118f0a990463c21fc118f047f0463c077c118f070f0463c18bc118f05c90463c08fc118f07850463c1d9c118f00e30463c02e4118f00bd0463c0074118f04590463c12cc118f0343019b421fe0906087f8108821fe042a087f80aa821fe08f6087f80e082dda0c9f0b6b0327c22cc0c9f07790327c22c40c9f0b410327c1afc0c9f08b50327c04840c9f080f0327c049c0c9f02250327c04dc0c9f01350327c2b240c9f04830327c05bc0c9f02110327c08540c9f0b790327c05540c9f047b0327c192c0c9f064f043fc18cc10ff0627043fc06e410ff0183043fc12fc10ff02b5043fc20a410ff0453043fc1d9c10ff080702eb420a608ae082985b9820a60686031c80b7c22c402df08b500b7c048402df06bf00b7c22cc02df080f00b7c049c02df013700b7c2a4c02df077900b7c115c02df022500b7c04ac02df0ac900b7c22dc02df047f00b7c2df402df062f00b7c230c02df064100b7c161402df04ed00b7c13bc02df064300b7c2b4402df01e300b7c075c02df01e700b7c05bc105308c10414c11ec1053064d0414c174c10530829043fc1e1c10ff0767043fc23ac10ff0a13043fc228410ff089b043fc225410ff088d043fc221c10ff08f5043fc21fc118f08cf0463c231c17030b5905c0c0c8c1703008505c0c0d0c170300b905c0c0074097508c782e98231e0ece08c784588231e116a08c780908231e116608c7822a8231e062a08c7805c8231e0ffe08c7805e8231e003a08c780128231e118e0b81822c82e0609760b81815f80cca16fb08b105bec1afc16fb08b505bec048416fb08b305bec203c16fb012705bec089416fb013705bec2b2416fb0b7d05c0c1d9c1703076905c0c2dec17030ad105c0c075c170301e705c0c06e415050b7d845982df60ef20b7d845882df60d7e0b7d845a82df602420b7d840782df6024e0b7d811282df6026e0b7d856482df617020b7d85bd82df616fa0b8380f381742170308b305c0c1de4170308b105c0c1afc1701) (ReplayFast.packedGroup 3 0x7ad827b81eb60b1a07ad827a81eb6115e07ad853b81eb6118207ad843e81eb6073a07ad847981eb6110a07ad844581eb6112607ad844c81eb60cbe07ad845281eb616c608e683d0c284c0f4308a103d0c226c0f43089503d0c22340f43088703d0c2d4c0f430b5f03d0c22cc0f4308b103d0c203c0f4308b503d0c04840f4308b703d0c1db40f43037303d0c2d2c0f43040903d0c106c0f43047503d0c10cc0f43046d03d0c1f040f430b5d03d0c1dec0f430a1b03d0c01d40f430ab303d0c20340f43069104b6410ce07a6043381ea810ce105a043385a8810ce0e8204338408810ce0cbe0433843d810ce11320433843e810ce112604338479810ce1116088481cfc2d4c073f08c301cfc1904073f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x34f809380d3e049a034f809a80d3e0266034f809880d3e1592034f845b80d3e0906034f856c80d3e16a6034f81c980d3e00f6034f84df80d3e13c2034f81cf80d3e0396034f84e680d3e1622034f81a781e8616aa07a1804581e86091207a1807281e86045607a183c281e8608fe07a180f181e86117e07a1822981e86160a07a1847581e860f42) (ReplayFast.packedGroup 1 0x34f80f980d3e03de034f80fc80d3e0902034f832780d3e1162034f85a080d3e0d7e034f845a80d3e0242034f845980d3e101e))))
def a0 : List (Nat × Nat) := [(6,0x84012006e01f00b8040012004), (183,0xe203e01c00ae05482000e206e03681900c004101e00c005e01f), (423,0x3880f807002b810007e03881bc0c806001e00c005e01f), (457,0x7002a00e206f032018005e028), (462,0x1d00dd60e003501980c8060), (463,0x7c03800f006a03301900c0022), (537,0x1bb01fe0f206f835019e022), (807,0x1c407c038015c0a904001f80e206001e00c005e01f), (1044,0x9703c81e00e807003001700ae054829012208803701980c806001f00ec06002f), (1087,0xb804b82580f807003301700ae05482000e206e03601940c003e01e00ec06002f), (1127,0x5f010007d03a01c80d806a03301900ac04d01e00ec044012), (1146,0x17e01c00a803000dc05e027)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8950038c223400e308870038c2a1c00e3007100c8c01140323005300c8c29fc03230ae700c8c20ac0323019100cdc066c05f3068d0544408de03de023780f9808de16a602378564808de15b2023780fc808de16be023780c3808de1162023785a0808de0d7e0237845a808de024202378459808de101e02378093808de04e602378112808de02760237809c808de026e0237809a808de089e023785ad808de0fb202378400808de02fe0237856e808de05f2023781a6808de1622023781a1808de07220237822c808de017e0237811b80e6e0886039b8591815e20723034301c8c22dc0723078501c8c115c072308b301c8c1df40723033701c8c0ce4072302c301c8c0e44073703eb01cdc0fa407370b6901cdc0c8c073703e701cdc0f8c0737057b03d540e460b120391831280e461646039182798260a069f040901a7c107c0839034d80f980d3603de034d845880d36116a034d809080d360126034d840380d3615d6034d805f80d360d2e034d835180d360022034d801280d36154e034d84b580d360d22034d837580d36151e082a817cc07cc05f301ef017cc2b7405f30ac9017cc2b6405f3017f017cc22d405f30b5b017cc07e405f30b5f017cc22c405f30121017cc113c05f3018b017cc2c4405f30343017cc0b8405f300bf017cc08dc05f30443017cc2c8c0af102e181a180b86116e02e183c280b86091e02e1845a80b8608b202e1808380b86067202e1813080b86058a02e180ce80b860a7202e1826480b860a4e02e181f382c9a046f01f3011bc07bc046f0add011bc2d4c046f01f9011bc2d7c046f08b1011bc22d4046f0121011bc113c046f00bf011bc110c046f0aa7011bc2c8c046f08bf011bc138c046f04e5011bc15ec046f0b05011bc29dc046f08eb011bc21f4046f0a13011bc23cc046f08a1011bc2214046f08c5011bc224c1115018b80498062e100e018b85758062e0d76018b80b282b2a030f08b100c3c2d04030f06bf00c3c22d4030f012100c3c22cc030f080f00c3c049c030f024d00c3c0894030f013300c3c2b24030f064f00c3c0d3c030f018700c5c062c046f05b1011bc01ec046f01c503d04062e1166018b84588062e10a2018b80e08062e01c6018b85688062e0f4205a480c3c22c4030f08b500c3c0484030f0b4100c3c1afc030f08b300c3c203c030f012700c3c04dc030f034f00c3c2a4c030f064f00c3c0894030f0ac900c3c061c031705b100c5c18bc0317007b00c5c2b44031700bd00c5c06f40317009d01cf4061e11620187845a8061e0242018785a08061e0d7e018784598061e101e018780938061e026e018781a78061e1526018783278061e04e6018781268061e044a0187809a8061e0266018780968061e025e018785648061e0906018781e68061e15a20187823d8061e0396018780e48061e0372018782da8061e103e018782d68061e0ace018782d78061e099e018782d18061e117e0187853b8061e11560187843e8061e11e60187847e8061e111a0187844a8061e1136018784508061e1426018784758061e15760187804e8061e03ae018785768061e136e018783ee8061e0422018783e98061e0886018780108061e004a0187822a8061e01c2018782358061e0b52018783508061e069a018780c38062e05c2018b83b58062e11c2018b84188062e07fa018b81ca80f82030f08b100c3c22cc030f08b500c3c0484030f06bf00c3c203c030f012700c3c04dc030f07dd00c3c0384030f00e300c3c072c030f04cf00c3c16b4030f0a9300c3c04b4030f06a900c3c1dec030f050700c3c01d4030f0ac300c3c209c030f004b00c3c08dc030f018b00c3c061c05f30ab1017cc243c05f3095f017cc19cc008502e1845b80b860b6a02e182d980b86081202e183c380b860b5202e1825480b860b5a02e182d780b86117e02e1845580b860b4602e182b380b86103e02e1845880b860d7e02e1845980b860eda02e1845a80b86089e02e1817080be6106202f983df80be607d602f983ba80be6082202f9822380be6072202f9816280be60eb202f9817c80e6e05b2039b828380e6e087a039b803a8010a0723052901c8c01c407230045057340b86116e02e1820480b860f0e02e1845980b860eda02e1817080e4607fa039181ff80e4611c2039183df80e4607d6039181ef80e4616ba0391820880e460722039b81d780e6e0f3e07988170c22dc05c304090170c1e1c05c308b30170c0dcc05c3076d0170c0d7405c3041b0170c0f5405c3082d0170c1f0405c30b570170c1dd405c302e101cdc1e740737079b01cdc1d140735034d825480d36099e034d824180d36069a07ad82cb81eb6100e07ad857581eb60d7207ad835181eb6088207ad849f81eb605ae07ad816a81eb6056607ad822881eb6135205068350c123c0d4307310350c094c04c903cd82d280f3600f603cd84e680f36017a03cd811480f36013a0ad881a7c193c069f08b101a7c2d04069f06bf01a7c22d4069f012101a7c22cc069f080f01a7c049c069f013501a7c04cc069f0ac901a7c1204069f01f901a7c07bc069f01f301a7c0d3c079b0a4901e6c0f340d4305b10350c01ec0d4301c50350c1a84011503cd838680f360e1603cd845880f360d7e03cd845a80f36024203cd845980f36101e03cd809380f3604e603cd812680f36044a03cd809980f36026203cd845b80f3610a203cd80e080f36091203cd807180f3601ca03cd811580f360f4203cd82d280f360b6a03cd840f80f360ace03cd82d780f36099e03cd82d480f360b2e03cd856780f3606e603cd85a180f36117e03cd853b80f360f0a03cd825480f360b6603cd858e80f3610fa03cd820480f3611da03cd847980f36083603cd847e80f3608ea03cd81ea80f3607a603cd841680f36111a03cd847280f36112a03cd845180f36113603cd844e80f36114203cd844b80f360cc203cd844780f3611c603cd847f80f3611de03cd802580f36101a03cd855980f3600e203cd850d80f360a5203cd816280f36079a0aa083d0c1a840115) (ReplayFast.packedGroup 3 0x86f0097c010c025f06f90558401c61592007180f9801c603de0071856c801c61162007185a0801c60d7e0071845a801c6024200718459801c6101e00718093801c602760071809c801c6026e00718098801c6025600718097801c6116e0071811b801c608fe007180f1801c603ce00718588801c60f0a007183b3801c600e20191856e8064600ee0191800e8064610860191805f8064608820191822c80cca00e30b110038c1d9c00e308b70038c1e1400e301ef0038c07cc00e30b530038c22c400e306bf0038c22d400e301210038c0d0c00e30a9d0038c0cdc00e304410038c0b1400e307650038c116400e300bf0038c2a9c00e308bf0038c2c1400e308eb0038c284c00e308a10038c226c00e3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1210097c22cc025f080f0097c049c025f01350097c2d6c025f00b70097c0384025f00830097c1a64025f04550097c09cc025f012d0097c113c025f0b470097c062c025f0b110097c2ab4025f043d0097c0ad4025f02b10097c0abc025f02ab0097c188c025f057b0097c138c025f04e50097c144c025f07c90097c01d4025f003d0097c10fc025f) (ReplayFast.packedGroup 1 0x25f0ac90097c07cc025f01ef0097c2b64025f017f0097c22d4025f08b10097c1afc025f))))
def a1 : List (Nat × Nat) := [(56,0xe2038015c0a904001f80e206f03401900c003c01800bc04c01f), (151,0xe203801700ae054824410007d03881bc0d8064030014408203c01800bc04e01f), (195,0xe203e01c00ae04001f80e206001e00c005e01f), (197,0x17c09602000fa071036014409a03c01d80c005e02d), (368,0x1c40be03e41c00cf06002b41520a404f024410007d036018009a04801e00b0056010), (422,0xe204e826c12e09602b80fc07c03881bc0d806402680f007003001780b404c01f), (423,0x7f83f41f20f607702f817607e), (456,0x1c407c83c81c00cf06002b41540a9052027812207c0300120058010), (848,0xbe02000fa07903601ac07803b), (976,0x9402a00d006501c00c0052026)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7180ef801c608ae007183be801c6026e0071845b801c615020071839b801c6168e00718246801c6020e00718565801c6017e007180ce801c6033200718221801c600420071800e801c6004a007180388081e08f6020780e18081e035e020783c28081e0ece020780598081e068602078103808de063a023783b1808de062a0237815a808de09ca019a80d7c22cc035f077d00d7c122c035f08b700d7c171c035f05cd00d7c1354035f05d100d7c175c035f037300d7c0fe4035f041b00d7c20b4035f07bd00d7c0f0c080900718239801c6116e0071845a801c6021200718246801c603be00718386801c60e160071823b801c6044a0071809c801c6026200718241801c60fb200718235801c602fe007180b0801c6124e00718229801c60d4e00718038806be0f0a01af8059806be040e01af80d7808de103604c88103c0d0c040f04570103c22cc040f077d0103c0c8c040f0aad0103c0f9c040f02b10103c189c040f05130103c01d4040f03f90552406be068601af8459806be0efa01af845b806be0ec601af818a806be033601af81f3806be063601af829c806be058a02d680cdc0d0c0337078500cdc115c0337031d00cdc0644033702af00cdc0c9c0f9100b38459802ce0efa00b3845b802ce0eda00b38250802ce094a00b3825f802ce07f200b3854f802ce0f7a00b383af81dd200e308b30038c1df400e308b10038c203c00e306bf0038c22dc00e305c70038c173400e304d50038c134c00e305d10038c175c00e3052d0038c12b400e303e70038c257c00e303730038c0fe400e3041b0038c2dc400e30a7f0038c20b400e303530038c114400e300750038c1d7c00e307cb0285400f61166003d83be800f6116e003d83b6800f6116a003d8316800f60c66003d8274800f60b92003d8314800f606e6003d81fc800f6069e003d83c2800f60ece003d8318800f61502003d8246800f60212003d820d800f608ea003d8416800f61566003d83de800f60a2a003d83ad81dd2002701f30009c07bc002701f90009c22cc002701870009c1df4002708b10009c2d04002706bf0009c22d4002701210009c203c002701270009c04ec002701390009c04dc002701350009c04c40027012d0009c04ac00270ac90009c22dc0027044f0009c2b64002700710009c11ec002702050009c082400270b5b0009c2d64002707630009c1154002703550009c0d44002703150009c02cc0027034d0009c2c44002707850009c00f4002704590009c1a6c0027009b0009c02d4002701050009c04bc002701910009c2b74002700770009c210c0027086f0009c01ac00270a7f0009c004c0337047500cdc1a3c0337003500cdc25340337096b00cdc1ba4035d0191822b8064606860191818e8064606720191815780646057e07c88097c22dc025f08b30097c1db4025f07570097c13dc025f04f30097c102406c9003d822b800f603e6003d80f7800f60902003d8459800f60efa003d8245800f61162003d845a800f60242003d845b800f6017e003d801e804be003a012f8025804be15ba012f8415804be0686012f8382804be063a012f8559804be0562012f828d804be069e05188059c22cc016708b10059c2d04016706bf0059c22d4016701210059c203c016701270059c04ac016701870059c1df4016700710059c11ec016702090059c07cc016701ef0059c04d4016702050059c2d6c01670b590059c0d44016703550059c115401670b530059c2b2401670ad90059c07e401670b5f0059c12040167048b0059c09cc0167013b0059c04e4016701370059c04b4016706a90059c22dc0167076d0059c120c0167048f0059c2d1c016700b30097c2c44025f07850097c00f4025f069b0097c041c025f02650097c1cb4025f04870097c1ce4025f09690097c1dd4025f04070097c1014025f07550097c10d4025f079b0097c20b4025f041b0097c1034025f07990097c11bc025f096d0097c08cc025f068f0076400f603de003d80f9800f616a6003d822b800f61162003d835f800f6116a003d8354800f60242003d805f800f6003a003d8553800f615ba003d845f800f60686003d8582800f6063a003d8475800f6087a003d8158800f61426003d8450800f61136003d844a800f6111a003d8443800f61436003d803a800f60066003d801e804be0086012f8076804be0d1a012f8377804be0df6012f84ae808ca016701f30059c07bc016708b10059c22d4016706a90059c0484016700930059c201c01670aeb0059c2684016700bf0059c1a5c016706a30059c00440167072f0059c0094016709950059c25a40167068f0059c1b9c016702330076401c603de007180f9801c616a600718564801c615b200718459801c6030e007183be801c61162007185a0801c60d7e0071845a801c6024200718407801c6024e0071809d801c6026200718095801c6116e00718038802ce08aa00b3834c802ce01c200b3805b802ce0166012f80978064608fe019181038064603c6019180f38064615520191858880646008a019183c2806460ece019185ac8064607ca019181f1806460322019b856e8066e00ee019b84218066e0882019b85158066e0666019b819481eaa0323076700c8c2ab40323034300c8c2a74032302af00c8c0aac0323033700c8c0afc032302c500c8c1d94032304c903e4404be00e2012f8059804be016e012f8458804be1166012f8070804be0106012f834c804be08aa012f80f7804be03e6012f85a9804be1592012f856c804be03f2012f85af804be030e012f83be804be1682012f835f804be116a012f8090804be101e012f8093804be044a012f809d804be026a012f8098804be116e012f8227804be16b6012f83ec804be1002012f80bf804be15ba012f809780646155201918348806460092019180c88066e08b6019b85568066e0722019b815a8066e055e019b81558066e0eca019b81938066e09ca07c880c8c2d6c032301f300c8c07bc0323048300c8c2c4403230b7100c8c201c032303e700c8c188c13b9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x775018dc1eec063707bd018dc13cc06370589018dc194406370639018dc20b406370373018dc0fe406370aab018dc2ce40637040b03d540be60ece02f980ef80be608ae02f9845980be60efa02f9856780be60fb202f980bf80be6046e02f981a180be6055e02f981f380be6056a031c8157c22dc055f08b30157c1894055f06270157c0dcc055f03f901a7408de116e02378459808de097a0237825f808de06e6023781fc80d3a040f08b70103c22cc040f05d70103c1754040f03730103c0fe4069d00718009801c61592007185a0801c611620071835f801c6116a00718090801c6116600718407801c6024e00718098801c604e6007180c3801c60902007180fc801c6026a00718524801c6007a) (ReplayFast.packedGroup 2 0xc6e116e031b845980c6e06e6031b81fc8106a05f30477017cc22cc05f3077d017cc089405f308b1017cc22d405f306a9017cc22dc05f3076d017cc120c05f30207017cc1e1405f30767017cc0be40637047b018dc1c54063701c3018dc1c440637090f018dc0abc06370447018dc26340637))))
def a2 : List (Nat × Nat) := [(9,0x3880e005702a410007e03881bc0c806001e00c005e01f), (30,0x7102f811e07c83b81c00cc05482000fc071032818009c04c02080f005801f), (56,0x7101c00ae05482000fc07d03881bc0c003c01800bc04c01f), (89,0x1c407d03e41dc0e005e029012007e0300138038010), (151,0x1c407002f81780aa04981f80f8060), (200,0x7402f01700ad05502a41480a2049024410c02c), (205,0x3a01760b805682a41480a2049024410c02c), (215,0xe203e81f20ee074038015807e030013809002c), (259,0x1c407c83b81c00ac03f01f00c002c), (283,0x1c407c83b81c009003f01f00c0010), (343,0x1c407c83b81c00c803f01f00c0048), (380,0xe205041f20ee070030015208003f01f00e2066032818009c04d01e00e006002c), (397,0x7101fe0fa07c83b81bc07e)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbf0031c041400c700630038c192400e306450038c0dcc069d006384588018e116a006383548018e0242006382278018e12c2006384b48018e001a006380768018e00c60071837e808ca00bb0697002ec22c400bb007b002ec22d400bb06a9002ec048400bb0021002ec009400bb00b5002ec2a9c00bb09c1002ec25a400bb068f002ec1b9c00bb02330076400061162000180098000607260001803d800061592000180f98000603de0001856c80006030e000182458000616820001835f80006116a000180908000611660001840780006024e0001813980006026e000180988000602560001845b80006089e000182478000603c6000180388000604120001802e8000615ba0001803b80006003a0001842180006005e0001854280006017e0001834480006000202fd813280bf60d3602fd808280bf60e5a02fd858380bf60d1e006a802ec004c00bb0393002ec2d0400bb0187002ec122c00bb01ef002ec07cc00bb0ac9002ec2b6400bb0071002ec073400bb047b002ec123c00bb08b1002ec01ec00bb08b3002ec1df400bb06bf002ec22d400bb0121002ec203c00bb0127002ec04e400bb06a9002ec120c00bb005d017ec1dcc05fb02fd017fc122405ff03f9017fc03b405ff0435017fc189c05ff0033017fc100405ff03c7028d40bf6002602fd81c980bf6116202fd85a080bf60d7e02fd845a80bf6024202fd845980bf6101e02fd809380bf6026a02fd809980bf600f602fd84f080bf6162202fd802e80bf60ed602fd83b980bf60ee202fd83b080bf6030e02fd824580bf603de02fd80f980bf6159202fd856c80bf600e202fd823d80bf603c602fd824780bf6116e02fd83c280bf616a602fd83be80bf604e602fd809d80bf6027202fd809b80bf6026202fd809680bf6090602fd820380bf6086a02fd817f80bf6017e02fd808380bf604ca02fd813080bf60e5a02fd823980bf6033a02fd845f80bf6160a02fd847580bf6142602fd845080bf6113602fd844a80bf6111a02fd844380bf6150e02fd816280bf6154202fd817e80d36143a034d822880d3600660a26817fc078c05ff08b7017fc1e1405ff01ef017fc07cc05ff0b53017fc07e405ff0b5f017fc120405ff08b1017fc1afc05ff08b5017fc048405ff00b5017fc2a9c05ff08bf017fc2c1405ff08eb017fc284c05ff08a1017fc226c05ff0895017fc223405ff0887017fc0bfc069b048d01a6c0be4069b031b01a6c1e44069b04cd021940bfe091e02ff813080bfe105602ff823980bfe033a02ff822580bfe150e02ff816280bfa00bb0013002ec0e4c00bb0b41002ec061c00bb048b002ec07bc00bb01f3002ec2b2400bb0ad9002ec01c400bb01cd002ec11ec00bb08b5002ec22c400bb06bf002ec048400bb08b3002ec203c00bb0127002ec09cc00bb01e3002ec2d1c00bb048f002ec22dc00bb0135002ec04cc00bb007b002ec278400bb0b11002ec1e1400bb01f9002ec2d7c00bb0481002ec1df400bb0139002ec04dc00bb06a9002ec1db400bb0483002ec0174069b00bf01a6c1a6c069b010701a6c0994069b072d01a6c121c069b073901a6c1dd4069b032901a6c1224069b03f901a6c03b4069b04f501a6c00dc12d9032983aa80ca616a60329845980ca60efa0329824580ca6116e0329820380ca6080a0329821a80ca60f360329841680ca606360329820680ca60f320329823780ca6078203298271825b200bb08b5002ec22c400bb06bf002ec048400bb08b3002ec203c00bb0127002ec09cc00bb01f3002ec07bc00bb0ad9002ec078c00bb0b47002ec22dc00bb0393002ec04d400bb0133002ec01ec00bb09e1002ec2c4400bb0785002ec2d4c00bb01f9002ec2d7c00bb0481002ec1df400bb013b002ec04e400bb06a9002ec1db400bb0483002ec008400bb0025002ec02d400bb0aa7002ec22fc00bb0b05002ec23ac00bb0a13002ec228400bb089b002ec225400bb088d002ec221c00bb0327002ec0174065304890194c0fe4065300ed0194c162c065304f50194c00dc065308cf0194c1ce412d9005d8458801760d7e005d845a801760242005d845980176101e005d8093801760272005d809d80176154e005d82478017616a6005d83be801760916005d8139801760266005d8098801760d52005d802e80ca60b160329827a80ca6086a032984b580ca613820329820380ca6011a0329824380ca60ce2090e8193c123c064f07410193c1d54064f08250193c206c064f07750193c2a1c064f04870193c06741595005d8458801760d7e005d855380176091e005d8459801760efa005d824580176116a005d8354801760242005d845b801760eda005d817c8017604ca005d841580176090e005d839c801760d22005d802e80c9e0eea0327820280c9e01da032783cd80c9e105a0327818d80c9e081a032783cc80c9e08de032784ae808ca05f308b3017cc1df405f3048b017cc22dc05f308b5017cc123405f30109017cc0c6c05f30475017cc20b405f30ab3017cc1ef405f30a1b017cc0f140809007180f1801c6091e00718458801c600f60071835f801c6116a00718090801c6116600718407801c6024e00718139801c6044a0071809c801c6026e00718099801c60d520071845b801c60fb200718400801c60116007184c3801c602fe0071834b801c60d760071834f801c604ca00718397801c6020e007184b0801c612d20071805f801c6001a00718010801c6004a00718076801c6138200718244801c60dce02328009c07cc002701f90009c1204002701870009c22c400270b410009c1afc002708b50009c0484002708b30009c203c002701270009c09cc002701350009c04c400270ac90009c22dc0027044f0009c004c00e30a490038c00f400e301df0038c0be400e30a810038c1cdc00e300710193c1234064f01090193c2b2c064f00e10193c02dc064f04730193c0674064f006b0193c018c064f00750193c01dc064f04750193c0c6c064f05d70193c150c064f04bf0193c146c064f07850193c0b141541) (ReplayFast.packedGroup 3 0x8b70038c22cc00e303730038c0d3c00e304f30038c161c00e304f10038c0be400e309650038c26f400e3082b0038c19bc00e306750038c012c00e307d500b54018e0002006384588018e0026006381c98018e00f6006385648018e03e6006380f78018e15b2006380c38018e16820063835f8018e116a006380908018e1166006384078018e024e006381128018e02760063809c8018e026e006380998018e0262006383548018e0fb2006384008018e0116006384c38018e02fe0063834b8018e0d3e00638031801c60912007181fc801c601da00718324801c612c2000c8031c1a7c00c706970031c22c400c7007b0031c120400c7048b0031c22d400c701210031c22dc00c708b30031c017400c7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x71805a801c6154e0071802e801c6117e00718046801c6160a00718475801c6142600718450801c611360071844a801c6111a00718443801c600e2016b82c5805ae09ea016b8328805ae137a016b83dd805ae000e016b8202805ae078e051a8038c082400e3047b0038c2d4c00e30ad90038c2d7c00e304810038c22c400e308b50038c048400e3) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x7181c9801c6039a00718157801c608f600718458801c600f6007180f7801c603e6007185a9801c603f200718459801c60efa00718245801c60d7e00718010801c6004a) (ReplayFast.packedGroup 0 0x1c60902))))))
def a3 : List (Nat × Nat) := [(0,0x3880e005702000fc07d03881bc0c806001e00c005e01f), (9,0x1c407002b815208003f01c40de06001e00c005e01f), (46,0x1c409d04d81ec07e03c01bc0d406603200f007002f014809403e00f), (49,0x7101c00ae04001f80e206f03601a00c806001e00c005e01f), (56,0x1c40a604e826c12808f03e41ec0e006602a00fc07c03881bc0d8069032018008203c01800bc03e00f), (403,0x2e805f01c00cc05e02e01640a4049824410007d036018009a03c), (404,0x7101f80f907b03d01e00ee074038019e0c004a82000fc07203501980c806002d0150090022)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x518805bc11ec016f08b3005bc1df4016f048b005bc16b4016f05b3005bc02dc055f07bb0202408261166020983be80826116e0209810480abe08fe02af811980abe15a202af823d80abe02d602af83c280abe0ece02af819b80abe068602af825e80abe097e02af83dd80abe083e0b6480b5c1df402d705d700b5c0fe402d502338459808ce0efa02338319808ce0b9202338318808ce083e023383b3808ce0f760b648104c22cc041304830104c0844041302150104c05540413047b0104c0824046707b50119c0fe4046705d70119c18ec046704bf0119c1d9c072102098459808260efa0209824580826116a020980b5808260ece020985b6808260f760209820380826083e02098325808260c76020981c8812fa02d7048b00b5c175c02d705d500b5c1eec02d7041f0203401c6116e0071845a801c6020e0071804e801c601260071822c801c6116200718090801c6152600718038805ae02d60209823f8082603c6020985bd808260b4a0209856c808260966020983c280826037a020980458082608a60209819b808260596033280b5c123c02d708b300b5c120c02d7021100b5c085402d7026500b5c098402d7046b00b5c055402d706bd00b5c1aec02d7072d00b5c121c02d7073900b5c05ac041303f90104c01d4041301bd02da405ae08e6016b823d805ae091e016b8459805ae0efa016b8245805ae1162016b845a805ae0d52016b8090805ae116e016b83b6805ae0906016b8203805ae080a016b821a805ae08e2016b81b9805ae00ee016b83c2805ae016e016b80de805ae011a016b85a9805ae16be016b856e805ae15b2016b84b4805ae087a016b845f805ae168e016b80ce805ae1576016b8475805ae1426016b8450805ae1136016b844a805ae111a016b8443805ae02d6020983ba80826064e020983cd8082606520209820c8082606ca020981028082601da020981198082608de020983cc8082605da0209829382a1a040b068f0102c00dc12d9016b856e805ae0ec2016b83b5805ae150e016b8162805ae1542016b816c805ae143a016b8228805ae00660040805bc122c016f08b1005bc22d4016f06a9005bc0484016f0a09005bc168c016f071f005bc0f1c016f00ed005bc00cc0a0d00778269801de0b2e00778009801de137a007780038023200e308b50038c027400e300930038c116400e308b10038c048400e30a930038c22dc00e30071003bc11fc00ef01e3003bc2dec00ef04b3003bc1e1400ef0767003bc0d0c066d0071822b801c6091e0071845b801c6116a00718083801c608b200718245801c6116200718354801c6024200718459801c6089e00718241801c604220071810a801c604ca007180aa801c608f600718396801c6090e00718504801c60e3e00718076801c6089200718019801c600e2007781fc801de0c66007782eb801de0c760077825f801de0ece02e08038c22cc00e3077d0038c122c00e308b70038c1db400e304070038c101400e304350038c0dcc00e3035d0038c1d8c00e303150038c004c00e307850038c1d9c00e307750038c1d5400e301910038c12c400e303c702514004e0a16001381e38171a000301870000c22c400030b410000c1afc000308b50000c0484000308b30000c203c000301270000c09cc000301350000c04c400030ac90000c22dc000304810000c004c000300010038c292400e30071003bc01ec00ef00b7003bc169400ef05b5003bc165c00ef01df003bc0dcc00ef03f9003bc0d3c00ef05b3003bc2a0400ef0737003bc123400ef0109003bc2a1400ef0acb003bc01dc00b90071845a801c61162007185a0801c60d7e00718090801c6116600718407801c6024e0071809a801c6000200718524801c6002600718240801c6030e00718139801c6026e00718099801c6026200718564801c6116e00718031801c60b4a007182da801c60b2e007180ef801c606e6007181fc801c6069e007182d9801c615020071839b801c6091a00718083801c6021200718565801c6017e0071800e8017200c701c503d040176116e005d83c28017608e6005d82d2801760b6a005d825480176033a005d818d801760a52005d823a80176058a005d855080176156605068000c004c000301f30000c07bc000301870000c22c400030b410000c1afc000308b50000c0484000308b30000c203c000301270000c05c40003013b0000c04e4000301370000c04d4000301330000c04c400030ac90000c22dc000303930000c01ec000309e10000c2c44000307850000c000400bb0075002ec017400c702050038401761162005d85a0801760d7e005d845a801760242005d845980176101e005d8093801760272005d80c38017603de005d80f9801760026005d81c98017600f6005d803a80176116e005d809a801760266005d84f0801761622005d83c2801760916005d809d80176026e005d8241801760116005d80318017608a6005d802e805ae08fe016b805f805ae08b2016b819b805ae0666016b816580d2a00eb0b53003ac22c400eb08b5003ac1aa400eb0121003ac22cc00eb0489003ac0fe400eb03fb003ac03b400eb058b003ac13dc00eb058d003ac13d400eb0649003ac22bc00eb0037003ac29dc00eb08c1003ac21f400eb039d003ac23cc00eb08e7003ac221400eb08a5003ac222c00eb065f003ac2264112500718240801c60726007180e6801c6055e0071823d801c611620071803d801c603e6007180f7801c61166007183be801c609160071845a801c602420071845b801c6089e00718038801d6017e0075822c801d60d3600758082801d6016a00758328801d60f7600758202801d6078e0075828d801d600ea016b8019801aa016b0b53005ac22dc016b08b3005ac0dcc016b034f005ac04bc016b0645005ac13c4016b0589005ac22b4016b0a77005ac2304016b087d005ac0e74016b08f3005ac229c016b0885005ac222c016b0893005ac2264016b065f005ac2294016b0b63005ac239c016b06e1005ac1b94016b08d3005ac1e3411ad) (ReplayFast.packedGroup 3 0x47b005ac05ac016b0785005ac02d4055f03f90157c01d4055f01bd02da402d608f600b58459802d60efa00b58245802d6016a02af80e680abe0b6a02af82d980abe0f7602af820f8101a016f0ad1005bc2b4c016f04e7005bc1694016f0951005bc1a7c011500b5823d802d6116600b583be802d6091600b5805b802d6037a00b5805a80abe09ea02af832480abe0ca202af831380abe137a02af84e080abe0f7602af804680abe080a02af800380abe078e051a805ac06f4016b047b005ac22cc016b077d005ac122c016b00b50157c0abc059707bb0165c107c080d02af80de80abe091602af832280abe09e202af831280abe152202af84de80abe138202af840580abe011a02af81e380abe000e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8b50038c048400e30b410038c1afc00e308b30038c203c00e301270038c04dc00e300010038c2a4c00e301870038c09cc00e302250038c04e400e301330038c04b400e30ac90038c22dc00e3044f0038c02e400e307ff0038c02f400e304430038c00a400e3001d0038c009400e304590038c024c00e3009d0038c01c4016b0209005ac02dc016b) (ReplayFast.packedGroup 0 0x38c22c400e3))))
def a4 : List (Nat × Nat) := [(0,0xe2038015c08003f01c40de06001e00c005e01f), (9,0x7c83801b20ac0300120058018), (46,0x38811e07d03e41dc0e006602b415007e03e81800ba041014007c034010), (49,0x9402a00e206501c00c0052026), (56,0x1c407002b810007e03881900c003c01800bc04c01f), (58,0x1c409b03e41ee0e003f01a80cc06403000e004c01f), (59,0x9403e41c00d905602a00e407103501a40c004801c00c00580260120088014006), (181,0xf9074038016e0ac03f01f00c002c), (258,0xe406a03301900b405401b808803e017), (281,0x7101f20ec070033015207e03e018009802c)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6ad002ec22c400bb0121002ec02cc00bb0341002ec01740263038b0098c122c144100b381c9802ce00f600b3805f802ce0192008a802ec2b2400bb01f3002ec07bc00bb0ad9002ec000400bb0463002ec22d400bb06cd002ec1b2400bb06cf002ec1b2c00bb0b11002ec02dc00bb08b7002ec22cc00bb0367002ec1ddc00bb0071002ec2b7400bb0183002ec0174016700c10059c0884016700b30098c11fc0fb100718500801c6068a0071856d801c60622038c802ec22d400bb0001002ec1b2400bb00b7002ec2b2400bb01f3002ec07bc00bb0ad9002ec1b2c00bb0b11002ec07e400bb0481002ec1b3c00bb08b7002ec03ec00bb06cd002ec1adc00bb06ad002ec118c00bb08b1002ec048400bb0483002ec017400e300710098c09040263024f0098c02cc0263047f03ec402de03e600b780f7802de16a600b782bb802de09c200b7830b802de0aea00b7826f802de14ee00b7845f802de10fa00b78582802de11e600b78475802de110a00b78509802de111600b78450802de113608f88059c22cc016707790059c2c44016701f30059c07bc016708b70059c0d9c016703410059c0e340167003d0059c2014016704510059c2b74016704410059c00741085007183b3801c61166007183bc801c616a6007185af801c6116e007183b6801c600e200b38270802ce0c3e00b3829b802ce0c3a00b3830d802ce06e600b38204802ce047e00b38244802ce16c200b3820e802ce083600b38207802ce105a00b383af81dd200e308b30038c1de400e308b10038c22d400e301210038c22dc00e303670038c0d0400e3038b0038c00f400e30a210038c2b7400e3023f0038c007400e300e3005f4017603e6005d80f780176116e005d845a801761166005d8458801760306005d856e801760686005d801e801760a6e005d830e80176058a005d859a8017608860b20801ec22cc007b0779001ec22dc007b0367001ec2804007b0a59056d4000615920001845880006116a000183548000602420001845b800061166000183b6800060906000185a0800060d7e0001840780006024e0001809a80006026e0001811280006030e000183be800060002003d8038800f61492003d854c800f6007a005d802e802ce08f600b380e2802ce0e2a00b380e1802ce0e1e00b380b5802ce046600b38487802ce042200b383c2802ce0ece00b38223802ce0eea00b383dd82db200bb0483002ec2b4400bb0215002ec18cc00bb0631002ec11fc00bb0409002ec107c00bb07bb03f1400f61162003d85a0800f60d7e003d845a800f60242003d8459800f6101e003d8093800f6044a003d8000800f600e2003d854c800f6026a003d8524800f608ee003d80c3800f604e6003d809b800f60262003d8564800f60d52003d845b800f60906003d80ee800f61502003d8108800f6042a003d8565800f6091a003d8083800f60212003d80aa800f608f6003d80e2800f60e2a003d83ee800f60176003d8487800f608aa003d8014800f6003a003d8223800f6016e003d801e801760b6a005d82b3801760b5e005d82d4801761062005c801ec22dc007b0785001ec2a04007b048d001ec11dc007b08b3001ec1df4007b003d0059c0674016707670059c0c8c0167098d0059c0d0c016704b50059c129c016704bf0059c20c4016500b782e6802de0ada00b782e8802de0bae00b78418806ba007b0477001ec18b4007b0633001ec15fc007b003d005bc20c40c5100718000801c61166007180c3801c60efa00718245801c61162007185a0801c60d7e0071845a801c6024200718407801c6024e00718112801c602760071809b801c6026a00718096801c6025600718564801c6090600718038802de08aa00b78042802de00f600b7805b808260466020980e980826041202af823d80abe02d602af83b380abe064602af81a180abe055e02cb810880b2e16b202cb80eb82dfa055f047b0157c2b24055f01550157c062c055f0b6f0157c2dd4055f0aed025c408ce0efa02338245808ce0b4a023382da808ce0b6602338568808ce07f2023383dd808ce083e0233823d8101a041304830104c2b44041302150104c11fc046501d382418074e08b601d380e98082608f6020985b88082608a6020984038082603ce0b7a80e9c120c03a70ad100e9c2dec042900b78458802de00e200b7803d802de010a00b7845a802de024200b785a0802de0d7e00b78459802de101e00b78093802de026e00b78000802de152600b780c3802de091600b78139802de044a00b78564802de090600b78247802de016a00b78104802de042200b780aa802de016e01d382d28074e0b5a01d385048074e08fa01d3804e8074e04a601d3849a8074e02ba0260805bc0004016f08b1005bc2d04016f06bf005bc22d4016f0121005bc22cc016f080f005bc049c016f0225005bc120c016f0ac9005bc01c4016f0085005bc0824016f0211005bc02d4016f007b005bc1154016f0187005bc122c016f0137005bc04b4016f00b700e9c024c03a7009d00c5402de159200b78458802de00e200b78042802de041200b7803d802de08aa00b78000802de030e00b78245802de168200b7835f802de116a00b78090802de116600b78407802de024e00b7809b802de017600b7805b8074a041301e30104c075415b101d384588074e0d7e01d3845a8074e024201d384598074e101e01d380938074e026e01d3805d8074e003a01d380148074e159201d381128074e016a01d3823d8074e091e01d381398074e025a01d382418074e042201d380aa8074e03a201d380e980826133a020980c58082608fa0209812980826126a020980ae809820317015500c5c11ec031708b100c5c22d40317012100c5c2a4c03170b5300c5c282403170b7500c5c1d9c0b9d00b7800e802de005200b78458802de0d7e00b7845a802de024200b78459802de101e00b78093802de04e600b78112802de026e00b7809a802de090600b780f2802de158200b780c580842016b0483005ac2b44016b0215005ac075415b1) (ReplayFast.packedGroup 3 0x6b30004c1ab4001304630004c2b24001308b10004c0484001308b30004c113c00130b110004c2d4c00130ad90004c02dc001303670004c1ddc001300710004c2b740013001d0004c060c0013005d0004c11ec001300b30004c0e4c0013007b0004c072c001300bf0004c2884001300c70004c0324001303890004c0234001304510004c002400cf006b0033c019c026304490098c11d402630af10098c2b8c02630af301cf402ce0ece00b381a0802ce071a00b382288287a00bb01f3002ec07bc00bb0001002ec118c00bb08b5002ec1b3400bb06c9002ec1b3c00bb06cb002ec2c4400bb00b7002ec22dc00bb08b3002ec0d9c00bb0777002ec01c400bb0add002ec007400bb00fb002ec1acc00bb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5d809080176089e005d81b38017615aa005d801e8017615be005d800e80176159e005d810d801760442005d812780176017e005d80718017601c2005d84288017600d6005d85108017608a203888004c07cc001301ef0004c07e4001304810004c22d4001300010004c1b3c001308b70004c03ec001300fd0004c1b24001306cb0004c1b340013) (ReplayFast.packedGroup 1 0x1761166005d83bc80176116a005d8000801760d9e005d845b8017601f6005d807e801760d92005d8365801760d9a005d83568017608c6005d8564801761162))))
def a5 : List (Nat × Nat) := [(0,0x7101c00ae04001f80e206001e00c005e01f), (4,0xe2038015c08003f01c40de06403000c005e01f), (30,0x7101c00c105e02a412207e03e018008001c), (46,0x7101f00e006082b815208003f01c40d006503000c005e01f), (56,0x70030417c0bc05c02b412207e03e018008001c), (89,0xe806082f81780b805702b4152090028010007c03001780a802200e), (90,0xb8038019808003e81c40dc06803301900c0030), (197,0x71025c118070033015c0a905301e00e206e03501a40cc064030014408203001780b005001f), (233,0x2e012e09603801980c005c02b81520a604001c40dc06403000f807803b01b80c005e02d), (281,0x2e00f9070033016e0a804001f80f80710370180060028)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7dd0038c02ec00e3007b0038c007415f5005d8459801760eee005d845b8017606ce005d801e801760012005d845a801760002005d8367801760d92005d8365801760d9a005d8231801761162005d80908017600ba00718033801c600e201318098804ee0276014385108050e0b620143829f8050e0976014381c48050e003a014380c18050e08a2014381878050e145e0516809dc000402770463009dc22d4027706cd009dc1b24027706cf009dc22dc027708b3009dc0d9c02770777009dc1b2c0277003d009dc017402770067009dc01c402770009009dc03ec027700fd009dc1adc027708b1009dc04840277044f009dc072c027705b5009dc16cc02770529009dc1f9c02770afb009dc102402770389009dc007402770451009dc0c3c027700bb009dc28d4027700c7009dc00cc00d5006782cb8019e039605d2802ec22cc00bb0777002ec22dc00bb0367002ec00f400bb0009002ec22d400bb0001002ec1b3c00bb00fb002ec1b2400bb06cb002ec1b3400bb06b7002ec1ab400bb0463002ec2b2400bb08b1002ec048400bb0067002ec01c400bb0131002ec2b4400bb005d009dc0884027705b1009dc01ec0fb9006782e48019e00ba05d2801ec0024007b08b5001ec0004007b06cf001ec22dc007b00fb001ec1b24007b06b7001ec1ab4007b0ac9001ec22c4007b0121001ec22cc007b0483001ec1de4007b003d0033c184c00cf00b70033c186c00cf0067009dc070400b900b7845b802de116600b7830f802de06e600b781fc82cfa00cf08b50033c000400cf06c90033c00f400cf05770033c15d400cf04df0033c138400cf0a770033c21f400cf08f30033c221400cf088b0033c23e400cf089b0033c228400cf0a130033c23ac00cf06cb0033c171400cf07670033c185c00cf06190033c22fc00cf06cd0033c14dc00cf0ac90033c184c00cf08b30033c1de400cf04570033c002400cf08b70033c03ec00cf06b70033c1ab400cf08b10033c048400cf061b0033c017400cf047b0033c072400cf01b90033c184400cf0abb0033c075c00cf0067005bc2cec016f0183005bc12bc016f0343005bc0ad40639006780148019e00ce0614802ec2b4400bb0221002ec093c00bb07dd002ec038c047d003d8459800f60ef2003d8004800f6116a003d8000800f60d9e003d845b800f601f6003d8364800f60d96003d8366800f608c6003d8564800f61162003d8090800f60906003d81b3800f615aa003d801e8017615be005d800e801760306005d805d801760182005d81108017615a2005d8576801760422005d823d8017603be005d8059801761626005d80b5801760a5a005d81c4801760ba6005d822880176061e005d80dc82b92001308b50004c0004001306cf0004c1b24001308b70004c22cc001304810004c002400bb005d005bc02dc027701c1009dc0714027705a1009dc16c4027705b5009dc16cc02770367009dc0fe4069d00b78240802de116a00b78000802de0d9e00b78364802de116e00b78459802de016e013b809d8050e0c3e0143830e8050e06e6014381fc80d3a02770481009dc22d402770001009dc1b3c027706cb009dc02dc02770207009dc22cc0277077d009dc122c0277005d009dc0024027708b7009dc03ec027700fd009dc1b24027706cd009dc118c02770ac9009dc22c402770121009dc113c02770483009dc0d9c02770b0d009dc288402770071009dc0e2402770237009dc11440277001d009dc2b3c0277021b009dc08840277006b009dc0384017d00b7802e802de001200b78386802de0e1600b7823b802de03f200b78240802de116a00b78000802de0d9e00b7845b802de01f600b7807e802de01fe00b78364802de0d6e00b78359802de0d5a00b78564802de116200b78090802de116600b7805b804ee0c26013b826f804ee0c3e013b830e804ee0c2a013b830d804ee0b42013b80ef804ee06e6013b8204804ee00f6013b8031804ee1376013b8587804ee0192013b8494804ee0912013b8115804ee017e013b80b0804ee0286013b80a4804ee02b6013b820d804ee0042013b8012804ee08ea013b81e9804ee124a095e805bc0174016f0009005bc1204016f08b5005bc0004016f06cf005bc22dc016f00fb005bc1b24016f06cb005bc1b34016f06ad005bc118c016f0ac9005bc22c4016f0121005bc22cc016f0367005bc1ddc016f00b7009dc01c402770131009dc04ec030f001d00c3c2b3c030f022100c3c093c030f00bf00c3c01ec030f00e30546404ee116e013b8459804ee06ce013b8458804ee0952013b825d804ee097a013b825f804ee00f6013b8210804ee0812013b84dd804ee0912041c8098c22cc026307770098c22dc026303670098c22d4026300010098c1b3c026306c90098c118c02630ac90098c18bc026305a50098c2c6c026304b30098c2c2c0263045101c4402de15fe00b782e4802de0b2e00b780c1802de00f60b0e802ec002400bb0481002ec22d400bb0001002ec1b3c00bb06c9002ec1b2c00bb0463002ec04c400bb005d005bc0704016f061b005bc02dc0ba50131845b804c6116601318245804c6040e0131805b804c60c3e0131830e804c606e6013181fc80d3a016f08b3005bc1de4016f08b7005bc0d9c016f0a21005bc0d040715005d8459801760ef2005d8004801760e1a005d83858017608ee005d80fc801760902005d845a801760002005d836780176116e005d807d801760d92005d8365801760d9a005d83568017608c6005d8564801761162005d8090801760eda005d802e802de0c2600b782bb802de0c3200b78270802de09be00b7830f802de0a6e00b782e2802de0c3a00b7830a802de0c3600b7845f802de14ee00b781b9802de081200b7843e802de165a00b78479802de0c2200b78442802de111600b7847c802de113600b78450802de142600b78475802de00ce00b7859a802de095e00b78567802de161200b78110802de01c600be8033c110c00cf001d0033c12bc00cf03430033c0b1400cf02b50033c0eec05ad) (ReplayFast.packedGroup 3 0x5845980016089e000582418001606ce000583bb8001600ba0005824580016161a00058510800161402000581c48001614ca000582288001600e200058063800160182000581108001601920005807b8001615a2000581198001608f60005803d80016038a000580de80016011a0005809880016134600058035800160d1e0005822480016006600058578800160276000584218001615da00058002801d6001e0075803a8050e12d6014382038050e0f760644809dc12940277030f0251404c608a201318227804c6116e01318459804c606ce01318245804c6144201318516804c600520131800e804c615e60b008038c22cc00e307770038c22dc00e303670038c22c400e308b50038c048400e3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6c90002c03ec000b06cf0002c0024000b003d0002c001400bb0613002ec168400bb007b002ec02f400bb0221002ec2b4400bb01cb002ec186c00bb077d005b40016007a0005800480016116a00058000800160d9e0005845b8001601f60005807e800160d9200058365800160d9a00058359800160d5a0005823180016159200058458800160242) (ReplayFast.packedGroup 1 0x30ac90000c22c4000308b50000c0484000308b70000c22cc000304830000c0004000b))))
def a6 : List (Nat × Nat) := [(0,0x3880e005702000fc07103000c005e01f), (51,0x7c03801580a803881a40c002c)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x47b0038c22c400e300010038c089c00e306c30038c070400e301c90038c06e400e300750038c07dc00e304910038c2b2400e308b50038c048400e305c90038c2b6400e300710070c095c01c3028b0140401d608ae00758459801d60eee0075845b801d606ce0075845a801d60f9a00758000801d603ee00758564801d6116200758090801d6090600758049801d60d960075803a8038603ce00e1805b8038601c200fd805d803f6044200fd8065803f6042200fd8403803f615d600fd80c1803f608a600fd800b803f615ba00fd852c803f6068e00fd829c803f6056a031c8070c22d401c308b10070c048401c300010070c07dc01c300930070c2b2401c300750070c02dc01c301e70070c1aa401c308b30070c007401c309a50070c038401fb0455007ec02f401fb00f70076402de03ce00b78248802de090600b7812b802de016e00fd8140803f6052602108070c22d401c306cb0070c115c01c308b30070c1ddc01c308b70070c0d9c01c307cd0070c2b7401c30a590070c26c401c30acd0070c0d1c01c304510070c0c8c01c3031f0070c114c01c307690070c10f401c302b50070c201c01c30a1d0070c14e401c300ab0070c1a4c008500b78365802de092200b7823e802de04ae00b78140802de051200b7849b802de02be0aea803ac22d400eb0093003ac124400eb08b1003ac048400eb0009003ac2b6400eb00bb003ac095c00eb028b0140400f6000a003d822b800f6116e003d83c1800f61166003d83bb800f606ce003d845a800f60f9a003d8000800f603ee003d8248800f61592003d8458800f60242003d801e801d60c82007582c1801d60c5e00758321801d60b0a00758276801d60c9a00758568801d6043200758149801d6043e00758110801d600ba007582e9801d60ece007581a0801d6071a00758228801d600ea00b7822c802de020e00b7819c802de066e00b78140802de07d200b781f5802de01c600b783d5802de15ae00b781688283200eb08b5003ac22dc00eb07cd003ac22cc00eb0367003ac1ddc00eb0783003ac0e3400eb0451003ac13b400eb0583003ac190400eb0457003ac124400eb08b1003ac048400eb07dd003ac02ec00eb0455003ac020c00eb00e3003ac008400eb001d003ac0c9400eb0281003ac09f400eb04bb003ac0ac400eb00ff003ac096400eb0109003ac06ac00eb0a59003ac145c00eb0ab1003ac2b9c0a7d005d80fb801760922005d845880176116a005d8090801761166005d8049801760d96005d80f3801760fba005d805d80176100e005d8042801760106005d8071801760042005d84ee8017604ae0280801ec115c007b08b7001ec1e0c007b08b3001ec1ddc007b0367001ec22d4007b07cd001ec0004007b01f7001ec1244007b0ac9001ec22c4007b0121001ec089c007b06c3001ec00f400bb005d003ac1d9c00eb0341003ac0e3400eb0451003ac01d4016f0ad1005bc2c7c016f0217005bc0a4c016f0221005bc093c016f0a55005bc0a04016f027d005bc2a4c016f023f005bc095c016f0259005bc041c016f01ab005bc1af4016f0735005bc1f74016f00bb005bc1154016f0085005bc0384016f001d005bc0c94016f096d005bc2b74016f043d005bc0ac4016f00430262401d6090600758000801d609220075845b801d60f0600758459801d60eee0075845a801d60f9a007581b3801d615920075801e801d600ba007581a0801d607160075821b801d60ece00758458801d60d8600758113801d6000a007580fb801d6024200758316801d609ce007582be801d609d2007582bf801d60c560075853b801d6117e0075843e801d611e600758442801d6111600758449801d6113200758468801d6142600758475801d600ea00b78038802de020e00b78598802de050200b7814a8214200e300010038c07dc00e308b10038c22d400e301210038c01c4017500758458801d60d8600758113801d609220075845a801d6024200758145801d6044200758124801d605020075813e801d6047e00758428801d604ae0075812c801d603560075839a801d612b60ad28038c2b2400e3062b0038c15f400e304e70038c22d400e308b70038c1f3400e308b30038c0d9c00e307770038c1e0c00e303410038c0e3400e304510038c22c400e306c30038c000400e302270038c07dc00e306a90038c048400e300290038c008400e3001d0038c009400e309a50038c12cc00e30a470038c27ec00e30a590038c145400e3053b0038c1a4c00e300450038c1b3400e30a950038c2b6400e309c70038c1ccc00e308510038c1a9c1241005d8458801760d86005d81138017603ee005d824880176116a005d809080176116e005d82b5801760b92005d8269801760b9e005d856880176163e005d8149801760442005d8127801760502005d813e80176047e005d812b8017604b2005d8083801760356005d839a801760fba005d8042825b2007b08b1001ec1b0c007b0001001ec089c007b01f7001ec1244007b0ac9001ec22d4007b0121001ec22cc007b0483001ec024c007b06cb001ec2ccc007b04e7001ec18ac007b0009001ec02ec007b028b001ec0884007b00cb001ec03dc007b0249001ec0a04007b027d001ec083c007b0a49001ec08fc007b023b001ec095c007b0259001ec06ac007b0735001ec2b64007b0957001ec11e4007b0085001ec24c4007b014d05a7400260afa0009827380026116a000983658002601260009822b800261166000983bb80026116e000981b3800260f9a000984588002602420009801080026003a000980128002609660009852c80026136200098566800260a7600098228800260a2a000980228002613560a7a8002c22dc000b07830002c22cc000b07770002c0d9c000b08b50002c1f34000b00010002c07dc000b04910002c2b24000b08b10002c0484000b04830002c123c000b0a4f0002c0944000b04370002c2804000b03890002c0e2c000b04510002c0d04000b05c90002c12b4000b05d30002c078c000b001d0002c2ba414f9) (ReplayFast.packedGroup 3 0x7cd0017c07dc005f04910017c0484005f044f0017c01c4005f00fd0017c02ec005f00c70017c0a2c005f00c10017c2954005f02810017c095c005f01090017c2d4c005f08bf0017c2aec005f08eb0017c284c005f08a10017c226c005f08950017c2234005f08870017c2894005f07670017c0d04005f038d0017c0c74005f04510017c10f4005f006b0017c00cc005f0a1b0017c2b34005f0add0017c060c005d00fd8459803f60eee00fd8458803f6116a00fd8354803f6024200fd800e803f6134a00fd8070803f608aa00fd805e803f601ee00ec8070c115c01c300e1007ec12b401fb0767007ec0d04064500e1822b80386068e00e1819180386063e00e183b380386056a05c68038c00f400e3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6b81b3801ae0f9a006b8458801ae0d52006b8090801ae003a006b8058801ae15ba006b84e9801ae159a006b81a3801ae0066006b8289801ae142a0a1c8017c00f4005f047b0017c22c4005f00010017c089c005f06c30017c0704005f01c90017c06e4005f00750017c115c005f08b70017c1e0c005f08b30017c1ddc005f03670017c22d4005f) (ReplayFast.packedGroup 0 0x6b845b801ae116a006b8083801ae013a006b8459801ae0eee))))
def a7 : List (Nat × Nat) := [(2,0x1c407c03801820ae05482000fa07103000c005e01f), (4,0xe203801980c105482000fe06e030013007003001780b403e00f), (23,0x3880f8070030415c0a904001e40e206001800bc05401f), (30,0x1c407c03801820ae05482000e206803000c005e01f), (46,0xe205f825c12c05702000fe072038813406002f016808803e012), (53,0x1c4070030415208003f81d80dc066032018009003801780ac03e00f), (58,0x3880e8070030415c0a904001d80e2066032018009003801800bc05a01f), (91,0x4001fc0ec07103701ac09a03e01d80c005a02a), (112,0x1d00e006082e01520a60300120058010), (126,0x7101d00e006082b815208003f81d80dc06002400e006002f01600a803e00f)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b822a801ae01b6006b8071801ae003a006b807e801ae00d6013b80aa804ee0262013b8055804ee1402013b81a3804ee13c6013b83b380c8a026304910098c120c026302510098c078c026302810098c0a4c042100b58004802d6000a00b5845b802d60f0600b58459802d60eee00b581b3802d6116a00b583e6802d6000200b580fb802d6159200b58458802d6024200b58241802d6026200b58145802d6044200b58568802d6042a00b582e4802d6068200b581c5802d6084e00b58318802d604a200b580ee802d6157a00b48098c0024026300050098c22dc026307830098c22cc026307770098c0d9c026308b50098c1f34026300010098c07dc026304910098c2b24026308b10098c048402630a930098c1f74026300bb0098c020c026300e30098c00840263001d0098c01ac02630ad10098c0864026302930098c2954026302810098c09f4026302510098c03fc026302590098c0424026301ab0098c016c0263002f0098c02ac02630a010098c2964026304270098c1504026308470573402ae095a00ab825e802ae068200ab821380e2a00d708b70035c1e0c00d708b30035c1ddc00d703670035c22d400d707cd0035c22c400d701210035c00f400d704b30035c1b3c00d702510035c296400d709c90035c01140a75000980028002609160009822b80026116e000983c1800261166000983bb8002606ce0009845a800260f9a000980008002603ee00098564800261162000980908002609060009822d80026149e00098365800260012006b805d801ae0516006b8110801ae0196006b807b801ae14aa006b8524801ae00d600ab8038802ae03ce00ab8108802ae014e00ab8575802ae02aa00ab80c1802ae0d5e00ab835c802ae0d2e00ab835d802ae0d4600ab8008802ae02be00ab80b2802ae02c600ab8017802ae00ea00ab8504802ae14be00ab855e802ae141600ab851e802ae04b200ab80d5802ae006a00ab84af802ae129600ab8236802ae124600ab82388063a00eb047d003ac095c12710071823d801c6091600718459801c60eee007180fb801c6092200718458801c6116a00718090801c60c62007183dd801c6084e00718203801c6080200718244801c605020071812b801c615b20071852f801c603760071828a801c6078e06208035c120c00d70ad10035c085400d706310035c11fc00d701d90035c1eec00d704270035c1f8c00d70ad90035c123415790009845a800260d96000980008002611620009809080026149e0009822d80026000a000982458002608ae0009845b800260f0600098459800260eee000981b3800260f9a000980fb800261592000982418002600420009800e80026004a000984d280026005e0009801e8002603ce00098004801ae08f6006b8035801c6044200718065801c6042200718524801c6014e007180aa801c60d5e0071834b801c60d460071851e801c6129e01d08035c11ec00d701e70035c22d400d706cb0035c22c400d701210035c293c00d7045b0035c122c00d704570035c22dc00d707830035c22cc00d707770035c0d9c00d707cd0035c07dc00d704910035c1aa400d70a930035c1f7400d704550035c021400d700db0035c038c00d700b70035c01ac00e30a010038c296400e309b10038c2b3400e303470038c26cc00e304510038c299c00e303230038c011400e300170038c1a4c00e304530038c2bac00e3098f048b401ae08f6006b845a801ae116e006b83e6801ae1166006b81b3801ae0eee006b83c1801ae005e006b8365801ae0916006b80fb801ae0922006b8458801ae0d52006b8090801ae15ba006b825b801ae097a006b8524801ae0386006b8352801ae0e22006b83dd801ae084e006b8144801ae0962006b848b801ae0802006b8140801ae04fa006b81e3801ae04b2006b80d5801ae156204a28004c2b24001308b50004c22dc001307cd0004c22cc001303670004c1ddc001307830004c0014001300010004c22c4001301210004c293c0013001d0004c00f4001301f70004c002400d702210568400f60c62003d8259800f6084e0a008004c22d4001308b70004c1f34001308b30004c0d9c001307770004c1e0c001300050004c0004001308b10004c048400130a4f0004c00740013002f0004c07dc00130ac90004c2a4c001307dd0004c036c00130009001ec2b44007b0293001ec087c007b0a55002e400be09e2002f824f800be084e0a008002c22d4000b002f0002c024c0009002f8017800f609de003d82c2800f6007a006b823d801ae08ae006b845b801ae0f06006b8459801ae0eee006b81b3801ae116a006b83e6801ae0002006b80fb801ae1592006b8458801ae0242006b82e9801ae0ece006b81a0801ae071a006b818e801ae0646006b8228801ae0e8e006b822a801ae03360ad68002c2b24000b002f0002c18bc000b00050035c22cc00d707770035c22dc00d703670035c22d400d707cd0035c000400d701f70035c22c400d701210035c120c00d706cb0035c079c00d7006b0038c02ec00e302210038c032c00e302110038c2bac00e301830038c005c00e304bb0038c29640a7d006b845a801ae0d96006b8276801ae0b06006b822b801ae116e006b83c1801ae1166006b83bb801ae06ce006b83e6801ae1162006b8090801ae0042006b800e801ae004a006b84d2801ae0976006b8500801ae14b2006b84d8801ae159a006b829f801ae08a2006b84d3801ae0a2e006b8022801ae002e006b84e2801ae15d6006b849f801ae015609ae8017c00f4005f047b0017c0014005f04570017c22dc005f07830017c22cc005f07770017c0d9c005f08b50017c1f34005f00010017c07dc005f04910017c22c4005f01210017c089c005f06c30017c0704005f01c90017c06e4005f00750017c00bc00d7009d0035c041c00d701050035c2d4c00d702810035c0a1400d7028b0035c01ac00e308450038c02e400e30a570038c2b8400e304550038c1da400e303410038c038400e303210038c171c00e300730038c0adc0a15) (ReplayFast.packedGroup 3 0xb50024c11ec009300090024c00140093048b0024c115c009308b70024c1e0c009308b30024c1ddc009303670024c1f3400930ac90024c139c0093057d0024c13a40093057f0024c1724009307670024c0d040093031d0024c0e2c009303230024c1d1c009304270024c066c009306310024c12cc009306cf0024c0944009308490024c20ec0093001d0024c02cc009301850024c29ec00930abd0024c2a04009301ab0024c069c0093020b0024c2824009301d10024c012414dd006b805a801ae08f6006b8004801ae000a006b8245801ae08ae006b845b801ae0f06006b8459801ae0eee006b81b3801ae116a006b83e6801ae0002006b80fb801ae1592006b8458801ae0242006b83ee801ae0176))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xfd009dc02ac02770a01009dc2964027709b1009dc2b3402770427009dc150402770451009dc299c02770045009dc1b34027706930573403f603ee00fd8458803f6116a00fd8090803f6116600fd8367803f604a200fd841d803f600c20a7a8024c0004009308b10024c22d4009301210024c07dc0093006b0024c0a2c00930a550024c09c40093) (ReplayFast.packedGroup 1 0x9dc122c027708b7009dc1e0c027708b3009dc1ddc02770367009dc22d4027707cd009dc00740277))))
def a8 : List (Nat × Nat) := [(2,0xe203e01c00c105702a410007103000c005e01f), (4,0x1c4070030415c0a904001c40c003001780b405401f), (23,0x3e41c00c105f02f017007c0300100026010), (30,0x7c83801980c105f02f017007c0300130080010), (36,0x1c4070030415c0a904001c40c004c01800bc05401f), (53,0x1c409703801820ae05482000e206001800bc05401f), (56,0x1c40bf04d81f20e0066030410007f03e01c40d2064030013005e01f), (58,0x9781fc0dc06c035812807602a), (85,0xf9070030417c0bc05c02a412007c0300100058010), (90,0x1c4070030415c0a904001c40d006001800bc05401f), (126,0x7102fc08003f81f40e203001780a803e00f), (152,0x2000fe07d03b01c40dc05002680f8076030), (157,0x38817e08e03e41c00c105482000fe071030013406002f01600a803e00f)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11856880046042200118062800460306001182b280046099e001182d68004601660011824580046044e001180dc8004601560011805b800460176001180358004601960011801a80046100e0011857580046002209dc8062c116c018b007b0062c1a74018b00bd0062c032c014d00b38254802ce0fe20a008055c22c4015708b50055c0484015708b30055c024c015700010055c07dc015709a50055c0094015700210055c012401570ad10055c079c015706cb0055c116c01570af90055c28f4015700ab0059c0a240167028b0059c201c01670a930059c1f740167069d0059c1a8c016700e30059c133c016705ad0059c02dc133500ab8458802ae116a00ab8090802ae000200ab80fb802ae009200ab8568802ae116600ab8049802ae134a00ab857c802ae147a00ab8365802ae092200ab852a802ae00d600ab812b802ae152a00ab8030809fa00d708b10035c2be400d701e70035c22d400d706cb0035c024c00d701f70035c1aa400d7005d0035c02f400d700cb0035c03dc00d70a490035c201c00d700ed0035c1a5c00d7022701cf401761162005d857c801761166005d803d8017601c6005d847a801760b5e005d82d880176163e005d844680176117e005d844a801761576005d844d8017611d6005d850982282009301e70024c22d4009306cb0024c0004009301f70024c22c4009301210024c0a4c0093021f0024c088400930a550024c201c00930a930024c01740093069d026740026116a00098049800260002000984588002602420009852780026000a000980fb8002615920009845b800260b4a0009803d800260d820009850b800260d3a0009805e800260c5e000981458002601920009807b8002600c6000980388022a000b08b70002c1e0c000b08b30002c1ddc000b03670002c22d4000b07cd0002c0004000b01f70002c1244000b0ac90002c22c4000b01210002c120c000b00050004c122c001300090024c11640093069b0024c024c0093009b0024c0274009301070024c03ec009301050024c012400d7006b0055c02ac01670a7d0059c0a2c016702210059c114401670abd0059c2b440167038d0059c0e24016709b10059c02cc018b03410062c060c018b09e30062c078c042100ab8000802ae000a00ab8004802ae08b200ab834d802ae116a00ab8049802ae013600ab804e802ae116e00ab8083802ae01f600ab8082802ae159200ab80fb802ae009200ab8035802ae091600ab83c1802ae116600ab83bb802ae06ce00ab83e6802ae116200ab8090802ae017200ab8528802ae01c600ab8228802ae071a00ab81c4802ae136200ab81a0802ae13c600ab8256802ae030601308035c122c00d704570035c22dc00d707830035c22cc00d707770035c0d9c00d708b50035c1f3400d701f70035c007400d7006b0055c02ac018b0a010062c26c4018b03470062c0524018b09e30062c0864018b07670062c0ce4018b0ad10062c0b44018b047b018e401ae004a006b800e801ae0916006b822b801ae1166006b83bb801ae03ee006b8458801ae116a006b8354801ae0242006b8241801ae091e006b80f1801ae00d600c5823d80316018a00e1814680386052600e1814b80386042200e185408038604c200e1813280386168e00e180aa80386033200e180b08038602ca00e18358803860d7a00e1835d803860e5a00e182438038601c2013b8504804ee06aa013b852f804ee14d6013b8202804ee0d1e013b801b804ee0026013b84af804ee0ece013b81a0804ee0872013b818e804ee087a090a8062c078c018b04570062c22cc018b07770062c22dc018b03670062c22d4018b07cd0062c1244018b08b10062c1aa4018b01210062c2954018b02810062c09fc018b0abd0062c26b4018b00dd0062c08bc018b01a70062c016c018b00b30062c2964018b0acd0062c02d4018b00c5009dc282402770a81009dc1cdc02770715048f40316090600c580aa80316042200c5810c80316042e00c585738031610d20500805ac1a34016b0847005ac2ac40a0100b3823d802ce08ae00b3845b802ce0f0600b38459802ce0eee00b381b3802ce0eda00b38256802ce094e00b3825c802ce094200b3856e802ce0ece00b381a0802ce067200b3819b802ce08ee00b380e1802ce063a00b38191802ce16d200b38258802ce0f6200b3851d802ce0e9603648035c078c00d7048f0035c007400d708b30035c1ddc00d708b70035c0d9c00d708b50035c1f3400d701f70035c124400d708b10035c048400d704830035c27dc00d702150035c1ac400d7072d0035c1cdc00d707390035c0a4c00d702230035c09d400d70a970035c0a0400d702610035c2d1c00d70add0035c08bc00d7019d0035c296400d704c704b640126116e004983c1801261166004983bb8012606ce0049845a801260f9a004982488012609d2004982bf801260b92004983b38012606820049819c80126071a004982288012614fa0049800e8012609660049815f80126058600498168801260f920049818a82ab2001300050004c122c001304570004c22dc001307830004c22cc001307770004c0d9c001308b50004c1f34001300010004c07dc001304910004c22c4001301210004c120c001300090024c02d40093047b0024c01ac009300c50024c0a2c009302210024c09c4009300490059c04ec016701430059c0524016700ab0059c060c016700b300a6c0844029b09e300a6c1754029b047f00a6c1eec029b040700a6c105c029b048900a6c123405010149824580526116e014983c1805261166014983bb8052606ce0149845a805260f9a014985008052614b2014984d880526159a01498213805260a82014982288052614ce01498022805260d9a0149834982b9a028708b100a1c22d40287012100a1c07dc02870a5500a1c11ec028708b300a1c120c0287048f00a1c1b3c0287025100a1c078c0287083b00a1c29ec02870abd00a1c2a040287021100a1c098402870b4700a1c06ac0287069100a1c05540287019900a1c256403a1) (ReplayFast.packedGroup 3 0x4b30008c26e4002309fb0008c004400d70abb0035c145400d7028d052f40126116e0049845a801261162004982d280126142e00498317801260d820049803d801260b9200498459801260eee004980fb80126090600498145801260442004980648012601ee00498031801260022004983188012600e2004983dd80126084e0049810a8012601160049823f8012608a60b648008c18ac002304e70008c22c4002308b50008c0484002302510008c20ec00230abd0008c06ac00230a69056c40026000a0009845b800260f0600098459800260eee000981b380026116a000983e6800260002000980fb800261162000980908002609060009852780026012600098365800260012001180f3800460092))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1210008c18b4002304e70008c15f4002304e90008c15fc0023062b0008c1724002305a50008c22fc00230a770008c01ec002306c10008c285c0023087d0008c18bc002308f30008c22140023088b0008c224c002308990008c234400230a130008c23ac002300490008c2914002307dd0008c00740023009d0008c041c002300fb0008c00f40023) (ReplayFast.packedGroup 1 0x8c0024002300050008c22dc002307830008c22cc002307770008c0d9c002308b50008c1f34002300010008c07dc00230ac90008c22c40023))))
def a9 : List (Nat × Nat) := [(2,0x7101c00c105702a410007103000c005e01f), (4,0x7101c00c105702000e206001800bc05a01f), (8,0x7101c00c105702000e206002600c005e01f), (46,0x7101f00e005402000e407103701a80cc06002680c005e027), (89,0x70030417c0bc05c02a00f80780300100050010), (90,0x38013809803901800b40560110054014006), (98,0x2b80dc06c01f00f006e03001780b4054029), (161,0xe205f82f817004001fc0fa07803881a409a03001780a805001f)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf80008003e03ee000f82488003e1162000f83548003e0242000f82278003e0906000f801e8003e0916000f80298003e0176000f80638003e0516000f80608003e0442000f80648003e01ee000f81388003e14aa000f85688003e0092000f803d8003e0d82000f80318003e039a000f80de8003e00be000f82228003e0306000f85768003e0422000f85a98003e08fe000f80f18003e117e000f85328003e1576000f84758003e1426000f84508003e1136000f844a8003e111a000f84438003e001e0035852e800d601da0035813c800d6006a006b853d801ae14fa006b8359801ae0d9a006b8228801ae00e6006b8046801ae0712006b850d801ae087a006b8213801ae0c4a006b82a0801ae078e07e4801ac060c006b0445001ac22dc006b0783001ac22c4006b08b5001ac0484006b044b001ac0114006b0059001ac210c006b0a2f001ac1104006b0a1b001ac28ac006b0a3705434003e0002000f80fb8003e0022000f84588003e116a000f80908003e00a6000f805d8003e0442000f802f8003e15da000f82228003e15a2000f80028003e0012000f801e8003e0516000f81388003e0092000f80de8003e0d82000f80648003e00f6000f80318003e14aa000f80608003e1166000f83bb8003e1592000f83478003e0892000f80198003e006a000f84f98003e15e2000f84218003e001e0b06802fc004400bf0001002fc07dc00bf08b1002fc22d400bf0121002fc014c00bf00bb002fc088400bf0ad1002fc001400bf0009002fc00f400bf028b002fc09c400bf0049002fc06f400bf01cd002fc1b0400bf00c9002fc01ec00bf0063002fc03dc00bf00c7002fc122c00bf08b7002fc1e0c00bf08b3002fc1ddc00bf0367002fc1f3400bf0491002fc017c00d700710035c0a0400d704890035c039400d7006b0055c2804015704270055c278c015703450055c0e34015704510055c0c44015709d102a0401c6116e007183c1801c61166007183bb801c606ce0071845a801c60f9a00718458801c60d5200718090801c6089e0071812b801c602120071856e801c613ce00718500801c60066007182138273a00bf0011002fc000400bf01f7002fc22c400bf08b5002fc048400bf0053002fc02ec00bf0221002fc2b4400bf0005002fc002400bf003d002fc0a2c00bf0271002fc012400bf01bd002fc073400bf06c1002fc032400bf007b002fc018c00bf047b002fc295400bf00c3002fc122c00bf08b7002fc1e0c00bf08b3002fc1ddc00bf0367002fc1f3400bf0491002fc120c00bf048f002fc1b3c00bf0251002fc078c00bf083b002fc099400bf0b47002fc098400bf0a7b002fc0a0400bf0211002fc06ac00bf06bb002fc1ce400bf015d002fc1a4400bf005f0038c016400e304890038c023400e309550038c01d400e3096d0038c2c5400e3066b0038c199c00e3056b0038c27ec00e30a2704da4012603ee004985688012608f60049824580126116e004983c1801261166004983bb8012609220049845880126116a0049809080126090600498024801c60286007180c1801c60b66007183f8801c60422007183dd801c608fe00718203801c6082e00718244801c6091a02808029c00f400a7048b0029c004400a700090029c001400a708b70029c1e0c00a708b30029c1ddc00a703670029c22d400a707cd0029c000400a701f70029c124400a708b10029c1aa400a701210029c007400a709a50029c012400a7007b0029c1b0400a700bd0029c031c00a7028b0029c088400a700c90029c03dc00a700fd0029c2a5c00a70ad10029c018c00a700ed0029c073400a704890029c014c00e3027f0038c016c00e309f10038c01ac00e30a010038c109c00e309e30038c150400e303450038c0c440719006b8245801ae1166006b83bb801ae116e006b845a801ae1162006b825e801ae14c2006b8258801ae0f7607f28033c00bc00cf00630033c2b7400cf0a010033c275c00cf04270033c25ac00cf000704e74014e116e005383c18014e1166005383bb8014e06ce0053845a8014e0f9a005384588014e02420053812b8014e01fe005380848014e04f20053856e8014e0fd6005385008014e08a2005384f280e32009308b70024c1e0c009308b30024c1ddc009303670024c22d4009307cd0024c22c4009301210024c165c009300b30024c12a4009306cf0024c0944009303450024c29ec0093038d0024c0114009303110294400f60022003d8004800f6000a003d845b800f60f06003d8459800f60eee003d81b3800f6116a003d83e6800f60002003d80fb800f60922003d8458800f60242003d857c800f6007a0049805d80126051600498110801260192004985688012600ce004980248014e0b62005382c18014e00f6005380318014e037a005381cf8014e04ae005385768014e05020053825d8014e01ca005381a28014e071a005382288014e0622005384e8814fa009301f70024c2954009304910024c27ac009302270024c0704009301b90024c15940093081f0024c159c009305af0024c133c009302810024c29dc009308bf0024c095c0093087d0024c2aec009308f30024c23ac009308fd0024c284c0093088d0024c22840093089b044a400f61162003d8002800f615f2003d8008800f60012003d845b800f60f06003d8459800f60eee003d81b3800f6116a003d83e6800f60002003d80fb800f60d52003d8090800f6003a003d84d2800f6007a0049805e8012604420049807b8012615a2004980768012600ce00498113801260976004981a280126071a00498228801260622004984f8814fa007b08b7001ec1e0c007b08b3001ec1ddc007b0367001ec22d4007b07cd001ec07dc007b0491001ec22c4007b0121001ec120c007b0085001ec01ec007b00e3001ec165c007b05ad001ec12a4007b005d001ec0d14007b047d001ec095c007b01d7001ec0e34007b0281001ec1144007b0311001ec0a0c007b0293001ec24dc007b0529001ec0844007b015d001ec057c007b0045001ec1b3400a5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x498267801260b2e004980598012615ea004980f18012615ee0049839b801260e72096c801ec07dc007b08b1001ec22d4007b0121001ec22dc007b0af9001ec00d4007b0287001ec0a34007b0293001ec2b44007b003d0024c285c009301bd0024c018c073d003d8458800f615f2003d845b800f60f06003d8459800f60eee003d81b3800f6116a003d83e6800f60d52003d8090800f60b62003d857a800f6044e003d8019803b2006b0af9001ac1244006b0483001ac2954006b0281001ac2af4006b0227001ac16c4006b04ed001ac0e7c006b01df001ac0714006b0a8b001ac08740429000f80088003e0012000f80028003e116e000f83c18003e1166000f83bb8003e06ce000f845a8003e0f9a) (ReplayFast.packedGroup 2 0x29c1e0c00a707cd0029c123c00a701e30029c26e400a70b530029c2b7400a708bf0029c2cf400a708eb0029c284c00a708a10029c226c00a708950029c223400a708870029c289400a709fb0029c0d1400a70a1b0029c0e3400a70ac50029c0c4400a7096b0029c02d400a704c70029c067400a70ae70029c09a404c1))))
def a10 : List (Nat × Nat) := [(7,0x7101c00c105702000e206001800bc05401f), (26,0x5f81f00e005402000fe07a03881b80d406002680f806e0300130088014006), (30,0x1c407c03801820a804001fc0f4071035018009a03001780b004c02200f8040014006), (36,0x70030417c0bc05c02a010007803901c40d406603001680ac04d02000f00580280110080034010), (41,0x3801820be05d82e015c0a804001f40f407203881b80d406603001680ac04d01f00f007603801800bc058029013008804001a00b0040014006), (51,0x9403e41c00c105f02f01700a803e01c80e206a033018008003801800b00520260080028012006)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f819c800be058a053a8008c22c4002306130008c1afc002308b50008c0484002300310008c0a44002301f70008c04e400230a970008c04dc002301350008c04b40023001d0008c12cc002300290008c18a4002304430008c22cc002307790008c1244002308b70008c1db40023044f0008c0944002302570008c041c002306310008c2b64002309a50008c1f74002307870008c1eec00230a490008c1154002300e30008c17240023027d0008c1d9c002303430008c016c00230aad0008c1dd400230b230008c0ac4002304470008c188400230869028a40026003a00098459800260ef200098002800260002000980fb800260922000985648002611620009845a8002602420009800480046005e00118008800f60c36003d82c1800f60d7e003d8364800f60062003d809a800f6026e003d809c800f6044a003d8148800f6152e003d813f800f600c2003d854a800f6073e003d80ef821fa002307790008c07dc002304910008c120c002302270008c1b0c00230b1f0008c0a04002302910008c0a240023028b0008c0a4c00230ad10008c11ec002301b90008c0724002300310008c1864002304af0008c184400230011001ec0ad4007b0093001ec20a4007b076702e2400c60d9201268008c1f74002304550008c1de4002304570008c1864002304af0008c1844002302b50008c0c7c002303430008c1714002306cb0008400be1592002f8000800be000a002f8004800be1166002f83bc800be03ee002f8458800be116a002f8090800be116e002f8397800be04ae002f807f800be020e002f84d2800be005e0031830d800c60b060031835f800c6024e0031809a800c6026e0031809c800c6044a00318148800c6152e003181cf800c603be087e8017c0014005f00010017c07dc005f0ac90017c22c4005f08b50017c1aa4005f01210017c22cc005f04830017c089c005f06c30017c291c005f0b1f0017c2d4c005f08bf0017c2aec005f08eb0017c284c005f08a10017c226c005f08950017c2234005f000f0017c049c005f012d0017c04d4005f01370017c0894005f07dd0017c0044005f016f0017c2b44005f02110017c1154005f0a250017c11ec005f01c90017c1d9c16e9001183bc8004609060011822d800461666001180f38004608f6001180538004608a60b728007c15dc001f04e10007c15d4001f04df0007c23e4001f0a770007c222c001f087d0007c221411e5000980fb8002609220009845880026116a00098090800260c2600098317800260d7e0009836480026024e00098113800260272000981268002605220009842880026152e000981408002604ae0ad88002c0004000b01f70002c1244000b08b10002c22d4000b01210002c22dc000b08b30002c113c000b04830002c1f34000b03670002c1ddc000b07830002c0014001300090007c0044001f000f0017c1164005f069b0017c0274005f01070017c03ec005f01050017c00bc00630a750018c29f4006304510018c0e34006303890018c00f40063048b0018c109c006300490018c01ec00630a450018c27a400630b030018c0a2c006300c10018c08840063047b0018c06f4006301c50018c073400630a550018c0a0400630b530018c22fc006304890018c2aec006308eb0018c284c006308a10018c226c006308950018c2234006308870018c2894006303450018c2b74006301830018c01cc006302110018c286c0063047f0018c078c006306250018c1504006303c70018c1014006307e50018c1dcc0063043d0018c0ccc006304410018401260b2e004983f880126068a004980f1801261502004982548012603060b18801ec07dc007b08b7001ec22d4007b08b1001ec00f40093007b0024c285c00930b030024c06f4009301c501cf400f603ee003d8248800f61162003d82cb800f60b5a003d82d8800f6068a003d8113800f60952003d8140800f60306003d8145800f60526003d83f4800f60172003d80dc80172005f08b70017c22d4005f000f0017c03ec005f01070017c0274005f009b0017c1a6c005f00110017c0024005f00050017c1e0c005f08b30017c1ddc005f03670017c1f34005f00010017c07dc005f08b10017c0074005f00250017c02c4005f003d0017c122c005f00490017c0a1c005f028d0017c0a4c005f02970017c2b44005f005f0017c1b04005f01bd0017c018c005f0add0017c2804005f04270017c014c005f002f0033c191400cf09c10033c019c0119005380008014e000a005380048014e0022005380078014e0d360053845a8014e01360053804e8014e116e005380838014e003a005380128014e01620053801e8014e0f9a005384598014e06ce005383bb8014e0f06005380fb8014e0092005381498014e15a20053807d8014e0916005381468014e052e0053802f8014e037a005384588014e0d82005381438014e00c60053856e8014e1402005382138014e039a0053823d8014e020a005383548014e0242005380f18014e168e005381328014e0d76005383968014e090e0053839c8014e040a005380768014e0912005381178014e080a00538029801ae00ee006b8228801ae068a038c802fc07dc00bf0ad1002fc22dc00bf0783002fc22cc00bf0777002fc0d9c00bf08b5002fc1f3400bf0483002fc16b400bf00b3002fc2bd400bf01e3002fc2a0400bf0a5f002fc084400bf017f0504401260002004980028012600120049800880126001e0049834d80126116a0049804d80126013a0049845b80126020e0049800e80126004a0049805880126007a0049824580126020a0049807d801260f0600498459801260eee004981b3801260f9a004980fb80126092200498458801260242004982418012614aa004984d68012605020049813f80126157a0049806e80126045e004980d38012600b6004980248017e00a6005f80178017e00be006b80ef801ae038a006b8545801ae043a0214802fc00bc00bf048b002fc2b7400bf096b002fc280400bf0427002fc278c00bf09cf002fc27ec1589) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xa990017c1f74005f047b0017c070c005f00db0017c038c005f06110017c245c005f027d0017c0ad4005f01ab0017c211c005f0ab10017c14dc005f05110017c1f5c005f030d03fa4004600120011801280046003a0011801080046000a001180008004603ee001182488004615920011845880046116a001183548004602420011845b800461166001183098004609ce001182be800460c5600118259800460d7e001183648004600620011809b800460272001181128004605220011854b800460022002f8140800be04fe002f8071800be045e002f80d3800be00b6002f8030800be017a002f854a800be08b2002f8049800be15b2002f82e4800be1532002f83c2800be0ece002f81a1800be1536) (ReplayFast.packedGroup 2 0x5f08b50017c095c005f072f0017c1864005f08bf0017c003c005f089b0017c2284005f0a130017c23ac005f0abb0017c137c005f05750017c22dc005f01070017c0964005f00ff0017c22cc005f07790017c115c005f01f70017c1244005f08b10017c1aa4005f01210017c2774005f0a490017c087c005f00cb0017c2b44005f))))
def a11 : List (Nat × Nat) := [(2,0x3880e006082b810007103000c005e01f), (4,0xe203e01c00ae05482000e206001800bc03e00f), (7,0x65c07003000c0040), (8,0xe2038015c0a904001c40c004c01800bc03e00f), (23,0x1c40bf03e41c00c0054824410007f03d81c40cc060026810006002f016807c014006), (24,0xa0030010004101f00ec070030)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f815b800be078e002f8557800be06aa0404800ac2b44002b047b000ac22cc002b08b1000ac120c002b01df000ac2cdc002b01c3000ac0844002b061b000ac1844002b0183000ac2cac002b034302574004e000a001384588004e116a001380908004e0002001380fb8004e00120013845b8004e020e0013805d8004e026e001380088004e001e0013844d8004e1142001385098004e11d6001381108004e1592001383098004e15a20013823d8004e0e5e0013830c8004e117e0013807b8004e01960013807f8004e04ae001384598004e0ef2001382418004e08b6001380f38004e15d6001384038004e14920013859d8004e002a0013800b8004e08a60013855d8004e02fe001382578004e0a6e001385b88004e14be001383088004e06a6001382888004e056a0013818681f7a002306bf0018400261166000983bc80026000a000980008002603ee000982488002615920009845880026116a000983548002602420009845b800260eda000982418002600420009800e80026004a00098004800460916001180088004e005e0013801e8004e0d7e001383648004e00620013809b8004e044a001381398004e0522001385498004e15a20013852a8004e157a001381408004e04fe0013823d8004e01c6001381178004e034e001380308004e0fba0013854a8004e08b2001380498004e0092001380ef8004e15020013854c8004e03860013838a8004e0422001384878004e0d1a001382238004e108e001385588004e0026005383c28014e0ece005385b68014e0f7607748024c2b44009304570024c120c00930b530024c2b7400930a090024c22fc0093017f0024c2aec009302110024c23ac0093047f0024c284c009308a10024c226c009308950024c223400930a250024c1e14009307670024c0d0c066d003d8017800f60022003d800e800f61166003d83bc800f6000a003d8000800f603ee003d8458800f6116a003d8090800f6116e003d82bb800f609c2003d8257800f6007a0049804280126157a0049814580126051a0049814980126105e0049852f8012615a2004982e2801260a220049823d801260ece004981a1801261312019a801ec0014007b000f001ec226c007b08a1001ec284c007b08eb001ec185c007b0619001ec22fc007b001d001ec12bc007b0029001ec1854007b04e1001ec15dc007b0011001ec0024007b0443001ec22cc007b0779001ec0004007b01f7001ec22c4007b08b5001ec0484007b08b7001ec113c007b003d0024c1164009300930024c0274009300fb0024c02c4009305c50024c2aec00930b250024c1e14009307670024c0d0c009304770024c1874009303390024c0cdc009302c30024c0afc009303e90024c1f2400930b690024c0aac1559003d8002800f6001e003d844d800f61142003d8509800f611d6003d830b800f60c32003d845f800f6003a003d8257800f60052003d830a800f6005e003d8008800f60012003d8221800f60002003d80fb800f61162003d845a800f60242003d8459800f6089e003d8241800f6007a004982e280126068600498591801260c22004980bf80126008600498568801260422004980e18012603ae0aba8021c1244008702930021c0884008702810021c038c0fb9003d8017800f61166003d83bc800f6000a003d8000800f603ee003d8248800f61592003d8458800f6116a003d8090800f60d96003d853d800f600c2003d813f800f60512003d8145800f60526003d83ee800f608aa003c8017c0044005f00090017c122c005f00250017c0074005f00210017c22cc005f07790017c0014005f00010017c07dc005f04910017c2b24005f08b10017c22d4005f06a90017c0484005f08b70017c1db4005f04830017c1cbc005f02510017c095c005f00ff0017c0964005f01070017c2694005f002f0021c1afc008700310021c04ac0087012d0021c04d4008701370021c04e4008702250021c0a4400870a930021c1f7400870a530021c2b44008704550021c038c0087047b0021c09f4008701ab0021c00f4008700430024c077c00930a990024c1c54009301c30024c08440093090f0024c1a34009304470024c211c00930ab10024c004c009307850024c1d9c009307750024c1eec16d9001382458004e1166001383bc8004e1162001382ea8004e095a00138009801260b8e00498296801260a16004983dd80126080a0049815a80126061a004981ab80b9a0087047b0021c22cc008707790021c115c0087018b0021c2d64008707670021c1da41505003d85248074a005f08b70017c22d4005f01070017c03fc005f00110017c0024005f001d0017c22cc005f07790017c0014005f00010017c07dc005f08b10017c0484005f04af0017c00bc007b0085001ec02f4007b028b001ec0884007b00cb001ec03dc007b0ad1001ec2a5c007b0a5f001ec06ec007b06af001ec1444007b0611001ec2644007b0343001ec1714007b01e70053400be001e002f844d800be1142002f8509800be11d6002f8397800be0c32002f845f800be003a002f8257800be116e002f845a800be020e002f812b800be1166002f83bc800be08ae002f80fb800be1162002f8090800be1576002f8017800f60512003d8145800f60526003d8524800f60fba003d8568800f60b8a003d822a800f608f6003d83b3800f6068603228017c22d4005f02570017c1cbc005f06190017c22fc005f000f0017c226c005f08a10017c284c005f08eb0017c2aec005f01df0017c0944005f061d0017c1eec005f08b70017c1e1c005f001d0017c12bc005f00290017c1854005f08b10017c0484005f08b30017c07dc005f01070017c2694005f00250017c0084005f04430017c1de4005f04910017c1db4005f044f0017c120c005f002f001ec1714007b0767001ec0d0c007b0775001ec2c8c007b0447001ec1844007b01c3001ec0854007b0217001ec0884007b07dd001ec1154007b00db001ec038c007b0aad001ec09f4007b043d001ec0ac4007b005b001ec010c0a21) (ReplayFast.packedGroup 3 0x3d8049800f60d96003d80f3800f60086003d805d800f60422003d8145800f60196003d855e800f615d6003d8524800f602be003d803a82aea005f04910017c04dc005f02910017c02e4005f00e301404004e0012001384598004e0ef20013822b8004e000a001380008004e03ee001385648004e11620013845a8004e02420013845b8004e089e001383978004e04a20013812b8004e020e0013805d8004e026e001381108004e01ee001380088004e0c260013830c8004e001e0013830e8004e15a20013845f8004e11360013823d8004e1142001385098004e11d600138009800be0b8a002f83b3800be002a002f855d800be0372002f852f800be0376002f830d800be0a22002f8308800be0f76))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8b50024c22cc009301f70024c00bc009300110024c185c009306190024c22fc0093000f0024c226c009308a10024c284c009308eb0024c00f4009305c50024c1244009300430024c02ec009300150024c0a2c00930abd0024c0a0400930abb0024c089c009300e30024c075c00930aed0024c186c009304af0024c0d0c1651003d80fb800f60906) (ReplayFast.packedGroup 0 0x24c22c40093))))
def a12 : List (Nat × Nat) := [(4,0x7101c00ae05482000e206001800bc03e00f), (8,0xa0030010004101f00ec06e030), (9,0x7101c00ae05482000f607103000c005e01f), (10,0x7102e00e006002b815a0a904f02000e206e032818009a04001f00c005e00e), (23,0xa082dc15c08003f81e80dc03e01b80c005e00e), (30,0x3ab1c0c16e0ae04001fc0f407102680f807603701800bc05a00e), (33,0x5c416e08003f81e80dc03e01b80c005e02a), (36,0x1c4070030015c0a904f02000fe07a038818009a03e01800bc05400e)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa1839a8028612f200a1846d823a200ef0295003bc122c00ef0913003bc08fc00ef072104ee401ce0d9600738247801ce0e620073814c801ce04a200738539801ce051e0073814b801ce122600738085801ce014202648038c1edc00e307b30038c123c082d006b8261801ae0982006b80d6801ae044e006b814c809f200cf01790033c117400cf07310033c0a9400cf01e30033c084400cf0aef0033c088400cf02750033c00a400cf00bd0033c097c00cf02670033c03e40aad00618240801860f4e006183d280186084a0061821880fca00bb080f00294016e1166005b81b3822da00b304db002cc17b40f310053824a8014e117200538419822f20093044d0024c1d740601003d84c1800f6072a003d81cb800f60f56003d83e4800f60656003d821f800f60742003d8175800f6057a02ba801ac227c006b0891001ac2224002b0883000ac2204002b087d000ac21ec002b0015001ac1cfc006b0013001ac1994006b073b001ac19a410e1002f845a800be0d5208b0800ac2204002b087d000ac004c002b066d053c4004e10f600138408829da001f02510003400260e520009839582ae2000f06cf05404001607f20005821181072000708b10001c22d4000701210001c22dc000708b30001c0004000701f70001c0014000700130001c000c000f00110003c04dc000f002f0003c041c0175000385648000e0002000380fb8000e000a000380048000e00260003800a8000e0922000384588000e116a000380908000e1166000382418000e0c320003830b8000e0aea0003826f8000e001e000385638000e0b420003845f8000e1136000382458000e0efa0003803d8000e0d82000385228000e1142000385818000e0516000381108000e0192000385098000e08f6000380de8000e038a000380e68000e11d6000383088000e15760003823e8000e013a0003812b8000e03ae0003849c8000e05020003813f8000e0422000380ab8000e02b2000380ae8000e02b6000382448000e045e000380728000e00be000382388000e0fae000381e18000e078e0003800e8000e00b20003853d8000e0d660003835a8000e0d6e000380468000e1246000380018001e000e095e800ec030c003b07cf000ec0104003b000305584005611620015845a80056024200158309800560b4a0015800880056026e0a448009c0024002700050009c0004002701f70009c124400270ac90009c22c4002708b50009c1aa4002701210009c22cc002704830009c00a4002700210009c0074002700250009c004c002b0015001ac1afc006b06c9001ac0044006b0137001ac04e4006b0225001ac0a44006b0a93001ac2a5c006b0ad1001ac2954006b047b001ac00f4006b0281001ac09fc006b09ad001ac1224006b0227001ac038c006b022f001ac069c006b005b001ac0184006b0a95001ac00d40093077d0024c017c009300490029c071400a701c30029c1c5400a707110029c133c00a705a30029c243c00a703c70029c2ac40a0d004980b8801260266004980968012616a6004984b280126117e0049855d8012611d6004985098012611420049844d80126112a0049844680126110e004980248014e039a005380298017600ce005d84de8017612da005d84e08017600ba006b80a2801ae0d2a006b8046801ae121e006b8105801ae0cde006b8379805b200cf04710033c1a3400cf04e30033c0f1c00cf0041050d4017e0806005f82028017e0f760434802ec05c400bb0133002ec26f400bb096d002ec270400bb0145002ec1a5400bb008d002ec243c00bb066f002ec1bcc02d10053823481b720093081f0024c159c009304cf0024c23f400930a770024c23cc10f9003d8458800f6116a003d8090800f603ee003d8148800f614aa003d8112800f615a2003d809b800f61526003d8248800f60d52003d845b800f61166003d812b800f604b2003d8083800f60fba003d803d800f601c6003d847a800f600ba003d82d7800f6099e003d8254800f604fa003d8446800f60efa003d845f800f60356003d844a800f61136003d8450800f61426003d8475800f61576003d80e1800f60e2a003d8388800f60b46003d8487800f6088e003d8423800f61562003d8294800f60a0e003d8159800f6078e003d818680b92002b0013000ac0094002b0021000ac00a4002b0443000ac0024002b0005000ac0004002b01f7000ac1244002b08b1000ac22d4002b0121000ac22cc002b0483000ac1864002b0617000ac15d4002b04df000ac003c002b05a1000ac1854002b08bf000ac226c002b007b000ac1b04002b08a1000ac284c002b08eb000ac0054007b0049001ec00f400a7047d0029c027400a701d70029c010c00a707dd0029c084400a7028b0029c24e400a7046b0029c09fc00a704690029c11d400a703af0029c0ecc00a707af01f940126157a004980de8012605260ad0801ec2aec007b0477001ec077c148500158458800560d820015803d8005603ee0015845a8005602420015845b8005604ae00158083800560fba001581458005601920015807b8005600c60015854b82aea002700090009c0014002700010009c07dc00270ac90009c22c4002708b50009c0484002706130009c1694002706bf0009c00440027007b0009c04cc002701370009c04e4002702910009c018c002700bd0009c2a5c0027009d056c40026000a000980008002603ee000985648002611620009845a8002602420009845980026089e000980048004e00260015801780056002200158309800560c320015830b80056001e0015845f800561136001584508005614260015847580056007a001582e28005600920015804e8005600a60015805c8005605160015811080056157a0015800a82aea00a708b50029c012400a7009d0029c22c400a708b30029c07dc00a7002f0029c004400a706170029c186400a708bf0029c003c00a7089b0029c228400a70a130029c23ac00a7003d0029c171400a704910029c021400a700e30029c2aec00a702810029c0a4c0029) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4d81af8013605e60a5a8023c167c008f06a90023c024c021900378227800de0f2a003783c9800de0f1e00378023800de009a0037846d800de00ca0037801b823a2009f00510027c0134009d00778361801de0b7a007782cf801de0d5200778039801de0b76007783c4801de0d96007782b4801de0f5200778268801de00260077843e801de11e60077847e801de111a0077844a801de113600778450801de044e007783dc801de0f66007783ca801de0f2600778242801de0f1e0077813e801de051a00778147801de01d200778073801de006e00778019801de0d0200778284801de0efe007783ba801de0eb200778295801de008a0077840e801de021a0077804b801de01320077803b802860e66) (ReplayFast.packedGroup 2 0x58c1174016300290058c06b4016300b90058c0a2c0163027d0058c096c04f500ab83c7802ae11aa00ab83ca802ae0f2600ab8454802ae11b200ab8372823a20143037504b840196010600658042825aa002f03cb000bc0f24002f052b000bc005c0b4d004d83dc801360f6e004d822c801360126))))
def a13 : List (Nat × Nat) := [(1,0x1c407002b810007103000c005e01f), (2,0x7f83e81f20ee06082f816e07e), (3,0x5f010007d03d01c40ca03b), (4,0x2f812c04001f40e206f03580f006002d), (7,0x5f010007f03e81c40ca03b), (9,0xaf8012), (10,0x5f4), (11,0x7e83cc1c20dd05400b405000d), (14,0x12f05402600e405a02c0158070030014809804402000c805802400a), (23,0x388033), (26,0x696), (27,0x3821abc23c0f302f015007c03700f807403600e), (30,0x3c81c80cf064831c1760a204e8248122084), (35,0x4e81e60ba05400f807803701780b405001a), (36,0x1b80bc0500274134085), (38,0x3cc1780bb04f80bc05a02b), (39,0x8e02700b803c00f807402800c), (41,0xe282dc080037), (44,0x3e01b40d606a02b80f002e), (45,0x7101820bf), (46,0xe2830416e037), (47,0x3f81f20f607803a01c00d806002e0100078), (48,0x2020f307783841820ae), (50,0xe406a03200dc05e0270110048014004), (51,0x7e03cc1e00ba04f01f40f2071037017009e04d01f00c005e026), (53,0xbf03f81f80f304801e40dc04f01f00dc03e010), (56,0x10007e83cc1d80bc), (57,0xba03f81f40f206e02f00f807603801900b403e014), (59,0xfe07983041740b60540290100079037017807c03701680a003e014), (80,0x1fe0f3078833c17609f), (85,0x3811abc1e6054), (88,0x3f80fe07d03b01b809e03e01800bc04c01f)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb80f18002e1192000b82e58002e1006000b84338002e027a000b80a08002e039a000b83fe8002e0156000b810e8002e0442000b81118002e11c2000b84c38002e0172000b83ff8002e01d2000b80758002e0462000b833e8002e00160109801480426128607f8807fc05f401ff01f9007fc047c01ff06a9007fc202401ff0aef007fc0a4c01ff0223007fc00a401ff0175007fc03ac01ff0551007fc213401ff0449007fc177c01ff03d70181403f601f200fd82fc803f60bf600fd82e0803f60b3a00fd82f0803f60bfe00fd80be803f603f200fd8365803f603ca00fd84ec803f6043e0210807dc22dc01f70493007dc109401f7042b007dc10bc01f700e1007dc03e401f705fb007dc170401f7059d007dc17f401f70601007dc178401f705ff007dc07e401f706cb007dc079401f70731007dc072c01f7025104fb403e60f7200f983da803e60f4a00f983d4803e606b600f981ac803e608aa00f983a480c6201c3005d0070c036c01c300e1007cc16ec01f305ef007cc196401f30655007cc197401f306c1007cc047c01f3007b007cc089c01f309eb007cc07e401f309fd007cc05d404f900e183678038601c200f982db803e60b3600f982cc803e60b7a00f982dc803e603f200f9808f803e6012600f980f2803e604a200f98113803e614da02808070c1b3c01c306a90070c1b0401c300e1007cc17b401f305bf007cc17c401f305eb007cc089c01f30731007cc072c01f3069d007cc2484047d00e18360803860d9e00e1835480386023e00e1803d8038601ba00e18329803860bb200e1832b80386044e00e18398803860d3a00e1848d803a201bb007b006ec047c01bb06c1006ec07e401bb0a3f006ec176c01bb05df006ec089c01bb09eb006ec094401bb09fd006ec05d404fd00db83068036e0c1e00db82cf8036e0bc600db82e18036e0c1200db83058036e0d8200db803d8036e039600db834e8036e044e00db83988036e011600db8122808fa01b307b9006cc1edc01b307a7006cc1ea401b3049b006cc0d8c01b30361006cc116401b3074f019740356116200d5845980356116a00d5845b8035600b600d583bb80356101e00d5840980356023e00d583c180356071200d5822f80356068a00d5824980356084a00d58215803560b3200d582de80356149e05ba8067c1e9c019f07a30067c11fc019f00cf006ac125c01ab08b1006ac22cc01ab08b7006ac016c01ab0777006ac203c01ab0813006ac1e0c01ab0389006ac0d1401ab042b01f74033e08fe00cf81de8033e088a00cf83db8033e0f6600cf83d38033e0f4600cf81d18033e074e00cf84318033e068a00cf81f78033e091e00cf83c48033e085604148063c1e54018f078f0063c11cc07a100c383cb8030e0f5200c381698030e05aa00c381568030e057e07c8803cc16dc00f301f7003cc124400f30495003cc125c00f3014b003cc25e400f30147003cc15a400f307a9003cc134400f30013003cc21f400f308f3003cc23f400f3088d003cc225400f3089b003cc228400f30795003cc1e4c00f3078f003cc16ac00f308bd003cc05e400f300d5003cc0a8c00f30211003cc0a4c00f3027d003cc06a400f301a5003cc236c11d1001f845e8007e1176001f80608007e053e001f808e8007e0922001f82dd8007e0f12001f835f8007e092e001f82d58007e0f72001f83db8007e0166001f800f801e60b3e0079805a801e610c2007981b0801e60b3600798295801e605de0079819f801e6059a00798061801e6085600798214801e60b5e007982db801e600f200c783e28031e01b200c78148804a20187045b0061c1114018705bb0061c1edc018707b30061c1e9c018707a30061c1f84018707e30061c25f4018700170061c0f240187047f0061c0fb4018703bf0061c217c018702c9016a4007e0166001f82228007e0922001f845d8007e0b76001f83c48007e00ba001f845e8007e0b56001f83db8007e0f66001f83d38007e0f4a001f83d48007e003e00c382cd8030e067e00c381668030e018600c7822c8031e067600c7819e8031e104200c7822a8031e062e00c783a38031e085200c781698031e07ea04168061c16ac018708bb0061c22f40187005d0061c02cc0187001f0061c166c018702cd0061c0cfc018707cd0061c1aa40187045b0061c11140187011d0061c1244018705bb0061c1e240187044f0061c1afc018707950061c1e4c018707970061c031c018703090061c0c14018700c30067c1124019f04750067c0f6c019f00d90067c10ac019f08390067c16dc019f02df0067c0efc019f074501694031e0d5200c783d38031e0f5200c782258031e021a00c7808b8031e01d200c7822a8031e067a00c783a780cb2018700b30061c22f40187011d0061c1244018708bb0061c16ec018707890061c113c018706bf0061c0174018707b70061c1ecc018707950061c1e4c018703090061c0c14018704490061c11d4018703db0061c039c0187042b0061c03d4018704170061c10540187047f0061c005c15d5001f83e68007e0d52001f80608007e053e001f808e8007e0922001f82278007e0d7e001f822e8007e0406001f80678007e0126001f800f8030e008e00c382258030e018600c782248031e01ce00c781468031e01ee00c7813e8031e017600c7823a8031e088603048061c1174018704910061c113c018703090061c0c1c018704430061c11d4018700bb0061c0a2c04f9001f835f8007e089e001f82de8007e0406001f822e8007e051e001f808a8007e022e001f805d8007e0886001f800f8030e095600c381858030e018200c381138030e053e00c380738030e04fa00c382248030e08ea03028060c16ec018307890060c1edc018307b50060c1ecc018305b90060c1e04018304270060c1fcc018304070060c0e3c018304170060c0fdc10b100b5822d802d608ba00b583dc802d60f6e00b583d3802d60f5200b582cf802d606d200b58026802d606c600b581b0802d60e9e032e8059c1b2c016706d10059c22f41169) (ReplayFast.packedGroup 3 0xb83d18002e0f52000b808f8002e00f6000b8005804260b1e0109827c804260bb2010980098042610fa0109847980426110a010984458042611260109844c804260cbe010985a88042601fe010980fe804260402010980bb80426119a010984f78042611be010983898237201ff0093007fc1a7401ff007b007fc047c01ff06c1007fc1b3c01ff06a9007fc031401ff00bd007fc045401ff0919007fc09740215000b803d8002e023e000b83608002e0d52000b824b8002e092a000b83d38002e0f4a000b83d18002e0f52000b80fc8002e147e000b826b8002e0ade000b82e88002e0026000b843e8002e11e6000b84808002e111a000b844a8002e1136000b84508002e01fe000b80ee8002e03aa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb83ca8002e0f26000b83c78002e0d82000b80058045e0b7e011782f58045e0bd20117834e8045e03ca011780be8045e02120117802c8045e0846011782f88045e03ea011780918045e0342011781088045e0526084c8084c1cc4021301cb0084c245410a9000b83608002e116e000b824a8002e0f4e000b83ca8002e0f26000b83d28002e0f1e) (ReplayFast.packedGroup 0 0x2e0d9e000b83548002e116e000b802e8002e0926))))
def a14 : List (Nat × Nat) := [(5,0x8083cc1e00e0067830417c0ba05702b01500a004701f409e03b01b80c0052014), (15,0x38a0f306702f81500a004f82440fe07c03b00dc05a028), (60,0xe283cc1e00ce05401fc0ec06c02680f805e028), (89,0x33807a02d), (90,0xf306082f015009f01d00bc05a028), (96,0x79830417c0a805001f00f0028), (97,0x1e60d006482c015a0a00488238108010), (99,0xf3070037419809c), (103,0xf307803b41c20cf0668304140091), (106,0x3880f307083041500a004881c405e028), (108,0x1e60cf06282f81780bb05702b009e045), (109,0xfe07e03e01e60f005d02b81580a804000e806e030), (110,0x7f03e01e60cf05702b015008003e81c409e03b01b80c005e029), (112,0x1c507f03f01f00f3078033c1820ba05702b015008002780dc060014), (124,0x3cc17c0b805b82b8150036), (125,0x8083cc1e00e1067830417c0ba05c02b81580a802780ec060014), (126,0x1f80f3078038017c0b805702b015008002780ec06c030), (127,0x2e815c07d03700ec06e03001780b4052014), (132,0x1e008003e81e40e206c02780f007003201800a4048014)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x770011c22f4004700b30011c22c4004708b30011c22d40047002f0011c03540047011f0011c024c004705af0011c03040047048b0011c045c004704430011c00a4004700230013c009c025301290096c1084025b05bb0096c0794025b08090096c087c025b02210096c093c025b02750096c029c025b07dd0096c2cbc025b06a10096c1c8413b9012982a7804a60b5e012982cd804a603f201298268804a60ad2012983ca804a60f2601298242804a60f52012982de804a6034201298113804a607b6012983e2804a6060601298182804a6052601298224804a605ba01298404804a6148e012983fb804a608720998808bc05f4022f059b008bc024c022f011f008bc07e4022f0493008bc28a4022f00bb008bc16ec022f028b008bc1084022f05bd008bc089c0f8900c1845a80306116200c1808f80306092600c182dc803060182011782118045e149e05bc803bc260400ef0495003bc0364092d000b81c18002e06f6000b81bf8002e070e000b82498002e068e000b81a28002e067e000b816d8002e0692000b822f8002e0f72000b83d98002e0f2e000b83d48002e116e000b824b8002e1172000b845e8002e12f6000b83ba8002e088e000b83a18002e1306000b808b8002e0b3e000b807d8002e001600778247801de084200778213801de00ee0129807c81672022f045f008bc0d24022f02db008bc0cfc022f0345008bc0d1c022f037b008bc0e0c022f0387008bc22dc022f08b9008bc22f4022f037f008bc1ecc022f07b9008bc125c022f097b008bc1dd4022f0447008bc1e5c022f07a9008bc1d0c022f0983008bc04b4022f0129008b404b60926012d82e1804b601f6012d8005804b6091e012d8210804b6084e012d803b804b601f205c08094c1b04025306c70094c03e40253012902f94045e08be011781a48045e05b60117819f8045e068a011781a38045e06f6011781c18045e070e0117845b8045e11720117845e8045e06fe011783d98045e0f720117824b8045e12f6011783ba8045e088e011783cb8045e0f52011783a18045e1306011780998045e025a011781278045e09260117808b804d60d6e01358365804d60daa01358369804d60c1a0135829a804d6085601358213804d60eb201358303804d60c1601358287804d60396013580c6808e2026704930099c1824026700fb0099c002c0267048f0099c1084026704270099c01dc026700f902fd404b60926012d8095804b601f6012d8005804b60252012d8247804b60842012d8213804b60396012d803b804b601f2012d82f0804b60ff605f88095c22dc025705e30095c07e40257011d0095c180c025708030095c219c025701cd03fe4047603ce07d2808bc1a74022f08b7008bc125c022f0387008bc22f4022f037f008bc1ecc022f07b9008bc0e0c022f0347008bc0d14022f097b008bc1dd4022f0743008bc03f4022f0797008bc1ea4022f0983008bc111c022f08b9008bc0dec022f033f008bc0b6c022f0349008bc117c022f0445008bc087c022f0117008ec11ec023b011d0095c219c025708030095c049c025701cb0095c04a4025706030095c182c025701e70095c2174025700a30095c0e6402570441016c404a609260129807d804a6001601298247804a6084201298213804a600ee0129807c817f2024f069d0093c22dc024f04950093c17ac024f06090093c18d4024f07d10093c024c024f0167005340476039a011d80e7804760c12011d832980476084e000a808bc087c022f021d008bc1a74022f08b7008bc125c022f0387008bc22f4022f037f008bc1ecc022f07b9008bc0e0c022f0347008bc0d14022f097b008bc1dd4022f0743008bc03f4022f0797008bc1ea4022f0983008bc111c022f08b9008bc0dec022f033f008bc0b6c022f0349008bc117c022f0445008bc022c022f0089008bc10f4022f02d9008bc1104022f00a3008bc11fc022f0117008ec0e94023b0853008ec002c023b060d008ec07940c110117808b8047600f6011d82f58047603ce05e4808bc03e4022f05fb008bc079c0be900fd83c7803f60f4600fd81dc803f60776078a803bc22dc00ef0497003bc25ec00ef005d003bc1aa400ef00fd003bc16dc00ef059b003bc166400ef05af003bc030400ef05bd003bc07e400ef011f003bc1b2c00ef06c3003bc089c00ef01a1003bc1f1400ef0077008bc0a34022f028f008bc153c022f00e7008bc011c022f0449008bc112c061100fd807e8045e0bd6011782f48045e0be2011782f68045e02fa011780fa8045e0246011781138045e0396011783e28045e052607ee807ec1b0401fb06a9007ec047c01fb007b007ec03f4022f05d9008bc195c022f0653008bc024c022f0203008bc089c022f00bd008bc03dc01d100fd803d803f6023e00fd8360803f6090a00fd80fc803f601d600fd82e8803f60bbe00fd82ed803f6044e00fd84fe81f1201d7007b0075c047c01d706c10075c1aa401d708b70075c125401d7069d0075c1b2c01d700930075c031401d700bd0075c1c6401d701e70075c032401d700f70075c045401d709190075c298c01d709750075c03a401d700eb007ec042c01fb010d007ec1bd401fb0675007ec1b6401fb068f007ec1c0401fb070904a94002e01f6000b845b8002e092a000b82498002e090a000b807e8002e00ba000b83548002e0016011782dd8045e0bde011782c98045e09fa0117832a8045e0bba011783608045e023e0117803d8045e03f20117834e8045e0d96011780498045e017a011780648045e01960117807b8045e022a0117848c8045e14c6011783e88045e01d2011780758045e0216011780868045e0dea0117833a8045e0cfa011783438045e0e02011783848257a001704930005c1214001706cf0005c002c022f0569008bc1344022f05b7008bc166c022f0599008bc16bc022f01f9008bc047c022f0093008bc0794022f017d008bc0844022f0a29008bc087c022f0221008bc2934022f0023008bc009c022f00a7008bc1f74022f0253008bc021413b9) (ReplayFast.packedGroup 3 0x441000cc065c0031002b8398800ae03ca002b8361800ae0916002b8049800ae0d96002b808f800ae0106002b8071800ae0056004b84038012e048e004b81378012e047a004b80da8097a005701e50015c1b2c005707a70015c1214005706a30015c2774005709490015c2504005709f90015c094c0057002b0025c24ec009709df0025c012c022f0469036f4009e0126002783658009e023e0027810f8009e04420027813a8009e014e002785758009e0fba002783508009e0d460027834280192004703450011c0d1c004705990011c0cfc0047059b0011c0d24004705b70011c1344004705690011c002c0047037b0011c0dfc004703870011c124c004702db0011c117c004704850011c07e40047))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x19810a8006603720019800c800ae087e002b8010800ae0d0a002b8197800ae0a9e002b8052800ae06ca002b8137800ae05d2002b812f800ae032e052a800cc079400330a19000cc1cc400330093000cc1b2c0033011f000cc12140033002b000cc02f400330a41000cc032c00330271000cc258c003300a7000cc2bac0033025f000cc1a8c0033) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1982dd800660e62001984278006603ca001982cd800661432001980498006609a2001982b4800660f72001983db800660f4e00198242800660f5200198013800660422) (ReplayFast.packedGroup 0 0x660b3200198365800660b6e))))))
def a15 : List (Nat × Nat) := [(5,0x2020f306082e8162091), (12,0x1f80f307802f81780bb05b82b81580a804702000f206e030813807603701800a002000f), (17,0x4041e60c1058824409e028), (59,0x79833c17c0bc05d82b815804f), (96,0x1c408083cc1820be05402800f007101800bc05a028), (117,0x1740b605702a00e407103700ec06e03001780b4052014), (126,0x1e60d10678314122084), (142,0xb802000e206e027813406002d), (147,0x9603cc1e00cc05d02b815807001e00c005a029), (149,0x5c01e60ba05702000e204f01d00c005a029)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x493005bc071c016f07a1005bc26ec016f00af005bc089c016f00a7005bc195c016f01e9005bc10840ca900a5824580296116200a5836080296116600a5824980296039600a5805b80296014a00c180f080306042a00c1810e80306049e00c180318030601c608508052c02dc014b00a50060c15c4018307a90060c1364018300130060c21f4018308f30060c2214018309030060c22540183089b0060c2284018300270060c072c018308b50060c1b2c0183069d0060c22c4018306c10060c124c018307a70060c1e94018307a30060c030401ab00d50080c022c020300810080c2384020308c90080c0764020302150080c087c014d00d582b8803560f5200d5826c80356002600d5843e8035611e600d5844280356120600d5844a80356113600d5845080356004e00d5824580356116a00d5845880356092600d583d3803560f4a00d583d180356050e00d5810e80356048a00d5810a80356041e00d580f28035603b200d582f780356119200d5821580356084200d58470803560bd200d582f880356045200d580918035604fa00d580d98281a018300a50060c15c4018307a90060c1364018300130060c21f4018308f30060c2214018309030060c22540183089b0060c2284018300270060c072c0183048b0060c1a74018308b10060c1b04018308b50060c124c018307a70060c1e94018307a30060c0404018301070060c0264018308c90060c2384018300810060c08a40183008b0060c27f40183021d0060c2af4018302150060c17c4018301e50060c10840bdd00b78052802de0ae200b783d4802de09b200b78009802de10fa00b78479802de110a00b78481802de112a00b7844d802de114200b78013802de039600b78245802de116a00b78365802de0d3a00b78458802de0d8200b78249802de0f4e00b78242802de0f4a00b783d1802de016e00c182f880306084200c18212803060bde00c182f48030603ca00c1839880306018200d5806a8045e014e011780838045e0132011783f68045e1192011781368045e04ee011784708045e011601178391808fa01ab01e5006ac072c01ab08b5006ac1b2c01ab069d006ac22c401ab06c1006ac087c01ab00af006ac09bc01ab0855006ac022c01ab06a1006ac0204156900c180e580306091600c1845a803060d9600c1834e80306116200c1836080306116600c1806080356020e00d584c980356156e00d5807180356015e008a8060c1cc4018301cb0060c122c018308b10060c1b04018308b30060c26e401830a810060c038c01830277011f402de039600b78245802de116a00b78365802de0d3a00b78458802de0d8200b78017802de116600b783d3802de0f4a00b783d1802de03e200b78113802de03da00b78464802de11c200b78399802de03c200b78428802de132600b784dd802de049e00b78123802de124200b78496802de012e00b7803f802de0fb200b78051802de0dee00b7833b802de093200b78502802de02c600b7849e81b5a014b01cb0052c22d4014b06cb0052c1a74014b08b10052c1b04014b04930052c1e9c014b07950052c1e4c014b07a50052c1e3c014b07a30052c1ea4014b0a170052c01ec014b011f0052c024c014b0a390052c022c014b0afd0052c0324014b01e10052c1f74014b00230052c1084014b08af0052c1654014b04ff0052c198c014b00130052c292c014b087d0052c2374014b08f30052c2d44014b08850052c197c014b088b0052c22641125002383d38008e0f2a002383c98008e0f4a002383c78008e0f46002383d48008e0b260023827e8008e115a002380098008e0cc60023843e8008e1496002384798008e11ba002384428008e16a2002384458008e0cbe0023844c8224a0033000b000cc0dec0033037f000cc0e1c00330493000cc0d1c00330345000cc0cfc003302db000cc0d240033045f000cc1114003307a7000cc1e94003307a3000cc1ea400330569000cc1344003305b7000cc166c00330599000cc004c0033087d000cc23cc003308fd000cc223400330895000cc226c003308a1000cc008c003308b9000cc22c4003308b3000cc22d4003300d5000cc03040033011f000cc1b2c003305af000cc122c003306c3000cc009c00330083000cc1084003305bb000cc0064014b01e50052c1cc4014b04430052c288c014b0a330052c2324014b08e10052c07cc014b01b905184020e0ad2008383d48020e09a2008380098020e10fa008384798020e11fa008384468020e112a0083844d8020e1142008380138020e0916008382cd8020e0b32008380498020e023e008383d38020e0f4a008383d18020e0b7a008380fb8020e044e008380158020e0096008384648020e11c2008380428020e03720083805e8020e0516008381108020e04920083813e8020e0fde008380d98281a009701f70025c024c009706cb0025c047c009700b70025c0764009702570025c2a54009707db0025c0a240097028b0025c24dc009700a70025c2bac009707dd0025c11a40097068b0025c1c1c009706a30025c020c00970949036f400ae03c20a18800cc15a4003307a9000cc134400330013000cc21f4003308f3000cc23f40033088d000cc22540033089b000cc228400330027000cc1b0c0033048b000cc166c00330599000cc024c003306cb000cc16dc003307a7000cc1e94003307a3000cc16ec003301e5000cc1cc4003300190015c07bc005701f30015c2324005708e10015c070400570ab70015c265c005702470015c09bc005702390015c06d404bd002783308009e0f2a002783c98009e0156002783708009e0dc60027846c8238a003305bb000cc1cc4003305b7000cc1664003301e5000cc166c00330093000cc1b2c0033011f000cc15a4003307a9000cc134400330013000cc21f4003308f3000cc23f40033088d000cc22540033089b000cc2284003307a7000cc1e94003307a3000cc2864003300190013c288c004f0a310013c02ec004f08c90013c06e4004f02710013c2384004f025f0013c064c0155) (ReplayFast.packedGroup 3 0x26f0080c195c020306a10080c10840ca900e382f58038e092600e383928038e03b600e383938038e017a00e3832a8038e051600e382108038e0cae00e3811380a0201ab00af006ac032401ab00a7006ac1c940fb900c183c7803060f2a00c183c9803060b1e00c183d48030609f200c180098030610fa00c1847980306110a00c1844580306112600c1844c803060cbe00c185a8803060f4600c1803d80306016e00c1846e80306091600c1834e803060d8200c18249803060f4e00c183d280306011600c1805780306019200c1812280306014e00c183ee803060e4a00c184668030611be00c180ff80306045200c1832b80306047e00c18210803060e620654805bc122c016f069d005bc1b04016f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7950052c1e4c014b07a50052c1e3c014b07a30052c1ea4014b00a5005bc163c016f04f9005bc17ac016f0013005bc01ec016f011f005bc024c016f087d005bc23cc016f0885005bc222c016f0893005bc2264016f065f005bc2d44016f00b70060c2374018300c10071c06fc01c708df0071c233401c700e30080c0314020300a70080c07ec0203) (ReplayFast.packedGroup 0 0x14b08b50052c1b2c014b069d0052c22c4014b04930052c1e9c014b))))
def a16 : List (Nat × Nat) := [(12,0x2020f306082c4122028), (17,0x3f01e607c03881bc0c802f), (19,0x1c08d5e0f3), (21,0x8003c81c40dc06501d80c005e02d), (37,0xea05b82b010007f03b01c40d606102700ec06e03001780b4044012), (65,0x3f81e60b705702b015008003c81c40c204e01d80dc060028), (82,0x1c408083cc1e00c105d82b81580a803c80c005a029), (106,0x4a415806b01f00f006002f01680a804c024)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3470005c0d140017033f0005c0d240017045f0005c0e1c0017037f0005c0dec0017000b000cc0064014b007f0052c1254014b04970052c22e4014b00d9045e401fe0926007f8458801fe116a007f803f802960bb200a582df80296014a00b782ee802de084200b78213802de0bbe00b7850b8176a014b007f0052c15bc014b07a90052c135c014b00130052c21f4014b08f30052c2404014b088d0052c2254014b089b0052c2284014b00270052c22c4014b08b50052c16fc014b011f0052c01ec014b05d90052c1b04014b002f0052c124c014b07a70052c1e94014b07a30052c123c014b06cf0052c0294016f05df005bc1094016f0423005bc1744016f05db005bc072c016f0731005bc2844016f08c9005bc02dc01bf08e1006fc018c01bf01dd006fc087401bf0245006fc09b401bf07d9006fc08e401bf01b5012f402de039600b7803d802de0d8200b78114802de03e600b784e5802de047e00b78127802de048a00b78124802de126600b78107802de0ff600b78045802de130e00b783ff802de08ce00b7837f802de0d0600b780a7802de0d3e00b784a381b6a014b08b50052c1b3c014b007f0052c15bc014b07a90052c135c014b00130052c21f4014b08f30052c2404014b088d0052c2254014b089b0052c2284014b00270052c22c4014b05bf0052c047c014b007b0052c1764014b06c10052c00bc014b08b30052c124c014b07a70052c1e94014b07a30052c285c014b02510052c07dc014b05db0052c26e4014b042f0052c1744014b00430052c0754014b08c90052c2384014b01bd0052c2af4014b022d0052c29c4014b02870052c0a2c014b02930052c24bc014b008b0052c261c014b07ff0052c083c014b07fb0052c119c014b06ff0052c1a0c014b014f0052c1a7c014b0947036d4010e03ee004381288010e0922004383678010e091e0043808f8010e00f6004383d38010e0f4a004383d18010e014a004384708010e11920043804e8010e017a00438021802de051600b78138802de042200b7813f802de036202608052c06f4014b0abd0052c0a4c0429007f8458801fe0d82007f8017801fe116a007f8459801fe0926007f83d3801fe0f2a007f83c9801fe0f4a007f83c7801fe0f46007f83d4801fe0d3a007f8365801fe014a007f805b801fe022e007f834c801fe00f6007f8040801fe00fe00df806f804a609b20129802c804a6002601298213804a6085e01298211804a610fa012982f7804a60bd2012982f8804a611e6012980f2804a6026601298442804a6119201298481804a6112a0129844d804a6114201298013804a611c2012980e2804a60e6e01298007804a604ea01298136804a604de0129848f804a61256012983ec804a601120129855b804a601460129833b804a609320129837b804a60302012980a8804a6012e0129849e81b5a022f00b7008bc22d4022f06cb008bc1a74022f08b1008bc1b04022f0493008bc1e9c022f07a5008bc1e8c022f07a9008bc045c0253012d0094c04a4026f0663009bc230c026f042f009bc108c026f08af009bc048c026f0a4f009bc0944026f04d9009bc15c4026f05e9009bc26e4026f0013009bc21f4026f08f3009bc2214026f0903009bc2254026f089b009bc2284026f0027009bc04cc026f08c9009bc2384026f01bd009bc2af4026f02870045404ce04a201338247804ce0d960133804c804ce03da01338053804ce14da01338426804ce043e01338137804ce0422013380d8809820253012d0094c045c025308b50094c1b2c025308b10094c124c025307950094c1e4c0253078f0094c1ea4025301330094c047c02530129009bc293c026f0b51009bc197c026f0899009bc224c026f088b009bc2214026f0135009bc108c026f04fb009bc1644026f0013009bc23cc10f9013583d4804d60b2a0135827f804d611e60135843e8004a026708b10099c1b04026708b50099c124c026707950099c1e4c0267078f0099c1ea4026704d90099c15c4026700590099c004c026704230099c21f4026705f10099c23cc026702510099c2214026709b90099c240c026709770099c2254026700270099c22841135012d808b804b60f2a012d83c9804b60f1e012d8071804b60202012d8442804b60cc6012d8445804b61126012d844c804b60cbe012d85a8804b60252012d802c804b6084e05ee8094c22d4025306cb0094c22c4025306c10094c1e9c025307a50094c1e8c0253011f0094c024c02530afd0094c0314025301c50094c292c11b90117834e8045e1162011783608045e116a011783d38045e0f2a011783c98045e0f4a011783c78045e0f46011780f08045e03ca011780ec8045e01c6011784428045e1116011784498045e11320117832f8045e16a20117846e8045e0202011783318045e12ee011784658045e004e0117846f8045e1142011780de8045e01160117844d8045e01920117844a8045e12060117808f820ba020308c30080c109c115900e383d48038e018200e382138038e09f600e382c88038e002600e38479821f2018307a90060c164c018304fd0060c23cc0183087d0009402de116a00b78365802de116200b78249802de0f4e00b783ca802de0f2600b783d2802de0f1e00b783d1802de0f5200b782c7802de09f200b782f5802de0ca600b78009802de00f600b7808f802de012600b78213802de084600b7843e802de0caa00b7832b802de11e600b78128802de110a00b78445802de112600b7844c802de0cbe00b785a8802de016e00c180f48030603b600c1846e80306119a00c1846f8030603fe00c1811680306017a00c1814580a02016f078f005bc1e54016f0793005bc163c016f07a9005bc13e4016f0013005bc21f4016f08f3005bc2214016f088b005bc224c016f0899005bc197c016f0b51005bc1954016f05eb005bc01ec016f069d005bc1b04016f07a7005bc1e94016f07a3005bc0314016f00a7005bc07ec016f01ff005bc02bc016f026f005bc2334016f008b005bc0994016f08df005bc1c4411b9) (ReplayFast.packedGroup 4 0x1bf0743006fc03f401bf0797006fc1ea401bf0983006fc1e0c01bf000b006fc0d1c01bf0345006fc0cfc01bf02db006fc0d2401bf045f006fc111401bf0793006fc1e9401bf078f006fc1e8c01bf073d006fc1d4401bf02eb006fc1d2c01bf097f006fc0b6401bf02e3006fc10f401bf02b3006fc210401bf0867006fc1e2c01bf0837006fc029401bf069d006fc033c01bf05eb006fc194c01bf05fb006fc195c01bf06c7006fc073c01bf007b006fc080c01bf0089006fc0324017900cf822f8033e069200cf819f8033e068a00cf81a38033e014a00cf816d8033e088a00cf83ca8033e0f2600cf83c78033e039a00cf80bd8033e019e00df82f08037e00b200df82f88037e0a6200df83608037e03ea00df814e8037e0da600df84c28083a019f045f0067c0d24019f033f0067c0d14019f03470067c0294019f069d0067c002c019f02db0067c1e9c019f07950067c1e4c019f07a50067c07e4019f03f30067c0ed4019f04750067c0f64019f00cf006fc01c401bf00b7006fc084c01bf020f006fc079401bf065d006fc0a740cb100b7810e802de044200b78044802de017600b78360802de005205548052c1764014b05bf0052c1704014b05df0052c1544014b05db0052c00a4014b029d04f5400660f06001983dc800660f6e001983d3800660f520019803b80066117a001983e68006606c2001981b18006608b2001983a780cba0017))
def a17 : List (Nat × Nat) := [(5,0x1010798304162091), (12,0xe283cc1820be05d82b815804f), (33,0x70307983c016e0ae04001fc0fa07103601900c203b01b80c005e029), (63,0x7102020f307803041760ae05602a0060029), (82,0x1fc0f807983c016c0ae05602a013c04f01f00c0058029), (91,0xb883cc16c0ae05402780dc06802780f806002f01500a4048008), (96,0x2e703f01e607c), (103,0x3f81f00f3068033c19a0ca06303041780b6058827813809104701c409e04901f00a8052008), (111,0xfe079833c18a0c105d82d816209e04d825412208b02780f8054029), (113,0xb9c10107983040f8078), (128,0x76b08083040f8078), (154,0x2e703f81e607e)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcf83c98033e0f1e00cf83d48033e0b1e00cf82f58033e0ca600cf84798033e00f600cf84428033e111600cf84498033e113200cf832f8033e16a200cf80568033e014e00cf80578033e01ea00cf848b8033e011600cf811a803a2015b069d0056c1e9c015b07a50056c1e8c015b047f0056c1c64015b00710056c2374015b06550056c1cc4015b01db0056c270c015b08cd0056c06fc11bd001b834e8006e1172001b83648006e0702001b83d98006e0f72001b81a38006e068a001b824b8006e12f6001b81c28006e0eea001b82238006e0692001b80058006e016e001b81be8006e0d8a001b801f8006e067e001b816d8006e08be001b800d802b600ba00ad8354802b6023200ad8086802b6022600ad848e802b6014e00ad838b802b608fe00ad8038802b600a200ad8329802b60e6206548028c121400a301e50028c17bc00a3002300754006e092a001b845c8006e019e001b833a8006e087a001b834e8006e0d92001b821f8006e092e001b83d98006e0f72001b84bd8006e0eea001b83a18006e088e001b805b8006e0d8a001b82228006e0f2e001b82428006e0f52001b807c8006e09ba001b82b98006e0bc2001b80948006e0bfa001b82fb8006e003600518154801460396005184c18014601fa0051804580146130a0051816c8014600fa0051833f8014608820051816080146057a005184cc801460fa2005182fa801460a660051810680146015a005180b080142019f06c90067c02dc019f00cf0088c1764022305bf0088c176c0223011b0088c072c0223012d0088c1aa40223007b0088c04340223011104c3404b601f205c08067c1b24019f00cf0096c17ac025b011b0096c04a4025b06a90096c037c025b01110086404a601f205fa8067c1a74019f00b70067c1b14019f001b0067c0224019f01cb0067c17b4019f00df0067c03e40bf9001b834e8006e0d92001b824a8006e043a001b80578006e0222001b80548006e156e001b80538006e003600cf823f8033e03ca00cf80388033e0bde00cf831b8033e0cb200cf808d8033e004600cf84018033e107e00cf81548033e039600cf80868033e041e00cf835582812011b06c50046c1114011b05c30046c1824011b06050046c182c011b069d0046c1b44011b00fd0046c072c011b02d90046c10f4011b00890046c02bc011b00a70046c11fc011b01e50046c01c40c19003f81a2800fe067e003f83dc800fe0f6e003f83d3800fe0f52003f83c1800fe007e008d845c8023606fa008d83e68023606c2008d81b18023608b2008d83a780cba007f0783001fc0d1c007f0345001fc125c007f097b001fc002c007f033f001fc0b6c007f0349001fc117c007f0445001fc1ee4007f07b7001fc1ecc007f0795001fc1e5c007f07a9001fc0064007f0465001fc0d9c007f036b001fc0df4007f0369001fc0de4007f08bd001fc262c007f0775001fc1d0c007f0983001fc03f4007f00b7001fc0294007f003f0046c1164011b035f0046c112c011b008d0067c10f4019f02d90067c0bd4019f074b017840236011a00cf82f58033e0bf600cf832b8033e0aba00cf803d8033e01be00cf81018033e005200cf8064802e2011b069d0046c0234019f00cf0094c037c025305fd0094c1b1c025301cb00444037e00f60a628067c07e4019f021d0067c0324019f00df0067c033c025305fd0094c157c0253002905224037e0c0200df82b18037e00520a448067c072c019f01f90067c0a74019f020f0067c2154019f01730067c11fc019f01e50067c27ac019f007102ff402360f2a008d83c9802360f1e008d82f0802360be2008d82a98023600b2008d83608023603ea008d811380236053a008d80d6802360396008d813e80236050e0088801fc117c007f0349001fc0cfc007f0345001fc0d1c007f0019001fc1194007f0367001fc0dac007f0369001fc002c007f0379001fc02dc007f00a5001fc1a74007f0497001fc0df4007f08bd001fc1e0c007f07b3001fc1ee4007f097b001fc1dd4007f0743001fc03f4007f0797001fc1ea4007f0983001fc262c007f02db001fc1114007f07b7001fc1e9c007f003f0046c0d7c011b032f0046c1cf4011b07530046c1d34011b02d90046c10f4011b008d0067c033c01bf0803006fc037c025306c70094c072c025300890094c0874025300c90094c045c025305f10094c1794025301f50094c0a7415a1011780fc8045e0fba0117805d8045e00f6011780148155201bf05fd006fc17b401bf007b006fc07e401bf00bd006fc032414c500cf822f8033e069200cf819f8033e068e00cf821e8033e068a00cf80528033e0d3a00cf80468033e0e8600cf807e8033e0f2e00cf83d48033e130600cf83c98033e0f4a00cf83c78033e0f4600cf84338033e0f1600cf841b8033e057200cf83ac8033a016f07b5005bc1ecc016f048b005bc1fcc016f08590203400fe092e003f819f800fe068a003f800c800fe06fa003f845e800fe0f06003f83d9800fe0f72003f81a3800fe12f6003f81bc800fe0eea003f83a1800fe01fa003f83cb800fe0f52003f84c1800fe088e003f81b4800fe06d6003f81b3800fe08ca003f8005800fe05b6003f81a4800fe08be003f8222800fe0f6a003f83c7800fe0f46003f806f800fe0f92003f8432800fe05ea003f817b800fe0eb2003f816c800fe087a003f8156800fe10ce003f83c5800fe10b2003f83e1800fe007e00b78052802de09160406801fc1a74007f008d001fc0734007f017b001fc02dc007f05e1001fc17c4007f0553001fc1434007f06c1001fc07d4007f0033001fc0224007f008f001fc0874007f003f008bc21a4022f020f008bc11c4022f01b7008bc0f740bd100b7834e802de011a00b783db802de0f6a00b783d9802de03f200b7805b8045e0426011781078045e08fe011780f28045e0826011781d48045e0cba011781d58045e053a011781508045e10ae011782038190a011b05eb0046c17ec011b06570046c1b04011b007b0046c080c011b008d008bc03240179) (ReplayFast.packedGroup 3 0x11182fb804460552011180e58044613060111807e80446130a0111807a80446042a011182408044603ee0111841a8180201eb047f007ac079401eb007102ff4014600260051843e80146117200518364801460d8a0051824a80146090a0051802e801460d520051808c80146019e005180888014601ea0051823f8014603c2005180388014201eb0119007ac1aa401eb069d007ac1b2401eb06c5007ac029c01eb021f007ac02bc01eb0113007ac245c01eb010b007ac1c6c01e901118242804460bda0111831e8044601d6011180fb804461096065a807ac1b1401eb02a9007ac072c01eb0215007ac022c01eb0089007ac1ca401eb0699007ac020401eb067f007ac19d412d500cf834e8033e0f2a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1b83648006e087e001b824b8006e0702001b83d98006e0f72001b81a38006e068a001b84bd8006e070a001b83ba8006e0e86001b82238006e0692001b80058006e016e001b81be8006e0d8a001b801f8006e067e001b816d8006e08be001b82228006e0f2e001b83d48006e0036005183488014600a20111807c804460bc201118094804460bfa) (ReplayFast.packedGroup 0 0x6e1172))))
def a18 : List (Nat × Nat) := [(13,0x7141e60c1058824411604e01d80b4054029), (31,0x7141e60c105d82c4122029), (70,0x8003e01e60f006282f01740ac054028012208e046021009c04101d00c0054029), (86,0xdda10007983c01780a803c81c00da04501e00e006403001680a404c014), (91,0x2000f907983c01700a8), (103,0xb4a10007c03cc1e00bc05b02b81580a8038011407c03c01c00dc06403001680a8052014), (111,0x9402a006e03001780b4052008), (122,0x8003cc1780b603881b406c02d), (139,0x9703cc16c0ae04f01c409e03e01800bc054029), (148,0x7983c017c0b805702a00e0036), (150,0x7982f81700ae05602a006c02c)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8783ca8021e0f26008783c78021e0bc60087802c8021e0226008782f08021e0a1a0087801d8021e109605f0801dc1aa4007701cb001dc048c0077029d001dc089c00770855001dc087400770223001dc093c00770089001dc039c0077003b05034020602320081834d802060d3a0081824b80206092a008183d3802060f2a008183c9802060f4a008183c7802060f52008181c480206016e0081836280206093a008180758020609b2008182f18020600b2008180898020600260081804b802060132008181548020603960081843e8020611920081842a8020611e60081810e80206049e00818442802060116008180448020612060081833a802060cfe0081844a80206128a0081844d80206114200818013802060266008181f880206106a008182f880206010e00818040804de01f205e08043c1154010f07a50043c1e8c010f08e10043c021c026f02270428404ce0902013380fa804ce106a05f0808cc17ac0233009303044006e007e001b80058006e068e001b81a28006e067e001b816d8006e0692001b822f8006e1172001b81be8006e070a001b81c08006e003601198028804660232013382f5804ce01260608808cc22e4023306d1008cc1a6c02330497008cc1ecc023307b9008cc25ec02330775008cc1d0c023300b7008cc1b1402330495008cc1e9c02330795008cc1e4c02330797008cc1e940233078f008cc1e8c023307a9008cc03ac023304d9008cc178c02330059008cc179c02330113008cc004c02330099008cc0aa4023301cb008cc260c023300fd008cc21f4023308c9008cc23cc02330885008cc240c02330895008cc226c023308a1008cc009c023300a3008cc085402330481008cc20d4023305f1008cc07c4023308e1008cc052c0233013f008cc17940233080304334028e0d3a00a382228028e043a00a3810f8028e011200a3805180466087a0119822080b6201d7069d0075c02dc01d706c50075c024c01d7060b0075c0aa401d701cb0075c033c01d700eb008cc08540233021d008cc022c0233007b008cc03e40be500eb8240803ae03ee00eb841a8183a019f047f0067c0794019f00710306401460d360051805b801460d8a005183d3801460f4a005183d1801460f520051826b801460bb2005182df801460b86005182ed80146025a005180098014602360051804e8014600a200cf81548033e039600cf802e8033e0d5200cf803d8033e10fa00cf84648033e11e600cf84808033e111a00cf844a8033e113600cf84508033e004e00cf80468033e043a00cf81118033e0f4200cf80748033e045208e08046c1764011b01cb0046c1254011b0ad10046c0854011b020f0046c172c011b047f0046c200c011b00710046c219c011b05dd0046c1cc41405001b824b8006e1172001b81c08006e0f66001b83dc8006e068e001b81a28006e12f6001b81c28006e0eea001b83a18006e0692001b80058006e016e001b81be8006e007e001b824a8006e067e001b816d8006e08be001b80468006e003600cf8067803ae0bb200eb82df803ae0bb600eb8096803ae022200eb808d803ae00a200eb8154803ae00f600eb83ee803ae044200eb8064803ae15a200eb8107803ae130e00eb82e5803ae02a200eb84018219a019f08b90067c117c019f03490067c0b6c019f033f0067c0d14019f03470067c002c019f04970067c00fc019f037d0067c0e14019f03810067c0234019f06c90067c1ecc019f07b90067c25ec019f07750067c111c019f00b70067c1b14019f04950067c03ac019f04f90067c17ac019f01290067c004c019f011b0067c0174019f06a90067c033c10f900eb834e803ae0f2e00eb824b803ae117200eb81c0803ae0f6600eb83dc803ae068e00eb81a2803ae12f600eb81c2803ae0eea00eb83a1803ae0f5200eb822f803ae069200eb816d803ae067e00eb8005803ae007e00eb81be803ae011a00eb800d803ae0f9200eb8364803ae016e00eb8362803ae092a00eb8222803ae0f4e00eb83ca803ae0f2600eb83c7803ae022200eb80758046600b2011982f3804660552011984c18046601fa011984c28046602260119805380466042a0119810680466015e01198240804660112011980a88046610ce0119840180466072e011984b780ec20227047f0089c07940227007102f7404460f2e011183d4804460f920111824b804460f4e011183ca804460f4a011180e680446039601118433804460c7a0111840180446072e011184c18044601fa011184b7804460766011181d8804460902011181db80fca01d708b90075c117c01d703490075c0b6c01d7033f0075c0d1401d703470075c002c01d704970075c00fc01d7037d0075c0e1401d703810075c023401d7011b0075c1e5c01d707b30075c1ee401d7097b0075c1dd401d707430075c1ea401d7001b0075c1f2401d7043b0075c1b2401d704470075c1b1401d704950075c121401d701110075c017401d7007b0075c03ac02270afd0089c27bc022709f50089c1204022701f70089c07cc022706850089c19e4022708350089c1654022704ff04cc404460f66011183dc8044612f6011183ba804460e860111805b804460d8a01118222804460f2e011183d48044601f2011182fe804460bee0111807a804460552011184c18044601fa011184c280446042a011182408044603ee0111841a81802011b07b30046c1ee4011b097b0046c1dd4011b07430046c02dc011b06c50046c1e5c011b07a90046c178c011b05c30046c1824011b06050046c182c011b06d10046c260c011b01cb0046c0234022304410088c27d40223007b0088c03e40be5001b81a48006e068e001b80058006e1172001b81c28006e016e001b81be8006e092a001b81a28006e067e001b822f8006e0036011182ec804460b7e011182ed80446025a0111808d8044600f60111815480446039601118028804460fba011181108044615a20111806480446041e011182e580446130e011184018044602a208668028c120400a301f70028c20d40bbd) (ReplayFast.packedGroup 3 0x9780538025e043e08548040c117c010307950040c1e4c0103078f0040c046401030081004bc1dbc012f0463004bc1e24012f0381004bc02dc012f08bd004bc025c013305e3004cc016401330133004cc17bc013301cb004cc079401330731004cc0a94013309f7004cc09440133084b02f84025e02320097834e8025e0126009783058025e0c1a009783638025e0396009780f28025e054a0097842a8025e043a009780458025e00f60097807c817ca010301190040c1a740103045f0040c0204012f0461004bc1e04012f0777004bc1dfc012f0385004bc22f4012f0087004bc024c012f060b004bc17cc012f01cb004bc01ec012f008b004bc0874012f012b004bc0a74012f084b03074021e0d3a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x87804b8021e0226008780538021e043e0087804c8021e08c2008783c08021e0eee008783bf8021e070a00878043822f201330795004cc1e4c0133078f004cc0e24013300b7004cc0164013302a9004cc072c10a90097834e8025e0f2a009783c98025e0f1e009783b78025e0f120097805b8025e0bde0097802c8025e03ca009781528025e0396) (ReplayFast.packedGroup 0 0x21e01020087834e8021e08be008782f18021e0d96))))
def a19 : List (Nat × Nat) := [(13,0x7141e60c1058824409c029), (29,0x7c03c016c0a803f81e40e206c02780ec07003701800a4048019), (40,0x1c508003cc1e00c105f02f01740b805702b015004101800b0056029), (64,0x7142000f3078030417c0ba05882b81500a002780b4056029), (67,0x1c508003cc1e00c105f02e81620ae05602a014007102780b805a029), (70,0x7142e010007983c01780ac05402000f206e01800b0052026), (81,0x2e20d005602a014009104701b00d003c01c00c005a029), (103,0x8003cc1780ba03881b407402d), (136,0xe283e01e60f0057024411408403881a409c029), (137,0x8003cc1780ae03881b405c02d), (140,0x3cc1e00ba05701c005a02b), (153,0x8003cc17c0ae03881bc09e02e)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7930053c1e3c014f07a30053c024c014f06cb0053c0164014f01130053c1b1c014f01cb0053c028c014f08550053c0a94014f02a70053c17bc014f05e90053c1054014f00710053c0f2407d9009981bc802660f66009983dc80266068e009981a28026612f6009981bb802660eea009983a18026601fa009983cb802660f52009984c18026608ca009981a48026600160099804b80266067e0099816d8026608be0099804c8029e015200a783658029e014e00ad8056800b2014f069d0053c1114014f07b70053c1ecc014f07a70053c1e54014f07930053c1e3c014f07a30053c0164014f01130053c1b1c014f01cb0053c029c015f09850057c02bc017f0855005fc0224017f02a5005fc10f4017f05ef005fc0b64017f0415005fc01c4017f03a501f6402b606ee00ad8232802b6069200ad81a3802b6001600ad804b802b6068a00ad819f802b605b600ad822f802b6088a00ad80fc802b600f600ad805d802b6005200ad80b9802b6015a00bf82fe802fe01ea00bf8363802fe039600bf84c28084a015b03490056c0d1c015b000b0056c025c015b03450056c0b6c015b045f0056c1114015b036f0056c0db4015b055f0056c158c015b06c70056c072c015b029d0056c2614041d00a98232802a60bc600a980fc802a6005a00a9805d802a600f600a98014802a60be600a981b68155a013307b7004cc1ecc01330221004cc0264015306cb0054c1b54015306d30054c182c0153012b0054c1834015305350054c0a9c015304150054c0f2c0c0d009980658026601920099834e80266088a0099805480266014e009982208026608fe009980f28026605b20099803880266087a0099832c802660d8e009980e580222010f04970043c0d24010f02db0043c0cfc010f03450043c0d1c010f000b0043c00fc010f001b0043c00e4010f037d0043c22f4010f03790043c1ecc010f07b90043c25ec010f03770043c1dd4010f07430043c03f4010f07970043c1ea4010f09830043c1a74010f00970043c117c010f04450043c1824010f01190043c194c010f06cb0043c1b1c010f00810043c0324010f00cb0043c02a4010f01270043c1104010f08030043c0b64010f08670043c10f4010f01cf0044402060bd60081823280206005a0081803d802060bf6008181b78020606da0081832b802060aba0081810180206005200ba8016c02f4005b002d005f400e60d3a0039804b800e608be00398040800e6010e003982f5800e60c1200398365800e60ca60039804c800e60eee003981c2800e60bf60039801c802b600f600ad808f802b6014e00ad8062802b6019600ad8016802fa013306cb004cc17ac0133069d004cc125c0133097b004cc117c01330129004cc01ec0133011f004cc0264015b00a70056c0314015b00cb0056c00b4017d009982f58026602520099803d802660d520099804b802660ca600998363802660f1e009983ca802660f26009982c7802660f520099827c8026600260099843e8026611e600998442802661116009984498026611320099832f8026616a20099836580266092a0099822f802660f72009983d9802660072009981c0802660eea00998223802b2012f0781005b400e60f1e003983ca800e60f26003982c7800e60f520039827c800e600260039843e800e611e600398442800e6111600398449800e611320039832f800e616a2003983d1800e6092a0039838c800e611ba0039823f800e60d96003982f5800e60d3a003983d3800e60f4a00398245800e60d8e0039804b800e60ede003983bb800e60efe00398038800e60bf60039828e800e60caa00398354800e600f60039808f800e60e62003980ed800e6015a00398466800e611be003980df800e6045200398100800e6148e0039801c8208a012f06c7004bc1e3c012f0795004bc1e4c012f058f004bc1ea4012f04f9004bc004c012f087d004bc23cc012f0885004bc222c012f0893004bc2264012f065f004bc2d44012f07a3004bc1254012f0719004bc2374012f05eb004bc1a74012f07a7004bc1e94012f0389004bc04a4012f0137004bc1e24012f06a9004bc01ec012f011f004bc1954012f01db004bc2334012f08df004bc06fc012f0229004bc022c012f00f300744021e01020087834e8021e08be008780438025e03f20097804c8025e0ede009782318025e0f12009781c08025e016e0097845e8025e026e0097804b8049603ca01258306804960bfe0125832c804960d820125803d80496023e012580e5804960fba012580648022a012f01f9004bc1a74012f00a7004bc025c024b02890092c087c024b06c70092404de00a600f88092c182c024b06590092c03ac024b084b032d403ae03f200eb8092803ae053600eb83e38213201330087004cc07e401330081004cc1a7401330497004cc12540133045f004cc1e9c013307a5004cc026401d703890075c02dc01d7049d0075c1b4401d703f10075c20d401d700eb009bc029c026f021f009bc048c026f060b009bc046c026f00c5009bc03e40bf9012381548048e039608548075c07e401d7069d0075c125c01d704950075c121401d7047f0075c078401d701e70075c079401d701d90075c033c01d700710075c046c01d705930075c18dc01d704fd0075c196401d7065d0075c200c01d7083f0075c0aa401d701cb0075c04f401d7017b0075c1ff401d709ff0075c087401d7024f0075c06a401d701a50075c283c12d90099834e8026608be00998230802660f02009983bb80266070a0099845e80266013200eb823f803ae03ce00eb80f2803ae019e00eb807a803ae00e200eb803d803ae023e00eb831b803ae017a00eb8401803ae107e00eb8064825d2013307b7004cc1ecc013307a7004cc1e8c01330097004cc1b2c013306d5004cc1b4c0133060d004cc14d401330415004cc01c4013303cf01f64025e0d3a009780538025e012e009982fe80266018a0099808f8182a012f00af004bc087c012f01cb004bc0854012f008b004bc0a74012f007b004bc212c0c01) (ReplayFast.packedGroup 3 0x8782978021e0bba0087821e8021e082a0087817d80b620073001b001cc00fc00730347001cc0d1400730497001cc25ec00730349001cc002c00730097001cc0cfc007302db001cc117c00730445001cc1ee4007307b7001cc1ecc00730797001cc1ea40073069d001cc00e4010f037d0043c0de4010f03770043c22f4010f07750043c1d0c010f09830043c03f4010f0087004cc0264014f00a70054c178c0153060b0054c033c015301f90054c1b1c015301cb0054c02a4015b02130056c0874015b00a30056c0224015b06d50056c1b4c015b043d0056c1834015b05350056c0b64015b02fb020a402a602f200a980bd802a60c0600a984018219a014f07b70053c1ecc014f07a70053c1e54014f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9980e5802660d8e009983ca802660f26009983c780266088e009980438026610b60099812f8026604aa00998081802660de2009980848026611d20099838e8026612f208da8044c1edc011307b30044c1e9c011307a30044c123c011304150044c01c4011303a301f64021e088a008783db8021e0f66008783598021e0d9a008783678021e0112) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x9982ee80266054a009983988026604ea0099810e802660ade009983d48026609ae009980098026610fa009984798026612020099844680266112a0099844d802661142) (ReplayFast.packedGroup 0 0x2660bb2))))))
def a20 : List (Nat × Nat) := [(22,0x9702b809e03e01800bc054026), (28,0x7141e60c1058824405a029), (64,0x4b81e60f006082fc15c07002780c0054029), (67,0x25010007983401780ac054028012a09104701a007a03b01c00c0058029), (68,0x8003f41e60f006282f015806c), (75,0x2000f907983c01820a8), (76,0x17108003f01e60f006802f01580a8050025412208e03c81b80d8056028013c08a03b01800b0056029), (117,0xbf05c01e00cf03f81f40e206c02780ec06002f), (145,0x17007801e40e206c0278104060029)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f800f800fe08ea003f80d6800fe02ea003f82a7800fe0176003f8167800fe0606003f807b800fe089200e6801cc1aa4007306cb001cc166c00730093001cc0a2c0073028d001cc0a3c007300bb001cc039c00730047001cc110c00730029001cc11240073044b001cc0c240a9d001f82de8007e04fa001f84368007e035a001f81288007e003e054e800dc0d2400370347000dc002c00370097000dc0d140037033f000dc117c003707a7000dc1e940037003f000dc006c007300390028c176400a305bf0028c170c00a305db0028c07e400a3009b0028c014400fb009d003ec01f4010f08bd0043c0fc4010f037d0043c046c010f08350043c04b4010f008d02ef401f60692007d819f801f6068a007d81a3801f60016007d801c801f6007e007d82e1801f60bb2007d800d801f60b7e007d80fc801f6012e007d804d801f600a2007d804e801f60bb6007d824b801f6092a007d816d801f608be007d83d3801f6093a007d81c4801f608ca007d8043801f60bbe007d814e801f6011a007d82e0801f606da007d82a8801f60052007d80d6801f60176007d8145801f60442007d813f801f600fa0099812b82322011b06c70046c0174011b06a90046c01ec011b02270046c02f4011b00f700744021e06920087819f8021e068a008781a38021e00160087801c8021e007e008782e18021e0bb20087800d8021e0b7e008780fc8021e012e0087804d8021e00a20087804e8021e05b60087824a8021e092e0087824e8021e0712008782328021e0f66008783dc8021e12f6008783ba8021e0e860087807e8021e0132008782ed8021e0396008783638021e08be008783db8021e06de008781b88021e0b820087808b8021e0aa2008783548021e00f6008781108021e01920087808a8021e011a008780438027e054a009f81538027e021a009f82ee8027e0ba2009f80228027e082a009f81e5814ba013b0097004ec176c013b05bf004ec1764013b045f004ec1ddc013b0385004ec0de4013b05c1004ec22f4013b007b004ec047c013b00bd004ec0884013b008d004ec0a74013b084b02ef40266007e009981a2802660072009982e180266067e009982df802660036009981a480266068e0099800580266012e0099822f802660132009d83bb80276070a009d81bc802760b82009d845e80276023e009d81d680276059e009d841a8029201330443004cc0cfc01330345004cc0d1c0133000b004cc0d2401330097004cc006c01330039004cc17640133003f004cc170c0133009b004cc16fc013301f9004cc176c01330497004cc25ec0133045f004cc1ee4013307b3004cc1e9c01330797004cc1e94013307a9004cc1dd401330743004cc260c013308bd004cc0fc40133037d004cc046c013302a9004cc20d40133012d004cc27ac0bbd0051819f80146068a005181a3801460016005181a480146012e0051800d801460072005182ec80146007e005182e18014601360051824b8014612f60051822f801460f72005183d9801460f2e005183d480146013a0051804c80146013e005183ba801460e86005184c180146117a005181be80142013f033f004fc0d14013f0347004fc002c013f0349004fc025c013f001b004fc00e4013f05d9004fc00fc013f05c3004fc026c013f009d004fc0264013f05bf004fc027c014f045f0053c1ddc014f03850053c0de4014f08bd0053c0eb4014f02cf0053c20d40149009d801c80276068a009d804e8029e070a00a7845e8029e077600a781dc8029e10ce00a783e18172a013b033f004ec0d14013b0347004ec002c013b0349004ec025c013b001b004ec00e4013b05d9004ec00fc013b05c3004ec026c013b0497004ec25ec013b045f004ec1ee4013b07b3004ec1dd4013b0743004ec03f4013b08bd004ec0df400a1009b82ed8026e0b7e009b822f8026e0ede009b83c48026e0702009b81bb8026e025a009b82ee8026e117a009b81528026e01ba009b82488212a013307a7004cc0cfc01330345004cc00e4013305bf004cc00fc013305c3004cc0274013308c9004cc0d2401330347004cc002c01330097004cc176c013305d9004cc006c01330497004cc117c01330099004dc01f4013702a5004dc177401370071004dc11fc0111007d82b7801f60f52007d826b801f60026007d843e801f611e6007d8480801f6111a007d844a801f61136007d8450801f6004e007d82ec801f60396007d80fc801f6092a007d83d2801f60f46007d842a801f6011a007d838c801f600fa08e0804cc1e9c0133033f004cc0d1401330039004cc16fc0133003f004cc170c0133009d004cc23240133009b004cc027c0133056f004cc1ea4013304d7004cc004c0133087d004cc23cc01330901004cc223401330895004cc226c013308a1004cc009c01330349004cc176401330347004cc002c01330097004cc176c013301cb004cc1b1c0133001b004cc07e401330495004cc117c013307a5004cc1e8c0133021d004cc08840133024f004cc0264014f047f0053c1c64014f00710053c2384014f05dd0053c01f4014f07310053c07ac014f01e30053c022c014f09870053c02e4014f02390053c1a7c014f067b0053c054c014f06ed0053c24f40db10099813a80266049e009981a28026606920099801c802660bb2009981a38026600160099804b802660bb6009980e5802660d8e0099801f802660b860099800d80266092e0099816d802660112009982ee802660e620099815280266047200998238802660d9e0099812f8026608e60099804c8029e02fa00a781ee817420133003f004cc0d1401330039004cc170c01330349004cc002c01330497004cc0224013305dd004cc1b3c01330347004cc025c013305db004cc1cc4013306c7004cc093c013305d9004cc072c013302a5004cc08e40133023f004cc1bec0133001b004cc0cfc013305bf004cc07e40133097b004cc1254013302db004cc117c013300990053c216c014f098d0053c0944014f03850053c0de4014f05df0053c212c1179) (ReplayFast.packedGroup 3 0x1f83d18007e00ba001f83548007e044e001f83618007e003e0039845c800e6070a003981c0800e60f9a00398198800e6120a00398483800e6121200398439800e610ea0039843b800e610f20039801c800fe0fba003f8042800fe11c2003f8464800fe03b2003f812b800fe0112003f81f7800fe11e208fa801cc1aa4007307a7001cc1e94007307a3001cc0a2c007300f7001cc0a04007300e9001cc095c00730085001cc232411c1001f81a38007e0036001f81a48007e0016001f804b8007e0b72001f83618007e0b7a001f81138007e0d52001f802e8007e067e001f82cd8007e068a001f82cc8007e0126001f82db8007e053a001f80fb8007e05b6001f822f8007e0032001f801c8007e04fa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1f81a48007e0016001f804b8007e0b72001f82db8007e0b7a001f814e8007e067e001f82cd8007e03ee001f80158007e0d96001f80498007e0f4e001f83d28007e07e6001f82b48007e0f52001f82688007e0026001f843e8007e11e6001f847e8007e111a001f844a8007e1136001f84508007e004e001f824b8007e0f72001f83db8007e0f6a) (ReplayFast.packedGroup 0 0x7e08be001f81a28007e068e001f800d8007e0b32))))
def a21 : List (Nat × Nat) := [(13,0x38a0f306082c4122029), (15,0x38a0fe079830417c0b104880f8076037)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4290023c21ac008f06530023c01bc008f006d0023c0244008f00f10023c0a14008f00d30023c07dc008f00550023c2064008f00630023c297c008f027f0023c2a54008f07030023c065412d9004380908010e0926004382138010e085a004382dd8010e0bde004382a48010e0cba004382908010e0caa004383608010e00f6004380228010e0346004380198010e01a6004380fb8010e10d6004384e88010e050a00438083809fa0043055f0010c109c0ac1001b84588006e1166001b80058006e00b6001b84098006e116e001b83c18006e101e001b83bb8006e0716001b81c68006e08a2001b81858006e0622001b81898006e00360021822d8008609260021845a800860f4e002183d2800860f46002183d4800860d9e002180108010e0a9e004382a98010e0a9a004382b18010e0ab6004382af8010e0996004383608010e023e0043803d8010e04a2004382168010e0026004382ae8010e10fa004380698010e03ee0043847b8010e1372004384438010e111a0043844a8010e1136004384508010e004e004380218011e08fe004780f18011e03aa004782ac8011e1192004781638011e11c20047819a8011e157a0047822c8011e051607dc8010c22dc004308b50010c22cc004308b10010c0484004300250010c0084008f052b0023c14c4008f05470023c140c008f054b0023c01ec008f042d0023c0944008f01a30023c1514008f083b0023c034c008f01f70023c0a14008f028b0023c02f4008f01050435400960926002582d7800960bd20025832180096085a0025831f8009601a600028010c0114004301210010c1b3c004304930010c1214004301970010c00a4004305f10010c16f4004305950010c196c004305230010c13fc0043007b0010c1b040043042d0010c00cc004306930010c205c004306570010c0154004300210012c0094008f00d30023c015c008f006f0023c2b14008f08190023c0104008f086b0023c0624008f019f04af400a6032e00298022800a60242002980d1800a6102a00298072800a600d200298037800a604d6083c800dc124c0037002f000dc22d4003708b3000dc22c40037001b0014c10a40053042d0014c011c005306cb0014c020c00530029003fc01fc010f011f0043c021c011b06590046c157c011b065b0046c190c011b05470046c147c011b09730046c068c011b00450046c043c10d5008780418021e00f60087808f8021e0d8200878043802360ac2008d82a4802360cba008d8323802360a42008d802280236044e008d80d1802360066008d84358023601e200ec8043c020c010f069d0043c1b04010f06cb0043c1cc4010f00870046c158c011b055b0046c1494011b05050046c0944011b01970046c1a4c011b091f01314021e0e620087803d8021e023e008783608021e010e008d8281802360a96008d829e802360066008d80c680236044e008d811e80236049600ec8043c1cc4010f007b0043c1a74010f06c10043c1b2c010f04850043c021c011b05810046c192c011b04eb0046c089c011b09d504f64021e008a008783988021e032e008780428021e0a46008783498021e121a00548042c065c010b0227040a4020e0b36008382d78020e0a9e008382958020e0a12008382de8020e0b72008382dd8020e023e008380d18020e008a008380198020e044e008381288267a00ff00cd00144011e0bb6004782e88011e0aa2004782978011e0bbe004782ee8011e044e004780cb82052005306c10014c1e54005307930014c1e3c005305bf0014c0164005305e90014c154c005305310014c1434005305ef0014c1a74005306cb0014c0634005306930014c00cc005307310014c24440081001b800d8007e003e002980148011e0b7e0047806b817aa005300d30014c03340bb1001f82db8007e0b36001f80688166200370493000dc22dc003708b5000dc22cc003708b1000dc01fc003705b7000dc166c00370599000dc16bc0037054f000dc14ac003705bd000dc047c00370045000dc293c003709db000dc16ec00370083000dc109c0b71000b816d8002e0016001b800d8007e1162001f84598007e116e001f802d8007e0eee001f84078007e0f060388800dc0d2400370347000dc002c00370097000dc0d140037033f000dc117c003707b9000dc1ecc003707a7000dc1e94003707a3000dc1ea400370497000dc25ec0037001b000fc16e4003f0569000fc1344003f05b7000fc166c003f0599000fc004c003f087d000fc23cc003f08fd000fc2234003f0895000fc226c003f08a1000fc009c003f001f0014c11940053037d0014c0de4005303770014c22e4005308bd0014c1dd4005301f90014c011c005305bd0014c0a74005300510014c16ec0053007d0014c167c005300b50014c0d9c0053054f0014c1674005300290042c06b4010b06c30042c089c010b027d0042c02c4010b028b0042c0a54010b00850043c02ec010f08510043c2384010f00950464401f603ca007d8049801f60d96007d8128801f614da007d8526803aa00a300710028c11fc0111004782db8011e0b36004780fc8011e08ca004782b48011e0f52004782688011e00260047843e8011e11e60047847e8011e111a0047844a8011e1136004784508011e004e004782cc8011e012e004782dc8011e0f4e004783d28011e0f46004781b58011e06de004781b88011e0b3e004782ce8011e0a9e004780498011e0d96004783548011e00520047805d8011e01960047808a8011e1492004780858011e008e00518022801460a56005183ac801460a120051801980146148e00518470801461192005180ec8014604a600518044816ea003f0347000fc0cfc003f001b000fc166c003f000b000fc0d14003f0349000fc1edc003f07b5000fc1e9c003f07a5000fc00e4003f003f000fc047c003f001f0028c124400a3041d0028c212c00a3048101f8400fe0f72003f83db800fe0f4e003f83d4800fe0b3e003f83c1800fe06c2003f81b1800fe08b2003f83a780cba0073059d001cc1ddc01f1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x248019c1b0c006705450019c1474006706570019c00cc008306930020c0634008302270020c0104008700ef00764009600f6002583618009609160025850b80096039600258291800960a9600258019800960d26002580c68009600820025804780096048600258045800960d760238800dc22dc00370783000dc22c4003708b3000dc203c0037005b000dc002c00370777000dc0e2c00370493000dc0e3400370313000dc0c440037030b000dc114400370813000dc22d400370485000dc006c004b00210012c0484004b00250021c010c008b05b90022c17b4008b04fb0022c1644008b065b0022c151c008b051f0022c1964008b06c10022c01ec008b01a30022c1b34008b00450023c1a4c008f) (ReplayFast.packedGroup 0 0x9601a6))))
def a22 : List (Nat × Nat) := [(5,0x798304162091), (13,0xe203f81e60c105702a0122078), (15,0x1e60f005702b0150031), (16,0x4041e60c104f01f00f001e), (18,0x7f03cc1760a804e0260100079038818407603701780a404001f), (20,0x7f02dc13c08003f81f40c203b01b808003e01d), (25,0x1fc0f30780270130079038018407c037019009804001f), (28,0x3cc1820be05702a006c028), (31,0x79830417c0ae05602a0074028), (40,0x4001fa0f307803141780ac), (62,0x3c019e08003f81f40e204f01d80c005e02d), (65,0x3f81f80f8079838015c0a804f027013008001d80dc050020), (66,0x3f810007f03e81e40c203b01b808003e01d)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1474 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 39, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1474 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<103) : outRef i%2≠0 → outRef i/2<1474 ∧ newAt (outRef i/2)=i := by
  by_cases he0_1 : i<64
  · have h := routePg0 ⟨i-0,by omega⟩
    rw [show 0+(i-0)=i by omega] at h
    exact h
  · have h := routePg1 ⟨i-64,by omega⟩
    rw [show 64+(i-64)=i by omega] at h
    exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<103 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<103 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<103 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<103 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<103 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<103 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<103 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<103 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<103 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<103 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<103 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<103 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<103 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<103 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<103 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<103 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<103 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<103 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<103 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<103 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<103 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<103 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<103 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 2, newAt (1472+i.val)<103 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1474) : newAt i<103 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_12 : i<768
  · by_cases he0_6 : i<384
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
      · by_cases he3_4 : i<256
        · have h := newPg3 ⟨i-192,by omega⟩
          rw [show 192+(i-192)=i by omega] at h
          exact h
        · by_cases he4_5 : i<320
          · have h := newPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
          · have h := newPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
    · by_cases he6_9 : i<576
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
      · by_cases he9_10 : i<640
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
  · by_cases he12_18 : i<1152
    · by_cases he12_15 : i<960
      · by_cases he12_13 : i<832
        · have h := newPg12 ⟨i-768,by omega⟩
          rw [show 768+(i-768)=i by omega] at h
          exact h
        · by_cases he13_14 : i<896
          · have h := newPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
          · have h := newPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
      · by_cases he15_16 : i<1024
        · have h := newPg15 ⟨i-960,by omega⟩
          rw [show 960+(i-960)=i by omega] at h
          exact h
        · by_cases he16_17 : i<1088
          · have h := newPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · have h := newPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
    · by_cases he18_21 : i<1344
      · by_cases he18_19 : i<1216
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg0 : ∀ i : Fin 64, outRef (0+i.val)%2=0 → outRef (0+i.val)/2<6382 ∧ wantedMask (0+i.val)=rootMask (outRef (0+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg1 : ∀ i : Fin 39, outRef (64+i.val)%2=0 → outRef (64+i.val)/2<6382 ∧ wantedMask (64+i.val)=rootMask (outRef (64+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldEq (i : Nat) (hi : i<103) : outRef i%2=0 → outRef i/2<6382 ∧ wantedMask i=rootMask (outRef i/2) := by
  by_cases he0_1 : i<64
  · have h := oldPg0 ⟨i-0,by omega⟩
    rw [show 0+(i-0)=i by omega] at h
    exact h
  · have h := oldPg1 ⟨i-64,by omega⟩
    rw [show 64+(i-64)=i by omega] at h
    exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.H1 := by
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
