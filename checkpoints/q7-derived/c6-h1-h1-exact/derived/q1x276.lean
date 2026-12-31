import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2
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
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x1fec3d71a757e85f457b408dc238091423e15d17d05ecc1d007481e7074c1d8085870b06bc1ae1c1c1ad1c101ab5ec86b0046c4e7047457903d457003d00f315b056b03c810e043c1c704602880a1827309c8219086020c0820207066c1970658005057414e053407d01e40de03700da else 0x1c547101c498385fe8547152858515f8cf90fccb1f0fa03ec30603eb2c60b1732bc3ee2c68c1060b18155fe4252096425729ad8145fe17ea5f4d7b607a4a0f07b4b6006e0b5b2d601b52d5d7f75f497b52c8012d04bc13029a0a6629946af200c6a21a848ea0f7c3de1a946a40f347fc) else (if page < 3 then 0x5fc104a07ec2263d782243d682233d64f5806f41bc3fc0fef05ac16a3d541693d441683d2c0a83d7cf5d0294f563d5184760e982f60617fc5fb97d75ee891b247095f33f8954374c9573a1095a3a9095c33dce8123d88fa23d0cb123f8cb723c4d9e23d4cb223e4cb436617ed1b7c6e8 else (if page < 4 then 0x2ca0b2e3f84b2d46a9888617183e60cd8005fc97da5ef90b124ec94324f4907240d08d241108f241909043e108c448108e44c87a320448132058810412481520510474434fa21afc6c73f686c31b146c443d4fd8410c3fe0ff50890fdcfd13f403fa410103f616d7ff5fc426609a8269 else 0x4610f203c85187487126362e186061098045fd8e8e62cd8a7621985f60d98035fd57dd5f04e7739d0e7339c51384794e5339611d461798025f717c03718dc33709111470cda736a4dab629585d60fd83460718015f6d0b2337ccdb32f8cbb32f0cbd332109b3094c2430ad04f308cb29))) else (if page < 7 then (if page < 6 then 0x1f907e54f493d54f406fe4e814f7537c6801a446821a246844d905644ca13264c943b50ed83b70eec3b90ee13c24d3d3fc09b53da07f81ff4f613cd4f253c74ba52e74e3938d4e3136c4d7c1414d753594d612e14b812de4c4530f4c34f163c5cf1a3c60f1b460cf1f461521a3c64f1c else 0x57e153f57f553458a153857e564957ed62653d4e3938d4e3139754b13628d843600daf56c1450512d5e03278c9f328d59d2fd4c072fe93dd4f713e04f6cb4e4ead5c72c24b084dbd36e4dc93344cc555851014de50cd432545543a50e54d8535d43b23588d723788dc52f87e21fb07e6) else (if page < 8 then 0x551554a55116ee44b1129547d52554796dd5c7910544094ef53d14ee5ae5461516d45a5b5d6ac51656ef4fcd07742c13e74f9968d4f953e43f1537a4de56864de16845a0d3774ce0f6b3da954b3c08f0e3c20f053c10f353cecf325550f3d3ccd5563cf8f343ce0f3a58ecf3c5954e97 else (if page < 9 then 0x1c686c8162c53410042a308b41c205c810a4ae967059c56745cf967259d56775d0567359d967859e52b34ab92ab598d73a4a55294497d25e496d2134849211479d1e8580560847751dc47695ec57ad5f146cd5c056fd5c545f917845f517b45e91795be15615be971c5bd9142450513e else 0x192c625185860717e05e700045c116a44e1137c4dc135c4d213244c212a049e124848511dc467115c4460ec03ad0ea439d0e303830d04f1359ecf494b0d2b84a6d26448c922247d11e64715188453913944550cc4140fe53e3ceae3a20dd9342cccb30b0b6c2cbca7a28dc96a2444817)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x2fb4bea2f94bda2f44bc62ef4b972e28b7b2c04aff2bf0af42bb4ae22b68ab82aa8a9b2a28a0328049fe27e49f127ac9e427289c026cc99723548d223308c122e88ac228487e21c4861214083f20a87db1f607d31f247c11ed87ad1e2477c1dbc75f1d3472d19ec67819d06691984654 else 0x14b8dcf3464a29262452b0248526149043403e40dd028008b020591564398fe49c1250493120a481920245bd16b459515941d907341bd065417103440c502a4081018402cef538a8e27388ce1a3848e0637f4d7c35dcd7335a8d603554d4c34b4c9d3268c96322cc8331dcc6b3128c3b) else (if page < 13 then 0x4e2d32a4c8531f4c6d3154c4d3104c312fc4bbd2ed4b912e24c5d2e54b690ea48e8b6b3e34a7746a4a3346b119946547173ff05871624f8914c05323d910e33d8d0e143dc0c52034c1f2020e832030c1e391c80b39146bb1accdd21ae4b2336586b62c84d9414cca3614b0e8714bcdd7 else (if page < 14 then 0x4a2d2891a181d62368940337067e334c1f007a03c44a3c1aa246942a4b14f0d59b89273f3d6205dc97715dc157e5d897545d2d4965cb17185c312d9595d51a579d64854655e5591d63c53a55ba58954e856e562452654a752a94a9563163a56112f24bc54a04e9139b4e613944e4938f else 0x4a2144a5980f2f59581255b493bd1a7893723914e507700ef1ab93f1201d0a13c18d094cf96e5580c4ec24e84f714f080a240424013e81a94a5c1220f20da2245c8e6306d1760f08bf95ab92cd4d0949a4e0ccab0efc1da303d25a075c1cf0764cde250868b3bf86832c28efd0744687))) else (if page < 18 then (if page < 16 then 0x639d8e600d14d313d0dd51a68d7915b44e533f132d3f2024113bc1240f1cde24e054535bc03bd38dce3656b93c51fa43bc33592a424e133f1fb409a58b48f74f206903bfd6524d10cd124b4e4a55352a51f708f810083e059bce754ac12a63010801244d4e63c241170f043c6360ce34 else (if page < 17 then 0x141050214285030638d8d329cca63020b0d38ec8192614984445918143390cd43cd05142050831a4918b46a1192447111b43750db436903c10c51c648611cc473403f02e52623c4966d3b3564438f962236412b64a6990b64018ff63f18fa63e58f763d98f563cd8f263c58ee63b58ec else 0x8cc08c003825f0968403076c08e526c1c314d47f6545d2c90114133582931e32880424b3934d1f813243cc0696527cb254c2d65f49e958340ac92c1a6cf603578138361486535e94d453591943750dbd28154e254a8ea358e092b308552b4e2538225c001610a402700906ec143c506)) else (if page < 19 then 0x1448b19333150f0ec8a9c30808ec00f821d2d641d413ed65429155f336e1662325590263c0d2010c8b11453d703095425607c84f108bce722cd00981a713b74ee040726d08fd38e824f04806b545b41c809702300118119010ca0d1b04409150c12e13e4251300c3be096023608b8246 else (if page < 20 then 0x4ac4e8533e87c233e024d33f493224595df4e112d51ab4f2b23f0416330ce2b38b4de84fd534140e87fa3cb12cb399902c3ca93b6543925550d04f5243d4571fc977434294555770ab72aa4b1229055ad2c786b231e0b15302cb8835a10a44ad524b4a65773305cb1613f8511144cd8b else 0x6459609185cfe424608d1504490538412c41a8142b3c555f250bd3ba3f8cbce45a90934a5889c04b08324b3c8e122308e850d803c07d14b2239d2ca4980262)))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 1 then 0x18607540608071086a000400d82a9011e084c02d83cf00760cac09081ff073e04d411f815901e602e40fb81f901a6017404080330c1e005c00781b1043e02340368007012e0fe4034807b00a6008c3a980b1007a083c031804901f2056c062815d023e027405480050dd20cbc0ec834d003e000c04d800b else 0x17c01c8043043a04bc1f680c7035e049421b806b032a03dc03280bb01a200fc1118369004200440b08073025a02bc0ab866b017e061c004815f0252037c10a8027005e005407a8163)
  (v >>> (15*(i%64))) &&& 32767
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x19c0670060067019c067014003c019c01d0170019019c0590044067019802600d4067019c067005c067019c067019c010019c0670190067015801300cc065019c0670090067010c067019c06701100670058053000c06700e40670088042019c052008406700000490070008000803a else 0x19c067019c00f016804100ac067019c067019c067019c067019c0670118067019c067019c067009c057019c067019c067018000d00fc03d012c067016002a019c067019c0140138067019c009019c067019c067019c00a0004067006c067019c06700dc01e019c067019c067019c025) else (if page < 3 then 0x19c067019c067019c067019c067019c067019c067019c0670100051012000c003802c0134067019c067019c067019c067019c067019c067019c067019c067019c02e019c067018804f019c047019c05e019c031002c067019c067019c067019c067019c067019c067019c067019c067 else (if page < 4 then 0xc0067019c02800a4067019c067019c067019c067019c067019c067019c067019c005019c03e019c067019c067019c067019c067019c067019c067019c067019c067019c020017c067019c067019c067019c067019c067019c067019c05b019c067019c067019c0670128067019c067 else 0x19c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c06700b4067019c067019c067019c067019c067019c067019c0670154067007c063019c067019c04500d80670048067019c067019c067019c067))) else (if page < 7 then (if page < 6 then 0x19c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c038019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067 else 0x19c067019c067019c067019c067019c067019c054019c067019c067019c067019c067019c067019c067019c004019c067019c067019c067019c067019c067019c067019c067001806700c8067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067) else (if page < 8 then 0x19c067019c01a019c067019c067019c061019c067019c067019c067019c067019c067019c067019c06700d0067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c06700bc067019c067019c067019c067019c067019c067019c067019c067 else (if page < 9 then 0x19c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067017403b019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067 else 0x19c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x19c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067 else 0x19c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067) else (if page < 13 then 0x19c067019c067019c067019c067019c0670130067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067008c067019c067019c067019c067 else (if page < 14 then 0x19c067019c067019c067019c067019c067019c007019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067 else 0x19c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c0670054067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067))) else (if page < 18 then (if page < 16 then 0x19c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067 else (if page < 17 then 0x19c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067 else 0x19c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067)) else (if page < 19 then 0x19c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067 else (if page < 20 then 0x19c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067 else 0x67019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067019c067)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then (0x41010807c03b0807c03a0118403e01d00cc7c23b1f08cc7c2231e04f00f804001f00d005801d1e04f017804001f00d005801d1e04f017807c02000f806801d1e04f017807c02000f805801d7c03e01b00bc742331d088c7013803c010007403401400647013805c010007403401400647013805c01e008003a01a00647013805c01e007403401400647013805c01e008003a0140065d00e806c01b6c07601f00ddb00f806c017d807c03600bb603b00e806ed807403600bec03e01d00dfc03a01b005c64223840b202100cc60130038010006402c01400446013005801c008003201600a46013005801c00800320140045701b807c02fb807c02e007ae03700c805eb806402e007dc032017003d700f806402fb807c032017f806402e00788024006002000880380180088802400a002000880380180088802400a0030010004401c00c8802400a0030010004401c008be04f00f803e780bc03e00f9e01f008803ef00f804401f7409a01d006cd016807401b3405a011006cd00e804401b6807402200d9a01d006802ed0088034017d0088034017080440120050010004801800924052019004c900c804401348064022009a4032009002e4022009002d2019004801e48044012007c8044012007,0xe6f0e410e140de70dd10dbb0da50d410cdd0c790c150be70bd10bbb0b570af30a8f0a2b09c70999096b093d091008e208b40887085b0845081707b3074f06eb06bd069006620634060705d905ac0580051c04b8045403f003c2039403660339030b02dd02af02810254022601f901cd0169013b010d00e000b30087005a002c0000) else (0x5d81ec07601bbb01d80ac0377603d01d806e6e12f9b847e6c0b601f00e006e032013005a6c0b603b00f8070037013005adc0ee03700bdb80dc04e017810388104063c4082031008f102080c405304062029008f101880b4023c4082031016c101880b4023c406202d014c101880b4053c4082031017c101880bc0230406202f014c101880bc05b2f096cbc2532f08fcb815c03e01800bc0540260074b815c06e01f00c005e02a0074b815c06e01f00c005e0260076f01780ac04f2d094cb423f2d08ecb42332d088cb015803c01800b40540240064b015806c01e00c005a02a0124b015806c01e00c005a0240066b01d80bc057d80bc05600bd603b01680af580bc05a02bbc05a02b005f602f01680ae5211f94846652111e206901880a6500a801c00c00520260120022500a803400e00520260120022500a803400e00600290120023380dc052027ce02f014809f701780a404f8408202100ce1020808403b8404201d00cc101080740338408202100fe1010807c0230404201f008e1010807c0330404201f00cc201f00c80470808403e01d,0xc9b0c6c0c3d0c0e0bf80be20b7e0b1a0aeb0abc0a8d0a5f0a310a0309d509a70979094b091d08ef08c108930865084f0839082307bf075b06f706c906b3069d06870671065b05f70593052f050104d404a60478044b041e040803f203dc03ae034a02e602820254022601f901cb019d016f0141011300e500b70089005b002e0000)) else (if page < 3 then (0x14d08efd036817409b4c06601b00b80500268128019b409a045006ed02e813408b4409a045006dd028813408b34096045006ed026812c08b7409a04b022db026812c0173c09a04b005eb02781340976c09e04d025e9024811401364092045004e902c812408b44092045004d9028812408b2408e045004d9024811c08b8a04d0228017140ca04d022e2815409a045c5024811400b8a0650248117140aa049022d0426f41097d0425b41094d0423f4108ed0423341088d0010004101f00f007003001050018004101f00f0070030010608204082021c104081040638204101880870410204101ce08104072021c1040810407b8204101e80870410204101fe0810407e021c102080fc0638204101f80f7f80fc06e01ffe03f01d807ff01d80dc03ff80ec06e02ffe04101f807ff810407e02f8203f017807ff810407e0378203f01b807e080fc06e02f8203f01d807e080fc07602f8203f01d80de7611d9d02e807c03c01d80c805401a9d02e80f403e01e00ec06401a,0xbad0b970b690b050ad70aa90a7b0a4d0a1f09f109c3099509670939090b08dd08af08810853082507f707c9079a076b073c070d06de06af06990683066d06570641062b061505ff059b0537050804d904aa047b044c041d03ee03bf039003610332030402d602a9027c024e022001f201c401960168013a010c00de00c800640000) else (if page < 4 then (0xe206902480a7c81c40d2029f20710348127c81a40ce029f2071034819ec214fb08506c212fb084b6c211fb08476c2119b08446c00e004001840bc05c02c0142c00e003081780b80580280082c00e004001840bc05c02c0082c00e004001840b80580280083f817c09e01fbe057027807ff817c0ae04fbe05b027807ff817c0b604fc205f027807ff81840be04ffe06102f815f0817c0ae04ffe06102f816f0817c0b604f8103e81840bb5c06e01f00ba05a02a0130039f40ba04d00efd02e815403bf40c205d00ee102e813403bf40c205d026fd02e816c03b840ba05b00ee102e816c09b020790308166b00d803c01800b205602a0123c8164092019f206102c8067c81840b2049f205902a8067c81640ae019c205902b8067c81840b2057c205902b8127881840a204de205102780470814409e011e2061028813e8813c092011e205102781270814409e049a204f02680478814409e04dc205102781369e141a7847e9e11da703380bc050027812808c00ea703380dc05e028013c09400ea703380dc05e028013c08c00e,0xc600c320c040bd60ba80b7a0b640b4e0b380b220b0c0af60ae00aca0a660a02099e093a090c08de08b008820854082607f807ca079c076e0740071106ad067f0651062305f505c70599056b053d050e04aa047c044e042003f203c403960368033a030c02de02b002820254022601f801ca019c016e01580142012c00c800640000) else (0x8103f81c40c30207f03c8106040fe07d020c081fc0fa0618103f81f40e30207f03e81e6fe17dbf8506fe12fbf847efe11dbf03f810007f03d01b80bc03ebe85c6fa161be8536fa141be84b6fa11fbe8476fa119be8446f80fc04001f40f407403600f2f80fc04001f40f407402e00f2f80fc04001f40f406c02e00f2f80fc04001f40e806c02e00f2040fa07b02ec081f40f606dfe07b02d80eff81f40f603bfe07d03d81aef2141bc847ef2119bc8446f00f804001e40ec07402c00e2f00f804001e40ec06802c00e2f00f804001e40e806802c00e2040f206902cc081e40ea069f207702b80dfc81dc0ce037fe07903b80dee2161b88506e212fb884b6e2129b8847ee2119b803c010007103701b00d0050b803c010007103701b00a0030b803c010007103601a00a0030fe06f02780bf7819c09e02fde06b02780bf881bc09e02ffe07103780bff81c40de04ffa06d02680b7881b409a02dfa07103680b7e81c40da04dda06b02680b7c81a4092029,0xb840b550b260af70ac80a990a6a0a540a3e0a280a1209fc09980982096c09560940092a091408fe08e808d2086e080a07a60742071306e406b60688065a0644062e06180602059e053a04d604a70478044a041c03ee03d803c203ac03960380036a035402f0028c022801fa01cc019e01700142011400e600b8008a005c002e0000)))) else (if page < 7 then (if page < 6 then (0x1b80bc04e826812808c00e6e02f014009d04a0230039ba09d04a82377413a09b046ce826c12a08dda05d0270136092045006aec13a09b045dd827c13a09be106c8284133700a004c825812808800c6c02e014009904b0250031b00b804c825812808800c6c02e014009904b0220031b00b8050026412808800c6c826412a089d605b026012e092043005adc13e097043db826412e0879f04c825c10f600a0048823811808800868028012208e0460220021a00b004882381180880086802c01400910470230021a00b0050024411c0880086802c01400910460220021a209104782364411e08d044d882bc12208fce057027811e08a043003b7419a09d046e602b012008d0450210019980ac04e02341140840066682b413a08dcd056824411b9a09d0488236b413a091046e6824411a0859d048823410b9a091046822eb412208d045ce824411a08bd90648264113a20c90488227201500980448218108008c90548244113920990488226a4132091044e48264112085a904c822410b920910448216a4132089043e4824411208799048822410f020710308106040f2061020c081e40e20418103e81840830207d0388106040fa071030c081f40f20418103e81e40c30207d03c81c6040fe061020c081fc0e2041,0xea50e4f0df90dca0d9b0d6c0d160ce70cb80c890c330bdd0b870b310adb0aac0a560a2709f809c90973091d08c70871081b07c507960767073806e206b3065d060705d805a9057a054b051c04ed04be048f04600431040203ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x17e0bb05b82bffc1820bf04fff830417e0afc105f82bc13ffe0c105f82df0417e0b704fe082fc16e0afff06082fc177820bf05d82bf0417e0bb05bfd02f81780bb05902a8135f40be05e02ec1640aa01d7d02f81780bb0590268075f40bc05d82c815409a01d5f82ec13603bf605f02e016e0b2053025bd817c0b805b82c814c036f605f02e016e0b204b00dbd81700b7059029812c036bf05b825c06f820b105682a7c41620af048d882bc15a091c105882bc15b7c0b005782a814c08e0177702c015e0aa053023805ddc0be05802bc15408e0177782bc1560a7bc05802b41540a404600b3b01780b005682a814802cec05e02c015a0aa04600b3b415a0a5046d882b414a08ded05682ac11b5a0ab0528237a81740ae055828811402abb05782ac117760af05682afa01700b00548298110028e805c02c01520a404400a3a41520a5044d882a414a089e9054829c1136e0af053821ebc1520a7043c041c20c1050f08304142091e10608284133c20a104c824704142099048f0830414209de10508274123820a104e82478414209d04ce0828413a099c1050827c1237c0a004f826812c08e00f6f028013e09a04b023803dbc0be050027c13408e00f6f02f814009f04b023803dbe09f04d825ef014009d04d025011801cdc05e028013a09a04a0073701780a004e826811801c,0xf690f3a0f0b0edc0ead0e7e0e4f0e200df10dc20d930d3d0ce70c910c3b0c0c0bb60b600b0a0ab40a850a560a2709f809c90973091d08c70898084207ec079607670738070906da06840655062605d0057a054b051c04ed04be048f045f0430040103d203a303740345031602e702b80289023301dd01870131010200ac00560000)) else (if page < 8 then (0xff06f833c13ffe0e106f827f841be0cf04fff83841be0cffc07003741b40d40660173f01ba0da06a033013805cfd06e833413bfa0e106e8277841ba0cd04efe83841ba0cd8083e41c20d9f807003641ac0d404c0163e01b20d606a0320130058f906c8324133f20e106c8267841b20c904cfc83841b20c9f10708344123e20d10648247841a20c9048f883841a20cde10688334193a20cf0648247fc1de0df067f703781a00cf065031811dbc0d0067832818c08e02777837c19e04fed066831411bba0cd0628237b41ba0cd062e8833418a08dcd065831411bd00d8068032418c08802474832418a089d90648314113d20d90648317441920c5044f483441920c5d9068832418b920c706282273c1920c7043e6831410a045c9062821408b0006082f81780b805802830417c0bc05c02c014004080030417c0bc05c02c00810006082f81780b80500102000c105f02f01600a00204001820be05c02c0140040808304142041808304172041c105c82840830106082e41430106082f4083820bd0508106020c105e8286020c105f81070417e0a1020e082fc162041c105f82e40830106082fc173820bf05e8106020c105f82f7f817e0ba05b02b813c03e,0xdf00dc10d920d630d340cde0c880c590c2a0bfb0bcc0b9c0b460af00ac10a920a630a340a0509d609a709780949091a08eb0895083f081007e107b207830754072506cf06a006710642061305e405b505860557052804f904a2044c03f5039e034702f002c0029002610231020101d201a201720143011400e500b5008600560000) else (if page < 9 then (0x13601b9900ccb805e5402b220118f007c680362c0171200987003c041fc0f807803801800808083c41c20c18083e41c20c18083e41e20c18083e41e20e18083f41c20c18083f41e20c18083f41f20c18083f41f20e18083fc1c20c18083fc1e20c18083fc1f20c18083fc1fa0c18003fc1f40f607703780fd0007f83e81ec0de05f01fbfc1f40f6077037817c07eff077837c17f0107f83bc1bf0007e83e81e80ec05e01f2000fd07d03d01b80bc03e4001f20f607a03a01700788003e41ec0f406c02e00f1f20f607a03a01b00b803c4001e20ee07603401600708003c41dc0e806802c00e10007883b01d00d005801c3c01de0ea073033815c06efe07783a81cc0ce05701bbc41de0cf057ff83c41de0affc07803b41d40e406601b3f01e00ed075039015806cfc07683a81c80cc05601b3f41da0cd056f883b419a0adfd07883b415bf00e907303901900a80347c83a41920a9f10748324153f20f107482a6000e106f03701b00d00307083781b80d806802800c10007083781b80d80500182000e106f03701a00a00304001c20de06c03401400608003841b80d806802800c10107083641a30107083741430107083741a30107083741b3c20dd06c8347f81c00df06d035819c05efe070037c1b40d604f017bf81be0da06b033813c05e,0xef90ee40ecf0eba0ea50e900e7b0e660e510e3c0e270dd00da00d700d400d100ce00cb00c800c500c200bf00bc00b900b390ae20a8c0a5d0a2d09d6097f092808d1087b082407cd0776072006ca069b066c061605c0056a053b050c04dd04870458042903fa03a3034d02f6029f024801f101c1019101610131010200ac00560000) else (0xf30660260098018f305d0260074018f305b026006c018f3057026005c018f30560260058018f30540260050018f304c008c031e609e04c0078031e609c04c0070031fc0f303f004ff01e607c009fc03cc0f0013f307801c0027e60e0030004fcc19c04e009f98330098013f305d00e8027e60b601b004fcc15c02e009f982b0058013f305400a0027e609e00f004fcc13801c009f98260030013fe07982400fc010fc07982400f8010f807982400f0010f307802400e0010f3067024009c010f30660240098010f3057024005c010cf062830409e045020f14189c5022404103fe07ffd03efc81e7cc0e7e2071ef037f681b7a40d3c2061df02fee8177640b3a2051cd026e481271c08f7e03fbd01edc80e6c40635e02fad016d580aea40534e027a5012d080867c03f3a01d,0x960092408e808ac0870083407f807c9078d0751072206f306c4069506660637060805d905aa057b054c051d04ee04bf04900454041803dc03a00364032802ec02a3028d02770261024c02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000))))) else (if page < 15 then (if page < 12 then (if page < 11 then (0xfe07982b00fc02cfc07982b00f802cf807982b00f002cf307802b00e002cf307002b00c002cf306702b009c02cf306602b009802cf305d02b007402cf305b02b006c02cf305702b005c02cfe07982a00fc028fc07982a00f8028f807982a00f0028f307802a00e0028f307002a00c0028f306702a009c028f306602a0098028f305d02a0074028f305b02a006c028f305702a005c028f305602a0058028fe07981f8047f80f303e008fe01e6078011f983c00e0023f30700180047e60ce027008fcc19804c011f982e8074023f305b00d8047e60ae017008fcc150028011ff03cc13c07e00f7e03cc13c07c00f7c03cc13c07800f7983c013c07000f79838013c06000f79833813c04e00f79833013c04c00f7982e813c03a00f7982d813c03600f7982b813c02e00f7982b013c02c00f7982a013c02800f79827804601efe07982700fc01cfc07982700f801cf807982700f001cf307802700e001cf307002700c001cf3067027009c01cf3066027009801cf305d027007401cf305b027006c01cf3057027005c01cf3056027005801cf3054027005001cf304f027003c01cfe07982600fc018fc07982600f8018f807982600f0018f307802600e0018f307002600c0018f3067026009c018,0xe640e280dec0db00d740d380cfc0cc00c840c480c0c0bd00b940b580b1c0ae00aa40a680a2c09f009b409780949091a08eb08bc088d085e082f080007d107a20773073706fb06bf06830647060b05cf05930557051b04df04a30474043803fc03c003840348030c02d002940258021c01e001a40168012c00f000b40078003c0000) else (0x3900afa039ec06e033b4052025940475403a015e805400b54032015e806402b7009c700b801ee009003c501280162803400b14012005ed4757e2c703d30685fe07e03cc0fc07cfe07c03cc0fc078fc07c03cc0f8078fe07983c00fc070fc07983c00f8070f807983c00f0070fe07983800fc060fc07983800f8060f807983800f0060f307803800e0060fe07983380fc04efc07983380f804ef807983380f004ef307803380e004ef307003380c004efe07983300fc04cfc07983300f804cf807983300f004cf307803300e004cf307003300c004cf3067033009c04cfe07983000fc040fe07982e80fc03afc07982e80f803af807982e80f003af307802e80e003af307002e80c003af306702e809c03af306602e809803afe07982d80fc036fc07982d80f8036f807982d80f0036f307802d80e0036f307002d80c0036f306702d809c036f306602d8098036f305d02d8074036fe07982b80fc02efc07982b80f802ef807982b80f002ef307802b80e002ef307002b80c002ef306702b809c02ef306602b809802ef305d02b807402ef305b02b806c02e,0xcbe0cab0c980c780c580c450c240c050be40bc50bb30b920b730b520b310b100af80ae00ac80a8c0a500a1409d8099c0960092408e808ac0870083407f807bc07800744070806cc06900654061805dc05a00564052804ec04b00474043803fc03c003840348030c02d002940258021c01e001a40168012c00f000b40078003c0000)) else (if page < 13 then (0x4782341174e097043e3823c10f4e08f043cb823c10f8e089043d3822410f2e089043c7822410f8a0a5042e2823410b4a08d042e2822410b4a089042c5821e2c10b0e085fa07502afd03c81d7d81ac057bc0ce047d2067013ef034819f2811404bac0cfac0cb9c0cb740b601bba05b025d7023805ef815c02f640ae047aa04500add02a8056e815408bd40b2055b2055022dd02c8156d815e8c0c603301580900470037d01e8077e80f405be80b403bf408203d8203d00ec101e80b7e80f4077e80ec03b0407a03bf203900cf202900cf902080e6080e403304072029f203901bf203700cf2037014c101c80dfa8057a8096500af501efa015ea039,0x7d707b507930771074f072d070b06e906c706a506830661063f061d05fb05e605d105bc059b057a05590538051704f604d504c104ad0499047804570436041503f403d303b203910370034f032e031a02c302a2028102610240021f01fe01dd01bd019c017b015b013a011900f800d700b7009700760062004e003b002700140000) else (if page < 14 then (0x8003f41f40f407602ec0f90007e83e81e80dc05d81f2e014009d04c82581100188003081700b005001e008003a0140067082f813e09a04b023803d6004001840bc0580280082e008003881b00d005001870832417009904b0244110018b802000e206e036013c09a0309600f007603001780b405200cac040010407803b01c00c005e02d0120080019da0cd06282c01400910470042000fd07d03c41c20cd05e01f2e813c03e01e00ec06402f010007c02c00bfe04001fc0f406e02f010407c03c01c00c0041520a004c8258128091a2049022810c084e106082f81780b80580103841bc0dc06c0340183f00e004001e40e806803081780b005001c00838a04d024f982cfec1e7ee0f3f5079f9828fcc1d7e60e7f3072f9824fcc1b7e60d7f306af203501980c80628213f41820bdc105e82770417a0adfd05e82eef417609dbd05d82b70417a0bbf906082e704172099c105c82a7e41720b7b905b8266e416e0a9c105c82dfd01780b805902901294a095bd04adc8256e414b7a0b9ad05482967412a0859904a821674132095ab04d822eac11e08b9b047822f2c11a08bab046822e6c11a08b,0xd340cdd0c860c300bb30b5d0b060aaf0a4c09e8098408ed088a0826079c070506bc0680062a05e1054a0527051204fd04e804d304be04a90494047f046a04550440042b03e203c0039e037c035a0338031602f402d202b0028e026c024a0228020601bd01a80193017e016901540132011000ee00cc00aa00880066004400220000) else (0x7e83cc1e20dc05d81f3c419e0be05782a81230007f83cc1dc0be8083cc1820a404a0107cc1da0cc06082f63009802c010407001d00c8022000fc07083781b40d806a0340199b80b904e82681197407a02780f807603700f8074033e008003e81c40dc06803081780a004d01050010007102080f0070037016808003fe20e106082f81780b004cc700c204d020808003a0190064600700370100064028011003d801c0080030817809e0490100067b817c0b0057829811d2c02680ec06002f01680a403b00070837019e0c906282c0140091027c001820be05e02dc140040c105f02f0170081018e802c01400910460223f81e00ef075039819d0007883b01d00d0057c600c205701c00dc04001900a5801c008003081700ae05001047013807d02d80f007602000e80523c04f01f008003e01a00b5f010007d03a016c07803b00ed8010007d030813c09a04100fcf02700b803e01e00dc04001f00e806803200e8e02700f605b01e008003a0148e02700b803c010007402800bfd07d03e41b80c103e460130058010006402c0088002080f8078038016808003a01a00a00470416e04101bf103701b00c205e02c014008202d01058010006102e013c09a02000fdf01f808003e81d00c204d01e00b6000ed070836019a0c50500183401920c1054828012208e00876030415a0a904600b38a0cd064d7828812409104782138419a0b004e8244111e80c105d82dc148094ea05d02b01560a20455c0100071034013c092030017e803341600a9051028012409104700423807d03080f004001d00a0032e008003f81f40e205001800bc05b0007c83d81e80c905c01e2000fa06102f014007802000e80500197807c03b010007c03a01600a00323809c03e818407802000e80500197004001c40dc06802800c2c008003081780b80500106c030417009d04c822003100070830417c0bb05c0274081c20b804c825812808800c7883241700ad054822005100070830417c0bb05c02640811c01e008003a01a00a00330417009d04c8258110018,0x175b171216c9168c1642160615a2153114f5148513fb137d132712c3125f11ee11a5114110c3106c10230fda0f910f470ee30e7f0e0e0db70d530cef0c580bf40b900b470af00a660a3709bb095708e60882081f07d607b3076a072106d8068f062b05ae054a04d9048204050396032502ce0277022101bd0167011100ad00560000)))) else (if page < 18 then (if page < 16 then (0xb4c57fb4857daa80860420018009b80c104e82681331c04e017007803b010007c03a014f807982d80820398f02780bc03e01b808003e01a00cff03cc17c0b804b01f806de60e005f02e00c001f00c805e3009802480e004001900b0053cc15c0a80388104063e60be05c02dc14009d04c821fcc190048b604f02600bc05801f00dc04c02000f806401d3808003f817008203801b80c004001d00d0052d815009803c813c07c03801b80c005202000f8068032008f3068033c1900c506082c013a0910084001e60c105f02ec13c09102000ebcc13c09c04d822a000f1076034019e0af048c001fe0f3078838419fe60d006783141600a00488230021e60be05d827c13a03af305f02f017609e04e00ebcc1e00e906402a3cc1900c505d026c12208de106682f014009d04d0244039c507983c41a00c8058028013e0910460042e00f004001c40d806802780c2000ff07983c01bc0ce04f81fac00e004001fc0e206102c013c041e60b8050027c13a0990488234111f80f307002f014009d04d02500391c03e818408a03c010007400bf20f3074036016ff808003f81f40e8071036013c07803b00ff9832018a09d0488237e41e60e106402801320940488062000f907983801900c104e8103f41e60ec06e02f2e016e0af0548290122088fc07802000fa07403881b80c204d01e00c3f010007d03a01c40c205e02680f00417e04001fc0fa06e02f00f80770007f83841b80cf0668282000ff079833c1820af03f6282f014009d04d02140397e04001fc0fa07102780f807601fbc04701f00dc04001f00f207603901800b405601e00e004001d00d00500254004001c408203e01e00e00400118003e41e60d8060df00fe07d03d01e40b803cff07983c41bc0cf06081fa000ff07983c41820af03f7883341820ad05502440596007002000e206102f013404001da001f40e204101f00f00600290104001c20c105f02f0160099e106082f81700ad05481022007103080a40400110070023cc1a00cd06082c01320910470043cc1a00cd06082c015e09d0488043cc1700b7057825806de60bc05d82bc13403a,0x182c181417fc17bd1781171016d41663160d15aa154614fd149a147813e1134a128c120f119e1162110b10c1105110080fb20f760f200ebd0e320dce0d6a0cf90c890c190bb50b790aef0aa60a3609d20996094008b6083907d5077e072706d10660056d04fc04bf0468041203bb036502f40283022c01d601720102009200490000) else (if page < 17 then (0x11f03a00f007003201200523207401e00e006402400a5040e803c01c00c80480148e81d0078038019009002941045012805401a00700300178d0bee0b601b6342fb82b805d8c8bea0ae0175f82e782b00597e0b9e0a801465c31982e8075748b4e0a204f008803d740b4e0a20115ce2d28288045c10db20e006d01800b5c08dda0e00306dc35883581a805602a6da35783581a805602a6d836183580adb08d2e0d4067015009dac0d0e0ce0276ae34c833809d698afa09800c72e38183981c806603272c38b83980cdcb0e060e403270436d83680b5c08db20da02d6da35883500a9b08d320d402a6c034b83500a9ab8d0a0cc02657e2aa8248025cb41e00ea03801ab9783c00e1d58e5a0ea03572f07501aaaa022810800a0025540450218014006ed60f803c71419c040e28338181c50270103880bae200eb880b6e200dbb583f80fddac1f807ce086ddd60689d5c687d1065fd0c65dd0865bcbc637cb8635cb4633c6c5fbc685f9c645f7bf45d3bf05d1bec5cf,0xba50b4e0af70aa00a4909e509b30981094f091d08eb08b9086d083b080907bd078b073f06f306c106750643061105df05930561052f04fd04cb049904670435040303d10392036d033b031602d7029802730250022d020a01f401de01c801b2018d0168015001380120010800f000d800c000a80090007800600048003000180000) else (0x2200900278124060029010004401d2005001e00c004001d00d004401c0058e02700fa07202d0158076022010007c03a01200500180092e05701c40d603e01d80c005e00e9702f01700b005702b415208c04400f806002f016003b3c1740ae04f02700e4071030013c09804501d80c005e02d010007c03a0140095601b00bc03e01d80c005a02000f807402c00c8e027007802000e8068022005f305e02e01480949002800f006002000e80680280110070032760d0058027013009104700f007002000e80680320169e03f81f409e03e01d80bc05a02000f8077c419a0b005682a413bdc0d006682f81600af05102801240910470212aa021009e01f0078012500a803400c00520260047c83c41dc0ec06802c2e01600a9052023c10fdc0be05782a815208e0174f02000e4071034015009e04901d80c005e022010007c03401200700133c144092048823c109e60a504c8244114089bb05002741280910458073cc1b00be05c02dc132094043f9830417c0b805b827c1320418e02700b80410100074034019f30628270130095b803c01000710370140092041014f983a01700b005582a4114088043ff83cc1e20de05f4001fa0f307002ec13807cf306282b01500a5fe07983c417609d03f01f00994006002ec10004101d80823c04f02080dc04001f00d0067cc19e0be05c02dc13c0980278117cc1c00be05c027813006001b4601e60b604e02600b004101c00d8011e60be05c02dc13c09801b79831417c0b804f022809804501b007bf81e60be05c027813007e01b7983601820b805b027813a099f307483601780b8054828013a099eac7030798193e01e609802080e6f00f804001f40f207102c01240712805401240700300148098049f20f307882f01700ad0548266000ff079838017c09ef305702780fe04101ffc83cc1e20d805c5001800bb040010407803b0105c01e008003e81c40d005002080b7801be0da06b033813dd40da066032c115b40ba04f026c1150903901a80cc0640117202d01580a8022009002800c004ae81c80b405602a004ab2022009002800c004a3808802400a00300123a0da03d01780b805b025006afa07401e00e006402400a4b40e803c01c00c8048014,0x194618d51858179917281676157714e0147c144013b61304127a1231119a114e10f710ae1065100f0f2a0ee10e980e420ddf0d7c0d180cdc0c6b0bfb0bbf0b680b2c0ac90a720a0e099e093b08bd086707ea0787072406b40682064605d50571050e04c4047b043f03db036a032102e502a9025f01f001a6015c011200ae00570000))) else (if page < 19 then (0x7141fc0fc07c03cc1e00cf06082e815c0ac054020009e0370180053f81f00f306782b81580a804001f40e204f01d80dc06002f014ff03f01f00f307802e815c0ac05402000740370187983801ba0cc04e7983401920b0056828012208e04200438a0f3078033815007f03b01b009a03e01780a33807a02dfe03f81f40ec06e02780f806002f013007f901a80c8037017809c0440120050013f41e60e106e82a005a028006f982f017609f01780b40571c04e017007801f00e80500197407f03e81e40dc05e01f00ec070032016807c0290007e83cc1d80bcfc07983c017409e03e81e40e206e02e013c09a03e01800bc04d0107983bc1c20c10577141820b701bf101820bff806d03581a80ae03c00bb4b5f4e200cebe004ab80dc06c01f00f006e03001780b4054029f307001a80cc0640306ec34c83681ac0d4ae04001c40dc06802680f806002f013003ab810007103701b00a003e01800bc04c00e9601b007803001680a80191c04e013407802000e80680291006082e013a09a04c8258120030010006002200ebe02000fa07403601700797c09602000fa07a03880f006002d01547007802d0100074034005e204780bc04100f80680337809d04d026412208cdc05e02741320910467203001740b405602a01300380129701b807c030017808efc08003f81f40dc05e01d807fcc17c0bc05d82a80752e05701b806e03001780a403e00ef804c02000fa079038812407002000c80580110007d03c81c40dc05002480c003300079838017c09e03f0182b80dc03e01e00ec06002f016809001c00cae04001f40e206e02800f807603001780b401d3009003c8140092037018008003e019008803aaa021009e02f00780127813005e02c00f804001f00c805801c008afc110049024010804f02480c005a0200090038009f00a804001e40e805102481140600290125e00fa0790388124033fc0f207203881b80d006402f01500a003e01d80c0044012a803b01a007c03701900c0052026012005be015008003c81d80e806801c00a404c0240044e02000fa07402d80ec04001d00a5702a00d003e01d80e006002f01680a404c00ef106682f015a0aa04880b34019a0b0051028013209204882380215c0a804001fc0f207101f00dc06002f014803be016e0ae05402000f207403901c407603701780a404401f00b804801d1f07c02b815008003c81c80e203e01d80dc05e029011004802200ed005d02c015c0a8050024407c03c01d80c005e02d014809803400e,0x1c7f1ba61adb1a3719fb197e18e618c4183a17be175b170516a115fd15c014f514ab147b1458140213f713ec13d613be133412eb12ac12221198114110dd10380fe10f630f0c0eb50e6c0e230db40d6a0d060cbd0c4c0bb50b450aee0a6409cd093608ea086007b9072f06e50628059e05070497040003aa032d029601b100d80000) else (if page < 20 then (0x7f83cc1dc0de06081fbcc1740ac02080f7cc1d00c105802b811007102080c7f81e60f1070032418209d04882300e006e00e7983c015c0ac03801040639c08003881b80c205e027813408a030010007c01de60ae05601c4082031f3068830413a09104681fc0f806102f013c07c020a003cc1e00ae040010407c0380168083cc1e00ed06602b3cc15c0ac055822bcc19e0c906282c014009d0488212000fe07d03d01e40c205e02e00f00400198083cc1a00c9060825012208e020f030bf03cc10007f03e81900bc04f01d807efc0fe04001fc0fa07203701900bc05401f00dc044012e060f303f81bc0c802ff306602f01760a504f027011a08401d79833c1980c906282f01760b0050027012203afd079838018209e04e01f808203af305c02d81600ae054828013c099048823fcc1700b605802b81520a40478223cc1e20dc06703341820ad0488133cc182091030813804001f00ef9833c1820bf05c0250122041f306803241820a5050024411c084e2830417603b8083cc1980c103f01f0099e60cf06082fc12809104601072418a0b805802801320940488232000fd079838018209c8003e41e60e006082600f1e60cf0608264123a00b0050024411005e01f00ec04001f00e8053f81e60ce030817c03fc40798304123740afa0f304e00738283cfcc1e00ae05602a0063e60c10588246000fd07983c018a0bc05679830417c0ae05602a0074028f306082f815c0a801b00a25c0f3078030417e0ae038013c06002a014cb815c04f01f00c005e02a0134001f20f307803041517007801e40e206c0278104060029f807802d815007f03c81c40d804f01d80e006e03001480900330007982f815c071037813c05d7106802b01500a004882380d806801e00e006002d014c001e60bc05701c40da02e016f982f81700ae05602a006c02cf307802f81700ae05401c006dc5079830417c0bb05702b009f7381fc0f303f76b08083040f8078b9c0fc07981f3811abc1e77004001c40dc04f02680c005b2c07983c01980ba05702b00e003c01800b4053e008003e81e40e206c02780f007003201800a4048014ba05701f40dc03b01b80c005e02d0148052020f3078038419e0c105f02e81700ae05602a009e03b0180053cc17c0b805b82b8150036,0x19e3199a195e18ee18571801175d1714167015f215b6157a150a1480140f138212d01284120711701100107610060f960f330ed00e600e300dd90d760d060cbc0c650c290b920b490b190ada0ac20a790a4a09f30990093a08af084b0801079006c5066105af054b04e80485042103ef03b0037e035902f5025d01ac012200560000) else (0x1e60ec06e03141820bc05602a014409804a024411c0640278124078018f107603a01c20d006082c3cc1e00d005602a0140098048823810007d034013c09203c01c0063cc1c00c10488127c81c409e04902080f80780380178083cc1d80dc06082780f801ef305702b015608fd860f307001800be04f00ff983801780aa04d0180075900c105c822410c0848f04001e60f1070033c18209e03f018004001d00cc041e60cf06082fc1280918083cc19a0c1056026012208e0248107cc1e20ec074034019c0c105802bbcc1a00cd05c02c015c0a90500278132091d006082c01520990488233cc1a20c10488127cc1d80e006082a41180600167983b01c00dc06081f00c1e60e003881bc0c8060027fe83cc1d80dc06081f3cc1a20c506082780f804c00f5e028013a09a04602000c205802800e0040019004798314150091047813008a02800f79827c12208f0425d0079827803d7807c03cc1e009e04001f40b0049020807bcc182091030808003fe60d0066832018209e04e826c1234e09703380e406e02f01500a004f02480f805e01b00b8038014004a082b00fa061026810406002d0067141e60c105c02dc14c096f306082440f8061010007fcc1a00c9058028013a0910470212000f90798324182078e284001e60f106703241780ba05c02b80f807803701840bc04f01f00f006000e,0xf8d0ea80e520d7a0d3e0cc20c6c0c300bd70b810b380a930a3c09be094e08c4086e083207cf0779072306da067705d30563052704f5046a042103b102d80267021001ba014a01000000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1316 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<6422 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank) i else 0x8100010000022100011040112400000000010000082001000000001000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<6423 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<6423 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<6423 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<6423 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<6423 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<6423 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<6423 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<6423 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<6423 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<6423 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<6423 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<6423 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<6423 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<6423 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<6423 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<6423 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<6423 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<6423 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<6423 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<6423 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 36, refAt (1280+i.val)<6423 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1316) : refAt i<6423 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_10 : i<640
  · by_cases he0_5 : i<320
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
        · by_cases he3_4 : i<256
          · have h := seedPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · have h := seedPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
    · by_cases he5_7 : i<448
      · by_cases he5_6 : i<384
        · have h := seedPg5 ⟨i-320,by omega⟩
          rw [show 320+(i-320)=i by omega] at h
          exact h
        · have h := seedPg6 ⟨i-384,by omega⟩
          rw [show 384+(i-384)=i by omega] at h
          exact h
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
  · by_cases he10_15 : i<960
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
        · by_cases he13_14 : i<896
          · have h := seedPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
          · have h := seedPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
    · by_cases he15_18 : i<1152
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<6423, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1316) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<6423, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1316
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x60f85138183e1372060f825e8183e097e060f80a68183e0dae060f824e8183e1362060f823b8183e0daa060f83678183e0d8a060f83668183e0446060f82868183e0a32060f82698183e075a060f84a98183e142e060f84db8183e0f0e060f838f8183e05a6060f81688183e1006060f84658183e09de060f81598183e057a060f81e38183e1012060f836f8183e1182060f84078183e0ce2060f840a8183e1032060f84c68183e1152060f82f08183e0c1e07cb834f81f2e0d5e07cb83e681f2e061e07cb818681f2e070a07cb81fd820ba0c1f04a90307c12740c1f06c10307c1afc0c1f06ad0307c20c40c1f01af0307c0f9c0c1f04190307c10440c1f03fb0307c0e6c105d022385208088e0646022385138088e093a022384dc8088e097e022384d88088e08ee0223835f8088e0d8e0223835c8088e0f6e022381698088e0eae022383338088e0d7a0223850b8088e141e07ca80ffc290403ff032300ffc289c03ff049d00ffc26e403ff04bf00ffc26c403ff06bf00ffc1b1c03ff048300ffc07fc044704810111c1ae4044707b70111c1d5c044706670111c1af404470a0f03e5407fe090601ff8520807fe064601ff8513807fe137201ff836b807fe097e01ff825e807fe136201ff823b807fe0d8a01ff8366807fe0c1e01ff8096807fe026201ff8092807fe026a01ff8042807fe00fe01ff828c807fe09de01ff81d6807fe0d5601ff84df807fe121201ff828d807fe0e5201ff8289807fe145601ff8287807fe10a601ff8247807fe0d6e01ff815e807fe0eae01ff8237807fe0cde01ff836f807fe0d1201ff83c9807fe068e01ff828f807fe090e01ff80ff8088e0e42022381118027210a709b90429c12f410a704bf0429c053410a704d30429c254c10a709b70429c200c10a708090429c203c10a708150429c206410a7098d0429c22a410a705e10429c26c410a70a270429c1b5c10a705190429c13bc10a706ab0429c290410a703230429c1b1410a703ad0429c1b3410a704770429c242410a707290429c28ac10a7050f0429c144c10a704750429c127410a705110429c214c1233069b048cc1abc12330385048cc1ed412330517048cc20c412330201048cc243412330097048cc26040a29085384dc8214e1482085384df8214e0a36085384d88214e144e0853823b8214e0dae0853828c8214e0646085383628214e0d9a085384848214e08ea0853825e8214e097e085381d68214e0e5208538429824660d5609198515824660a1e09198288824660bf20919846082466029a091982698246612a6091984db8246610060919840482466101e0919840a824661032091984c6824661152091982f082466093a0919836a824660d9e09198364824660d8e0919834f824660f1a0919849482466078a091981e38246607da091983ab82466103e091982378246605c6091983cd82466106209198100824660cb60919821182466013a0919848c8290e145a0a4381118290e112e051e8494c143c125305130494c12a4125306c30494c1b04125304150494c1044125304a70494c0f8c125304010494c20c4125303710494c0ddc125302010494c145c125305150494c025c1219085382888214e097a0853825f8214e029a085382698214e12a6085384db8214e1006085384048214e101e0853840a8214e1032085384c68214e1152085382f08214e0a26085382348214e08b2085382308214e071e0853828f8214e10420853840f8214e132a085380ca8214e041a085384918145a0c1f0a410307c0c8c0c1f04a90307c289c0c1f09b90307c12f40c1f04bf0307c05340c1f049d0307c26c40c1f04770307c1b040c1f06c50307c1b240c1f06bf0307c1b1c0c1f06cd0307c20ac0c1f082f0307c26fc0c1f07d50307c19ac0c1f06bd0307c235c0c1f03c90307c0af40c1f03c70307c1c7c0c1f04d10307c01ec0c1f04d30307c14440c1f050f0307c254c0c1f09b70307c200c0c1f08090307c203c0c1f08150307c20640c1f098d0307c22a40c1f05e10307c13cc0c1f06950307c1ab40c1f07b10307c20c40c1f081f0307c06bc0c1f02010307c0f9c0c1f04230307c10640c1f04110307c29140c1f03f90307c147c0c1f08210307c06540c1f00df0307c12ec0c1f020d0494413ce137204f3825e813ce097e04f380a6813ce09a604f384a9813ce136e04f38401813ce101204f38407813ce102a04f3840c813ce131a04f38454813ce0bc204f38520813ce064604f3823b813ce144e04f384d8813ce105e04f383ea813ce093a04f38363813ce0d7e04f38335813ce0d7a04f3815e813ce0a2204f38366813ce0d8a04f3846b813ce0e3e04f38287813ce0bf204f38268813ce0c3604f38168813ce056604f3836f813ce0ce604f38338813ce118204f381e3813ce137e04f38465813ce105604f38241813ce0d9604f38477813ce141204f3835d813ce0d5e04f3828a813ce103e04f3828b813ce0e4604f3808d813ce069a04f38234813ce08b204f38233813ce0a3e04f38410813ce106204f3806f813ce040e09a08268c289c09a30a410268c0c8c09a309b10268c11dc09a309b90268c20bc09a306c50268c1b3409a304bf0268c1f5409a3066b0268c235c09a302d10268c127409a306c70268c1afc09a306bd0268c0acc09a306df0268c19cc09a306710268c1c7c09a303c70268c0af409a303c90268c26fc09a308cb0268c20ac09a304830268c12f409a3014d0268c1b2c09a304ef0268c134409e704f30307c13dc0c1f04f50307c254c0c1f062b0307c214c0c1f08670307c200c0c1f08090307c203c0c1f08150307c20640c1f098d0307c22a40c1f05e10307c291c0c1f06950307c1aec0c1f06af0307c28240c1f081f0307c13f40c1f07230307c13ec0c1f011b0307c183c1487034d0521c12ec148704690521c119c148705050521c290c149301fb041840d360952034d820a80d360f4e034d81cf80d360796034d81c080d360922034c8523c26e4148f04bd0523c12fc148f014d0523c1b34148d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x32303dac19ac0f6b06bd03dac1f2c0f6b052b03dac1abc0f6b053103dac1a6c0f6b069503dac183c0f6b06d703dac12f40f6b047703dac1b140f6b06cd03dac0b4c0f6b07d503dac11d40f6b072903dac20bc0f6b052d03dac04b40f6b013103dac04940f6b038503dac023c0f6b04f103dac28a40f6b07b503e6c28640f9b053b03e6c08040f9b090d03e6c025c0f9b09810297419ae0cd607cd833381d5a0f9706af03e5c29040f97032303e5c289c0f97049d03e5c26e40f9704bf03e5c12f40f9709b103e5c11dc0f9706c503e5c1b340f9703ad03e5c285c0f9702d303e5c0b440f9702b303e5c1f340f9706df03e5c19c40f97030f03e5c0c340f97038503e5c0fec105d060f85208183e0646) (ReplayFast.packedGroup 2 0x48cc17e4123304bb048cc11a412330467048cc14e41233053b048cc037c1233020704c341f360d8a07cd836681f3611ae07cd816581f360cee07cd841781f36011e07cd8384813c20f6b06b703dac07fc0f6b049d03dac1b1c0f6b06bf03dac26e40f6b04bf03dac26c40f6b0a2703dac29040f6b))))
def a0 : List (Nat × Nat) := [(255,0x1e60c1048812404201f), (273,0x1e60c104e824409201c), (422,0x4001c20dc068033c19a0c105d02e016c0b0055029814009e047013c08003e), (616,0x798304138091024810003e018), (633,0xf306082e0138091024810003e01c), (775,0x1e60c1048812403c01c), (821,0x1a00c50580280122085), (986,0x3cc1820bd0488230092021), (997,0x7983341820bd04f824409201e), (998,0x38a0f307082e013c094048823c11a087042008403c01d), (1065,0x1e60c10560278138091040012408203e01c00c0038018), (1164,0x2020f3070830413c07d02780f007003201680a403c014), (1315,0x3cc1d80dc06082f01580a804c025012208e0278124078018)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9b100ecc289c03b30a4100ecc0c8c03b3066b00ecc1af403b3047700ecc1b1403b306cd00ecc1ca403b302d300ecc0f1c03b3071f00ecc1ba403b3078700ecc12a403b306c100ecc104403b307d900ecc128c03b309a501f3404b60252012d824e804b60d8e012d835f804b61372012d825f804b61362012d8513804b61482012d8191804b60cd6012d835e804b608ee012d8362804b60d9a012d8394804b605a6012d81e3804b6057a012d838f804b60f0e012d8254804b60d86012d8360804b6105e012d8517804b6082a012d8208804b6094e012d8251804b60802012d81f3804b60972012d83ca8269202530a270094c2904025303230094c26c4025304770094c1b14025309b90094c12fc0253066b0094c1b34025307290094c0b440253049d0094c1b1c025306bf0094c1af4025302d30094c0acc025306df0094c19c40253071f0094c0af4025308c10094c1e14025307870094c232c025306e90094c1b2c025306c90094c120c025307cb0094c0de4025308ef0094c0c24025308e50094c1ab4025303fb0094c0ff4025307550094c11a4025307530094c12ac084500d1824e803460d8e00d1835f80346137200d1825f80346136200d1851380346148200d18191803460cd600d1835e8034608ee00d18362803460d9a00d180ff8034601a20129850b804a605a601298168804a60566012981e0804a6078e0129836f804a60ce20129833a804a60252012d81fd804b6024a012d81bc80c220253049d0094c1b1c025306bf0094c26e4025304bf0094c26c402530a270094c2904025303230094c19ac025306bd0094c11dc025300d10094c285c025302d30094c0f1c025302bd0094c07fc0253060f0094c1204025307870094c232c025306cd0094c1b140253071f0094c1ba40253034d0094c20bc0253008f0094c1404025301290523404960952012581fd80496079e012584b08105201a3034d0068c07fc01a3060f0068c127401a306c70068c1afc01a309b90068c12fc01a309b10068c289c01a30a410068c0c8c01a3066b0068c1af401a304bd0068c052c01a3014d0068c1b5c01a304770068c1b1401a306cd0068c285401a308030068c202401a3080f0068c205401a308190068c263401a308a90068c178401a3039f0068c04b401a301310068c049401a301350068c023c01a304f10068c1aac01a309bf0068c242401a305350068c11d401a307290068c14b401a30a2b0068c286401a303f90068c0e3c01a301d90068c14bc01a300970068c09bc01a303710068c14c401a307690068c17e401a300ab0068c228c01a300d104d341da613620769851381da608ee0769824e81da60d8e0769835f81da613720769825f81da614820769819181da60cd60769835e81da60d8a0769836681da603fe0769830781da6073e0769804781da609e20769848481da60e52076981a681da6097a076980a681da6142a0769840181da610120769840781da6102a0769840c81da6131a0769845481da60bc20769809881da6024a0769809a81da608ea0769835581da614560769836b81da61432076981fc81da60296076984df81da6071e076980ec81da60a5e0769829681da6012e0769813781da606e20769819c81da60a6a0769829581da6057a076981a181da60f260769825681da60a72076980ca81da604220948819cc1b2c067306cd019cc123406730689019c409be0a5a026f829a809be142a026f8401809be1012026f8407809be102a026f840c809be131a026f8454809be0bc2026f826a809be0a4e026f8254809be0d86026f8360809be0966026f8410809be042e026f80ea809be0192026f8200809be04de0769820a81da613c2076981f6814f203b309b900ecc12f403b304bf00ecc1b5c03b309b100ecc289c03b3047700ecc127403b306c700ecc1afc03b30a4100ecc0c8c03b3066b00ecc1af403b306c500ecc1b3403b3090900ecc1aac03b3072900ecc28ac03b30a1900ecc14b403b309bf00ecc14d403b3014d00ecc285403b3080300ecc202403b3080f00ecc205403b3081900ecc263403b308a900ecc178403b304a900ecc052c03b306c300ecc1b0403b3037700ecc0db403b3082100ecc14c403b3021700ecc075403b3040100ecc104c03b3041500ecc0f1403b303e300ecc285403b3080300ecc202403b3080f00ecc205403b3081900ecc075403b304d500ecc149c03b3049d00ecc12cc03b306c900ecc1b1c03b3053b00ecc080403b3042300ecc291403b3053900ecc0654122901d584da807560d8601d58360807560d7e01d580ea8076603b2076984258217207f3052d01fcc1aac07f303a901fcc1da407f3045901fcc119c07f3053901fcc208407f3053b01fcc241c07f30981029740e7e069a039f80ff80e7e0c1e039f824080e7e093a039f836380e7e0d7e039f84dc80e7e097e039f84d880e7e144e039f852080e7e0646039f833580e7e0d7a039f825480e7e08ee039f836080e7e0d8a039f836480e7e0d9a039f841580e7e105e039f84df80e7e0faa039f846b80e7e09e2039f846580e7e0792039f815e80e7e078e039f838f80e7e0bde039f846080e7e0a56039f83d880e7e0a52039f847780e7e0d5a039f835080e7e0a76039f829780e7e035e039f810080e7e07ce039f821180e7e0832039f820880e7e148a039f81fc80e7e0796039f825d80e7e1462039f829c80e7e11ca039f84ca80e7e01be097e81a6c07fc069b060f01a6c1274069b06c701a6c1afc069b09b901a6c12fc069b09b101a6c289c069b0a4101a6c0c8c069b066b01a6c1af4069b047701a6c1b2c069b06c501a6c1b34069b069501a6c1a6c069b049701a6c1aec069b06af01a6c1adc069b07cb01a6c14f4069b053101a6c14ac069b07b501a6c0acc069b03c701a6c1b7c069b072301a6c1f34069b078701a6c1c7c069b02d101a6c13c4069b052901a6c19c4069b067301a6c023c069b05ef01a6c186c069b0a0901a6c20ac069b082f01a6c14bc069b05fb01a6c2464069b039f01a6c12640699) (ReplayFast.packedGroup 4 0x3b300d100ecc04a403b309bf00ecc289c03b30a4100ecc0c8c03b309b100ecc11dc03b309b900ecc12fc03b3066b00ecc1b1403b306cd00ecc235c03b302d100ecc11bc03b3049d00ecc1b1c03b306bf00ecc1af403b307d500ecc0f1c03b303c100ecc0acc03b306df00ecc19d403b3012500ecc12ec03b3046900ecc118403b3046700ecc125403b306a100ecc04b403b3096100ecc0f3c03b304a700ecc0af403b307df00ecc232c03b30a3100ecc28bc03b3082b00ecc265403b3071f00ecc26cc03b3045900ecc12a403b306d700ecc12f403b304b300ecc134403b3011900ecc137403b3051500ecc166c03b3056f00ecc164c03b305ef047a40466004e011984d980466006a011984bd8046612fe0119808c807660bde01d9848e80766035e05208096c1b0c025b06c10096c1afc025b052d0096c163c025b04f90096c162c025b095b0096c1604025b00350495404a6093a01298363804a60d7e012984dc804a6097e012984d8804a6144e01298520804a6064601298335804a60d7a0129823b804a60d9601298362804a60d9a01298248804a60e52012983c2804a60f0e01298169804a605a201298465804a605660129815e804a60dbe01298339804a60252012d80968076603b201ff8518807fe069e01ff8391807fe0d5e01ff84e581f4203b3012d00ecc127403b306c700ecc1afc03b309b900ecc12fc03b3))
def a1 : List (Nat × Nat) := [(104,0xf30608244092021), (140,0x1c507f03f01f00f3078033c1820ba05702b015009e04e026010005e027812406e02f010007c032008), (146,0x7983841b80d0067832818c0c1057028013e08e), (148,0xf306082bc122049), (150,0x1f80f807983c016c0ae04f026010004901c00b8040008), (234,0xd5e0f303f817c0a804f), (236,0x8083cc19e0c105c824409201f), (412,0xf305d02b815608f)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x753803681d4e09460753806781d4e0fca0753847c825ba0e7b04bb039ec10dc0e7b077b039ec0df40e7b0127039ec04ac0e7b05c1039ec174c0e7b058b039ec14e40e7b0289039ec009c0e7b05d1039ec19d40e7b04a303cd410de0d9604378364810de095e0436833ac14e40ceb054f033ac139c0ceb05c1033ac12e40ceb06d3033ac1b440ceb04b3033ac1dec0ceb0451033ac0dc40ceb0377033ac129c0ceb05a9033ac166c0ceb05fb033ac00d40ceb07e5033ac1b940ceb091d033ac01b40ceb096f033ac05640ceb015d033ac06240ceb021300c0413ce097604f38417813ce024a04f38096813ce086a04f382e9813ce04f605d4821ac0a34086b028102ed40f2e0a7203cb82e080f2e0ba603cb82bc80f2e0a3e03cb82c580f2e0baa03cb8474816a2078309b101e0c26e40783049d01e0c289c07830a4101e0c0c8c0783011901e0c04a40783012501e0c04b4078306c701e0c1afc078304bf01e0c19ac078306bd01e0c12a40783047701e0c1b0c078306c101e0c1b14078306cd01e0c10540783041101e0c129c078304a301e0c1004078303e701e0c285c0783071f04d2409be0cd6026f8254809be08ee026f8361809be0d82026f81e2809be0dd2026f820a809be142e026f825381002025b06c70096c1afc025b04bf0096c19ac025b06bd0096c12a4025b04770096c1b0c025b06c10096c12c4025b043d0096c0f14025b03c90096c1054025b07c90096c129c080101258365804960d9201258257810d202330129008cc03440233049d008cc1b1c023306bf008cc26e4023304bf008cc26c402330a27008cc290402330323008cc19ac023306bd008cc12a402330477008cc1b54023306cf008cc1b04023306c5008cc1b34023309bf008cc1f7c023307d5008cc235c023308cb008cc11cc023303c9008cc0acc023303c1008cc0af4023303c7008cc1c7c023302d1008cc1b7c023308c1008cc19c402330673008cc19d402330125008cc0464025b07a70096c1054025b04110096c129c025b04a30096c0f9c025b06ad0096c2694025b069f0096c2824025b08df0096c125c025b06bb0096c1abc025b04af0096c0f2c025b082b0096c273c025b012d0137c07fc04df039f0137c0f3c04df026f0279c0fe409e704d10279c09ec09e705250279c15ac09e708af0279c16bc09e7057f0279c17bc130904d1829e813460a4604d182cf813460b5a04d1801a813460bde071481fcc142407f3027b028540f3e0c1a03cf830b813ea073f00d701cfc03540aad026f8094809be144e026f8520809be0646026f824e809be0d8e026f835f809be1372026f825f809be1362026f8335809be0d7a026f823b809be0faa026f81e3809be0d8a026f8366809be11ae026f81e0809be05a2026f8159809be0dbe026f833a809be024a026f808c809be0f4e026f8254809be082a026f8360809be137e026f8208809be0946026f81f3809be0792026f838f809be134a026f846f809be0796026f8415809be01a2026f815e809be094e026f8338809be0ce6026f8356809be1412026f83ef809be1196026f8367809be0daa026f8460809be0d3e026f824b809be0d76026f8357809be095e026f8096809be03fe026f8368809be096a026f8221809be0956026f8237809be0272026f809e809be0286026f845a809be04de039f81a680e7e09ea039f804b82382069b0035039e409be1372026f824e809be0d8e026f835f809be097e026f84d8809be144e026f8520809be0646026f8335809be0d7a026f823b809be0faa026f81e3809be0952026f808c809be082a026f8360809be137e026f8208809be0946026f81f3809be0792026f8366809be0d8a026f846b809be0e3e026f84d2809be11be026f81e5809be1056026f81e0809be0252026f8168809be0566026f836f809be0cea026f8092809be08de026f8307809be0eea04f080ffc227403ff0113029f40766027a01d980a180766008601d9830380272025b052d0096c163c025b04f90096c1564025b05810096c1644025b056d0096c160c025b02470096c185c025b00dd0096c043c025b027b037140466144e011985208046606460119824e804660d8e0119835f8046613720119825f80466136201198335804660d7a0119823b804660faa011981e3804660d8a011983668046611ae011981e0804660252011981688046605660119836f804660cea01198092804660ce6011983388046608de0119838f804660fbe011984df80466119601198068804660daa01198368804660976011982348046608c201198233804661462011980ec8046606c20119808c804b609f2012d82ac804b60c36012c808cc289c02330a41008cc0c8c023309b1008cc11dc023309b9008cc12fc0233066b008cc1b14023306cd008cc235c023302d1008cc1274023306c7008cc1afc023306bd008cc1f54023302b3008cc1b7c02330673008cc1b44023307df008cc26fc023308cb008cc28c4023306d5008cc19c4023301d9008cc0d84023303c1008cc19d402330129008cc2584023303cf008cc129c023302bd008cc28bc0233082b008cc26540233071f008cc11a4023309b3008cc119c02330461008cc1164023304bb008cc0f1c02330125008cc11bc023303c9008cc0344023301ff008cc1344023304f3008cc046404df05ef0137c260c0b2501ff84d9807fe0a5201ff851e807fe0a7201ff8298807fe12fa052e80ecc04a403b3049d00ecc1b1c03b306bf00ecc26e403b304bf00ecc26c403b30a2700ecc290403b3032300ecc19ac03b306bd00ecc11dc03b307d500ecc0af403b307df00ecc26fc03b308cb00ecc28c403b306c500ecc1b3403b308d700ecc28bc03b3082b00ecc265403b3071f00ecc11a403b309b300ecc119c03b3046100ecc116403b304bb00ecc0f1c03b303c100ecc0b4403b302b300ecc1b7c03b3067500ecc049403b3046f00ecc0f2403b300d100ecc125403b306a100ecc04b403b301d900ffc14a403ff0a3d00ffc14e403ff053100ffc25f40a5d) (ReplayFast.packedGroup 3 0x769829481da60a560769829881da60a5e0769829681d4e012e090c839ec24740e7b0035039ec14540e7b0593039ec17bc137906e9833780aa20aa704b102a9c1b1c0aa706bf02a9c19ac0aa706bd02a9c12a40aa7047702a9c1b040aa7043b02a9c10f40aa703c902a9c1ba40aa7073102a9c1d5c0aa704a302a9c11bc0aa7066f02a9c0f9c0aa7041d0154413ae097204eb8099813ae024e04eb8095813ae097604eb8369813ae0da204eb8259813ae086e04eb83bd813ae08a204eb81be813ae06e204eb81bb813ae094e04eb839e813ae051a04eb8148813ae0a7a04eb82e2813ae0b1e04eb82a9813ae09d6075382d681d4e0b3e075382eb81d4e004e075382fd81d4e006a075383cd81d4e0dca))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x73d808c81cf6105e073d809981cf6024e073d809781cf60976073d809481cf601a2073d824e81cf60d8e073d835f81cf60d7a073d825481cf60d8a073d836681cf60dd2073d83ab81cf60e4e073d815981cf6057a073d81e381cf61196073d836f81cf61182073d820a81cf60cee073d833c81cf611de073d825381cf61412073d835781cf60e7a) (ReplayFast.packedGroup 1 0x1cf61362073d84dc81cf6097e073d851381cf61482073d819181cf60cd6073d850b81cf608ea))))
def a2 : List (Nat × Nat) := [(140,0xf30678304122049), (146,0xfe07983bc19c0ae), (150,0x1c508003f81e60f107703841a00ce06402c0140091), (236,0x50415009803401600700300148080032008), (255,0x3f81e60ae04f010407e02f), (311,0x8003f81e60ed070834019c0cd06282c0140091), (422,0x8c02600b0037010007c032008), (463,0x1e60ac054010406202f), (480,0x8003f81e60dc0608260122049), (485,0xfe07e03cc1e00ce05d02b815809e04e01c007c020), (487,0xf305b0260082039), (508,0x3f81f80f304c0204082018), (538,0x1fc0fc07982040e2041), (539,0xf307803bc19c0ae), (616,0x7e03cc1740b604f02700f805e01f008003200c), (629,0x7f83f01e60f0067030415c09804081900920450208080032004), (633,0x1c507f03f01e60e106803381900b00570280122081), (681,0x8003cc1e20ee07083401900c50580280130091), (826,0x10007f83cc1e00ee067030413c09803801900b004902280f807802f010006401c004), (884,0x3201500980478224108008), (926,0xf306082e0150098048823c10206802c0124032008), (937,0x5702a00d003e01d80e006e03001780b405200e)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2a9808c80aa60a0202a9809480aa609f202a9809780aa6137202a9841780aa601a202a9824e80aa60d8e02a9835f80aa6097e02a984d880aa6144e02a9852080aa6064602a9833580aa60d7a02a9825480aa60dae02a9836880aa60d9e02a9836080aa607da02a9828480aa60c5202a98154813ae082a04eb8208813ae078204eb8253813ae07fa04eb8251813ae09e204eb81f3813ae022604eb8013813ae096a04eb8356813ae088604eb8255813ae09d6066f82a9819be083a066f84e9819be0896066f827a819be073e066f81d4819be132a066f830a819be0d72066f827e819be0272066f8429819be009e066f80a0801ba09d705010275c13e409d704370275c141409d7077b0275c036c09d707210275c0ddc09d702290275c0f3c027102a9852080aa6093a02a9836380aa60d7e02a984dc80aa6097e02a984d880aa6144e02a9819180aa60cd602a9835e80aa607da02a9828480aa6023202a9828080aa6025202a9827c80aa6025e02a9841780aa608ee02a9836a80aa60da602a9836280aa60d9a02a981e280aa6078e02a9816980aa60eae02a9823a80aa6142e02a9823780aa60cde02a9827880aa60dd202a9836f80aa6022602a9834380aa60d1202a98154813ae0a0a04eb806d813ae042204eb80ca813ae09d606718491819c609fa0671835780d9209d7072d027b40aa6137202a9808c80aa6105e02a9809480aa609f202a984d880aa6097e02a9851380aa6148202a9819180aa60cd602a9823b80aa6093a02a9836380aa60d7e02a9835e80aa6078e02a9816980aa6142e02a9827880aa6022602a983ab80aa60cde02a9851a80aa608de02a9837480aa608ea02a981f780aa609de02a9846580aa6078a02a9806880aa60da602a9836880aa60aa602a9851680aa6095e02a9809280aa6065e02a9825c80aa611de02a9835780aa60d6e02a981c280aa609fa02a9827b80aa6089e02a9802780aa601aa02a9805580aa6094e02a9803780aa6019e00ca8097c26e4025f01190097c20bc025f049d0097c1b1c025f06bf0097c12fc025f09b10097c289c025f0a410097c0c8c025f066b0097c1af4025f04770097c1b44025f06cf0097c12ec025f03ed0097c0aa4025f05090097c0a34025f02890097c1414025f05070097c1ab4025f04430097c1074025f012f0275c0f1c09d702d30275c1d5c09d7046f0374404be1482012f824e804be0d8e012f835f804be1372012f825f804be1362012f8513804be0646012f8335804be0d7a012f825d804be07da012f8154804be0d9e012f8368804be0232012f8417804be0a12012f8144804be0a0e012f8356804be0886012f8146804be0a0a012f820e804be09ea012f8255804be0aa6012f8280804be0252012f827c804be09e6012f8099804be024e012f8097813ae095204eb836b813ae082a04eb84e9813ae07fa04eb8225813ae132a04eb827b813ae09e204eb827e813ae004e04eb83a9813ae130204fa81f6c1b4c07db06cf01f6c12dc07db06bb01f6c0fb4088902a984dc80aa6023202a9841780aa6025602a9825d80aa6025202a9806880aa6093a02a9836380aa60d7e02a9825f80aa6136202a9851380aa6148202a9819180aa60cd602a9835e80aa6095202a9825e80aa6029e02a980a680aa608ee02a9836480aa609e602a9827580aa60aa602a9825780aa6055206718251819c602ae067180ad819c602be067180d7819c60822067183cd819c60e6206718209819c60b8606718252819c6078e067181f7819c6145a06718253819c607fa06718225819c605a606718290819c6084606718307819c608ea067182f7819c60d52067180c0819c60752067180c3819c60d5e067183fb816aa055309b90154c12f4055304bf0154c05340553014f0154c0344055301290154c04640553082f0154c26c40553049d0154c289c05530a410154c0c8c055304f30154c13ac055301270154c12ec055306c70154c1afc0553066b0154c1af4055304a90154c11dc055306c10154c1b24055302a90338c0f9c0ce304110338c1cc40ce304130338c0f1c0ce30a2d0338c129c0ce303fd0338c0b4c0ce307570338c12ac0ce304750338c11bc0ce3066f0338c108c0ce30a350338c0cac0ce3060f0338c24740ce3047b0338c00d40ce30a090338c167c0ce3028902ce4183e0a7a060f8144814ea055309b10154c26e4055304bf0154c127405530a270154c2904055303230154c12ec055304bd0154c05340553014f0154c0344055301290154c04640553082f0154c13cc055304eb0154c154c055304af0154c04cc055301270154c04bc0553012b0154c1b1c055306bf0154c19ac055306bd0154c12a4055304770154c1b44055306cf0154c12d4055306ad0154c110c0553041d0154c12ac055307270154c0b4c055302d10154c11cc055307b70154c0af4055303c70154c11bc055302a90307c232c0c1f08c10307c10540c1f06710307c19cc0c1f08ef0307c129c0c1f03fd0307c112c0c1f0a090307c1abc0c1f04d10307c1cf40c1f060f03b4c14a40ed3052b03b4c14b40ed3053103b4c14bc0ed305ef04c241cf60e7a076983b481e160a1e078584d581e160bde0785801a81c520ed3076903c2c1e140f0f034d03c3c01dc0f0f00a703c3c1fcc0f0f009d03c3c013c0f0f05f9028841e160b2e07858013816020ed3091d03b4c00d40ed3058103b4c26640ed305f9049241cf60b4a073d82c181cf60b26073d82ae81cf6004e073d804b81f920e4f06cf0393c1b440e4f04bb0393c12d40e4f06ad0393c110c0e4f04ab0393c26e40e4f04bd0393c12fc0e4f014d0393c053c0e4f00d10393c04a40e4f01190393c20bc0e4f09b10393c12740e4f0a270393c29040e4f03230393c13cc0e4f04eb0393c10740e4f05530393c049c0e4f06c70393c1afc0e4f066b0393c1af40e4f04a90393c1b5c0e4f073d0393c11bc0e4f000f0393c1d5c0e4f072703b4c143c0ed30a1903b4c0af40ed303c703b4c17bc0ed3041503b4c129c0ed3044b03b4c26f41359) (ReplayFast.packedGroup 3 0x6170337c04bc0cdf01290337c03440cdf049d0337c1b1c0cdf06bf0337c12fc0cdf09b10337c289c0cdf03230337c19ac0cdf06bd0337c11dc0cdf06d50337c1b3c0cdf06c30337c1b040cdf06c50337c1b340cdf01af0337c28fc0cdf03e70337c17540cdf04eb0337c1c7c0cdf0a170337c14e40cdf01dd0337c10040cdf06db0337c0fbc0cdf08cb0337c1a7c0cdf06930337c2654079504eb80d7813ae0c2e04eb82b2813ae001e04eb806b813ae040204eb80ec804e2055309b90154c04640553082f0154c04a4055300d10154c2904055304f90154c1404055302a90275c11a409d704590275c118409d704670275c141409d7050b0275c142409d708a70275c141c09d701150275c18a4147d))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x66f8335819be0d7a066f822c819be08ce066f8337819c60bb2067182e8819c6042e0671806d819c6032a0671809c819c604520671810d819c611920671838d819c6095a067182b3819c60af60671815e81cb20cdf09b90337c04640cdf082f0337c0e540cdf039b0337c0e3c0cdf0a410337c119c0cdf04590337c18a40cdf04b70337c0aa40cdf) (ReplayFast.packedGroup 1 0x66f84dc819be0232066f8417819be0c52066f8154819be0c2e066f8097819be01a2066f824e819be0d8e066f835f819be097e066f84d8819be144e066f8520819be0646))))
def a3 : List (Nat × Nat) := [(151,0x1e60c104c0244102049), (340,0x1e60c104c0244092018), (502,0x2000fd079838419a0c1), (629,0x1e60f00540260100079038012408203e01e00bc040019), (775,0x3f01f00f304f020408201e), (823,0x4041e60f0060826012207d027812407c02f)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15d808c805760b8a015d8417805760c2e015d80978057601a2015d80fd80576147e015d82758057207db046101f6418960a3e0625828d81896147e05208275c1aa409d709b90275c046409d7082f0275c12fc09d706d50275c1b3c09d704970275c189409d706270275c088c09d705110275c232c09d70693034f4057e02b2015f84dc8057e0232015f84178057e0552015f830b8057e025e015f80688057e093a015f83638057e0d7e015f825f8057e1362015f85138057e1482015f81918057e0cd6015f835e8057e0da2015f83678057e096a015f83568057e08ce015f83cd8057e0886015f81f68057e0946015f82558057e0b8a015f80ae8057e083a015f82e98057e01b6015f83908057e0452015f809c8057e0c4e015f81118148a02bb061700aec19ac02bb049d00aec061c02bb056900aec1edc02bb000f00aec035c02bb052300aec076402bb0627009c4056613720159808c80566105e01598154805660c2e015980978056601a20159824e805660d8e0159835f80566097e015984d880566144e0159852080566064601598335805660d7a0159825480566097a0159823b805660da201598367805660d82015983148056609d601598234805660aa601598257805660cde015980ab8056602be015981f380566096a015983568056608860159825580566083a015980c3805660f6e0159815e80566078e015981cf80566082a0159809c80566094e015980c580566065e015982378056602b2015d80ae819c605a20671823a80602065f013d0197c185c065f01d90197c1dd40a1d0187823b8061e05a6018783ab8061e08de06e880afc26e402bf011900afc20bc02bf062900afc13ac02bf066f00afc055c02bf012900afc26c402bf04bf00afc127402bf0a2700afc290402bf032300afc11a402bf055300afc049402bf04b100afc0aa402bf061700afc04bc02bf00d100afc1b1c02bf06bf00afc19ac02bf06bd00afc12a402bf06c900afc104402bf079b00afc1cc402bf041300afc129402bf03c700afc0fbc02bf043900afc0ff402bf075700afc232c02bf04ab00afc108c02bf046f00afc0cbc02bf06a900afc23bc02bf06af00afc1adc02bf015f00c3c196c030f023700c3c090c030f023f00c3c04e4030f077500c3c03540a21015f830b8057e0a42015f829d8057e0b56015f82f78057e0eea015f803481fda02af012900abc046402af09b100abc26e402af04bf00abc127402af0a2700abc290402af032300abc11a402af055300abc049402af04af00abc12c402af02a900abc034402af06c700abc1afc02af066b00abc1af402af04a900abc12f402af047700abc1b2402af04a300abc055c02bf015b00afc057c030f01af00c3c1044030f079b00c3c1cc4030f041300c3c1294030f03c700c3c0fbc030f043900c3c129c030f03fd00c3c0b4c030f075700c3c232c030f052100c3c108c030f053b00c3c11d4030f032f00c3c17bc030f06a900c3c0604030f08ef00c3c061c0ce306af0338c1fdc0b55066f8520819be09d6066f8234819be0552066f808c819be0cde06718251819c6035e067183cd8170a0cdf09b90337c12f40cdf04bf0337c05340cdf01190337c152c0cdf06cd0337c138c0cdf09530337c1ff40cdf08650337c20040cdf08070337c20340cdf08130337c17740cdf08550337c26340cdf08a90337c17840cdf0a410337c13ac0cdf04690337c12c40cdf082f0337c18a40cdf02a90337c185c0cdf012f0337c03440cdf049d0337c1b1c0cdf06bf0337c26c40cdf0a270337c0c8c0cdf066b0337c1af40cdf04a90337c1b040cdf06710337c20c40cdf03e70337c196c0cdf04110337c1cc40cdf066f0339c10e40ce7023f0339c12ac046d0671830b819c60da206718367819c6096a06718356819c6088606718255819c6083a067182b0819c6001e0671806b819c603b201388275c26e409d701190275c20bc09d706290275c0aa409d706170275c04bc09d701290275c034409d7049d0275c1b1c09d706bf0275c12fc09d709b10275c289c09d70a410275c0c8c09d7066b0275c1af409d704a90275c11dc09d706c50275c1b3409d704370275c13ac0ce305c10338c036c0ce301390338c04f40ce301410338c090c0ce309170338c170c0ce304670338c1e6c0ce309a50338c128c0ce3071f0338c11d40ce30a170338c14d40ce3066f0338c10540ce303c10338c129c0ce3077b0338c01b40ce303770338c00d40b2d066f830b819be078e066f81f7819be0eae066f828d819be08de07748275c04a409d701190275c10dc09d709b90275c20bc09d706290275c0aa409d7012f0275c034409d7049d0275c1b1c09d706bf0275c12fc09d709b10275c289c09d70a410275c0c8c09d7066b0275c1af409d704a90275c12f409d7014f0275c053409d704770275c1b0c09d706c10275c1b1409d706cd0275c19bc09d706710275c19cc09d704eb033ac12d40ceb01af033ac1c7c0ceb03e7033ac11d40ceb0a17033ac104c0ceb06750393c129c080106738094819ce02320673821b819ce055206738068819ce093a06738363819ce0d7e067384dc819ce097e067384d8819ce144e06738520819ce064606738335819ce0d7a0673825e819ce029e067380a6819ce08ee06738368819ce0d9e06738362819ce0d9a067382e8819ce0d5a067383cd819ce134a06738221819ce09460673838f819ce08ea0673850b819ce0a720673833a819ce0782067382ea819ce078e067380ee819ce0eae06738237819ce06560673848e819ce08f60673801a819ce1412059a8338c26e40ce301190338c20bc0ce306290338c0aa40ce306170338c04bc0ce300d10338c12740ce306c70338c1afc0ce304bf0338c26c40ce30a270338c29040ce303230338c19ac0ce306bd0338c12f40ce300db0338c08440ce301950338c04e40ce3013d0338c08a40ce3021b0338c1c840ce308c90338c12b40ce302070338c057c0ce301630338c1dd40ce302230338c143c0ce305110338c0af40e59) (ReplayFast.packedGroup 3 0xa4100acc127402b306c700acc1afc02b309b900acc12fc02b309b100acc289c02b3032300acc19ac02b306bd00acc0fb402b3011900acc04a402b300d100acc12a402b3047700acc1b0402b3015900aec057c02bb05d700aec06bc02bb03e700aec0574065705d30195c11a4065705530195c1044065707310195c104c065701250195c0f1c065704390195c129c065703fd0195c0b4c065707570195c061c0657053d0195c11d40657046f0195c0cac09d706a90275c247409d7047b0275c00d409d70a0902cf405760552015d80ac8057602be015d852080576093a015d8363805760d7e015d84dc80576097e015d84d880576144e015d8191805760cd6015d835e8057607da015d82eb80576035e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x15d825a805760cb6015d81f3805760822015d839880576078e015d81f7805760872015d83ab805760a26015d82558057608de015d811b80576047e077480acc0aa402b3) (ReplayFast.packedGroup 0 0x15d8258805760c2e015d8363805760d7e015d8335805760d7a015d8254805760d82))))
def a4 : List (Nat × Nat) := [(171,0xf3078830413009102c813c09203c), (172,0x3cc182098048812407c02f), (174,0x4001e60f107083401900c505802b814009804882000fa07902c010405c019), (195,0xd006402c01500a004c0244118084), (407,0xa083cc15009c04c01a00b00410180080032008), (502,0xfd079838419a0c1), (786,0xf807983c019c09c024810407c03c01c00bc04001c)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12d8344804b60d0e012d81e2804b606d2012d8092804b609e6012d80ca804b608d2012c81b4c119c06d303e303cd406be08b2077a80cac0aa4032b036900cac125c032b06af00cac1adc032b027100cac26cc032b03cb00cac0af4032b016300cac0654035f021100d7c09b4035f092300d7c06bc0afd0369815480da60daa0369836980da606d60369813880da6057a036981b480f0604da03c1830f80f06035e03c182ec80f060c320a3e8136c145c04db055d0136c16ac04db06270136c1854147d01af8154806be057a01af8195806be0c3e01af80d7809b602c6026d810f809b604da07a881b4c174c06d3051f01b4c14e406d305d501b4c16a406d303cb01b4c23a40685032b810b80cae042205d48138c0aa404e3058f0138c156404e305830138c162c04e301590138c18a404e300e90138c09c40f1d02a9844e80aa603fe059080aec1aac02bb015700aec12ec02bb046900aec116402bb046700aec0e5402bb015d0154c2274055301ff02c84057602ba02a983e880aa60b0602a9828b80aa60aba02a982d480aa60b4a02a982d580aa60c4e02a9830a828fa02bb06c300aec1b0402bb01af00aec100402bb015d0154c128c0db501af830f806be047e01af80d780aa6057a02a9815480cae0a52032b829d80cae0a72032b830a828fa0553004f015440af60b8202bd82e180af60b8e02bd82b080af601b602bd848380af6130205968154c12cc055301dd0154c1754055305d90154c13b4055305550154c036c055301fb046c408fe0b0e023f8296808fe03ba059080aec0574047f021f011fc144c047f020f02964087e0c3e021f80d78087e041e021f829a8087e0a52021f829d8087e0a72021f830a828fa041f004f0037406be0a1e01af830a8189202bb061f00aec090402bb026d00aec056402bb016300aec05741425016382e28058e0bae016382e98058e0c320a3e80aec057402c705d500b1c176402c706190452405761262015d810b80576041e05c080acc163c02b3058700acc14b402b3058b00acc1e840b21015783558055e0952015783618055e0d820157835f8055e0f1a015782088055e082a0157824b8055e0d5e0157835b8055e0946015781f18055e094e015782008055e0ef6015782578055e02ae015982c7805660a2601598296805660ab2015982c18056612b601598144805660cb601598027805660c2a0159810080566021601598037805660482023680abc0e7c02af012100abc055c02b3015900aec051c02bb00cf00aec057402c7052100b1c14ec02c7004f0037405760c32015d809c805760c1e015d81448057600de015d80278148a02b304b300acc24cc02b300c900acc032c02b300ab00acc02cc02b300b500acc266402b304d904b74055e0aba015782d68055e0b560157830a8055e0402015781448055e0cb60157809c8055e048602368090c044c0243010902984029e137200a7808c8029e105e00a780948029e093a00a783638029e0d7e00a7825f8029e136200a785138029e148200a781918029e0cd600a7835e8029e095200a7836b8029e097a00a783608029e014e012180ac8048609320121808980486022a01218086804860212012180908055e02ae015d815980576057a015d81e38057613d6015d80ae8058e08220163820a8058e0782016381f38058e07fa01638356822c202bb06d500aec1b4c02bb045900aec0e5402bb036902d74055e13720157808c8055e105e015780538055e02b2015780868055e02260157824c8055e13620157825f8055e144e015785208055e0646015783358055e093a0157823b8055e05a6015780c38055e142e015783548055e1166052e8090c26e4024301190090c20bc024300a70090c0564024301150090c044c0243012100abc0aa402af0a4100abc128c02af01af00abc04bc02af05c300abc176402af053b00abc055c02bb045900aec0ff40f89012f823381e6a014f02a90053c04a4014f0a410053c029c025f04a30097c06bc025f058d0097c119c0f3500a7808c8029e025200a782c38029e014e012f82c5804be032a012f8111804be0a26012f8520804be093a012f8363804be0d7e012f84dc804be097e012f84d8804be144e012f8191804be0cd6012f835e804be07da012f82c7804be105e012f8154804be0c2e012f8097805760da2015d83678057602ba0163824c8058e0246016380b18087e08de021f83ba8087e043e023f811f80cae122e032b82c680cae0d5a032b823380cae0886032b84cf80cae0956071080b1c126402c7011900b1c04a402c7058700b1c26e402c7082f00b1c127402c706c700b1c1afc02c704bf00b1c26c402c70a2700b1c290402c7032300b1c19ac02c706bd00b1c11dc02c702d100b1c1d5c02c70a1700b1c0af402c7052d00b1c265402c7010b02c1405760232015d8094805760b0e015d8053805760b16015d80ca805761372015d8417805761482015d824e805760d8e015d835f80576097e015d84d880576144e015d8191805760cd6015d835e8057607da015d82c7805760c52015d8154805760c2e015d8097805760446015d806880576097a015d80ae8058e08de016380b180cae0eae032b815e80cae13e6032b82b680cae0272032b81148225a02bb051300aec185c02bb077500aec04f402bb013900aec1fac02bb09f300aec1aa402bb069300ae4088e0902022280aec185c02bb08cb00aec144c02bb08ef00aec1dd402bb06b700aec04f402bb09f3009c4029e137200a7808c8029e105e00a785208029e093a00a783638029e0d7e00a7825f8029e136200a785138029e064600a783358029e0d7a00a781f68029e025200a782c78029e0c5200a782c38029e055200a7830b8029e025e00a783688029e0d9e00a782348029e02ae00a780ae8029e0b1a00a780af8029e0d5a00a780c38029e0ab200a782218029e0f6e00a7815e8029e001e00a782558029e0a2600a782b68029e0eea00a782fc8029e01ba00a780538027202bf06d100afc1b3c02bf06a900afc10740885) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x15783628055e0d9a015784848055e142e015785158055e06d2015780ca8055e08ea015781118055e07da0157808c8055e105e015780688055e09520157825e8055e029e015780a68055e0962015782348055e08720157821d8055e078a015781378055e02ae03c1822581052032b06c900cac1b1c032b04ab0211404b61362012d8513804b608ee012d824e804b60d8e012d835f804b61372012d825f804b61482012d8191804b60cd6012d835e804b60d8a012d8366804b6014e012d8484804b6097a012d80a6804b60296012d80a7804b601a2012d8094804b60232012d8417804b607da012d8111804b608ea012d850b804b60d56012d8515804b602ba012d81e3804b60eae012d814b804b60dbe) (ReplayFast.packedGroup 2 0x58e0c3e0163810f8058e02c603c180a080f06051a01388054c162c015305d10054c16a4015305650054c087c015300d70054c0804015300a9004e4055e093a015784d88055e144e015783638055e0d7e015784dc8055e097e015785208055e0646015783358055e0d7a015780538055e0d56015780948055e08ee))))
def a5 : List (Nat × Nat) := [(83,0xf30608260122049), (84,0x3e01e60f006702e815c0a804f02700e005e024810407c038012008001c008), (144,0x1e60ba04f010407e02f), (150,0x1fc0f306082f8122049), (151,0xf907983841b00c1), (171,0xf30788304122049), (172,0xbf03f81f80f3078033815c09e04000f807602e), (174,0x1f80f307083701a00ce06082f81600ae054028013c09c04c81900a8049020808001c004), (175,0x4001f20f30788304152078), (177,0x3f01f00f3078033815009e04e01c40bc04902080f807603801800bc04000e), (202,0xf807983a41900a8), (215,0x1fe0f307703841820be), (263,0x11e04f017807c03b010007c03a00e), (273,0xf30608274122049), (287,0x3f81e60ce05702780be02e), (310,0xf807982e815009c038813c09204101f00e805e020), (312,0xfe07e03cc1e00ce05d02b815009e040010405c020), (340,0x1fc0f3057027808203f), (350,0x3f81f00f3078033817c0b805702a010004e02080f805e00e), (405,0x1fc0f307801bc09e02f), (436,0xf90798384182099)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9cd00adc0b4402b708cb00adc0ef402b7069f00adc1ddc0871015780638055e08d2015780548055e014e015783f38055e07b2015781918055e0952015784dc8055e097e0157825e8055e0756015784d88055e0d86015783608055e0d8a015783668055e11ae015784178055e070a0157808c8055e0252015783ab8055e02ae015b81dc8056e0826015b82088056e094e015b82008056e0896015b821e8056e025a015b84778056e05f608ca80abc12a402af043900abc10ec02af012500abc112c02af041500abc04b402af08ef00abc0bec1195012d81a082302025304a90094c0eec025303bd0094c104c0253043b0094c112c024901198362804660d9a0119824580466054e0119820f804660eae01198199804660cfe0119833c81b7a018f04990063c02a4018f00a70063c1f9c018f03d90063c0c8c018f04a90063c26e4018f04bf0063c12f4018f03ab0063c1cac018f09b10063c11dc018f06c50063c1b34018f05b70063c14e4018f05050063c0344018f00c7008cc122c023302a7008cc1cbc02330757008cc11d4023308d7008cc19fc0233082f008cc1b7c02330385008cc0e3c02330085008cc19dc02330679008cc237402330333008cc282402330693008cc0ee402330421008cc166c02330579008cc26bc02330413008cc1044023305d1008cc00d402330973008cc174c023304a7008cc129402330289008cc196c0233020b008cc01b40233025d012740346014e00d183f38034607b200d1819180346137200d1825f80346097a00d181d5803460e5600d184d88034608ee00d18361803460d8a00d1835f803460d9a00d1834a80346071200d181c380346105600d18417803460eba00d184f48034611ae00d182528034612ee00d184d780fd2018f05650063c02a4018f05050063c14e4018f058b0063c26e4018f00a70063c1f9c018f072b0063c16dc018f03d90063c0c8c018f04bf0063c12f4018f03ab0063c26c4018f04770063c1b54018f06cf0063c031c01a30a050068c273401a309770068c232c01a3051f0068c26cc01a305790068c1a7c01a3007b0068c17bc01a3062b0068c1aec01a306af0068c262401a305d30068c16a401a300c10068c070c0fed00c782b28031e015200c782828031e0c3600c7829c8031e093200c780538031e0fce00c781ec8031e064600c782548031e137200c7825f8031e097a00c781d58031e0e5600c784d88031e0d8600c783608031e0d8a00c783668031e08ea00c7846b8031e105e00c781c28031e071e00c7806b8031e010a00c784d28031e0ba200c78063803460eae00d181dd80346082600d1825380346080200d181b88034606ee00d182d4803460b3600d182fd80346012e00d1801a8034601ea00d1807b801b2018f06c50063c1b34018f08d70063c1414018f061b0063c16dc018f04730063c19fc018f00c70068c0ae401a309af0068c15e401a305d30068c082c01a309730068c17e401a302890068c02dc01a30145009c4031e08e600c782828031e0b6e00c7836a8031e0d9e00c784658031e0a3e00c781608031e0d3e00c783138031e0bde00c781a08031e12ca00c782e98031e051200c780e18031e027200c7809f80172015300a70054c1f9c015303d90054c0c8c015309b90054c12fc015304bd0054c0eac015309b10054c11dc015306c50054c1b340153047d0054c1aac015302a50054c1bc4015302d10054c1d5c015306770054c19fc0dbd00a784dc8029e097e00a7825e8029e136200a7823b8029e0d8a00a782598029e0d7e00a783638029e0d9a00a7824e8029e029600a780a78029e144e00a785208029e095200a781918029e0cd600a7835e8029e01a200a780948029e023200a784178029e07da00a781118029e014e00a98355802a6121200a9823a802a6142e00a98515802a606d200a980ab802a6025a00a9824c802a6071e00a980548031e0b8200c782e98031e0b1600c782e88031e0a3e00c7829c8031e0aca00c783148031e051200c7830c8031e0cb600c7806b8031e040200c7809c8031e027e00c780a08031e028600c780a38031e031600c781218031e135200c7811b8031e094600c780ad8031e02c200c782088031e082600c784708031e013a00c782528031e094e00c78063805760c0e015d83a08057600de015d8506801b2025b01290096c0464025b01570096c10dc025b0a410096c06bc025900a980548057602ae015d852080576014e015d81b4805761362015d851380576093a015d8363805760d7e015d84dc80576097e015d8191805760cd6015d835e805760d56015d80948057608ee015d8362805760d9a015d848480576142e015d85158057608ea015d81118057607da015d808c80576105e015d8068805760952015d836a805760d9e015d81c280576071e015d80ae8058e082a016382098058e078e016383ab8058e052e016381718058e0dbe0163834f8058e0d12016384608058e091e034280aec126402bb07eb00aec1b0c02bb06c100aec129c02bb040100aec0dc402bb037700aec1fd402bb016300aec163c02bb051300aec14b402bb055900aec160c02bb062900aec083c02bb014103c7402a602ae00a98520802a6014e00a981b4802a6136200a98513802a6093a00a98363802a60d7e00a984dc802a6097e00a98191802a60cd600a9835e802a60d5600a98094802a608ee00a98362802a60d9a00a98484802a6142e00a98515802a608ea00a98111802a607da00a9808c802a6105e00a98068802a6095200a9825e802a6029e00a980a5802a6029a00a9836a802a60d9e00a98365802a60d8600a98360802a6095a00a981e2802a6079200a98216802a602ba00a983ab802a60d6e00a9824c802a6071e00a98237802a60e6200a98137802a6082a00a98251802a605c600a981b8802a606ee00a98253802a60d3e00a983fa802a6090e00a980548087e0fd6021f80b18087e0b1e021f82898087e0a5a021f82c18087e12b6021f81468087e041e021f81208229202c70163010fc09b40b49) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x15b81c18056e0822015b825280fd202af09b900abc12fc02af00a700abc1f9c02af03d900abc0c8c02af09b100abc11dc02af06c500abc12f402af03ab00abc1b3402af072900abc0b4402af03bd00abc0e2402af038700abc034402af082f00abc10cc087500c7824c8031e064600c784dc8031e097e00c7825e8031e014e00c783f38031e075600c783958031e136200c780638055e08d2015780ab8056e0d2a015b83508056e0712015b84178056e13d2015b83eb8056e0702015b84e58276a02af00c700abc11a402af00a900abc029c02af07e700abc0f6402af032300abc26e402af04bf00abc12f402af03ab00abc1cac02af09b100abc11dc02af06d500abc1b3c02af015700adc281402b7) (ReplayFast.packedGroup 2 0x15780548055e014e015783f38055e07b2015781918055e0952015784dc8055e097e0157825e8055e0756015783958055e13620157823b8055e0daa015783678055e0d86015783628055e0d7e015783668055e0e52015785028055e139a015781688055e1196015781dd8055e02ae015b834f8056e0d76))))
def a6 : List (Nat × Nat) := [(83,0x798304122049), (84,0xf30708304132091), (99,0x7983841820bf0570278122070), (104,0x3cc1e00e106082fc172091), (140,0x3cc1e20d006482e01600a9050024411e084), (148,0x2000f307883841a00ce064831417e0b00570280112070), (150,0x1e60ed06282a014a08d), (171,0x3cc1c20c105f82bc122070)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xab004cc03d401330595004cc165c013304dd004cc151401330153004cc254c013307fd004cc219401330801004cc21d40133080f004cc205401330819004cc263401330149004cc0264040708510101c20dc040702130101c080c046700cb0119c034c0171014980558052609020149848080526019a0149823f8052601a6014981828052608e606ec807ac00d401eb05fb007ac025c01eb00f500a4c03e4019900f7830f803de0da600f78368803de09ee00f782ab803de0af600f78295803de0ade00f782b6803de010a00f78085803de006a00f782fd803de01ae00f7804b803de01ea00f780a4803de01ee0233807c808ce027202338036808ce125a0233813e808ce094e02338257808ce089a057e80b0c1a5c02c3069500b0c123c02c302b901a3402fe136200bf8063802fe064600bf834a802fe074200bf8053802fe0fce00bf84dc802fe0e5600bf825f802fe097a00bf81d5802fe015200bf8350802fe02ae00bf8354802fe0d5a00bf824a802fe0d2e00bf81ec802fe0d8a00bf8366802fe02c200bf823a802fe0e5200bf805f808ce091e02338111808ce0672023381a2808ce068e02338165808ce04660235811b808d608e60234811bc1434046f04f1011bc14e4046f052f011bc14cc046f0529011bc14b4046f008f011bc041c046f00d7010f408d60c3e02358085808d6046e0235827a808d60a1e02358042808d2046f010b011bc187c046f02370136c13bc04db051f0136c148404db05150136c144c04db00850136c109404db00350136c17ec04db00d70136c025c04db05230136c03d404db02890136c0524027102378085808de0c3e02378256808de00fe0237811a808de09fe02378282808de0a0e0237827c808de084a0237806b808de0a1202378144808de0cb6023780e1808de0272023781308093a046b004f011ac12a4046b06c3011ac1afc046b05ef011ac26f4046b0703011ac129c046b0079011ac1054046b0073011ac1294046b0035011ac0fd4046b042502cd408ce095a023382d1808ce09fa023382c1808ce0a2e023382ae808ce0b5202338298808ce0b5602338042808ce02260233806b808ce0c4e02338212808ce0b5a02338144808ce0cb6023380e1808ce0272023381308093a044709cb03e84087e0c4e021f829d8087e095a021f82128087e0c1e021f829e8087e0272021f832d8087e0386021f81308093a017f06c5005fc26e4017f04bf005fc12f4017f00a7005fc1f9c017f03ab005fc1b34017f09b1005fc1cac017f0323005fc02a4017f0695005fc1254017f06ad005fc1a84017f06a9005fc0e84017f0161005fc1ca4017f08d7005fc11d4017f0157005fc02fc043f050d010fc13c4043f052f010fc14cc043f053b010fc14a4043f052b010fc14d4043f052d010fc023c043f0627010fc17bc043f05f9010fc0374043f001f010fc2654043f0121010fc025c043f0531010fc2434043f05fb010fc1bac043f075f010fc08cc110100bf8362802fe137200bf825f802fe097a00bf8053802fe0fce00bf81d5802fe0d9a00bf84d8802fe0e5600bf8191802fe015200bf834a802fe092a00bf8356802fe0d4200bf8354802fe074200bf80b0802fe0e5200bf851d802fe11ae00bf823a802fe02ae00bf81ec802fe095200bf836a802fe0da600bf8361802fe0d8200bf835f802fe017e021f82398087e0eae021f81dd8087e0532021f82098087e0822021f836f8087e094e021f82528087e07ea021f83438087e0802021f84b28087e06d6021f80d78087e095a021f84fe8087e095e021f810f8088e046e02238111808d6046a04f6811bc27f4046f0517011bc1444046f0515011bc144c046f010b011bc0374046f00ab04a8408d6010a023584fe808d60446023582b8808d60ade02358085808d6009e07448111c03740447001f0111c1614044705950111c168c044701210111c02ac12a1021f84b68155a017f06c5005fc1b34017f0161005fc1ca4017f0a3b005fc0f64017f04a9005fc1b54017f06d3005fc058c017f0757005fc11bc017f03bb005fc0a64017f0413005fc1044017f06df005fc129c017f0687005fc0dac017f04a5005fc1b0c017f06bf005fc0fd4017f0965005fc12b4017d0163833f80b0202c3015700b0c0f6402c304a900b0c11dc02c306d500b0c1b4c02c306c300b0c1afc02c3097700b0c0b4c02c302d100b0c11cc02c3046f00b0c0eec02c302c100b0c104c02c3041100b0c1a0c02c3068100b0c129c02c304a500b0c0dac02c303f500b0c27f402c3096500b0c12b402c3015b005fc02fc02c304f500b0c143c02c3055b00b0c157402c3008500b0c17bc02c3010f00b0c00d40e2900bf84fe802fe017e016182778058609ee0161827e8058600fe016182fc8058601ba0161802780586016e0161806080182017f0085005fc02fc02c3051100b0c15c402c3056f00b0c17bc02c3010b00b0c00d40e2900bf8042802fe13fa00bf82fc802fe01ba00bf805b802fe018200bf80a2802fe017e0161806280586013a016180ae805860a2e01618290805860a2a0161808580586069a0161811a804e202bb05ef04b44056e0a1a015b82788056e0a52015b82958056e0bde015b80478056e0bf2015b806e8056e00ba015b8060802da02af03d900abc11dc02af06c100abc1b1402af048300abc285c02af0a0500abc25dc02af02d300abc0b4402af047300abc0a6402af02c100abc1a0402af06f700abc11ec05c100c780548031e014e00c783f38031e07b200c781918031e095200c784dc8031e097e00c7825e8031e075600c784d88031e08ee00c780ab8031e018e015b850b8056e140a015b84e68056e05a2015b84658056e0776015b80ad8057611de015d81c480576070e015d84178057607f6041280adc26e402b704bf00adc029c02b707e700adc0f6402b7032300adc26c402b7047700adc12f402b703ab00adc285c02b702d100adc0eec02b7072b00adc1b0c02b706bf00adc1aec02b7038500adc0e0c02b7077300adc0fec105d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xb18036802c604fa00b18253802c6089e056a804dc032c013709a7004dc084c12dd009980428026602160099830f802660d9600998361802660d8200998364802660d7e00998363802660d9a009982fc8026601ba0099804c8026e0b0a009b826d8026e0a86009b82c08026e12b6009b80a98026e12a6009b801a8026e0bf6009b83fe8026e10ca009b84008026e10e6009b84078026e102a009b840c8026e131a009b80618026e0172009b80588026e106e009b84288026e03f2009b804d802ee045e0912805cc02ec01730179005c4030e0da600c383688030e028a00c38061803d6027200f58036803d604fa00f58253803d6089e023e804cc17e4013306cb004cc1b24013306c7004cc1b340133) (ReplayFast.packedGroup 2 0x26602160099830f802660da6009983688026609660099804280266013200b182af802c60a8200b1826b802c60ace00b182ad802c60ac200b182ac802c602a600b180aa802c6006a00b182fd802c6073e00b18055802c60dca00b1804d802c6028e00b18067802c60272))))
def a7 : List (Nat × Nat) := [(76,0x8003e01e60d0067033018a0be05e02e816c0b005702b01500a004f02741280910228104076038016807c03200e), (77,0x4b815c072032013c07c03701800bc0540220090038014004), (92,0x12c056013408a03c01800b4054024), (95,0x8003cc1c20c105c8270122070), (99,0x1e60e106082fc122070), (123,0x1f00f305f02d815c0ac054027813004101d80e005800e), (164,0x3401780ba05802b81500a004e825012203e01e00ec06002f01680a404c00e), (171,0x7983841980c905f02d81600a004f8260122084), (173,0x7982b015009e04e02600d805c02080f003c00c), (174,0x8e02700b803c00f807403200c), (176,0x1720b005682a813a091), (177,0x33015809c047823410800c), (271,0x1f00f307883b415a09e026810407c038018008003c01d), (273,0xe283cc1820be05e02ec13c09c)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc3825e8030e075600c384f48030e0e5600c380548030e00be00c384178030e0d8a00c383668030e07b200c385028030e0e5200c3850b8030e0eae00c381538030e077600c380978030e0d7200c382408030e053200c3836f8030e0d0e00c381808030e094a00c381f88030e0d1200c381828030e0d3a00c380578030e018600cd84b9803360fd600cd825880336019a00f7807a803de010a00f78299803de0a7600f78294803de0a7a00f7829a803de041200f7832d803de134600f781338093a01eb0973007ac12c401eb04ff007ac13d401eb0507007ac140401eb0509007ac082401eb065b007ac268c01eb026701274034e09f200d38042814b2019b09b10066c26e4019b04bf0066c0c8c019b00a70066c1f9c019b04bd0066c0eac019b09e90066c1cac019b00a90066c017c019b082f0066c1b14019b06cd0066c0f64019b0a050066c1ca4019b0a170066c1d5c019b02a70066c0eec019b012f0066c1ae4019b04810066c0a64019b06df0066c1a1c019b03010066c1294019b03f10066c1a24019b03050066c1a74019b00af0066c030c019b09730066c11e4019b06990066c11c4019b08a70066c1fac019b046f0066c12c4019b04370066c031c019b04750066c12a4019b06c30066c1b04019b01390066c051c019b02290066c033401a7038f0069c104c01a704a70069c100401a703710069c0ddc01a700d3007ac13e401eb052d007ac266c01eb003302c74034e045200d384b98034e01a600f58104803d601e600f58280803d60b8a00f58019814d201e7021104c54034e0b6600d382af8034e0b4600d382dd8034e0b2a00d3810882612019b07eb0066c12c4019b04370066c031c019b06d50066c1b4c019b01af0066c0dac019b02710066c0af4019b032b0066c262c019b00cb0066c02ac0b4500c7824c8031e035e02a88019c04f4006701450019c0984006700470019c010c0067024f0019c17b4006700330063c00dc018f06370063c1824018f065b0063c02dc018f01b10063c1544018f05e504444030e0fd600c382b98030e09ee00c382bd8030e0a5600c382b68030e0afa00c382ab8030e040a00c380428030e052200c380898030e0cb600c383148030e0f1e00c381308093a015f048f01a34017e0152005f80538017e0fce005f81ec8017e0646005f84dc8017e097e005f825e8017e0756005f84d88017e0d8a005f83668017e018e005f80578017e00be00c3835c8030e13d200c385028030e0dba00c381d48030e0e5200c3850b8030e097600c382348030e08b200c382308030e08ce00c382828030e0baa00c382e88030e0ba600c382e08030e0b1600c3829c8030e055200c384538030e010a00c380ee8030e065600c3806180336057200cd83ab80336054e00cd84cb803360aca00cd811680336012e00cd806b825c20187058b0061c0cac018706290061c1754018709950061c27dc018705a90061c091c0dc5005f80578017e018e005f80538017e0fce005f81ec8017e0646005f82548017e1372005f825f8017e097a005f81d58017e0e56005f84d88017e08ee005f802f8030e075200c3835d8030e0d6e00c3805d8030e082200c381dd8030e05a200c383ab802fe08e60162805dc1b0c017706bf005dc129407e9005f80538017e0fce005f81ec8017e0646005f82548017e1372005f825f8017e097a005f81d58017e0e56005f84d88017e08ee005f83618017e0d82005f835f8017e08d2005f822c8017e08c2005f82db8017e0baa005f82e98017e0a3e005f80e18017e07ea005f802f802ee05a600bb83ea802ee0eae00bb850b802ee0b8200bb81dd802ee0a7200bb80ee802ee08020418802fc118400bf0469002fc174c00bf051f002fc18bc00bf09b9002fc029c00bf07e7002fc1cac00bf05b7002fc070c00bf0467002fc174400bf065b002fc116400bf05d5002fc02a400bf0505002fc12ec00bf04bf002fc232c00bf00af002fc031c00bf0323002fc12f400bf03ab002fc11cc00bf005f005dc096c01770799005dc093c01770247005dc082c017705a9005dc15e4017706af005dc24bc0177033b04774017e0a3e005f82f78017e02ba005f802e8017e00be00bb829c802ee011e00bb823f802ee142e00bb8417802ee07f6030a8057c031c015f00a90057c029c015f07e70057c0f64015f03230057c26e4015f04bf0057c12f4015f03ab0057c1cac015f09b10057c11dc015f06950057c1a84015f01570057c02bc01770469005dc11640177039b005dc14e401770505005dc17540177059b005dc20ac0177082f005dc047c017701dd005dc00d4017709e9005dc1f5401770223005dc147c01770473005dc16a40177007b005dc17bc0e2900af8063802be014e00af83f3802be07b200af8191802be137200af825f802be097a00af81d5802be136200af8362802be0d9a00af805f802be140a00af8394802be015e00bb8344802ee147600bb836f802ee057200bb814c81d5a015f06c50057c26e4015f04bf0057c12f4015f00a70057c1f9c015f03ab0057c1b34015f09b10057c0f64015f03230057c2814015f07290057c11d4015f09e90057c1a54015f03a10057c1cac015f00a90057c1a84015f01570057c1aa4015f06ad0057c1254015f06990057c0584015f00990057c272c125d00998365802660d9200998363802660d9a0099804c802be13fa00af82d1802be09fa00af82c1802be0aba00af82d2802be0a8e00af826f802be0a6200af82d5802be0ae200af82c9802be02a600af8089802be01ae00af82fc802be12a600af801a802be012e00af83fe802be10ca00af8400802be100e00af8435802be102a00af840c802be131a00af8058802be015e00bb841b802ee10a200bb810a802ee045e00bb8496802ee01f200f28058c02e4016300d30066402660c3e0099807b80266013200b18297802c60a5200b18296802c6020e00b1804b802c601ba0148804cc03dc0133061f004cc042c013300990058c13d4016304fb0058c13e4016300dd0058c025c0291) (ReplayFast.packedGroup 4 0x8c26e4002309b10008c12fc002303230008c029c002307e70008c12f4002303ab0008c27a40023082f0008c1cac002300a90008c017c002306c50008c1b34002303d90008c2814002307290008c285c002304b10008c10dc002300c70008c030c002302b90008c1ae4002300cd0008c03dc002306290008c27cc002301390008c0984002302290008c05140023013d0008c0abc002306df0008c19ec0023046d0008c0b2c002304730008c11dc002304b30008c081c002300b70008c251c002304870008c181c002305f70008c1824002306510008c179c002305f90008c093c002302550008c196400230011007cc05cc01f3055f007cc1aa411b900118258800460de60011810d8004609560011832980046077e00118447800460946001180088010a01ef09f3007bc142401ef05bb007bc163c01ef05c5007bc14f401ef057d007bc03cc01ef0085007bc25cc01ef0229009c40336096200cd8053803360fce00cd84dc80336097e00cd825d80336051a00cd814880336135e00cd85018175a018709b90061c26c4018704bf0061c0c8c018700a70061c1f9c018704bd0061c0eac018709e90061c20bc018703d90061c2814018706b90061c12040187005f0061c1b14018706cd0061c1d5c018703bb0061c0a640187012f0061c1b7c018706870061c0c04018703f10061c030c019b028d0066c0a440bad00c384d88030e137200c3825f8030e064600c380538030e0fce))
def a8 : List (Nat × Nat) := [(8,0x1f80f3070830413a09101c00b4040019), (25,0xa083f01f00f306c02b013008003e81b00c005c024011407803801800b404001f00c8050014008), (47,0xf30708304122070), (76,0x10007c03cc1a00ce066031417c0bc05d02d81600ae05602a014009e04e8260128091022810407000e), (87,0x1780b005682a814808c), (88,0xae056013408a03e01e00c005e02d015009804800e), (93,0xfc079837419809c), (95,0x1980ac04e023c11a084), (97,0x1e60e1060827412208c), (99,0x7983b81c20c1057027808203f), (102,0x7983041780ac04882040e2041), (105,0x3cc15c09e04c010405c021), (121,0xb802000e204f02680c005e02d), (122,0x1f80f807983381980a804c02000e205c02080c005a018), (123,0x1f80f3067033015c0ac04f026010007c038810407c038)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5b84658016e014e005b83f38016e07b2005b81918016e0952005b84d88016e08ee005b81688016e13ca005b81dd81042004304350010c1fac004301730010c189c0043008f0010c04e4004301410010c019400430021002dc016c00d705330035c16cc00d708bb02ca401960fd60065821a8019602e60065831380196011e0065809c80196027a0065809f80196096200658138801960bde0065805d8019607b20065825480196029200658032801ae094e006b820c801ae0946006b81dd801ae008a006b807c801ae00d600f7807b814a20363005f00d8c1fac036309b900d8c029c036307e700d8c1cac0363001100d8c047c036300bb00d8c12fc036300a900d8c232c036304b100d8c0f640363032300d8c12a4036309b100d8c1b4c036306d100d8c12e40363045900d8c06bc0363037100d8c0ddc0363045100d8c1044036309a500d8c0344036309cf00d8c129c036303bb00d8c1d5c0363047300d8c04d40363016300d8c0a440363017300d8c0524036304ff00d8c070c0a11016382dc8058e0a42016380e18175a029307eb00a4c0a440293017300a4c189c029305ef00a4c023c0293013900a4c13440293013f00a4c070c0293006500a4c14cc0293004f02d1404d60fd60135809a805260292016380b98058e0c4e016380b1806c60bde01b18047806c600ba01b1809f804e202c704b100b1c13fc02c7050100b1c13e402c7050900b1c13ec02c704f500b1c084402c7009704b14047e0022011f802f8047e0962011f80548047e014e011f83f38047e07b2011f81918047e0952011f84dc8047e097e011f825e8047e0756011f83958047e1362011f823b8047e0da6011f83678047e0d86011f83608047e0d8a011f83668047e096e011f835d8047e08c2011f82228047e088e011f84d78047e094a011f82568047e091e011f84bb8047e08ea011f846b8047e0e52011f850b8047e086e011f80638047e023e0163836f8058e0cfe016383448058e0eae016381a38058e08de016381538058e07760163834b8058e0fd6016384d28058e0826016381d48058e094e016382008058e06e2016381bb8058e026a016380a48058e02e6016380b1806c609fe01b18280806c609f201b1827d806c609ea01b18108806c6012e01b180fe8252a02c7062700b1c12c402c7008f00b1c058c0363013900d8c14d40363052900d8c08a4134501738287805ce0a320173828a805ce0a3601738289805ce012e017380fe805ce0422094a80b1c17bc02c7062700b1c04e402c7013f00b1c04f402c707f700b1c011c02c7003502c9405260a0e01498290805260a76014982ce805260b560149803f805260c4e0149802781d12026b012b009ac04d40293029100a4c141c0293052100a4c14ec0293059d00a4c16ac0293004f03a24047e0d8a011f84dc8047e097e011f825e8047e014e011f83f38047e0756011f83668047e0646011f84d88047e08ee011f81ec8047e00be011f82588047e0d76011f82308047e135e011f84bb8047e0e52011f850b8047e11ae011f821b8047e018e011f823a8047e0da6011f83678047e096e011f82238047e095a011f82228047e094a011f80548047e0022011f84658047e0e56011f836a8047e0cc6011f814c8047e0fb6011f83ab8047e067a011f81a08047e11de011f83568047e0d42011f83548047e0712011f80d78047e06d6011f808f8052605220149814081762023f07eb008fc030c023f011f00a4c02140293008f02864047e0fd6011f807c8047e023e014980a48058e0a5a016382898058e047e016382c18058e0bde09bc80a4c12c4029300f700a4c157c0293056b00a4c08b412e9011f82908047e0a76011f82ec8047e0b56011f82f78047e009e07e2807cc145401f3052f007cc168401f30593007cc165c01f305ef007cc0774137900f780fe803de120e00f7804b803de0b7a00f782e3803de0422094a8061c141c018704f90061c13ec018704f50061c241c0a150011802f8004609620011805480046014e001183f38004607b2001181918004613720011825f80046097a001181d580046136200118362800460d9a0011835c8004613d20011850280046105e0011806180046057200118157800460dbe0011833b800460cf20011807b80046002200f98230826ba01ef0495007bc2824079d0011802f800460d72001184dc8004613620011825f80046064600118053800460fce0011825e800460756001184f480046105e0011806180046057200118066800460d8a001183668004607b200118502800460e52001184f98004605960011823980046142e0011825880046086e001180638004608ea00118054800460e560011807b800460c5200118008803e601a600f9807c8047e010a011f82998047e0a56011f829a8047e0412011f81088047e031e011f80798047e1246011f81128047e0a62011f805b8047e132a011f81b68047e090e011f82fc8047e01a2011f84ea814a201f309b9007cc26c401f304bf007cc0c8c01f300a7007cc1f9c01f304bd007cc0eac01f309e9007cc20bc01f30629007cc017c01f306b9007cc030c01f302b9007cc033401f306c5007cc1b3401f303d9007cc281401f30729007cc27cc01f302cb007cc11cc01f30a17007cc12c401f30437007cc031c01f30475007cc02a401f3072b007cc13fc01f304f7007cc140401f30209007cc084401f3018f007cc03cc01f30923007cc089401f304fd007cc02dc01f30995007cc0db401f30487007cc17e401f300d1007cc275409e9001184dc8004613620011825f80046064600118053800460fce0011825e800460756001184f480046105e001183958004601520011802f800460d8a001183668004607b200118502800460e520011850b8004609620011821b80046018e001180618004605720011835c80046019a0011807b800460c52001184f9800460272001181148004601f2001180088047e09fe011f82808047e01e604f8807cc15cc01f30575007cc15b401f30205007cc08440ddd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x218054800861196002181ec800860646002182548008613620021803280086082a0021820c800860736002183bc80086072a002181dd800861182002183ab8008605620021836f800860cee0021833c80086071e0021819d8008600d60021823380086141200208035c272c125d002180548008600be0021808f80086086a002183f58008601860021819180086014e002183f38008607b2002184d88008613720021825f800860e56002180088008601760021825480086097a002181d5800860d8a002183668008600b60021846b8008600ca0021820c800860776002183ab8008608e60021809a80086004201628032c1b0c00cb06c10032c129c0801005b84dc8016e097e005b80548016e0022) (ReplayFast.packedGroup 2 0x21802f800860962002184dc80086097e0021825e80086014e002183f380086075600218362800860d9a002183958008600220021808f8008601760021802d8008611ae0021821b800860362002184dc80086097e0021825e80086014e002183f380086075600218362800860d9a002183958008600220021808f8008601760021802d8008611ae))))
def a9 : List (Nat × Nat) := [(8,0xf3070830413a091), (16,0x3cc1c20c105702a013c09102080f807000e), (45,0x3cc1c20dc060824411c041), (50,0xfe079837c19c09e), (53,0x7141e60c105f02f01760aa), (143,0x3f41e60e10608244082038), (177,0x3f01f00f306602700f005d)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc382f78030e097200c382e58030e018600c7825d8031e050a00c7844f8031e0b9200c781b88031e146600c782d38031e00f207f68061c021c0187007b0061c2844018700110061c1734018705cb0061c196c018709b90061c029c018707e70061c1cac018705b50061c070c0187062f0061c00840187005f0061c1844018704b90061c0f4c018709b10061c02a4018704b10061c115c0187043d0061c28cc018704ad0061c0974049d008780088021e0a3a008782868021e09de0087804382842015300110054c02a4018705030061c13c4018700810508402a6002200a984dc802a6014e00a983f3802a60e5600a980548030e0a6e00c3829c8030e0a6600c3829d8030e0a7a00c380488030e0cb600c3831781eaa015305ef0054c26e4015304bf0054c12f4015300a70054c1f9c015303ab0054c1b14015306cd0054c235c015303d30054c00440153072b0054c26c4015304770054c00d40153007b0054c2844015305b50054c1724015305cb0054c1734015301c30054c196c0153062f0054c08140153024f0054c096c015302590054c0574015300470054c11cc0153046f016a4017e0022005f827d8017e0b32005f828a8017e0a5e005f804882842004306a10010c257c0043037704594004613720011825f80046097a00118053800460fce001181d5800460e56001184d88004608ee0011836a800460d9e00118362800460d9a001181918004607b20011805480046002200218465800860042005f84158017e105e005f846b8017e139a005f81688017e0776005f802f8030e0d4200c384af8030e0d3e00c3835d8030e017600c383ae8030e0db600c385188030e07f608b2802fc030c00bf09b9002fc12fc00bf00a7002fc1f9c00bf03d9002fc0c8c00bf09b1002fc11dc00bf04bd002fc0eac00bf06c5002fc1b3400bf0021002fc20bc00bf08d7002fc0b4400bf03bb002fc04bc00bf07d5002fc1cac00bf0011002fc11cc00bf0977002fc0b0400bf0683002fc1a0400bf072f002fc20ac00bf005f0063c12c4018f00a90063c1b54018f06d30063c03dc018f06950063c0344018f03a10063c0dac018f01570063c12ec018f04610063c02ec018f06db0063c129c018f00f90063c031c026b05a3009ac145c026b05ad009ac1574026b0571009ac18bc026b0205009ac07f4026b00df009ac26740f8d00c7807c8031e08c200c7822c8031e097600c7809a8031e09de00c783108031a026b0461009ac1164026b04bb009ac04d40293050d00a4c14f40293052b00a4c14bc0293052900a4c17bc0293062100a4c17ec12310135809a805260a2a014982cf805260b2a014982d0805260c420149832d80526040a07b8809ac12c4026b011f009ac143c026b0519009ac1494026b0523009ac1444026b05f9009ac0814026b00df04d04047e006a011f808d8047e0bde011f803d81c5201f30507007cc148401f3059d007cc16ac01f3053b007cc17bc01f3007b007cc046c01f30035038a403de137200f7825f803de014e00f783f3803de07b200f78191803de136200f7823b803de097a00f781d5803de0d8a00f78366803de004200f78417803de11ae00f78168803de077600f78097803de139a00f783ea803de08e600f78054803de002200f78465803de0e5600f7836a803de0d9e00f7834f803de0d7600f78357803de017600f7836d803de094e00f781fd803de01ee00f98283803e60a4200f982ce803e60b5600f9829d803e60bde00f9803d803e6023600f9801a81c5201ef09b9007bc008401ef082f007bc029c01ef07e7007bc0f6401ef04bf007bc0c8c01ef09b1007bc11dc01ef04bd007bc0eac01ef06c5007bc1b3401ef08d7007bc0b4401ef03bb007bc1cac01ef0011007bc273401ef06cf007bc1b5401ef00a9007bc232c01ef069f007bc1aec01ef00bb007bc1b6c01ef03fb007bc129c01ef082b007bc1d7401ef0a31007bc12ec01ef06af007bc125c01ef00c3007bc04bc01ef072f007bc25dc01ef07d5007bc11cc01ef005f007bc12c401ef00f7007cc168c01f305ad007cc157401f30571007cc081401f301fd007cc037c01f3099d03e3403de097600f7822c803de018e00f7807b803e60a1a00f9829e803e60a5600f98297803e60a5200f982f7803e60bf60918807bc031c01ef00f7007cc146401f305bb007cc165401f305bd007cc15cc01f305ef007cc046c01f305fb007cc083412cd00f78258803de01ee00f982be803e60ad200f982cf803e60bb600f9806f803e6041200f982fc8268201ef065b007bc081401ef07b9007bc149401ef08af007bc15ac01ef057f007bc01ec01ef011b007bc00d401ef00df04794031e09fe00c7827b8031e0a1200c7827e8031e0a1600c782788031e041200c7832d81ee2018709b90061c12fc018700a70061c1f9c018703d90061c0c8c018709b10061c11dc018704bd0061c0eac018706c50061c1b34018700210061c20bc018708d70061c0b44018703bb0061c04bc018709cd0061c20ac018700a90061c0044018708cb0061c1cac018706d50061c1b3c018704950061c1a7c018706bb0061c02ec0187075d0061c1b6c01870a310061c0fec018708b9002dc016c0187061d0061c184c09f5005b82838016e0c22059c8010c02a4004300a70010c1f9c004306d10010c1b3c00430021002dc125400b70619002dc229c00b70467038c400860022002184dc80086097e0021825e80086014e002183f380086075600218395800860d8a0021836680086023e0021805d8008600b6002183948008613720021825f80086097a00218053800860fce002181d5800860e560021800880086023e0021805d8008600b60021850b8008601860021823a800860d8a002183668008611ae0021802f8008609620021821b80086018e00208061c26e4018704bf0061c02a4018700110061c232c018700a70061c1f9c018703d90061c0c8c018704bd0061c0eac0187072b0061c26c4018706a90061c0a9c018707570061c02fc018706b70061c1a4c11dd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6c30054c1b04015308950054c100c015303d10054c02a40187031704f4402a6002200a98043802a6015200c382818030e09e200c3804082842015300110054c0344015300870054c26e4015300210054c017c015300a70054c1f9c015300c70054c016c015303d30054c1cac015309b10054c030c015305370054c14cc0153053b0054c14f4015301bd0054c0244015301ad0054c0a1c0153065b0054c18bc015301e10054c02a401ef07ab007bc099401ef0457007bc10f401ef04ad01274034608a609c28063c1b44018f06cf0063c12d4018f06ad0063c11540e3100c380088030e137200c380538030e0fce00c383958030e010e00c3803d8030e142200c382da8030e0b9a00c380e18030e0c5e) (ReplayFast.packedGroup 2 0xc382818030e09fe00c382838030e0a1200c382808030e0a0a00c3827b8030e0cb600c380dd8030e0c5200c380718030e0f5a00c3807a8030e042200c384638030e069604f88054c129c015300110054c26e4015304bf0054c12f4015300a70054c1f9c015303ab0054c26c40153))))
def a10 : List (Nat × Nat) := [(8,0x798384182091), (16,0x7141fe0f306082dc13c098), (45,0xf807982d8130039), (47,0x79830416c09e04e0260122036), (67,0x3cc18209e04e026012201c), (84,0x1e60df0608278130091), (97,0xfc07c03cc1e00ee074038019c0cc05f02e01600ac04c02381140880438200082018), (99,0xff07c83cc1920c1), (104,0x1fe0fd079838018209c), (143,0x17807603700f807403200c)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x498053801260fce004981888012613720049825f80126097a004981d580126142e004980ab8012608e600498008801260e560049814580126011e00498277801260a3200498288801260a1e004980dd80126033e004982fc8012601be0049805b8012603de004980f2801260092070e8047c26c4011f00a70047c1f9c011f03110047c26e4011f04bf0047c12f4011f03ab0047c285c011f01570047c1cac011f04730047c0b04011f06830047c080c011f01990047c067c011f082b0047c13fc011f05730047c157c011f008f010ac0374042b05ef010ac17e4042b00b7010ac03040e25020381458080e0962020380628080e0a160203827b8080e09ea020382fc8080e01be0203805b8080e044a0203838d8080e04360203827c8080e095e020381bc80d2a018b05ef0062c02440e2d009d8188802761372009d825f80276097a009d8053802760fce009d81d580276142e009d84d88027608ee009d81e98027605a2009d8237802760e5e009d84bb8027602ae009d8239802760022009d83958027612f2009d82da802760a06009d828e802760b9e009d82bb802760ac6009d80a9802760c56009d830d802760bf2009d8101802760962009d81048027601be009d84f680276016e009d851180276018a009d812f80276096e009d80e18027604ee009d805080276013a02158128808560caa021581228253a040709b10101c029c040707e70101c0c44040709b90101c12fc040704bd0101c0eac04070a170101c055c0407072b0101c11cc040704770101c0f4c040709770101c0b04040706830101c1a04040702d10101c0a64040703bd0101c1cbc040708cb0101c120c040700110101c1b04040706c50101c1724040701490101c28c40407030f0101c1df40407047b0101c03dc05c10149800880526137201498053805260fce0149839580526136201498365805260d8e014984e180526087201498256810aa026b09b1009ac029c026b07e7009ac02a4026b0311009ac26e4026b04bf009ac12f4026b03ab009ac285c026b0157009ac11cc026b00c3009ac129c026b0011009ac1cac026b06c3009ac1b04026b082f009ac1014026b00c7009ac0344026b0213009ac0524026b05b5009ac140c026b051d009ac172c026b05cd009ac070c026b05ef009ac023c026b005d009ac0a24026b065b009ac096c026b024f009ac0814026b013502e4405261372014984178052600220149806880526042601498053805260fce014980638052613620149818880526097e0149825e8052607560149850b8052602ae01498239805260e560149810180522042706290109c189c0a45020380fc8080e052a020381018084e0b76021380cf806c2040701fd0101c13fc040705b30101c1464040705ef0101c06640e2d01fd80cf807f60f5601fd8305807f60cb601fd838b8148203f3009500fcc024c09dd01b18284806c60b7601b18291806c60bae01b182f7806c6012a01b180de806c6035a06f880b9c0a5402e7020500b9c13fc02e705b900b9c146402e705ef00b9c025402e701ad00b9c06fc0df10157823b8055e05a60157815580b620293001100a4c0344029300a700a4c1f9c029300c700a4c26e40293082f00a4c1cac029304bd00a4c04d40293051f00a4c16dc0293050500a4c1744029305d300a4c17040293008f00a4c06f4029305ef00a4c06b40293028700a4c196c0293018d00a4c1c3c0293026500a4c189c029306f900a4c05e4049d013584dc804d6097e0135825e804d6014e013583f3804d607560135850b804d6062201358395804d613620135823b804d60d9601358363804d607b60135822b804d605a2013584bb804d6077a0135821c804d6095a042a807bc1a8401ef095f04c04030e137200c3825f8030e097a00c380538030e0fce00c381d58030e015200c3850b8030e062200c382538030e002200c383958030e136200c3823b8030e0d8600c383608030e090200c3835c8030e13d200c385028030e105e00c382028030e094200c381da8030e055600c381ed8030e06fa00c380638030e05b200c384538030e08e600c3815c8030e055e00c3807b8030e018601358257804d60892013584d7804d607520135834c804d60d4201358354804d60f7e01358178804d601ea0135809a805260b36014982db805260a0a014982e8805260ba6014982bc805260aca014982d480526012a014981438052601ba014980838052614160138809ac04d40293050900a4c16ec0293057d00a4c175c0293009500a4c0824029301ad039b404d6026a0149827f805260b72014982b980526012a014980d680526040e0736809ac0a54026b00f9009ac13dc026b057b009ac155c026b0095009ac07f40ed900f98102803e6052a00f98071803e60f5a00f9810d803e60c1200f98112802da01eb05b5007ac172c01eb05cd007ac16fc01eb05c9007ac15dc01eb0563007ac081401eb00e3007ac17e401eb09a3007ac0894016d00c383628030e137200c3825f8030e097a00c380538030e0fce00c381d58030e0d9a00c3836f8030e105e00c380638030e114e00c380088030e0e5600c384d88030e0ef600c3825d8030e08a600c381cd8030e018600f5807a803e60b6a00f982e6803e60b7e00f982e4803e60aee00f980a9803e6040a00f98510803e601c600f9810d803e6044a00f9805b803e6090e00f982fc803e606620562807ac025401eb00f5007cc16e401f305d7007cc174401f3057b007cc06ec01f30205007cc1eac01f300e3007cc1c3c01f30609007cc07bc016d00f5804a803d6035a00f5837a803d601ea00f98132803e60b6e00f982e9803e60af200f9832d81cca01ef061f007bc1f4c13f900f5837a803d603de00f58115803d601ea00f782dd803de0b8a00f782be803de01c600f78104803de01e600f784a3803de134600f782c7803de091a00f7846d815a201eb06f5007ac07bc01eb065b007ac1b6401eb07ab007ac07f401eb0573007ac157c01eb00e3007ac081c01eb00b7007ac121c0661) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x4a70024c26e4009304bf0024c12f4009300a70024c1f9c009303ab0024c1cac009309b10024c11dc009306c10024c1b14009300a90024c120c009303110024c285c009300c30024c232c009301570024c11cc009301350024c0f4c009303ff0024c25dc0093072f0024c0b44009302c10024c0ef4009302990024c1a04009306830024c0274009300490060c067c018300c100f2c052403cb0a3100f2c0c3c03cb077d00f2c11ec03cb00f7017040306011e00c1828f803060b6e00c18282803060ba600c182bc803060aca00c182ea80306037e00c182f780306012200c18105803060bf200c1813c8030600ba00c1806280306018201e580c680796016e01e5806e820aa033f001100cfc26e4033f00a700cfc1f9c033f072b00cfc25e4033f04b700cfc270c033f0a1f00cfc117c13d90049800880126137200498053801260fce004983958012612f2004982588012613da004980248067e0d7607b08024c26e4009300a70024c1f9c0093072b0024c023c0093004900cfc037c033f05bb00cfc08240af900df81028037e040e05728047c023c01bf062f006fc18b40a21008f82918023e0c56057c8024c26c4009300a70024c1f9c009303110024c26e4009304bf0024c12f4009303ab0024c285c009301570024c11cc009300110024c1cac009300490047c1424011f05bb0047c148c011f05db0047c15f4011f05690047c0244011f027f0047c17e4011f00df0047c1e44011f01ef005b401261362) (ReplayFast.packedGroup 0 0x93))))
def a11 : List (Nat × Nat) := [(36,0xf306f8304130091), (71,0xfc07982b013803d), (98,0x8003e81840bc05001e007403200c), (111,0x1e60cc05601f40e206d), (122,0xfc07c03cc1e00e006703301580a8030010407800c), (123,0x7141e60c105f02dc15c0a8), (124,0xfc07802b00fa07103701840a004d02080f005a00c), (164,0x2000f307883a01a00c10560270122070), (171,0x1920b0050024411c08c), (185,0xf8079833013809803e81c40da061028010407800c), (207,0x1fa0f306082b0138091), (216,0xfc07c03cc19809c04c02000f8061028010407800c), (252,0x1e609c04c0184082021), (254,0xfc07c03cc13808003e81c40c205e02680f004000c), (265,0xfc079827008203d)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17381d9805ce043a017381ed805ce009201738395805ce051e017380b9807f6026201fd8049807f60a3e01fd828c807f60a3601fd8290807f60cb601fd83d6807f6095e01fd8106807f613fe052480b9c029c02e707e700b9c0aac02e701ef00b9c059c02e7047300b9c0c4402e700e900b9c26e402e704bf00b9c0ed402e703b300b9c087402e703d300b9c20bc02e703db00b9c1cac02e7017300fec170c03fb065b00fe405ce01d2017384dc805ce014e017383f3805ce07a601738417805ce051e01738155805ce03de017380b3805ce08e60173825f805ce097a017381d5805ce142e01738188805ce090601738109805ce076a017381d9805ce043a017381ed805ce094201738024805ce0e5601738362805ce096601738366805ce02e602078103808b60c16022d832d808b60cba022d80df808b60e3a022d8054808b60b72022d82a8808b609d2022d82e8808b602fe022d80e4808b6039a022d80e8808b602aa022d8102808b602f6022d82ec808b602d2022d81be808b6111a022d8185808b608da022d834081b7a043b06d1010ec1b3c043b04b5010ec1ab4087d01fd8147807f6042601fd82d9807f60b8201fd828d807f6037601fd8102807f6049e01fd812d807f600ba01fd83b3807f608f201fd8280807f60d5602e480b9c03a402e709b900b9c029c02e707e700b9c0f4c02e7082f00b9c0a3c02e702ab00b9c07bc02e7016700b9c11cc02e704bf00b9c12f402e703ab00b9c285c02e7031100b9c120c02e7021300b9c0f6c02e704a100b9c012402e7072b00b9c1b0c02e706c500b9c081c02e701bf00b9c07f402e7069500b9c1aac02e7038900b9c0e6c02e7030b00b9c11fc02e7068100b9c0bd402e7006100b9c0b0402e7006b00b9c07ac02e7025b00b9c0cd402e7070f00b9c093c02e7043700b9c074402e70173010ec1dec0ba9020782698081e0a3e0207828c8081e12a60207810380876136e021d840c808761006021d840a80876101e080880fec03a403fb09b900fec029c03fb07e700fec0f4c03fb082f00fec0a3c03fb02ab00fec07bc03fb016700fec11cc03fb031100fec084c03fb04bf00fec0ecc03fb04a100fec1cac03fb04bd00fec26d403fb06c300fec1b0403fb06bf00fec1b3403fb01bf00fec07f4043b0549010ec1384043b0953010ec1ff4043b0865010ec2004043b0807010ec2034043b0813010ec2104043b021d0116c02a4045b06f90116c0724045b01cd0116c18dc045b084b042e4087608f2021d82f78087605ca04fe80fec03a403fb01bf00fec26e403fb00a700fec1f9c03fb03d300fec20bc03fb028f00fec0aac03fb01ef00fec059c03fb047300fec12fc03fb04bd00fec0eac03fb0a1700fec0c4403fb048300fec084c03fb03db00fec0ecc03fb04a100fec012403fb001100fec054c03fb015100fec087403fb01fd0116c0814045b01d10116c093c045b025b0116c0174045b00610116c1d9c045b04790116c11fc045b02e50116c0c2c045b037d0285408760d86021d8360808760d7e021d83668087609ce021d82a78087612a6021d83fe8087610ca021d840080876100e021d8406808761026021d82ee80876108a021d810a80876043a022d80f5808b60e1e022d83a7808b60392022d84248216a043b005d010ec1d9c043b0479010ec0b940a090215841d808560d9602158364808560d8e021584268085610a202158327820f2040f04bf0103c12f4040f09b50103c1b0c040f06c10103c1afc040f01510103c07f4040f01c90103c0734040f084b042e407be01d201ef84dc807be014e01ef83f3807be07a601ef8417807be042601ef81ed807be097e01ef81d9807be076a01ef80fb807be142201ef829e807be040601ef829a807be096a01ef832d807be0c1e01ee8101c1b44040706cf0101c14ec040706ad021f407de012601f780468143203df09b900f7c029c03df07e700f7c1cac03df04bf00f7c12f403df09b500f7c1b0c03df06c100f7c1afc03df0a1100f7c14cc03df0a1500f7c054403df080300f7c202403df080f00f7c205403df053900f7c1eac03df081900f7c072403df01cd00f7c212c10b9016784dc8059e097e0167825e8059e014e016783f38059e0756016784d88059e08ee016781888059e142e02d88074c26e401d300a70074c1f9c01d303d30074c20bc01d302130074c0f6c01d304bf0074c0ecc01d303b50074c128401d300110074c1cac01d304bd0074c1b2c01d306c70074c16d401d3051d0074c16fc01d305c90074c173401d301530074c070c01d302050074c288401d3028d0074c10bc01d301e50074c196c01d301670074c093c01d304730074c007c01d302670074c289401d3021b0074c03a40ac501e58368807960d9e01e582e5807960d5a043e80b3c172402cf0a2100b3c173402cf05b500b3c081402cf065b00b3c093c02cf026700b3c098c02cf021d00b3c05ec02cf01f700b3c059c129d013584388255a0187084304ac4030610b209588024c0044009309b90024c12fc009304bd0024c029c009307e70024c0eac0093072b0024c26c4009304770024c1b54009306d30024c1b0c009306c10024c1b14009306cd0024c129c009300490060c11f40183031d0060c1aac018309bf0060c0a940183082f0060c2254018304050060c285c0183037d0060c031c018301570060c0b44018308cf0060c1fd4018304730060c1f04018304a10060c0ed4018303b30060c0f6c018300d10060c0b9c018302e50060c084c018302db0060c0c1c0183069b0060c1a74018304790060c1b7c018303a90060c0ac4018306830060c12ec018304490060c0dac018300c10061c03d40187048b019840306042600c1804e80306018200c382dd8030e0a4600c382be8030e0b3e00c382d68030e012600c380718030e020e00c383c88030e03e601388060c0274018302130060c02a4018305190060c146c018305110060c03e4018302110060c0d2c0a2500a9804981c5a013b0213004ec147c013b05d3004ec024c0e2d) (ReplayFast.packedGroup 3 0x4bf0074c029c01d307e70074c0ed401d303b30074c087401d303d30074c20bc01d303db0074c0aac01d304a10074c1cac01d304bd0074c1b0c01d306c10074c1afc01d302130074c03a402e701ef00b9c0c4402e7016700b9c11cc02e7017300d1c16ec034705c500d1c263c0347052300d1c174c0347081f00d1c175c0347015300d1c0544034701bd00d1c20040347009300d1c0a44034705e100d1c201c034701b100d1c22a40347080d00d1c11f4034706ab00d1c0b940347081300d1c11e4034705dd00d1c0174034706f900d1c2114034701eb00d1c068c03fb085b00fec1c3c03fb01c90424405ce01d2017384dc805ce014e017383f3805ce07a601738417805ce04260173825f805ce076a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9b100d1c11dc034706c500d1c1b340347016700d1c0b640347053f00d1c1ca4034701d100d1c0834034709fb00d1c1c3c0347022b0377405ce0daa01738367805ce0d8a01738366805ce0562017381a0805ce0dbe0173834f805ce08f201738465805ce00ba0173823e805ce05ce017380f5805ce05b601738387805ce03a2053e8074c26e401d3) (ReplayFast.packedGroup 0 0x34709b900d1c12fc034704bd00d1c029c034707e700d1c0eac0347))))
def a12 : List (Nat × Nat) := [(36,0x79837c182091), (78,0x7e03cc1e009c04001c00c205e028010402800c), (84,0x10007d03081780a004101e007402800c), (96,0x6c206a03380a804e), (97,0x1b001a8054), (116,0x1f80f30688304138091), (154,0x18c815c02e), (179,0x1e60c104f8244118088), (185,0x7f03cc1da0d806282f01700ad050027012208d044021010006102e014009e03c010007803a00c), (209,0x3f81e60e8060828012208c04402000e206c03081700a004f026810404001e), (242,0x3cc1d00e006c03040f0060), (251,0x1e609e04e0184082021), (257,0x3cc1d00d806082780f001e), (266,0x70307983c00e0064), (270,0xf907983a01b00c1)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8784e18021e04460087845b8021e124e008782e68021e0b4e008780878021e048e076e8019c00440067007b0019c2844006709b90019c12f4006704bf0019c029c006707e70019c1cac006705b50019c0544006706bf0019c1534006706cd0019c1394006709530019c1ff4006708650019c2004006708070019c2034006708130019c1774006708450019c16fc00670a390019c1474006706270019c0204006705030019c17bc006704830019c03a4006703ab0019c26c4006704770019c1b14006700870019c11bc006702a70019c0eec006703bd0019c0a64006705630019c0874006701e50019c1b7c006704710019c0244006702d30019c11d4006707290019c1a1c006706890019c1624006701130019c035c006700330049c1adc01270a370049c013c0127020f0049c01e4128900338008800ce00f600338508800ce010200338281800ce0c2e0033828e800ce0c4e003382f7800ce137200338053800ce0fce00338395800ce0b6a0033825e800ce033e003382bb800ce0b9a00338105800ce038600338144800ce006601388048c1b14012309b90048c12fc012304bd0048c029c012307e70048c0eac012306cd0048c0a64012306df0048c0ef4012303bb0048c0874012302a70048c00440123007b0048c28440123051d0048c189c012300810048c232c012300e90048c1cac012304730048c19fc012302b10048c27940123019f0048c03d4012304b100a44021e00220087803d8021e14220087828e8021e0102008782818021e0bde008784dc8021e097e008784658021e0906008780748021e097a008780538021e0fce008781d58021e0e56008784d88021e08ee0087836a8021e0d9e008783628021e0d9a008781688021e0eae008783948021e017e008782c48021e0d6e008780898021e137a008782d38021e0fa2008784ee8021e0712069e8040c26e4010304bd0040c12fc010300110040c029c010307e70040c1cac0103007b0040c2844010305b50040c0544010306bf0040c1534010306cd0040c1394010309530040c1ff4010308650040c2004010308070040c2034010308130040c1774010308450040c1474010304830040c03a4010309790040c0eac010309b10040c11dc010306c50040c11f40103031d0040c1aac010309bf0040c0a940103082f0040c16fc010302d10040c1d5c01030a390040c11d4010307290040c02fc0103067f0040c1624010306b70040c1b7c010307db0040c044c010306770040c19e4010302ed0040c2824010302e70040c11e4010309d70040c1664010303b90040c0f94010309bd0040c158c010305cb0040c169c01030a370040c035c010307d10040c0dc40103033d0040c173c01030a2d0040c288c0103027b0040c241c0b91007b84dc801ee00f60081804880206090600818046802060102008784178021e137e00868048c1214012300e90048c0124012309b90048c12fc012304bd0048c029c012307e70048c0eac0123072b0048c26c4012304770048c1b04012306c50048c02440127050d0049c285c012701570049c0b44012709770049c11cc012702a50049c0a64012702c10049c1a040127030b0049c0c34012703750049c11ec05c10091803d80246090a00918074802460092009184dc80246097e0091825e80246014e009183f3802460756009183958024613620091823b802460d8200918362802460d9a00918049802460122011784178045e137e0117846b8045e0faa011782788045e05a2011784bb8045e08e60117814c8045e0582011783408045e0616011781868045e06ea0117823d80b8200f70485003dc03a400f70049003dc004400f709b9003dc12fc00f704bd003dc029c00f707e7003dc0eac00f7072b003dc26c400f70477003dc1b0400f706c5003dc147400f7007b008bc14dc022f0a17008bc055c022f02d1008bc25dc022f0473008bc0a94022f0299008bc0b04022f0681008bc0c2c022f030d008bc0dd4022f047b0170401ee0022007b84dc801ee00f60117803f8045e0a06011784df820ba01d300110074c029c01d307e70074c26e401d303d30074c20bc01d300e9008bc045c02cf051d00b3c01fc0345011780748045e1372011780538045e0fce011781e98045e105e011780468045e02ce01f68074c029c01d307e70074c0f4c01d300110074c03a4022f05bf008bc146c022f09d1008bc059c0a6900e98008803a6137200e98053803a60fce00e98395803a612f200e980748045e096e0117850f8045e095a011781e98045e105e011784e18045e073a011781cd8045e071e0117825d8045e033e011780688045e0d76011781ed8045e05560117825f8045e0766011781da8045e097a011781d58045e13620117823b8045e0d8a011783668045e02e6011782da8045e0a3a011782e48045e0b9e011781068045e0346011782418045e03ba0117808b807be044601ef82d3807be036201ef816c807be08ea01ef8394807be041e01ef84fd807be044206ee80d8c1b54036306cf00d8c11cc0363034100d8c1a7c0363047900d8c232c0363071500d8c11f40363047b01734068e002201a380b3814da02e700e900b9c12dc02e700a700b9c1f9c02e703db00b9c26e402e704bf00b9c281c02e7016700b9c287402e7053900b9c05cc0a19016784dc8059e014e016783f38059e07a6016784178059e0022016780748059e1386016781ce8059e071e016783958059e12f20167825b8059e143e016780cf8059e0d76016781558059e00920167825f8059e097a016781d58059e0d86016783628059e142e016780b38068e061601a381588068e067a01a3823f8068e00d602f480b9c26e402e700a700b9c1f9c02e703d300b9c20bc02e7062700b9c03a402e704b700b9c281c02e7001100b9c1cac02e7097900b9c287c02e704ad00b9c270c02e7039d00b9c0e6c02e704bb00b9c067c02e700d100b9c1aec02e702ab00b9c12fc02e703b300b9c0ed402e704a100b9c12f402e703ab00b9c06f402e701a300b9c11cc02e5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1110493402460d8a009183668024611ae0091823b802460faa009181688024612ee0091823980246076200918160802460d0a03cc8043c01ec010f0a110043c0044010f00a70043c1f9c010f09b90043c12fc010f00810043c232c010f00e90043c12f4010f03ab0043c1b14010f06cd0043c00cc010f08d70043c2794010f09c30043c1734010f05030043c185c010f051d0043c189c010f04830043c26c4010f038d0043c0e64010f03930043c088c010f08b70043c249c010f07ef0043c169c010f05fb0043c013c010f02470043c23ac020100338008800ce00f600338508800ce010200338281800ce0a3a00338241800ce1372003382df800ce0066008781ce8021e071a008781cc8021e0726) (ReplayFast.packedGroup 2 0x19c26e4006704bf0019c0204006708cb0019c01ec00670a110019c120c006700e90019c0124006700110019c12f4006700a70019c1f9c006703ab0019c1cac006709b10019c1b14006706cd0019c00cc010f08d70043c1304010f09e50043c0244010f038d0043c0e64010f00870049c22dc0127))))
def a13 : List (Nat × Nat) := [(25,0x1e60c104e024408201f), (61,0xf30608270122021), (64,0x1e60c104e026412201f), (72,0xf306f034019e0cc06483141600a004e024410804e), (116,0xf30688304138091), (216,0xf3076836018a0bc05c02b414009c04682200bc03e01d808003e01d)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6c1001cc1afc00730039001ec14bc007b06a1001ec0084007b08b3001ec0db4007b0373001ec2084007b0499001ec14c4007b052d001ec1884007b09df001ec0174007b01eb001ec00f400a3084b0028c217400a301cf0028c069400a301e30028c078400a3018d0028c0a0c1055003d8135800f6037a003d80e5800f600a6003d8124800f604d2003d8442800f60506003d80b2820aa00730033001cc017c0073050d001cc13c4007305ef001cc285400730803001cc20240073080f001cc205400730819001cc004400730537001cc26e4007300a7001cc1f9c0073072b001cc14cc007301bd001cc12fc007304bd001cc055400730151001cc135400730527001cc01ec007300e9001cc25e400730049001cc0eac007309b5001cc2074007306cb001cc1b0c007306c1001cc1b14007306bf001cc1b3400730081001cc00f4007300390028c217c00a3085d0028c206c00a3084b0028c205c00a308110028c202c00a308050028c21a400a307ff0028c20fc00a307fb0028c198c00a308930028c20d400a300510031c05ac00c700630043c021c012708570049c235c012703af01e64021e03d6008780bf8021e0a66008783618021e031a008780e48021e02f6008783878021e110a008782568021e04960a3c8040c017c010300330040c13c4010306110040c1434010305ef0040c26e4010304bf0040c232c010300110040c14dc010300a70040c1f9c0103072b0040c14cc010301bd0040c12f4010301510040c054c0103007b0040c0204010f00870049c0174012707670049c125c012706210049c20bc012705310049c28c40fa10087825d8021e09e2008783088021e0bde0087850a8021e1006008784048021e101e0087840a8021e1032008784c68021e1152008782f08021e0a6e008784da8021e0d86008783608021e0d7e008780348021e03d6008783a88021e008a0087842e8021e035a008784258021e0a76008782328021e08aa0087810a8021e1042008780e581e420103050d0040c13c4010305ef0040c14dc010309c30040c14f40103062f0040c1c4c010300690040c0114010304a30040c06b40103079b029d4017e0066005f80748017e0092005f84dc8017e097e005f825e8017e014e005f83f38017e0756005f83958017e1362005f823b8017e0d82005f83628017e0622005f850b8017e02ae005f81688017e12ee005f82398017e054a005f814c8017e0582005f83408017e0616005f81868017e06ea005f823d80b820067007b0019c0044006709b90019c029c006707e70019c1cac006704bd0019c2844006705b50019c1474006700810019c140c006705ef0019c00cc00bf082f002fc024c00bf09c3002fc173400bf062f002fc070c00bf00f5002fc196c00bf0101002fc021c00bf005d002fc1fdc00bf0179002fc169c00bf024f002fc09cc00bd010180248040600220101813a80406050a010182e7804060f2e05c8807ac27040b95008781358021e00f20087803d8021e1422008780088021e0126008784e18021e0b9a00878043803d6137200f5825e803d6097e00f58053803d60fce00f58395803d60b6a00f580a8803d60d7e00f582a6803d60d9a00f58272803d612a600f583fe803d610ca00f58400803d6100e00f58406803d6102600f582ee803d6108a00f58019803d6105600f5851c803d6105e00f58361803d60d8200f584a6803d610c200f580a9803d60a3a00f58241803d600be00f582d3803d6041e00f584f1803d6004e00f582e7803d60f4a0588802fc01ec00bf0a11002fc00cc00bf0093002fc004400bf09c3002fc173400bf00f5002fc021c00bf09b9002fc12f400bf04bf002fc029c00bf07e7002fc1cac00bf05b5002fc054400bf06bf002fc153400bf06cd002fc139400bf0953002fc1ff400bf0865002fc200400bf0807002fc203400bf0813002fc177400bf0845002fc20ac00bf0a39002fc020400bf0153002fc120c00bf04b3002fc0dbc00bf0371002fc0db400bf0589002fc173c00bf005f0080c085c13c100f58008803d6137200f5825e803d6097e00f58053803d60fce00f58395803d60b6a00f580a8803d60d7e00f582a6803d60d9a00f58272803d612a600f583fe803d610ca00f58400803d6100e00f58406803d6102600f582ee803d6108a00f58415803d6147200f58361803d60d8200f584a6803d610c200f580a9803d6090600f58493803d613c600f583ee8169a012700870049c26e4012700330049c20bc0127082b0049c00440127007b0049c28440127051d0049c0204012705030049c17bc012704bf0049c232c012700a70049c1f9c0127072b0049c16d4012704830049c12ec01270a310049c024c01eb0397007ac0e4401eb07ef007ac088c01eb05a7007ac013c01eb0621007ac251401eb007903a54024e13720093825f8024e097a009380538024e0fce009381d58024e0d8a009383668024e0066009384178024e11ae009380088024e00f6009385088024e0a3a009380408024e0a06009382f78024e0e56009382da8024e01d2009384d88024e08ee009383ea8024e05a2009384bb8024e08e6009381dd8024e077a009380cf8024e011e009382bb8024e03ca009382e68024e04160093832d8024e0386009381278024e04b6005c8043c26e4010f04bf0043c12f4010f00a70043c1f9c010f03ab0043c1b14010f06cd0043c00cc010f082f0043c235c010f00110043c01ec010f0a110043c1474010f00810043c140c010f05ef0043c1cac010f05b50043c03a4010f09b10043c11dc010f00870049c12ec01270093007ac1f5401eb02d1007ac25dc01eb0473007ac0eec01eb03bd007ac067c01eb008f007ac15dc01eb01e5007ac173401eb020b007ac196c01eb01c3007ac093c01eb025b002e4024e00f6009385088024e0066009380438024e0932009380408024e0906009380088024e1372009381cb8024e07220093845b8024e04460093808d8169a010f04990043c120c010f00110043c249c010f011d0043c1f740b4d) (ReplayFast.packedGroup 3 0x490028c0eac00a309b10028c11dc00a306c50028c1b3400a3082b0028c215c00a300910028c189c00a309c70028c235c00a3039d0028c227c00a302230028c0b5400a309c30028c208400a305310028c0eec00a303bd0028c14f400a302830028c072c00a302490028c279c0405003d80f5800f600d2003d80d2800f603c6003d80e6800f60c86003d8415800f60c2e0044801cc00cc0073005f001cc1434007304f1001cc17bc007309b9001cc12f4007304bf001cc029c007307e7001cc1cac00730533001cc054c00730a15001cc200c00730809001cc203c00730815001cc20640073098d001cc22a4007305e1001cc004400730537001cc06f400730151001cc01ec007309b5001cc1b0c0073))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5f0028c14cc00a301510028c285400a308030028c202400a3080f0028c205400a308190028c1afc00a306c10028c217400a3084b0028c207400a3085f0028c143400a300390028c007c00a3052b0028c1adc00a304730028c13c400a308cb0028c054c00a3098d0028c22a400a305e10028c004400a305370028c06f400a3007b0028c03a400a3) (ReplayFast.packedGroup 1 0x28c26d400a306c30028c26e400a304bd0028c12fc00a300a70028c1f9c00a3072b0028c00cc00a3))))
def a14 : List (Nat × Nat) := [(25,0xf3060827012201f), (28,0x1e60c104e026012200c), (30,0x71423a0e004c01840b80570280080032014), (40,0x3cc18209c04c02440ac04e), (47,0xf3060827c138091), (122,0x4001e60e006082600f0060)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x39830b800e6012a0039850a800e6100600398404800e6101e0039840a800e61032003984c6800e60e5600398299800e60a6a003980c6800e602a600398024800e6002200398362800e60d9a0039823a800e60e520039833b800e60cf200398296800e60072004381da8010e0766004381ed8010e059a004381018010e042a0043821b8010e0526004380d68010e04220043806d8010e00860051802980146007600508029c1b4c00a706d10029c126400a702a90029c0454089900518295801460a5a0051800b801460d72005184dc8014613620051806580146091a005180b08014614120051801e814ba008702270021c07c40087021b0021c05dc03bd003d8295800f60a5a003d8064800f611ee003d804b814a2007700db001dc03cc0077022904f7400e60d8a003984dc800e6097e0039825e800e6014e003983f3800e6075600398366800e60e5200398296800e60cf60039833c800e60cee0039823a800e60532003984d8800e6002e0039818b800e613d200398417800e6006600398278800e60c2e0039804a800e6142a00398401800e6101200398407800e6102a0039840c800e6131a0039829a800e60e5600398299800e60d7200398008800e60daa00398369800e60d820039835f800e60eae00398239800e6057200398295800e614760039806a800e60072003b829d800ee0526003b80d6800ee07d2003b81df800ee0956003b801d800f60d3a003d834c800f605ee003d846e800f61412003d8294800f60a5e003d804b800f6021a003d8486800f606ca0530801dc26e4007709b1001dc12fc00770017001dc0c5c007700a7001dc1f9c007704bd001dc0eac007709e9001dc20bc00770033001dc13c400770617001dc14d4007706b9001dc1cac0077003b001ec1a84007b06a9001ec0e24007b039b001ec26540131003b84dc800ee1362003b825f800ee002e003b818b800ee014e003b83f3800ee097a003b81d5800ee13d2003b8417800ee0a5a003b8295800ee01aa003b8019800ee09e2003b830b800ee142a003b8401800ee1012003b8407800ee102a003b840c800ee131a003b8395800ee0a66003b80a9800ee0a6a003b835c800ee1412003b8477800ee0a5e003b8460800ee021a003b820f800ee13de003b810a800ee045200f2801cc26c4007309b9001cc12fc00730017001cc0c5c007300a7001cc1f9c007304bd001cc0eac007309e9001cc25cc00730153001cc22a4007305e1001cc06340073082f001cc1b44007306cf001cc12d4007306ad001cc1c6400730465001cc11540073045d001cc264400730215001cc0cac01f10033800b800ce062e0033835c800ce13720033825f800ce097a00338053800ce0fce003381d5800ce136200338362800ce0d9a0033823e800ce0d5600338152800ce0d1a00338386800ce0e02003384e2800ce11de003381d9800ce055e003384e6800ce0cee06de800bc0044002f09b9000bc12fc002f04bd000bc029c002f07e7000bc0eac002f072b000bc26c4002f0477000bc1b14002f06cd000bc03a4002f007b000bc00cc002f005f000bc14dc002f050d000bc14cc002f01bd000bc005c0073047d001cc0c74007306ab001cc26fc007302a5001cc0b440073082f001cc14d400730757001cc189c0073018d001cc11cc0073067f001cc1b7c00730677001cc0bb4007302e7001cc11e4007304a3001cc0f94007306f9001cc0a4c0a75001780198005e00be0017850a8005e1006001784048005e101e0017840a8005e1032001782868005e00220017829b8005e1372001780538005e0fce001783958005e0a66001780de8005e097a0017825f8005e02a20017803d8005e136a001783618005e0d820017835f8005e0072001780ba8005e00a60017800b800ee0e9e003b8387800ee10ba003b8425800ee03920050800bc0044002f0033000bc017c002f0053000bc26e4002f04bd000bc029c002f07e7000bc1cac002f0533000bc00e4002f0179000bc1434002f0017001dc13c4007705ef001dc12fc00770153001dc285400770803001dc20240077080f001dc205400770819001dc2634007708a9001dc178400770537001dc06f400770155001dc0544007704d5001dc149c0077007b001dc0eac007709b5001dc1b0c007706c5001dc1afc007706cd001dc07a400770265001dc00f400770633001dc06940077084b001dc211c0077081b001dc205c00770811001dc202c00770805001dc21a4007707ff001dc20fc00770835001dc198c007707fb001dc00ec008700450021c17f4008706010021c1874008709410021c2644008709c1029d400f604ca003d80f4800f60022003d8019800f600be003d8029800f6007a004384dc8010e097a004380538010e0fce004383958010e0a660043801c8010e02f2004382868010e002e004382788010e0bde0043825f8010e02a60043850a8010e1006004384048010e101e0043840a8010e1032004384c68010e1152004382f08010e0a6e004380de8010e02aa004380a88010e09aa004382938010e00f6004381d58010e136a0043840e8010e0d86004383608010e0d8a0043835f8010e0d9a0043842f8010e10ba0043840d8010e10960043840b8010e1022004384058010e100a004384348010e0ffe0043841f8010e106a004383318010e0ff60043802e8010e096e004384e18010e13220043830e8010e035a004380218018e0bd20044802ec143400bb053d002ec18bc00bb074301284014e0a6e0053825d8014e13860053829e8014e050e005384e0814ea007b09b9001ec029c007b07e7001ec1cac007b0033001ec017c007b0533001ec12f4007b0039001ec05d4007b050d001ec13c4007b05ef001ec2854007b0803001ec2024007b080f001ec2054007b0819001ec0044007b0537001ec06f4007b04bf001ec0544007b007b001ec26d4007b06c3001ec1b04007b06bf001ec07ac007b003d0029c217400a7084b0029c014400a701c90029c1c3c00a701e30029c12ec00a701b30029c27040a75) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x39818b800e6014e003983f3800e6097a003981d5800e613d200398417800e6006600398278800e60c2e0039804a800e6142a00398401800e6101200398407800e6102a0039840c800e6131a00398395800e60a66003980a9800e60d720039823b800e605320039801c8014605a20051816c80146076a005181d98014607b6005182398014605720051810180146042a00518295801460526005184b98014601c6005180288014e0932005381c78014e0272005384d78014e1416053c8028c012400a309b10028c26e400a304bf0028c005c00a303170028c029c00a307e70028c12f400a303ab0028c27a400a3082f0028c1cac00a305330028c14d400a300330028c13c400a300950028c185c00a302990028c11dc00a300390028c0b4400a303db0028c285400a308030028c202400a3080f0028c205400a308190028c263400a301530028c085400a302d90028c0ae400a3052b0028c0ed400a303b30028c080c00a302930028c010c00a302090028c25cc00a304730028c063400a306d30028c1b4400a306cb0028c1b2400a300510029c12bc00a707550029c12e400a7044f0029c114c00a700f9029e401460a5a00518071801460696005183b080146091a0051819380146128e0051829480146044a09a28021c12440087003b0021c10dc00a500398053800e60fce0039814c800e61372003984d8800e6097e0039800b800e6062e0039825e800e60756003984f4800e6105e00398019800e609e2) (ReplayFast.packedGroup 0 0x3984dc800e613620039825f800e6002e))))
def a15 : List (Nat × Nat) := [(11,0x798304138091), (25,0x798304132091), (28,0x3cc18209e048821c0c201e), (29,0xf307802b8100071027813408203e01c00bc05a020), (30,0x9703cc1780b805802b813c08c04401b807c03701800b003c00e), (33,0x1e60f006f033813c080038813c09a04101c00bc05a020)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd5001dc0a4400770209001dc03cc00770225001dc251c007700ab001dc25ac0b4d00398019800e61372003984d8800e6097e0039800b800e6062e00398053800e60fce0039825e800e60756003984f4800e6105e00398024800e600220039801c800ee142e003b80ab800ee140a003b815c800ee076a003b81d9800ee0556003b81ed800ee043a003b8453800ee0086003b801d8014e09ee005382bd8014e0af2005382ba8014e012a005380d68014e00a2005382b68014e086e005384fd8014e00a6005f80e88017e022a005f802e8017e0c5209f08029c27fc0afd005182488014200770049001dc26c4007709b9001dc12fc00770017001dc0c5c007700a7001dc1f9c007704bd001dc0eac007709e9001dc20bc00770039001dc285c00770a05001dc0f6c00770043001dc00cc007703b3001dc0ed40077021d001dc229c00770011001dc1cac00770973001dc00ec00a705b70029c16cc00a705b90029c13fc00a700e30029c06b400a700950029c014c00bf0491002fc10dc00bf005d002fc27fc0b79005d83e180176022a005d80f9804e200a709b90029c029c00a707e70029c1cac00a7005102c24010e0976004381418010e052a004383e281752007709b1001dc26e4007704bf001dc005c00770317001dc029c007707e7001dc12f4007703ab001dc27a400770973001dc00e400770a17001dc2814007703db001dc055c00770473001dc00cc0077082f001dc1ae40077003b0021c04c4008700950021c1404008705050021c010c00a70051027c4010e0412004380798010e044a004384a38010e0156004384b5813f2007700a7001dc1f9c007709b1001dc005c00770317001dc26e4007704bf001dc12f4007703ab001dc00e400770a17001dc2814007703db001dc27a400770043001dc263400770819001dc20540077080f001dc014c0077005f001dc0174007704e7001dc00ec09c5005f80538017e0fce005f84d88017e002e005f818b8017e1372005f825f8017e097a005f81d58017e140a005f81ed8017e13d2005f82a78017e0076054a802ec254c00bb07fd002ec26e400bb09b1002ec12fc00bb0017002ec0c5c00bb00a7002ec1f9c00bb04bd002ec0eac00bb09e9002ec20bc00bb0819002ec205400bb080f002ec014c00bb00d5002ec124400bb0809002ec200c00bb0155002ec25cc00bb0033002ec285c00bb0a05002ec0ecc00bb03b5002ec087400bb08a7002ec0f6c00bb0157002ec0abc00bb02b9002ec11cc00bb0049002ec1b1400bb06cd002ec219c00bb0865002ec1ffc00bb0801002ec20fc00bb0807002ec20d400bb080d002ec02b400bb0813002ec177400bb0855002ec00ec00bb091f002ec05a400bb005d002fc0c2c00bf0995002fc11fc00bf05a9002fc21dc00bf0109009c401760922005d824c8017606fa005d809c801760656005d80a38032a00a706cd0029c014400a704db0029c150c00a708730029c254c00a708010029c21940ff9004384dc8010e097a0043825f8010e02a6004384d88010e002e0043818b8010e014e004383f38010e0756004384f48010e12e6004384178010e00660043801c8010e142e004385028010e0766004381da8010e043a004384538010e07b6004380088010e11520043810a8010e0bc2004380718010e1062004380218014e00a2005382c38014e09f2005380d68014e00a6005d824c8017606fa005d809c801761042005d80f981f0a00a709b10029c26e400a704bf0029c005c00a703170029c029c00a707e70029c12f400a703ab0029c27a400a700390029c285c00a700430029c014400a705870029c20bc00a70a050029c0f6c00a701530029c085400a700e30029c22a400a705e10029c25cc00a700330029c0ecc00a703b50029c087400a708a70029c055c00a702b90029c1cac00a709ed0029c1b1400a706cd0029c0abc00a706df0029c11cc00a706b90029c012400a7030b0029c0c2400a709950029c0be400a702df0029c160c00a707b10029c160400a7081f0029c041c00a70a0b009c401460d8a005184dc80146097e0051825e80146014e005183f38014607560051836680146002e005184d880146062e0051850b8014602ae00518157801460dbe0051815c801460092005183658014606f20051818580146061200518178801460cfa0051839180d3a008700a70021c1f9c008709b10021c005c008703170021c26e4008704bf0021c12f4008703ab0021c2814008703db0021c054c008702150021c0824008709e90021c20bc008700e30021c25cc008700330021c0ecc008703b50021c0874008708a70021c1284008704910021c10dc0087003b0021c010c00a301150028c277c00a301390028c08a40435004384d88010e13720043825f8010e002e0043818b8010e014e004383f38010e097a004381d58010e13d2004380248010e13fe05c6801dc26c4007709b9001dc12fc00770017001dc0c5c007700a7001dc1f9c007704bd001dc0eac007709e9001dc2814007703db001dc124400770437001dc20bc00770033001dc0ecc007703b5001dc0874007708a7001dc055c007702b9001dc01240077003b0021c1264008701150021c0424008709950021c27fc0b5d00398019800e61372003984d8800e6097e0039800b800e6062e00398053800e60fce0039825e800e60756003984f4800e6105e0039835c800e6090200398395800e60d8a00398366800e60a660039850a800e60a6a00398401800e6031a00398404800e6101e0039840a800e61032003984c6800e609e20039804a800e60c2e0039801c8010e0dbe004381578010e02ae004383948010e0d0e004383448010e0a5a004381828010e0d3a004380578010e0a56004380218014607b6005183ab8014608de005181dd80146077a00518101801460526005180d68286a008709b90021c12f4008704bf0021c054c008709b10021c005c008703170021c029c008707e70021c0eac008709e90021c20bc008706b90021c0124008702150021c03340085) (ReplayFast.packedGroup 3 0x51803780146006a0051801b801460b320051842d801460d420051843180146116e0051802c8014606da05a68021c063c008701890021c0884008701830021c05bc0435003b8019800ee1372003b84d8800ee097e003b800b800ee062e003b8053800ee0fce003b825e800ee0756003b84f4800ee105e003b8008800ee0976003b8148803d2007309b9001cc26c4007304bf001cc005c00730317001cc029c007307e7001cc12f4007303ab001cc27a40073082f001cc1ae400730011001cc1cac00730039001dc16d400770537001dc16fc00770a17001dc014400770157001dc281400770589001dc11cc007702b9001dc0ed4007703b3001dc0f6c00770577001dc0794007705c9001dc25cc0077))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4382da8010e02a6004385108010e0072004380a88010e0d7e004382a68010e0d9a004382728010e12a6004383fe8010e10ca004384008010e100e004384068010e1026004382ee8010e108a0043851c8010e105e004380198010e0a06004380428010e0906004384da8010e0d86004383608010e0226004380138010e01b6004380218014600da) (ReplayFast.packedGroup 1 0x10e0022004382e48010e0076004384d88010e13720043825f8010e002e0043818b8010e014e004383f38010e097a004381d58010e13d2004382df8010e0e56))))
def a16 : List (Nat × Nat) := [(28,0x79830412201e), (29,0x1e60c104882040e2060), (33,0x1e60f006082440c002f), (46,0xe004001fc0e206102c013c08203c01c00c005e020)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x72b0019c12fc006706c30019c120c006706c10019c12a4006708950019c0234006700110019c1b54006706d10019c12e4006700c70019c27fc00670033001cc10dc0073037b001cc227c0073039b001cc114c0073003b001cc18a400730043001cc012400730025001cc00e400a3010f0028c042c00a300510029c165400a705a30029c0d7c00a703490035401460336005180128014603a600518046801460e8e005180f38014603ea005180168014602e201828024c132c009304c50024c13240093065b03d64010e0b66004382e08010e0b860043832d81eb200730629001cc023400730483001cc074c00730043001cc16e400730619001cc04e40073013b001cc0504007301f3001cc01b4007300390024c11ec0093095f03c14010e03a6004383148010e011a004383a38010e13ea004380f98010e0ba20043830c804e200770011001dc2724007705d3001dc1714007704cd001dc074c0077002504fa400ce0d8600338241800ce0d8200338254800ce112a0033825c800ce13fe00338046800ce0d7200338462800ce08620033822b800ce0932003381c4800ce06ee003381b8800ce0fea00338019800ee0272003b830f800ee0c52003b84fe800ee0b5a003b821282592006700110019c008c0067008d0019c1ae4006704810019c12cc0067013b0019c0504006701470019c07cc00670033001dc00e4007704e3001dc152c007705b3001dc161c00770597001dc169400770153001dc0554007700cb001dc0324007700b5001dc02cc12dd00398046800e6090600398008800e603a6003983a3800e600da00398037800e6098a003982ca800e608f60039801a800e608fe003984a1813fa00470023001cc00940073002702614008e098e002380118161a006701470019c12cc00670033001cc074c007304e3001cc152c007305b3001cc161c00730597001cc169400730153001cc0554007300cb001cc0324007300b5001cc02cc12dd003380a3800ce028200338241800ce096600338036800ce00de003382f6800ce0066003982a5800e60b66003982c3800e60b2e003982d2800e602a6003980aa800e6019600398064800e600aa0039805a825ba006701f30019c1b4c006706cf0019c12cc00670033001cc1334007304c5001cc1114007304a5039a400ce0bda003380f9800ce03160033809d800ce0336003380c0800ce030600338016800ce0e1e00338322800ce0c8e003380b8800ce094a0033831d800ce111601c4800bc1b0c002f0483000bc1b04002f04a9000bc2254002f0011000bc12ec002f0283000bc0a3c002f0295000bc049c002f0133000bc0a4c002f012b000bc280c002f05d1000bc1764002f04cb000bc170c002f08c5000bc27fc002f0371000bc1e54002f0025000bc074c002f0389000bc12bc1401001184d88004613720011825e80046097e00118053800460fce001181d580046002e0011818b8004613d20011841780046007200118008800ce011a0a108008c00e4002304830008c00cc002309b90008c26c4002304bf0008c005c002303170008c029c002307e70008c12f4002303ab0008c27a40023082f0008c1ae400230011001dc1b14007706cd001dc00ec008703db0021c2814008707290021c1624008701130021c0144008705630021c035c008700490021c010c00a704bb0029c04ac00a700f50029c0a2400a7027d0029c173400a705cf0029c249c00a709650029c0ddc00a703710029c12b400a704250029c166400a705a70029c15dc00a700ab04a8401260022004983628012613720049825f80126097a00498053801260fce004981d5801260d9a004984d880126002e0049818b801260076004981ed80126140a00498394801260b120049835f801260d8600498360801260a9a004982728012612a6004983fe8012610ca0049840080126100e00498406801261026004982ee80126129a00498430801260e56004982da8012602a6004980248014e095e005384ef8014e13fe05ce8028c26c400a300170028c0c5c00a300a70028c1f9c00a309b90028c12fc00a304bd0028c0eac00a303db0028c281400a306a9008c4010e1372004384d88010e097e0043800b8010e062e004380538010e0fce0043825e8010e0756004384f48010e105e0043801c8010e0022004383628010e0d9a0043801d8010e07b6004385028010e0e52004382c48010e02260043823a8010e0962004382df8010e0e56004382da8010e02a20043835f8010e0a9a004382728010e12a6004383fe8010e10ca004384008010e100e004384068010e1026004382ee8010e108a0043851c8010e0066004382818010e0c2e004380428010e09060043835c8010e0902004380218014607120051808c801460ac6005180288014e0aee0053815c8014e13f2005381bb8014e0b320053801a8014e125a00538067801b200a305890028c044c00a304750028c120c00a3048f0028c25cc00a305f90028c28ec00a301390028c050400a301450028c01bc00a300b90028c11fc00a300ab051b4010e1372004384d88010e097e0043800b8010e062e004380538010e0fce0043825e8010e0756004384f48010e105e0043801c8010e0022004383628010e0d9a0043801d8010e07b6004385028010e0e52004382c48010e02260043823a8010e0962004380198010e0a060043830b8010e010a004382df8010e0902004380248010e118a004384fc8010e0572004382bb8010e132a004384b98010e0b4e0043809c8010e0156004380a38032a007709b9001dc26c4007704bf001dc005c00770317001dc029c007707e7001dc12f4007703ab001dc27a40077082f001dc004400770033001dc140c00770617001dc00e400770085001dc1cac007705b5001dc054c007705bf001dc120c007706c5001dc1b34007705c9001dc28840077003b0021c010c00a305890028c1ca400a301570028c0ae400a305770028c25cc00a300e30028c262c00a302290028c04e400a3076b0028c126400a305990028c1a84116d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x3b8314800ee097e003b825e800ee096e003b82e3800ee0022003b8267800ee0336003b829f800ee0116003b8410800ee0bc2003b8012800ee1326003b801c800ee0b7a003b836b800ee02a6003b83a3800ee0376003b83f3800ee1152003b80f6800ee03ce003b84c6800ee1032003b840a800ee101e003b8404800ee00760051823980146005a005180178014601ce005180708014601d6005182378014610da00518437801460baa0051835481c1a007706b9001dc12040077082f001dc0044007704cf001dc14fc0077008b001dc26ec007705c7001dc00940077003b0028c0bfc00a302fd0028c11fc00a303130028c0e3400a303990028c01bc00a3010f0457400ee0d72003b8240800ee105e003b8008800ee099e003b829f800ee0116003b84dd800ee0b8e003b8012800ee0d3a003b834c800ee0d1a003b8285800ee0092003b82d0800ee115e003b801d80146071a03008024c043c0093003500364010e097209fe801dc20bc0077008d001dc120c00770011001dc11fc007704a9001dc1b2c007706c3001dc1b1c0077095f001dc0084007708b3001dc26ec00770499001dc0e2c0077038f001dc0dcc0077036d001dc008c00770125001dc22440077006f001dc1a2c00770141001dc07b4007700af001dc1c3c007701e1001dc1284007704a3001dc1e6c007708a7001dc04e4007709f3001dc27dc0077043d001dc12b4085500398361800e60d7e0039825280fda006706b90019c005c0067) (ReplayFast.packedGroup 0 0xee0b9e003b8417800ee051e))))
def a17 : List (Nat × Nat) := [(8,0x3cc182091), (11,0x38a0f306703241820bc040818408201f), (17,0x1e60ce057024003e00f), (25,0x1c507f83cc19c0c906082740dc061022810406001f), (28,0xfc07983801ba0cc), (29,0x7141fc0f307003381980c104f02740fc07d), (33,0xff07983b81bc0c1), (36,0x11e04f0178082037010007c03200e)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x771044d4021e0efe05da802fc15fc00bf0829002fc149400bf06b3002fc129400bf05d5002fc017c010f05bd0043c27b4010f01bb0043c1ec40bb5005f84138017e0c3e005f84148017e0a4a005f83598017e0c6a005f82528017e09da005f82598017e093e005f815d8017e126e005f82858017e1276005f80d28017e0c92005f807e8017e01fe005f84458017e127e01c4802bc129400af04a9002bc1b4c00af06cf002bc188400af01bf002bc06f400af05db002bc1bf400af077f002bc16f400af06b5002bc1ec400af05d5002bc10a400af04ad002bc15fc00af0057002fc004400bf046b002fc16c400bf0899002fc1eec00bf00e3002fc08a400bf04ab010c4015e0a7e005782678015e004a005780728015e0032005781078015e00ea002c801dc14fc007709bb001dc264c00770801001dc201c0077080d001dc204c007705dd001dc2084007705e1001dc171c007704bd001dc12fc0077082f001dc20b40077008d001dc0044007704cf001dc066c00770057001dc00ec00bf0525002fc017c010f070f0043c1bd4010f01b70043c01c4010f01bd0043c1f9c010f072b02de401c60d8600718360801c60d7e007180a6801c6029600718454801c6108a007180d0801c61092085a802fc12a400bf04bb002fc0a3c00bf09c302ed4005e105e001780468005e105a0017836b8005e037a001783f38005e002e070e801dc015c007705c7001dc20b400770011001dc133c0077019b001dc14fc00770025001dc20bc0077008d001dc12fc007704bd001dc26ec007704a9001dc264c00770801001dc201c0077080d001dc204c007705dd001dc2084007705e1001dc1b0c007706c1001dc1afc007706b9001dc00ec00bf0075002fc062400bf005f0038c01c4010f05bd0043c1b5c010f01530043c0544010f07e70043c22a4010f08450043c005c010f070f0043c1bd4010f016d0043c06d4010f01850043c2124010f0641042d401c60bb60071835c801c60da600718367801c60e56007181f9801c60fce00718222801c60e7e0071825d801c60bb2007180d581bd20077082d001dc1ae400770057001dc171c00770011001dc133c0077019b001dc14fc00770025001dc20bc0077008d001dc26ec007704a9001dc018c0077047f001dc02040077006d001dc01c4007705db001dc0a3c0077003b0043c1c3c010f072b0043c1294010f07e70043c1fe4010f07630285402060daa00818369802060932008180858020606ce05ae8038c12dc00e3047f0038c1ae400e304810038c12fc00e304bd0038c14fc00e306d30038c1b3c00e3047b0038c01a400e300710040c1684010307f10040c0e3c0103038d0040c0db4010309650040c1114010307a30040c16bc010303c50040c016400f50071829f801c600d20071823d801c6097e0071835f801c60d8e007184af801c6006a00718285801c60e02007183fc801c6115a00718333801c607e60071815681af200d306a10034c1aac00d305a10034c00d40a150063829f8018e00de006380388018e0932006380878018e08f6006382d08018e0d4207f0802bc171c00af082d002bc004400af04cf002bc066c00af053f002bc009400af082f002bc023400af09bb002bc12a400af06d5002bc1b4c00af06d1002bc07b400af01e7002bc07d400af0063002bc176c00af06bb002bc01a400af00570040c12640103010f0040c042c010305a10040c16bc010306a10040c0d74010303670040c11ec0103047f00384015e0b8e0057829f8015e105a005780088015e099e005780128015e105e0057825f8015e097a005782768015e0aaa005780378015e00da0057823f8015e0102005782de8015e0dae005780aa8015e0fce005781d58015e00f6005783198015e02ca0057802b8021e0306008780c28021e09360087832b8021e0bd600878443818c2010304810040c176c010306bb0040c0044010306d30040c1b3c010300510040c0fcc010303010040c0e740889007b823d801ee1326007b8400801ee100e007b8406801ee1026007b82ee801ee1042007b82f0801ee0d86007b8360801ee0d7e007b8363801ee0b7a007b835e801ee02a6007b80a8801ee1152007b8422801ee1092007b842d801ee006e007b8285801ee0d56007b8346801ee0e02007b8189801ee077602ea8034c14fc00d305250034c276400d3010b01074018e03ce006380f58018e0b8e006384168018e0022006382678018e03360063829f8018e004a006384178018e011a0063825e8018e1376006382548018e0c520063802f8018e0a4a006383de8018e00c6006982de801a60dae0069800d801a60fce006983b3801a6005a00698017801a60a1600698073801a601c200698075801a608de00698355801a60ad6006982bf801a60e0e05d48031c079c00c701ed0031c004400c704cf0031c12fc00c704bd0031c208400c705e10031c13b400c705550031c264c00c7053f0031c1b1400c706cd0031c1cac00c703ad0031c1f9c00c7014d0031c22a400c7098d0031c206400c708150031c203c00c708090031c200c00c708670031c1ffc00c7083f0031c000c00c701230031c036400c700e10031c01bc00c7020f0031c164400c7086f0031c11fc00c705af0031c1adc0f01000380168000e0056000380098000e00060063841a8018e0cc607fa802fc171c00bf053f002fc20b400bf0011002fc133c00bf0025002fc20bc00bf04bf002fc12f400bf0821002fc178400bf04ed002fc155400bf0993002fc1b5400bf06cf002fc1b1400bf06cd002fc1ae400bf003b002fc1cac00bf03ad002fc1f9c00bf014d002fc053c00bf08a9002fc263400bf0819002fc205400bf080f002fc202400bf0803002fc219c00bf07ff002fc014c00bf002b002fc23fc00bf091b002fc003400bf086d002fc21bc00bf050b002fc1aa400bf0693002fc1a340d3d005384c98014e0926005380738014e01c2005380758014e10da005384378014e11ce05d48028c133c00a304730028c0afc00a3002d0028c03840afd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2f823f800be0a16002f823d800be0d4a002f8346800be05d2002f817f800be08de002f8239800ba00bf0827002fc16c400bf0829002fc22f400bf0261002fc051400bf0141002fc209400bf0823002fc14fc00bf011b002fc1c3c00bf06f5002fc128c00bf0057002fc149400bf04a5002fc024400bf05d5002fc024c00bf057f002fc038c00bd009384148024e0a4a009383598024e10460093829f8024e091e0093815c8024e126e009382858024e1276009380248024e08fe009380138024e05fe009382c88024e0d3a009381a98024e066a03468048c20a4012306b30048c128c012300870048c1d1c012305bd0048c0aec012309370048c142c0123093b0048c06b40123047f0048c17640123) (ReplayFast.packedGroup 2 0x2fc14fc00bf006f002fc01b400bf047f002fc00d400bf07f90285400be1052002f8412800be104e002f8411800be0a7e002f808d800be0e1e002f837a800be0946002f802b800be0a4a002f8359800be094a002f82d8800be117a002f809d800be0282002f802f800be099e002f8012800be00de002f8024800be00da))))
def a18 : List (Nat × Nat) := [(1,0x2aa0440120084028012406002000e804401c004), (11,0x7142c00f306702f00c205e028013403e01d), (23,0x1c40b003f81e60c004f02000fc06102f014009e020), (29,0x7141fc0f306702780fc061), (40,0x8803f81e60cd04e824011a07e028010404000e), (41,0x5f807f03cc19a09d03f0104062011), (43,0xfe07983601760b704f02000fc06102f01740a004f01f00ec04001d), (47,0x11e07f03cc1b80c104f02740fc05e01f00dc04000e), (49,0x4781fc0f306082780fc05e020808003400e), (52,0x3f81e60c105c81f803e017), (56,0x75634c83cc18a06102d0164092045), (61,0x7f03cc1980c5060827410807e02d011403e017), (64,0x7f03cc17809a03f010407e01f), (67,0x3f81e60f106e02ec0fc07c)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3b84a2800ee0fda003b8022800ee0b7a003b83f3800ee0946003b81ea8106a003f053f000fc003c003f01db000fc075c003f0029000fc12ec003f0823000fc209c003f011b000fc20a4003f0825000fc13b4003f0555000fc12cc003f0011000fc2574003f06a1000fc1ce4003f04cf000fc1c14003f070b000fc142c003f0525000fc1844003f0035000fc17bc003f004f000fc1884003f074b000fc1d14003f0079000fc01dc003f0703000fc23c4003f0045000fc1d94003f0013000fc18d41119000f825d8003e1046000f829f8003e104e000f808d8003e1052000f84128003e001e001f80088007e12ba001f83508007e0e72001f83578007e074a001f82678007e0e0a001f83858007e004a001f82858007e0a4a001f81078007e0c22001f801a8007e0bde001f808f8007e00ee001f80238007e0032001f80058007e0afe001f81ab815aa001f04bb0007c208c001f053f0007c209c001f011b0007c1b44001f06cf0007c16c4001f060d0007c003c003f0525000fc013c003f003b000fc007c00af05d9002bc110400af04a3002bc0f8c00af050b002bc00d400af05ef002bc1fcc00af007700224007e0a7e001f84138007e001e001f82928007e009e001f82d88007e0c3e001f84118007e0c1a001f825d8007e0236001f84148007e0da6001f83678007e0522001f81448007e0baa001f82ed8007e0dfa001f837f8007e0d6a001f83738007e094a001f82128007e0b7a001f82bf8007e003e0057808f8015e00c2005782858015e00f20057809f8015e041e0057809b8015e08ea005780128015e09260057806e8015e099e005782b58015e07ba0057818f8015e054602d0801dc14fc00770827001dc14940077004f001dc12ec00770823001dc046c00770829001dc2094007706d3001dc1b3c007706a7001dc1a94007705d9001dc142c00770289001dc1fcc007705db001dc1bf400770079001dc12941199000f82d88003e0976000f84148003e104a000f80178003e0512000f82ec8003e051a000f82ea8003e0d4e000f82ec8003e104e000f82d88003e0c3e000f84118003e0c1a000f829f8003e0236000f83688003e0d9e000f838c8003e0882000f82218003e0fce000f81f18003e0a16000f82518003e006a000f820e8003e0ad6000f8007800ee069a003b848e800ee027a003b823a800ee004a003b809b800ee099e003b8249800ee01ba003b818c800ee07ba003b82bf800ee057202d28017c1b4c005f06cf0017c176c005f03f1037e4009e0b8e0027829f8009e0da6002783688009e0d9e002782548009e13760027801d8009e1046002784128009e104e002784148009e0236002780178009e004e0057825d8015e00ae005f82d88017e0c1a005f830f8017e051e005f814a8017e0526005f82ed8017e0dfa005f837f8017e0baa005f82ec8017e1186005f82528017e084a005f83538017e117e005f82bf8017e0882005f82218017e031a005f82518017e083a005f80f18017e0ad6005f80f98017e01ba0136802bc14fc00af002f002bc009c00af04bb002bc208c00af0827002bc046c00af0829002bc209400af04a9002bc1b4c00af06cf002bc004400af095d002bc1a8400af0739002bc1abc00af04cf002bc0e8c00af0759002bc009400af019b002bc017c00af00570045c0c4c0117050b0045c022c011b00350046c1f9c011b006d0046c01d4011b00910046c078c011b04a50046c071c011b044502ed4022e0a16008b80088022e099e008b824e8022e0f66008b84908176200af04bb002bc12a400af0525002bc270c00af05db002bc06fc00af028b002bc0a1c00af01e3002bc175400af05d9002bc128c1135002f8045800be011a002f8267800be002205b08013c009c005f07e70017c064c005f002f002bc004400ad002f80178025603e60092802bc14fc00af04cf002bc009400af0027002bc1f9c00af0193002bc208c00af0827002bc046c00af0829002bc209400af04a9002bc257400af06a1002bc1ce400af06af002bc017c00af070f002bc1bd400af0763002bc128c00af01ab002bc142c00af0057004ac1764012b0525004ac226c012b021d004ac0c4c012b08ab03e74017e099e005f829f8017e0236005f80f68017e03ce005f81078017e00de005f80368017e0a4a005f823f8017e08f6005f801a8017e0a16005f81898017e1286005f824980e9a004f08230013c14fc004f08270013c046c004f08250013c009c00bf005f004ac07cc012b01ed004ac024c012b0011004ac1a84012b04cf004ac0094012b020f004ac01b4012b0525004ac11ec012b0035004ac142c012b0313004ac1a34012b0701004ac0ab405d5009384148024e104e0093845e816c2004f08230013c14fc004f08270013c046c004f08290013c2094004f06d50013c1b4c004f06c50013c1b34004f04a10013c066c004f01990013c0634004f04cf0013c1754004f05bd0013c0044004f05b10013c22f4004f01410013c024c004f050b0013c24ec004f00490013c11fc004f004f0013c11d4004f0027004ac1494012b0591004ac1acc012b02bb004ac0dfc012b0355004ac0dac012b02d5004ac0cdc012b0299004ac0a740dbd009382678024e0a7e0093836a8024e0da2009383628024e0d9a009383528024e054a009380498025608ea00958013802560b22009581bf8025606aa0095816a80256056e00958159802560dbe009581948025605ba03608049c14fc0127020f0049c01bc012705250049c11fc012706b30049c0aec1271005f84118017e0a7e005f84138017e0236005f84148017e104a005f83628017e0d9a005f83878017e0dea005f82528017e0946005f802b8017e0a4a005f80178017e0022005f84ae8017e0d42005f82678017e004a005f802f8024e00ea009380488024e0a16009381898024e0e1a009383fc8024e0fd2009381508024e05e606de8048c0044012304cf0048c128c012301ad0048c17640123089b0048c0874012305d50048c10840123056b0048c002c0f11) (ReplayFast.packedGroup 3 0x5910046c1a44011b03190046c0f74011b02b90046c1ca405a5008b83698022e0d9e008b82528022e0382008b837e8176a00c308270030c16c400c3061f0030c208c00c3060d0030c12ec00c3011b0030c01e400c301410030c015c00c301370030c03b40ba9005f83658017e0d92005f82ef8017e1152005f83258017e0c9a005f841c8213a00af0525002bc013c00af05cf002bc251400af07f7002bc16f400af04a5002bc0f5c00af041b002bc0bbc0829003b829f800ee104e003b8292800ee009e003b82e7800ee003e003b82d8800ee0c3e003b8411800ee0c1a003b8007800ee0052003b825d800ee0236003b8285800ee006a003b82f7800ee1176003b83a2800ee00f2003b803b800ee094a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6cf0046c1b14011b06cd0046c1acc011b002f0046c0a34011b02890046c1974011b05d50046c1764011b06a70046c1104011b04430046c128c011b03e30046c1074011b050b0046c15ac011b00350046c17c4011b00450046c04f4011b087d0046c04dc011b04870046c17e4011b04930046c039c011b00d70046c1a7c011b057f0046c133c011b) (ReplayFast.packedGroup 1 0x11b08270046c16c4011b061f0046c208c011b060d0046c12ec011b011b0046c2554011b08290046c2094011b06d50046c1b44011b))))
def a19 : List (Nat × Nat) := [(7,0x3880fe079838413c08103f017809e020), (15,0x3880fe079838418209e04081f809e020), (19,0x1fc0f306702780fc061), (23,0x8003f81e60e105d82740fc07c), (29,0xe203f81e60de04f027013008103f018009e020), (43,0x4702000fe07983c41bc09c04c81f80c003c01d808003e014), (47,0x1d58e060f3), (48,0x38811f07f03cc1bc0c004e026410207e030008003e014), (69,0x8003f81e60bb03f01740aa01d), (70,0x7101fc0f3070830013a08103f015404001f), (73,0xe205001fc0f306002000fc020)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x80d001dc204c007705dd001dc1b0c007706c1001dc1afc0077003b0036c149400db004f0036c17bc00db05f50036c1d2c00db050b0036c211400db01410036c01d400db02410036c097400db06a50036c024c00db00110036c257400db07390036c1abc00db03250036c11a400db04610036c119c00db03a70036c133c00db05d50036c176c00db05d90036c124c00db00250036c067400db07490036c00ac00db08490036c11bc00db085b0036c0b9400db02310036c128c0475003b823c800ee0c16003b8301800ee1046003b829f800ee104e003b808d800ee1052003b8412800ee0d9e003b8240800ee0d66003b801d801b600da008d8049802360022008d84ae802360d42008d839c8023608d2008d8230802360e4a008d81d380236099e008d82ea802360bb6008d824980236004a008d80ce8023600e6008d823f802360e96008d803a8023604ba008d80168023608e6008d817e80236094a008d81f7802361282008d8102816f200e706b30039c120400e706d50039c1b4c00e703050039c0c0c00e7036b0039c11cc00e702c50039c19a400e7033f0039c1a0c0585006d8414801b60d66006d8240801b608f2006d8305801b60c06006d8411801b6104e006d808d801b60282006d8130801b60e96006d823f801b601fe006d8181801b6094a006d81f8801b604a605da801dc208c0077053f001dc209c0077011b001dc2084007705e1001dc017c00770993001dc200400770807001dc203400770813001dc1774007706c3001dc1b04007706bf001dc0c640077031b001dc0c54007704cf001dc16c400770093001dc142c00770025001dc0504007705f1001dc22ec0077006d001dc211400770059001dc076c00770849042d400be001e002f8411800be0a7e002f8413800be0236002f8414800be104a002f82e7800be09da002f8259800be0076002f8240800be0d66002f8017801ce096e00738311801ce00c20073839c801ce0c1a0073845e801ce028200738121801ce04c200738039802360c16008d823c802360116008d83a58023608fe008d802c8023601fe008d812a8023604a6008d80be80236094a008d831e802360606008d849a802360632008d80ed80236099e008d8012801b2011708250045c208c0117047b0045c00d4011700f10045c142c011703150045c1a94011702eb0045c128c011703e30045c08ec0bb100738413801ce104a00738411801ce0b9e0073801d801ce00c20073839c801ce001e00738414801ce117a00738306801ce005e00738311801ce0d66007384aa801ce0a7e007380398022e08f6008b801a8022e0a16008b818a8022e0d4a008b83468022e05d6008b84778022e07c6008b82438022e0bb2008b832d821ea00e708270039c209400e708230039c173c00e7003b0039c018400e707390039c003c00e708290039c22f400e702610039c050400e7013d0039c183400e7002f0039c188c00e704b70039c14fc00e7011b0039c1b4400e706cf0039c1d2c00e700ff0039c01cc011702530045c196c011705d90045c1a9c011704410045c0f7c011703e30045c1f9c011707ed0285401ce104e0073829f801ce10460073808d801ce104a007382e7801ce007600738030801ce0e7200738007801ce10520073845e801ce0282007383a5801ce00aa0073802c801ce08fe0073809e801ce0c1a00738359801ce09da007382aa801ce096600738252801ce00e6008b818c8022e062a008b82678022e0a16008b80238022e004a008b83b28022e008a008b80038022e00da008b831a8022e03b6088c8039c120400e705cf0039c105c00e703030039c128c00e7068d0039c01140a1500618414801860d6600618412801860b62006184ae801860636075a801dc003c00770823001dc14fc00770827001dc046c00770829001dc2094007705cf001dc14940077004f001dc18840077003b0030c16c400c300110030c257400c306a10030c133c00c307050030c009400c3050b0030c184400c300350030c17bc00c307450030c1d2c00c300290030c01dc00c300450030c128c00c301a70030c04bc0bb1003b8413800ee0a4a003b8310800ee009e003b8411800ee0236003b8414800ee104a003b8276800ee0d8a003b8366800ee0aaa003b8410800ee0bc2003b802f800ee131a003b840c800ee102a003b8407800ee1012003b8401800ee10ce003b83ff800ee107e003b82e7800ee0e72003b8306800ee117a003b809f800ee0282003b80a1800ee1176003b83a5800ee0a16003b823d800ee007e003b8020800ee01de003b8352800ee0052003b83fb800ee0c0e003b823c800ee003e003b8384800ee0ad6003b8237800ee013e003b8050800ee0146003b804881752005308210014c17840053005f0014c264c005308010014c201c0053080d0014c204c005305dd0014c1b4c005306cf0014c1b0c005306c10014c1afc005304a50014c022c005308450014c216c005308490014c06e4005306fd02ed4007e08f2001f82f98007e0e12001f814d8007e053e07fa8007c208c001f053f0007c209c001f011b0007c20a4001f08250007c2084001f05e10007c017c001f05cf0007c264c001f08010007c201c001f080d0007c204c001f05dd0007c1b0c001f06c10007c1afc001f04bb0007c003c003f0029000fc075c003f01db000fc007c007705b1001dc18340077061f001dc21240077085b001dc21140077008d001dc14940077003b0030c013c00c305f50030c022c00c306a50030c018400e707f70039c01cc012b013f004ac11ec012b0137004ac03b4012b05d5004ac0244012b056b004ac0254012f057f004bc0384012f00d5004bc133c012f0591004bc0c7c012f06e1004bc0a8c012f069d03d740256097600958369802560d9e00958358802561142009582ec802560512009582ed80256084a06fe8048c173c012300dd0048c039c012300d70048c15fc012304cf0048c1644012306b10048c0f740123031f0048c0cd4012304150048c242c012300bb0048c109412c9) (ReplayFast.packedGroup 3 0x8270046c046c011b04ed0046c1b14011b06cd0046c1554011b08210046c1784011b005f0046c2634011b08190046c2054011b080f0046c2024011b08030046c219c011b07ff0046c20fc011b09930046c2004011b08070046c2034011b08130046c1774011b06c30046c1b04011b06bf0046c17d4011b001f0046c2114011b085b0046c2124011b01d70046c01b4011b02eb0046c0c84011b031f0046c024c011b04cf0046c0504011b00250107401b60ad6006d81f5801b607c2006d82ec801b60fce006d81008244200770479001dc182c007705ff001dc180c00770823001dc14fc00770827001dc046c00770829001dc209400770821001dc17840077005f001dc264c00770801001dc201c0077))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6d8046801b60a4a006d8359801b60116006d818a801b611de006d8121801b605d6006d8049801b600da009184ae802460e720091819680e9a011b04790046c00ec011b047b0046c208c011b053f0046c00d4011b08250046c142c011b06a50046c1c24011b046f0046c03bc011b00f10046c0104011b003f0046c182c011b06070046c17fc011b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3b8412800ee1046003b829f800ee0bfe003b8303800ee0c16003b823c800ee0076006d823d801b6006a006d8078801b601de006d8285801b60d4a006d8384801b608de) (ReplayFast.packedGroup 0 0xee1052))))))
def a20 : List (Nat × Nat) := [(7,0x3880fe079837813c08103f018009e020), (15,0xaa80e105c02a413209600e806002a006), (20,0x8003f81e60bb03f01740ac01d), (23,0x38810007f03cc1bc09e03f018009e020), (29,0x7102020fe079838413c08003f013c040015), (48,0xe204001fc0f307082740fc040), (57,0x1e60be05d82c414a0a004e8268128090)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x984c68002610320009840a80026101e0009840480026100600098433800260ffe0009841f80026010e0009834d80026008200098292800260d2200098346800260a160009830880026006a00098004800560e96001580a08005600ee0015803a80056012600158023800560022001584ae800560e720015823480056074e00158267800560baa0015824980056004a001580ce800560eca0015800380056001600158016800560ff6001582b5800560cc6001583c580056106a0015800a815fa001308230004c021c001305250004c1a340013050b0004c00d4001306110004c1a440013069b0004c0254001308290004c209c001308250004c2084001305e10004c017c001306c30004c11fc001300fb0004c0164001300550004c03fc001308490004c022c001305db0004c00140013013d0004c012c001302590004c024c001300110004c2574001307390004c11a4001303a70004c0244001304cf0004c1754001304930004c094c001300250004c0674001304a50004c00b4001304730180400160a1600058276800160d8a00058366800160aaa00058410800160bc20005802f80016131a0005840c80016102a00058407800161012000584018001610ce000583ff80016107e000584c98001610020005840380016101a00058409800160bba00058368800160d9e00058022800160fda00058023800160946000583f380016012e000582ec80016087e00058210800160ad60005800480016000a009983fd802660cc60834804bc1b04012f06bf004bc06a4012f01a7004bc216c1089008b84118022e0a16008b83088022e1326008b84008022e100e008b84068022e1026008b82ee8022e0d82008b835f8022e08c2008b822d8022e0126008b82ec8022e027a008b80228022e0352008b80d38022e10b608448020c14fc008305cf0020c00ec008300870020c1a6c008308230020c209c0083011b0020c2094008308210020c17840083005f0020c264c008308010020c201c0083080d0020c204c008305dd0020c13b4008306c30020c1b04008304b30020c1afc008304810020c013c008306210020c022c008305b10020c024c0083060d0020c04fc008301410020c090c008307f70020c1d2c008308bb0020c129400830041004bc03c4012f050b004bc1a3c012f0097004cc21240133085b004cc2114013301c1004cc176c0133045b004cc1e7c0bb1009782408025e104e009783108025e0a7e009783fb8025e094a009780278025e128a009782de8025e10460097808d8025e09da009783628025e0d9a009782aa8025e1042009782f08025e00be009784c68025e10320097840a8025e101e009784048025e1006009784338025e0ffe0097841f8025e0e9a009780eb8025e0bb6009781078025e0f62009784718025e08520097849e815fa011708270045c18840117004f0045c021c0117069b0045c0254011708230045c046c011708250045c13b4011705550045c12cc011700110045c2574011707390045c11a4011704670045c0e9c011700910045c133c011705d50045c1764011704930045c00940117019d0045c23b4011700190045c15fc011703570045c0d440117056b0045c1644011709050045c240c0e950087804a8021e1046008784138021e0236008784aa8021e1052008784128021e09da008782aa8021e0d9e008782598021e0116008782408021e009e008783108021e010e009780088025e12ba0097839c8025e0d5e009782348025e08c2009782338025e0e4a009781d38025e0122009782678025e0baa009782ed8025e0bb2009782438025e0926009780128025e033a009784878025e0c26009784768025e11fa0097843c8025e10fe009780098025e0fee009783a58025e03820097801f8025e0082088c8043c209c010f00950043c022c010f06210043c013c010f04810043c208c010f011b0043c20a4010f08250043c16c4010f00930043c1834010f013f0043c0504010f02430043c1fdc010f074b0043c22ec010f04a50043c11ec010f00f10043c142c010f02eb0043c128c010f03eb0043c0f84010f05d90043c1f9c010f023b0043c08e4010f065b0043c07ec010f008702ea40256104600958413802560236009584128025609da009582aa8025609660095824a802560d4200958351802560d4e00958352802560126009582b5802560bb20095828580256027a009580a080256006a0095802280256008e009583a5802560352009580d380256000a009580048025600b20095802a82232011708290045c1494011706b30045c208c011708270045c046c011708210045c17840117005f0045c264c011708010045c201c0117080d0045c204c011705dd0045c1b0c011706c10045c1afc0117008d0045c142c011706110045c00d40117008b004ac1814012b0091004ac024c012b013d004ac0504012b0261004ac0114012b074b004ac18e4012b047f004ac0164012b00ff004ac2114012b0305004ac0c0c012b0849004ac0b14012b04a5004ac0fc4012b085b004ac16f4012b05db004ac069c012b0251004ac1764012b0205004ac118c0ba9009182308024608ce009182ed802460cb605d88045c208c011705250045c02340117050b0045c00d4011706110045c20a4011706b30045c23bc011704870045c209c0117011b0045c25540117008b0048c0c0c0123047f0048c1d2c012301410048c21fc012300930048c188c0123046102ed4022e094a008b81f88022e011605da8046c20a4011b06b30046c23bc011b08250046c208c011b06d50046c1b4c011b06c50046c1b34011b047d0046c01b4011b04090046c0bac011b02e50046c0b74011b03590046c1994011b06df0046c0bcc011b03050046c1a0c06d5008b84138022e0c46008b84118022e0236008b84aa8022e1052008b84418022e10fe008b81298022e01fe074a8036c20a400db06b30036c23bc00db08270036c209400db06c50036c1b3400db02fd0036c0c0c00db06690036c0d8c00db02f30036c1fa40dbd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3f8107800fe0e96003f839d800fe11e2003f82de800fe0026003f80eb800fe03b6003f801f801060afe0041847d801060d62004182ed80106085207b0800ac208c002b060d000ac209c002b04ed000ac1b14002b06cd000ac1554002b0821000ac1784002b005f000ac2634002b0819000ac2054002b080f000ac2024002b0803000ac219c002b07ff000ac20fc002b06c3000ac142c002b0035000ac22ec002b004f000ac0164002b0055000ac1494002b0849000ac0c64002b0005000ac133c002b065f000ac1984002b07650419400260a7e000982e78002600760009804a80026104600098413800260236000984128002609da00098362800260d9a000982aa800261042000982f08002600be) (ReplayFast.packedGroup 2 0x98411800260a7e0009841380026023600098414800260b9e00098276800260aaa0009825980026001e000980178002600760009804a8002600120015820680056064a001582d880056012600158306800560c3e0015809f80056027a001580a080056002a003f818f800fe062a003f8267800fe0a4a003f8012800fe009e003f84a2800fe0e06))))
def a21 : List (Nat × Nat) := [(2,0x6d808c03f81e60b804c02100fc038010005802800a), (4,0x1c407f03cc1bc09e03f018009e020), (54,0x1c407983701700a004e826412801c), (70,0x38810107983841700a004e826412801c), (72,0x4041fc0f307083040fc075), (75,0xdb069907981e40b2019)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6bf0003c0644000f01510003c0074000f002d0003c2114000f00750003c018c000f01d70003c076c000f0849042d400060a160001830b800060a7e0001800880006099e0001804480006004a0001825f800060a4a00018465800060026000182f7800060c4e0001801d800060016000180008001e0d76000783578001e0d6e000781c28001e0bb6000782d78001e0afe000784578001e0216000780278001e0ede0007839d8001e049a07448000c142c000305250000c17bc000304bf0000c232c000304cf0000c0094000304ed0000c1b14000306cd0000c1554000308210000c17840003005f0000c2634000308190000c20540003080f0000c2024000308030000c219c000307ff0000c20fc000308ef0000c00ac0003066d0000c15fc000300190000c00a40003000d0000c001c000300010018c1f9c006307fb0018c1cac006306630018c16f4006308350018c06440063004d0476400a60a1600298292800a60bde00298267800a6006200298033800a6009600298381800a612d200298023800a6009e0029801b800a6005205ae8005c12fc001708cb0005c00ec001705250005c142c001706170005c14fc001700110005c133c001700890005c1a84001706a90005c0e24001706ad0005c16840017056b0005c00fc001705d90005c043c0017000b001ac16bc006b004f03f0400ae0a16002b82f7800ae099e002b8012800ae11de002b8243800ae0d26002b82b5800ae0016002b801a800ae00560041847f801060322004183f3801060e5605bc801ac15ac006b050b001ac1b54006b06d1001ac012c006b00a5001ac011c006b00a1001ac11ec006b00350020c12240083035b02d0400ee0022003b8267800ee0daa003b8367800ee01ce003b8070800ee0ad6003b82bf800ee0d52003b8349800ee0d6e069e800dc14fc00370011000dc133c00370089000dc0094003704bf000dc12f400370821000dc17840037005f000dc173c00370993000dc200400370807000dc203400370813000dc1774003706d5000dc1b3c003706c3000dc1b04003706bf000dc0c84003706ab000dc0da4003705d9000dc18640037003b000dc149400370627000dc004c00370041000dc014400370499000dc0e2c00370385000dc006c008b00eb0022c039c008b00e10022c0364008b05d50022c15ac008b057f0022c1644008b06930022c0dbc008b03730022c1a7c008b05af0022c1684008b04790022c013c008b05fb0022c015c008b00790022c0414008b020f0022c040c008b01d70022c076c008b048d0022c2124008b03450022c216c008b04270022c2114008b015102de4006e0a4a001b83138006e0c32001b80088006e099e001b80448006e0da6001b83678006e0056001b80228006e00ce001b805e8006e0512001b81488006e0bb6001b82ea8006e07da001b82228006e12ca001b82de8006e094a001b82568006e084a001b800d801560afe005584b4801560c0e00b68028c173c00a300110028c133c00a303210028c0da400a305d90028c186400a304bf0028c00ec00a300130028c010400a305250028c189c00a306ab0028c14fc00a300890028c009400a304bd0028c208400a305e10028c017c00a309930028c200400a308070028c203400a308130028c177400a306c30028c1b0400a306bf0028c00fc00a305af0028c042c00a3004f0028c014400ab002b002ac011400ab0067002ac01d400ab0291002ac01bc00ab05d5002ac075c00ab01db002ac015c00ab0849002ac18fc00ab085b042240146002200518267801460926005180708014607520051835b815fa008b06270022c04e4008b013b0015401060942004180cb801060826004181f081f9a007f06af0111400ae099e002b825f800ae097a002b8276800ae0d8a002b8366800ae0aaa002b8410800ae0bc2002b802f800ae131a002b840c800ae102a002b8407800ae1012002b8401800ae10ce002b83ff800ae107e002b8015800fe005a003f82f1800fe0036003f82de800fe0e56003f81d6800fe000607e68009c1494002706270009c14fc002700110009c133c002700890009c0094002704ed0009c1554002704b30009c12ec0027038f0009c0e54002704690009c1184002700910009c088c002705d50009c176c002705af0009c0674002700eb0009c042c0027004f0009c1e74002708fd0009c04fc0027013b0009c0504002702610009c00ac0027002d0009c01bc0027074b0009c1d2400270013001fc076c007f05e9047d400ee0b9e003b81b4800ee0bb2003b830c800ee0d56003b8190800ee0a7e003b8008800ee099e003b8044800ee004a003b835f800ee0d8e003b8240800ee0d72003b8346800ee11de003b8336800ee005e003b825d800ee071e003b8234800ee08c2003b8048800ee0baa003b82ed800ee033a003b8075800ee0c52003b801d800fe007e004182518010607c200418204801060fce0041835e8010605fa0041845280106047a0050801fc1a34007f047d001fc133c007f05cf001fc0b94007f0419001fc11bc007f04a5001fc0fbc007f002b001fc16f4007f0257001fc08141281003b8346800ee0d72003b8240800ee0d56003b8190800ee0d8a003b8366800ee081e003b8205800ee115a003b8468800ee05fa003b8181800ee0d0206de8017c1a34005f08ef0017c19b4005f047d0017c1afc005f06c70017c0054005f06bd0017c0f84005f04130017c0edc05c9001582408005607de0015820a80056078602fc8004c009c001305cf0004c171c0013053f0004c0194001306c50004c1b34001308250004c20a400130009000ac1214002b000f000ac1494002b06b3000ac0054005f050b0017c1a94005f068d0017c23bc005f008d0017c01b4005f00610017c0224005f04cf0017c234c005f08d50017c1bec005f02e50017c0b74005f04070017c1b7c005f02b50017c0b3c005f02d70017c11d4005f02c9016340056010a00158041800560b62001580088133a001f007f0007c01f4001f05b10007c0044099d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x53f0003c0044000f04cf0003c0224000f00250003c2084000f05e10003c017c000f09930003c2004000f08070003c2034000f08130003c1774000f06c30003c1b04000f) (ReplayFast.packedGroup 0 0x2e08ce000b80cb8002e115e000b849081762000f))))
def a22 : List (Nat × Nat) := [(0,0x7141fc0f3070830413c09c04c01f809e041), (3,0xfe079831418209e03f013c09a04502080c005a01a), (4,0x3880fe079833813c07e), (5,0x4041fc0f3070830417c0b804f026012007e027812406002000f806402200e), (7,0x1fc0f303f008403e01d), (10,0x2000e106f033418a0bc0500274128060), (13,0x7141fc0f306f030413c09903f018009e041), (23,0x4001e60e106f03141780b80500274132060), (29,0x3f81e60c104a01f8082031), (31,0x7141e60c105f02ec13c09c)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1317 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 39, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1317 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<103) : outRef i%2≠0 → outRef i/2<1317 ∧ newAt (outRef i/2)=i := by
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
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<103 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<103 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<103 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<103 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<103 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<103 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<103 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<103 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<103 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<103 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<103 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<103 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<103 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<103 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<103 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<103 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<103 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<103 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<103 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 37, newAt (1280+i.val)<103 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1317) : newAt i<103 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_10 : i<640
  · by_cases he0_5 : i<320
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
        · by_cases he3_4 : i<256
          · have h := newPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · have h := newPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
    · by_cases he5_7 : i<448
      · by_cases he5_6 : i<384
        · have h := newPg5 ⟨i-320,by omega⟩
          rw [show 320+(i-320)=i by omega] at h
          exact h
        · have h := newPg6 ⟨i-384,by omega⟩
          rw [show 384+(i-384)=i by omega] at h
          exact h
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
  · by_cases he10_15 : i<960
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
        · by_cases he13_14 : i<896
          · have h := newPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
          · have h := newPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
    · by_cases he15_18 : i<1152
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg0 : ∀ i : Fin 64, outRef (0+i.val)%2=0 → outRef (0+i.val)/2<6423 ∧ wantedMask (0+i.val)=rootMask (outRef (0+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg1 : ∀ i : Fin 39, outRef (64+i.val)%2=0 → outRef (64+i.val)/2<6423 ∧ wantedMask (64+i.val)=rootMask (outRef (64+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldEq (i : Nat) (hi : i<103) : outRef i%2=0 → outRef i/2<6423 ∧ wantedMask i=rootMask (outRef i/2) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.H1 := by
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
