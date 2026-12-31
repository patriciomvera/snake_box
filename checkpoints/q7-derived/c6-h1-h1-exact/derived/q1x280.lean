import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2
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
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x1b303e80ff43fc1b406cf0fa482d20b03f21b258a86245874093c25b0955890078451607f01e808a022708a873806fc73161c812904ac168151858f040059003fc11b04741da0494121056415c055829d0a3828a0a240f408d821b00ec22d088421d08701a7058c15f05780ec03a40e8 else (if page < 2 then 0x2df473d1d04ba763e18d662e856a2a1457516a45a2352c407102c40a2d644052d60b5b1018b5a31644093160b5463b18d562e589461dc26a2a0827209bc26c63518aa61d81fe2938200081c201080cb9e0720b9b2e698b761d413e29181412aa0aa62a9499810086dd0fb08390fe06cd else 0x251893c43e90f643e11a0212885021250af45ec6ec1bd06eb4114421106841d40dc420107d03b40e841c42942ba3fc10f462c0211416817b3ef01153fbc0b43f28fc802c4fc1643d90763e98ef63618ae625d87a254c954257c92e340493237b492a33fc92d24c4d0237b18f962b470d)) else (if page < 4 then 0x49612e23ad0eb6647990063d58dd6270e1c387517f48d518248d92b9380ce0238118ff63d18dc34acd3048c196b49890c43434d15345cd0c495108331c8c6f31d0c7131e0c7031dd85e48cd0132dacb6a2dc0b682db4b6f2db991c63f98f3636d8c062c989a61f897425e893d43dd0f9 else (if page < 5 then 0x84c214517d453513536450301934fd13ea053414e053d3e84f713d84f5d3594e3597065b8f3f3e08f833e191f03e10f8747c4f8c47d12903e14f8847c8f8d47d52913e391f64a492d965dd976645990e63dd8823bc4eee46dd2653c45966647d8f663798c36274ed63b48ecf4695257 else 0x2d1cb4a2d253ed588d3f04fb96204fad61f4ed164358ed636298097e2610982260157452f54c355b156b531d57155c15ad56b15cc523959556c4811207953455d53c71a986a71aa155316214e30f443d3532d3dd4f6945151413d052153d35121446521c2820a0c2845255484520d44c))) else (if page < 9 then (if page < 7 then 0x3a34e893afcec23af8ec13af4ec0568167b550cdd43740dd13830e10382ce0f3828e0e34d0d3a34d4d3734d94d759754db5a3565659554de5a816595a294d95a2565433cccee526549d58f568e30e4c4c30f8c3b30f146551a5627589967059d4b922e3d67659c542a59b565e2d10b4d else (if page < 8 then 0x57815e5577d7ad465d5ba57015b95e6917445bd170561958b561577444714ee53a176e53ad7945da14ed5e9d76b5e4547f439d0df438910a445579b5e550a051bd74851c57825d110304fe17415ce97523f50fd33de8f733ea8fa057ccefc3bed5d55b495d35a896d357516d15630e88 else 0x5c016e34b512d34b492d15f798194ad56dc5b6d6dd4ab128c4a292884a1d2865af5816608d6b05ac97b45abd8115ac4001493d24c5a616955a6d7a15a5d6995e7d81d489566559ad77b599d6695de580e485920057a51ec47a51e8479d5f557d95f95ed55f757e97b657f17b85f691ac)) else (if page < 10 then 0x491d237488d21247dd1bb469d18344d50b6413cf123ba8e36356cd1b31e4baf2dc4aba29dc9a725208511bd85af155c503108c2bb09041d4060d3335cad72f5cc18014ca93274c993254c913235fd97f860a17195c0930f4c3130b4c293095fbd7f05fc982460ed2e04b712dd5bfd6fe else (if page < 11 then 0x202080520007fc1fd87ee1f907db1f3c7c41ed879c1e2c76a1d6469f1a706981a3468519e0666195864818ac61c17905cc0f0c3ba0e5838b0f0831e0f203c50f042cc0ef43b50eac3a20e6438f0dfc3560d183210c402fc0b9cdef5cd8fb44ced32e4c4d2e34b692bb4ac9298499d259 else 0x42490884201026409102140610113d70f583d3cf4a3d10f3b3cb8f253c70e8239e8e693954e4c38fcdc83618ce93398ce13374cd7333ccc332dccae3288c2e30acc263084c1b3048c072ff8bf12f90bbc2900a3e28eca2e28449f02788907240c8ff23d48ed23588cd23088b52260887)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x1f247b51ed07b31ec07af1e647881d607571d4c7521d386971a786841a0c67619b0664198c658193064b1918645190862a18b4625188061b187861618445e217785dd172c5ca17145c416ed2e44b0d2be4a992a44a8127c49e127447611d4473d1cb47150da435d0d343250c04265096 else (if page < 14 then 0x407d00f3d78f5b3ce8f3d3c8cf1f3c68f1539f4e7939e0e683998e5c396ce583924e46337cce83338ccb3344cc132e8ca4308cc3030b4c0e3050c05300490223f88fd24188eb23788db234c8cb23188c422cc8b222bc8ad2268890222487e200c7ff1fb07eb1fa87e31f887e11f787cd else 0x483120728c1206463c5ab3fd1167459514e4528c6b20fcee331a8ea43190ea21ba0b641b80e2d1b98dea1b8cb6037a0556153ca7238a8d6e29c0d6b35a4a6f29a49d5151c1a906940eb024008a02141c506e19d2673d9c166f12bd4b991d347391cd43590d142fd0be42f509041f9020)) else (if page < 16 then 0x6041807600d5615f515605f3d53c5d2d74a54995225fad5215f5d7d254817cb5f1d7c34d50fb156d96f656d168f5bd56d055f965f5b3d52958bd70c58ad6ef58a96e758a56284de56244de162254614ff53e54f850613994dc536b4d8150a50793a14db915548412b02eb0ab63fd521b else (if page < 17 then 0x3a992cf25ecf773da52f11aa4f782d2cf6b3d9cf684c0d30107fca834bd8975243090e4be12fa25e4f4e08181350f7d3065504eac4a114b54cf538a40e580c602d8365b2d83060bd82e5a0578c5a0182059fd81e607164a5d8d64c5d89812592d761603d80d5d358095d318065829813 else 0x3e5931a2f9c3eb54483ee19653c53e00ca54e08f943e616ae3e48223059011f09e932d2d312e852c15011ad06b5543d51049ed6e525454b425cc0fd157c701547c71725b425652cd5174f501305438e0d549cdfc520150d4b2147531994fb58c54dc4a2ca505da560504e952a581d34c))) else (if page < 21 then (if page < 19 then 0x52bd3c65a1481004d86dc4bb09043d64962546951b5465525201151e37395114f0c5a320f8997051c99d20e9515544cf9735694b104b170e548d51d5490d335450a45258d44a540cf934a252f44c093194ce129307752964a5179e4a557354ce4f894ce86903e457780ee02260ee4f95 else (if page < 20 then 0x48f52d84a6929b3df97203cc50e65bc8e975b34de04cb131267419ca67219c767119c366f99bd66e99b866dd9b566d19b366c59b066bd9ad66b19ab66999a5668d9a2667d99c6661993661d97c65e01224b842613bb45181b1050740c54e10fe95650ffd38904cd60953cc25a582c713 else 0xa40182e14b832e08b8d2a3852c14a852914bc52814c0527149452d1498f033c10ede3584d602e5ca4a2994cf431387061c0cf7b3a54852270c9c2270450b16352ae47bd13844dd15f4579161173c8231ae81270a1d1fb48512184869204480d20246291894519145428c2bc0f8123e)) else (if page < 22 then 0x200c050e83f30af47082fa03e605092cc04e150209141db094c4270910248440092904991f93d94567048c20431188361c40f66092451f1c280041bed2fd07d00a75bcc09907e88264eb014458216b54d3934a572110f2528e30291082f25bd6e43b0d5c650217ce005c9bc00ac02a else (if page < 23 then 0x143c3e707100324d0026604813ae51043d430d93d50fd19a7669095e0ff93861b2152c3d4812815946bf60cd4e407b944509a0a4d07bc25f4d0c27004d06cb3a1527f2088a810519311291d83156a49210101714338cdfb35c0b534748e9f58e97c2485c24a08205150948ed147e80a2 else 0x19d34e15634596960120f025e293d507540143f384547e51e5341260c6c7)))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 2 then (if page < 1 then 0x2a6107c043845902f207ac05580b502aa0bb410f8227050a034c08081450112061c04081ef042607dc01382ab02ee002418882c305f203140238193076a01340c781b502e205f406a80af06de02641cd81590776030405f808b01f6006c2488197015a06640468139006e04f42668163072e00040998023 else 0x960bdc19c836d02ce0bac01c816d01ba04dc1778265005207e40bd829f05e2017400f804f040e00d4245820908fa008408d8387001608ac25d830f07d201dc0768075037201b40ae80cf01c20f0414b81d107be00ac12e8399088a0a041c480190152066c105853d029e03e400b826f0322039c0388015) else (if page < 3 then 0x19a031c02c809d00c203940cf80e3075e003c02982fd058a00ec18084b304ce01e401282ff0082028c13e828904ea017c02181b3001a02e4152826304fe128405b818d052a12f412d823f04e605fc15382df055a000c0b0801d007e004c171845301be075c017814708aa12a40028085000e004422484b7 else 0xb041d083a302de047c15c827906120e440b484b500ae0edc0b2827105ea0b7417984c1090a03f402880db))
  (v >>> (15*(i%64))) &&& 32767
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x35c0d7035c0ae017805c035c041035c05a035c0d7035c0d7035c0bb029806e035c0bd032c0d702d40c101b001e01fc0d700840d702940ab023c0d702c8079001c06a035c0d702240d7014807300a40ad000006601b4090003804c0114040023808202d80a3018c026020c0850248002 else (if page < 2 then 0x35c0c2003c046035c0d7035c0d7035c05d035c0d701080ba02e0057022c07703000d7035c01900c80d701600bf035c0d702f8022035c01200440d7035c0a20274038035c0d7006000b00e404b035c0d702a80d7035c0bc035c016035c0d7035c0d7035c009004002f00f4084035c02d else 0x25801a01c403b009c0d7035c01b034c078035c0cd01ec0c90010091035c059035c014035c03700fc0d7011c0d7035c0d70220030035c0d7035c006035c00801d80d700040d7035c0d7035c0d7035c0d7035c0d703480d701940d7035c0d7035c0d7035c0d7035c0d7035c0d7035c031)) else (if page < 4 then 0x35c0d7035c07200a80d7035c0d700b00d700e80d7035c0d7035c0d7035c0d7035c0d702280d7035c054035c0d7035c0d7035c0d7035c0d7035c0d7035c05b035c01c02900d7035c0d7035c0d7035c0d7035c0d702e40d7012800a00300d70080043007409c035c0d700b80d7035c0d7 else (if page < 5 then 0x27c0a9035c0d0035c0a7025c0c801100d7035c0d702bc07402800d7035c05102640d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d702600d7035c0d7035c0d7035c0d7035c0d701880d700d00d7035c0d700d40d7035c0d7035c0d700ac0d7035c0d7012406801ac0d7035c0d7 else 0x2b00b4035c02301f80c7031406f01d403601e80d7035c0d702340d702500c6035c0d7035c0d7035c0d7035c0d7035c0d7035c0b300900d6035c0d7035c0d1035c0d7035c0d7035c09300a00d702540a1035c0d701c00d7035c0d7015409b035c0d7035c0d7035c0a8035c033035c04e))) else (if page < 9 then (if page < 7 then 0x35c0d7035c0d7035c0d7035c0d7005c07c035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c07d035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c02501800d7035c0cf035c0d7035c0b1 else (if page < 8 then 0x35c0d7035c0d7035c0d7035c0d7035c0d7035c05f035c0d7035c0d7014c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c056035c0d7004c0d7032801f035c0d702dc0d7035c0d7035c0d703500d5035c0d70054050000c0d7035c0ce035c0d7035c04d01900d7035c0d7 else 0x35c067035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c03c035c08702300d7035c0d7035c081035c04f035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d700f80d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7)) else (if page < 10 then 0x35c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c005035c0d7035c0d7035c0c4035c09a01840d702000cc02c00d7035c0d7035c086035c0d7035c09e035c0d7035c0d7035c0d7035c00d035c0d701a40d7035c0c3035c0d7 else (if page < 11 then 0x35c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c048035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7 else 0x35c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x35c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7 else (if page < 14 then 0x35c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7 else 0x35c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7)) else (if page < 16 then 0x35c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7 else (if page < 17 then 0x35c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7 else 0x35c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7))) else (if page < 21 then (if page < 19 then 0x35c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7 else (if page < 20 then 0x35c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7 else 0x35c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7)) else (if page < 22 then 0x35c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7 else (if page < 23 then 0x35c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7 else 0x35c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7035c0d7)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then (0x20808403a0198403a019008e1010807c0230404201f008e1010807c0330404201f00cc201f00c80470808403e01d8202100f8076100f80740230807c03a0198f84763e1198f84463c09e01f008003e01a00b003a3c09e02f00f804001f00d003a3c09e02f00f804001f00b003a3a1198e027007802000e806802800c8e02700b803c01000740340148e02700b803c010007403400c8e02700b803c010007402800c8403a015006f4036015006c201d00d8036d80ec03e01bec03e01b005f601f00e806e321118c026007002000c80580280088c02600b0038010006402800884032015004d900c805c02b0807c032017dc032017003ee01f00c805fe01900b801e20090018008002200e00600222009002800c002200e00600222009002800c004001100700322009002800c004001100700222009002800c004001100600228804401a009a20110078026200f0068026780bc03e00f9e02f008803e7807c02200fbc03e011007de011007801f6813405a00d8403a011006c3011804c00e004001a00a0024d016807401b3405a011006cd00e804401b6807402200db402200d005c9014804401324032011004d20190088026900c802400f48044012007c8044012007,0xe160de80dbb0d8d0d5f0d310d030cd60ca80c7a0c4d0c200c0a0bf40bde0b7a0b160ab20a9c0a3809d40970090c08df08b308860858082b07fe07e80784072006f306c50698066b063e061205ae054a04e60482041e03f003c203960368033a030c02df02b20284025701f301c501970169013c010f00e100b300860059002c0000) else (if page < 2 then (0x9d02e80f403e01e00ec06402abb01d80ac0377603f01d806eec07a03b015cdc25f37094cdc23f3603b00f8070037019009802d3605b01d807c03801b80c804d3605b01d807c03801b80c802d6e07701b805edc06e02700bc081c4082031820310148047880c405a011820310168047880c405a029c405a029008c101880b4053c406202f014e202f0148046080c405e029e203101780b7101780b40230406202f016e202f01680a65e12d9784a65e11f9784665e1119702b807c03001780a804c00e9702b80dc03e01800bc0540269702b80dc03e01800bc05400e9702b80dc03e01800bc04c00e9702b80dc03e01780a804c00e9684a65a11d968446580ac01e00c005a02a0120032580ac03600f006002d0150092580ac03600c005a02a0120032580ac03600f006002d0150032580ac03600f005a02a0120032580ac03600f006002d0120033580ec05a02bec05a02b005eb01780b4057d80bc05a02b94847e521119402a007003001480980480089402a00d003801800a404c0249402a00d003801800a4048008ce037014809f380bc052027dc05e029013c08184082021c20410108047081040420198202100c80470810404201d8202100e80470808403a019,0xe140db00d810d520d230d0d0cf70ce10c7d0c190bb50b860b570b280afa0acc0a9e0a700a430a1509e709ba098c095e0931090308d608c008aa0894087e0868080407a0073c06d80674065e0648063205ce056a050604a2043e03da03ac037f03510324030e02f80294023001cc019e01700143011400e600b8008a005c002e0000) else (0x3f81840be01fc205f027807ff81840be04fc205f02b813f0817c0b604f8103e81840bbf40ba04d00efd030817403b840ba04d00efd030817409b020790308167c8164092019f206102c806708164092019f206102c8127881840a2011c205102480470814409a011e205102681278814409e011c205102780478814409e049c205102781268813c09a011c205102781373c0de04f007e7817c09e047cf037814409f4d08ed3019806c02e014009a04a0066b027813409764092045004d9028812408b9c09e047003e702b813c08f8a04d0228017140ca04d022e2815409a045c5024811400b8a06502481168213ba084de8212fa084b682129a0847682119a084468008002080f80780380180082800c002080f80780380180082800c0040010407c03c01c0083f80fc06e01ffe03f01b80bff80fc07601ffe03f01d80dff01d80dc03ff80ec06e02f8203f01b807e080fc07601f8203f01d80be080fc0760379d84be7611d9d02e807c03c01d80c805401a,0xb8e0b600b320b040ad60aa80a790a4b0a1d09ef09c1099209640936090808da08ac087e0850082207f407c60798076a073c070e06df06b00681066b060705d905ab057d054f052104f204c30494046504360420040a03f403de03c803b2039c0386032202be025a022c01fe01d001a201750148011a00ec00be0090007a00640000))) else (if page < 4 then (0x10207d03d81b6040fe07d03dff03d81ac077fc0fa07b01dde428379097de425b79094de42337807c01e40ec07403401600717807c02000f20740340160071020790348166040f2075034c081e40ee0598103c81dc0d30207f03c81dff81dc0ce037f207703380dff81e40ee037b884bee212db884a6e00f003881b80d806802800c2e00f004001c40dc06c02800c2040e206d034dbc2db0207f03881bedc0ee03f01c00de06a033013bf81bc09e02ffe06f03380bff81bc0d602fe206f02780be040fa071036db01d807c03801b40d40640267d036813405bb40ca04d016fd036819405bc40da04d016fd03881b405bb40d604d016fd03681ac05b69086c081e40e2069b403a00f007003481980c8048f206902480a7881a4092029f207103480a748194092029f206903280a7c81a40ce029e206903380a6c2141b084bec212db084a6c211fb08476c2119b08446c00e003081780b80580280082c00e004001840bc05c0280083f817c09e01ffe05f02b813ff817c0b604f,0xbc10b920b630b350b070af10adb0ac50aaf0a990a3509d109a209730944091508e608b8088a085c08460830081a07b607520723070d06de067a064c061e05f005c20593052f050104d304a504770449041b03ed03d703a80344031602e802ba028c025e0230020201ec01d601c001aa0194017e0168015200ee008a005c002e0000) else (if page < 5 then (0x330158090046822810800ccc056027011a08a04200333415a09d046e682b412208dad04e824411b5a0910468216b412208d045e502a813408e046022c015d20c9054822764192099044d40260120089043021001190098048022410c0840046402a01200890430210011920a904c822724152091044e48264122089a904c8244113520910448216a4122089043e042df810b6e0020008103f01f00f00700204081c40c20418103c8184083020790388106040f2071030c081f40c20418103e81c40830207d0388186040fa079020c081f40f20618103e81e40e30207f0308106040fe071020c081fc0e20618103f81e40830207f03c8186040fe079038c081fc0fa0418103f81f40c30207f03e81c6040fe07d03cdfc2fb7f0bcdfc2777f09bdfc25b7f088df81fc08003f81e80dc05e01f5f81fc07f03d01d80dc05e01f4081fc0de05f8103f81dc0df0207f03d80fefa161be8506fa12dbe84a6fa11fbe8466f80fc04001f40f407403600f2f80fc04001f40f406c02e00f2f80fc03e81e80e806c02e00f2040fa07502ec081f40ea06d,0xc8a0c340bde0baf0b800b510b220af30a9d0a6e0a3f09e90993093d090e08df08b0088108520823080d07f7079307640735070606d706a80679064a061b05ec05bd058e055f0530050104d204a304740445041603e703d103bb03a5038f0379036302ff029b026c023d020e01f801e201cc01b601a0018a012600c2005e002f0000) else (0xe805c02a414c0a404400a3a01700b00548298110028e805c02c01520a404400a3a41520a5044f482c41520a5e9054829c113620a90538227a41520a7052d4829c14a089b1054829c14bce0af053821f9c16e0af053f382dc1520a7b705782a414fc80ac054029414408401260028413c09c04c0240041c00c0050827813809801070030014209e04e0240041c00c00508270130090010708304142099e10508264123c20a104e82478414209d04ce0828413a099e1050827c123c20a104f82670414209f04cf0828413e09dc1050827c13bc20df050827f7c13e097047df828413e09be106e828413b780a004e826812808c00e6e02f014009d04d02500394209d04d8257841b20a104cec02e014009904b0250111700a004c825812808800c6c028013209604a0220031b00b804c825812808800c5f82dc13e097d604f026012e092043005bc41a20b1048e802c012208e0460220021a00b0050024411c0880086882c4142091d10588244113a20a1048822744142091046d8828412208dd10488234113620a1048823f4412208f044e8824411e08da1048823c11b620af048823eb813c090047822810c00ece057024011e08a043003b3815c09e047822810c00ecf057827c11f9e09f048823ebc13e091047d0827412208d,0xecc0e760e200dca0d9b0d6c0d3d0d0e0cdf0cb00c810c520c230bf40bc50b6f0b190ac30a6d0a1709e809b9098a095b092c08fd08ce089f08700841081207e307b40785072f06d906aa067b062505cf0579052304f4049e046f041903c3039403650336030702d802a9027a024b021c01ed01be0168011200bc008d005e002f0000)))) else (if page < 9 then (if page < 7 then (0x3e817c0bc05d82c813403afa05e02ec1640aa04d00ebec1760ab01dfd82fc17603bbf05d82ac077f60bd05d80eef41760ab01ddf82f417603bbf05e82ec1377e0bd05d82afd817c0b805b82c814c096f605f02e016e0b204b00dbd81700b7059029812c036f605f02dc1640a604b00dbdc16e0a701bfb82fc16e037bf05b829c06fee0b905b80dee416e0a701bdf82e416e037c005882b81580a804800c3c01800b105702b0150030f005882b81580a804800c3c01800b105702a0120030f006002c41580a804800c3c41620a9048f883041620a9f105882b4123e20c105882b7c41620ad054e082c415a0a9f105882bc123e20c105882bfc41620af054f882c415e0adb105782b4123820b105782b6c415e0ad054f702f81600af055029805ddc0be05782a814c08e0175882bc14e08fb105782ac11f620af055829fc41da0b1056de02c015a0aa0520230059d80bc05802b41540a40167602f01600ad0550230059d80bc05682a814808c0167602f01600ad0520230059da0ad0528237b41620ad046f682c415a0a5ed05682ac14bda0b105682aefc1760af055f502e815c0ac0558288055d40ae05602ac14408a0157582ec15e0abeb05d82b4157760ad055822eec15e0ad055f883a41620a9b805802a414c0a404400a3a01700b00548298148028,0xf1a0ec40e6e0e3f0e100de10db20d830d540d250cf60ca00c4a0bf40b9e0b6f0b400b110ae20ab30a840a2e09d80982092c08d608a708780849081a07eb07bc078d075e072f070006d106a20673061d05c705980569053a050b04b5045f040903b3035d032e02ff02d002a10272024301ed019701680139010a00db00ac00560000) else (if page < 8 then (0x7f837c19e09fff070837c13fc20df067827ffc1c20df067fe03741b40d406602700b9fa0dd0668277f41c20dd04ef0837419a09dfd070837419bf00e006c83581a80c802c7003641ac0d406402600b1f00d906b035019009802c7c8364192099f90708364133c20d90648267e41c20d9064f0034419c0cc06402400a1e20e10688247c41a20c9048f883841a20c9f10688334123e20e10688337c41a20cd064f8834419e091f1070834419fe20d10678327c41a20cf066f703781a00cf065031811ddc0de068033c1940c602777034019e0ca063023809ddc0de068033c18c08e0276f833c11e04fdf067832c09ffa0ed06e8337c41da0d1066f603701a00cd0650230099da0cd0628237b41ba0cd062f6833419608ded06e8334197da0cd0658317a01b00d00648318188048e90648314113d20d90648317a41920c7062f3833c1920c7cd062821408b920c50428116000c105f02f01700b00204001820be05e02e014004080830417e041c105f82840830106082fc143fc0c005f82e815c09e01f7f030017e0b6057027807dfe0bf05b827ffc17e0bb05bdf82ec16e09fbf05d82dc15ffe0c105f82df0417e0b704fe082fc1760b7fa05f02f01760b2055026af81780bb05902a813403a,0xe5b0e2c0dfd0dce0d9f0d490d1a0ceb0cbc0c8d0c370be10b8b0b5c0b2d0afe0acf0a790a4a0a1b09ec09bd098e095f0930090108d208a3084d07f707a1074b071c06ed06be068f0639060a05db05ac057d054e04f804c9049a046b043c040d03de03870330030002d102a1024b01f501c6019701680139010a00db00ac00560000) else (0x7f83f41f60bb8003e41ec0f407403601710007c83d81e80e805c01e2000f907b03d01b00b803c4001f20f607403601700788003e41e80e806c02e00f1f20f50748367e41ee0f5074ff03e01ee0f206b02d80edfe0f707382dfe41ee0e705bff83e41ee0b7fc07c03d41e40e406a01d2000f107703b01d00d00384001e20ee07603a01600708003c41dc0ec06802c00e10007883b81d00d005801c2000f107603a01a00b00387883b41a20b18083c41da0e98083c41de0edff077839c15ffe0ef07582bffc1e20ef067f883bc1ce0afff07883bc1cfe20ef07582be020fd07883b7f01e00ed075039019806cfc07683a81c80cc05601b3f41da0e5056f883b419a0adfd07883b415bfa0f10768337c41da0e5056f883b41d60adf107683ac19bfa0f107683afe01d20e60720320150068f10748324153f20f107482a7e41e20e9064f883a41ca0a9f1074839c153e20e90738327e41e20e9073fb03b81d00e706302980cde80ec07403941880a40324001c20de06e03601a00a08003841bc0dc06c03400c10007083781b80d00500182000e106f03601a00a00304001c20dc06c0340140060e106c8344143c20dd0688287841ba0d9050f083741b20d1e106f8344143c20df06c8287841be0d9068f0837c1ba0a1e106f83741a3c20df06e8367f81be0da06b033813c05e,0xf530f240ecd0e760e1f0dc80d710d420d130cbd0c8e0c5f0c300bda0b830b2c0ad50a7e0a2709f809c809980969093a090b08dc08ad087e084e07f807a207730744071506e606b706880659062a05d405a505760547051804e904ba048b043503df0388033102da0283022c01fd01ce019f01700141011200e300b4008500560000))) else (if page < 10 then (0xeb035f481a79c0cfca065e1030ef817f740bbb2059d1028e68137240937e03fbd01edc80e6c40635e02fad016d580aea40534e027a5012d080867c03f3a01d9900ccb805e5402b2601391008c7803e3401b1600b89004c041fc0fc07c03801800808083c41c20c18083e41e20c18083f41e20c18083fc1f20e18003fc1f40f607703780fd0007f83e81ec0ee05f01fa000ff07d03d81bc0be03f4001fe0fa077037817c07e8003fc1ec0ee06f02f80fdfe0fa07b03b81bc0be03f7f83dc1de0dfff07d83bc1bffe0fb07b83be020ff06f82fe000fd07d03d01d80dc05e4001fa0fa07a03b01b807c8003f41f40f407602f00f90007e83e81e80dc05e01f2000fd07d03b01b80bc03e4001fa0f4076037017807cfd07a83b41bbfa0fb0768377f41f60f506efe83ec1ea0ed8083fc1fa0fbfe07e03ec1e40ea06d01ebf01f60f2075036817407afe07d83c81d40da05d01ebfc1f60eb05dfe83ec1d60bb,0xae80ad30abe0aa90a940a7f0a6a0a550a400a2b0a160a0109ec09d709c209ad09980983096e09590944092f091a090508f008db08c608b1089c08870872085d0848083307dc07ac077c074c071c06c5066e061705c00569051304e404b50486045603ff03a8035102fa02a3024c021d01ee01bf01900160010a00b4005e002f0000) else (if page < 11 then (0x3f813809303f0073f013809303e0073e013809303c00727012607300e78027012607000e70027012606000e67027012604e00e66027012604c00e64027012604800e60027012604000e5d027012603a00e57027012602e00e56027012602c00e4e024c04601c9e04e024c03c01cfe04c024c0fc018fc04c024c0f8018f804c024c0f0018f004c024c0e0018e004c024c0c0018ce04c024c09c018c804c024c090018c004c024c080018ba04c024c074018ae04c024c05c018ac04c024c0580189e04c024c03c0189c04c024c038018f807982400f0010f804801e00e6010f806602400f004c0087c03201200780240043e014609003c0043e01200780118043f812609003f0043f012609003e0043e012609003c0043e012007800980424c12007300878024c12007000870024c12006000867024c12004e00866024c12004c00864024c12004800860024c12004000857024c12002e00856024c12002c0084982400460109e049824003c0109c0498240038010980498240030010c505d82dc08a03b01bf14189c5022404103fe07ffd03efd81efe40f3ee077f503af881c7bc0dfda06d,0xd220ce60caa0c6e0c3f0c030bc70b8b0b4f0b130ad70a9b0a5f0a2309f409b8097c0940090408c8088c0850081407d8079c0760072406e806ac0670063405eb05a20566052a04ee04b20476043a040b03cf03930357031b02df02a30267022b01fc01c00184014800ff00e900d300bd00a80093007e00690054003f002a00150000) else (0x3e019809303c0133c01980930380133801980930300133f819009303f0123f019009303e0123e019009303c0123c01900930380123801900930300123f818009303f0103f018009303e0103e018009303c01030012607302078030012607002070030012606002067030012604e02066030012604c0206403001260480207f02e812607e01d7c02e812607801d7002e812606001d6602e812604c01d6402e812604801d6002e812604001d7f02d812607e01b6002d812604001b7f02b812607e0177e02b812607c0177c02b812607801757024c0e602ef0057024c0e002ee0057024c0c002ece057024c09c02ecc057024c09802ec8057024c09002ec0057024c08002efe056024c0fc02cfc056024c0f802cf8056024c0f002cac04981cc059e00ac04981c0059c00ac04981800599c0ac0498138059980ac0498130059900ac0498120059800ac04981000595c0ac04980b8059fc09303f008ff012607c011fc024c0f0023e0049818004780093020008eb812602e011d6024c058023fe04f024c0fc01efc04f024c0f801ef804f024c0f001ef004f024c0e001ee004f024c0c001ecc04f024c09801ec804f024c09001ec004f024c08001eba04f024c07401eae04f024c05c01eac04f024c05801e,0xe7e0e420e060dca0d8e0d520d160cda0c9e0c620c260bea0bbb0b7f0b430b070acb0a8f0a530a1709db099f0963092708eb08af0873083707fb07cc07900754071806dc06a00664062805ec05b005810545050904cd04910455041903dd03ae037f0350032102f202c302940258021c01e001a40168012c00f000b40078003c0000))))) else (if page < 18 then (if page < 15 then (if page < 13 then (0x7003201380600240073f817409c03f00e8039f80ba04e01f007401cf805d02700f003a00e7002e813806001d00733817409c02700e8039f00ae04e01e005c01cf805602700f002c00e7f027813807e00f0073f013c09c03e0078039c009e04e018003c01cce04f027009c01e00e5d027813803a00f0073f81f009803f01e0031f80f304c01f0031fc0e004c01f80c0018fc07002600f806000c7e033813007c0270063e019809803c0130031f80c804c01f0090018f806402600f004800c79830013004000c66030013004c0200063201800980240100031f80ba04c01f0074018f805d02600f003a00c7002e813006001d0063f815c09803f00b8031e60ae04c00b8031c00ae04c018005c018ba057026007402e00c7f02b013007e0160063cc15809801600638015809803000b0031740ac04c00e8058018fc04f02600f801e00c70027813006000f00633813c0980270078031fc09c04c01f8038018fc04e02600f801c00c70027013006000e00633813809802700700317409c04c00e8038018fe07e024c0fc07cfe07c024c0fc078fc07c024c0f8078fe04981f80e7f809303e01cfe0126078039ff03c012607e0387e03c012607c0387c03c01260780387f038012607e0307e038012607c0307c038012607803070024c0e6060f0070024c0e0060fe067024c0fc04efc067024c0f804ef8067024c0f004ef0067024c0e004ee0067024c0c004efe066024c0fc04cfc066024c0f804c,0x10c7107e10350fec0fa30f5a0f110ec80e7f0e360ded0da40d5b0d120cc90c8d0c440bfb0bb20b690b200ad70a9b0a520a0909c00977092e08e508a90860081707ce07920749070006b7066e062505dc0593054a050104b8047c0440040403d503a60377033b02ff02c30287024b020f01e001a40168012c00f000b40078003c0000) else (if page < 14 then (0x7e03e019007c03c0123f01c00c803e0180091fc0f306001f8081f80f306001f0081fc0e006001f80c0040f307003000c0040fc06603000f804c0207003301800600260103f01900c003e0120081c00c80600180090040fe07e02e80fc07c01d7f03e017407e03c00ebf01f00ba03e01e0075fc0e005d01f80c003af807002e80f006001d7e033817407c02700ebe019c0ba03c0138075c00ce05d018009c03af806402e80f004801d70032017406002400ebf01f00ae03e01e005df80f305701f005dfc0e005701f80c002ef807002b80f006001779838015c0600177e033815c07c02700bb8019c0ae030013805de60c0057010005df80f805601f00f002cfe07982b00fc02cfc07982b00f802cf807002b00f00600167983801580600167e033815807c02700b38019c0ac0300138059fc0fc04f01f80f801efe07c02780fc07800f7e03e013c07c03c007bf01e609e03e007bf01c009e03e018003df00ce04f01e009c01ee006702780c004e00f7c033013c078026007bf019009e03e012003d9c0c804f013809001ef3060027808001efc05d02780f803a00f7c02e813c07801d007b8017409e03000e803d980ba04f013007401ef3057027805c01ecc057027809802e00f7982b013c02c00f6602b013c04c016007bf81f809c03f01f0039fc0f804e01f80f001cfe07002700fc06000e7e038013807c0300073e01c009c03c0180039fc0ce04e01f809c01cfc06702700f804e00e7c033813807802700738019c09c0300138039f80c804e01f009001c,0x1197114e110510c9108d104410080fbf0f760f2d0ee40e9b0e520e090dc00d770d2e0ce50c9c0c530c0a0bc10b850b3c0af30ab70a6e0a2509e909a00964092808df08a3085a081107c8077f073606fa06b10668061f05d6058d0544050804bf0476042d03e403a8035f032302da0291024801ff01b6016d012400db009200490000) else (0x750368197681a40cb940479c0cbec0be05bae04700bf702b811fb817c0af6c0af6c0ab5c0abf407a02df405a01dfa04101ec101e80b7e80f4077e80ec05b0407a03bf203900cf901c80a790148067c810407304072019f203901bf203700cf2037014c101c80dfa8056500afa025f4073d4067980979019f6037019e50168096d0148096b011f4032015d8034017e00d005dc012007a803400b14012005a802400b1802e600bed4757e8072dd846afd30685fe07e03e00fc07c03c7f03f01e607e03e7f03f01c007e03e0183f81f00e003f01e00c1f80f807001f00f0060fe07e03380fc07c0277e03e019c07c03c013bf81c00ce03f018009df80e006701f00c004ef807003380f00600277e03e019807c03c0133f01c00cc03e0180099fc0f806401f80f0048,0x937091608f508e108cd08ac088b086a084908350821080d07ec07cc07ab078a076907490728070706e606c606a50684066306430623060205ee05db05c805b505a1058e057b055b053a051a050704e804c904ab048c046d044c042d041a040803f003d803c003a8035f032302da0291024801ff01b6016d012400db009200490000))) else (if page < 16 then (0x3ac1cfd60e5e7072ef835c12fee0df06bec835c12fbe0d906bea831412bea0d5062ee835418be6093db049f9836f5c127e60d7db06bea824fcc1abb60d5d706af203501980c80628213901a80cc0628210089fa0bd04efe82f41777a0bb04ede82ec15b820bd05dfc82e416f720b704cdc82dc153820b905bfa02f01700b20520253d414bea0bdbd052fa82e6e414b7a0b9b3052f282b414b5a0a5042f282a414b520a5042d682a414b660939b049cb824e541273608f045cb823c10f8a095042e2823410b8a089042d1824e4c1172608793042fd03a8157e81d40cbf40f2075da06b015e7023809f4819c08fbc0d2067,0x782076d07580743072106ff06dd06bb0699067706550640062b0616060105ec05d705c205ad05980583053a04f104cf04ad048b046904470425040303e103bf03760361034c03370322030d02f802e302c1029f027d025b02390224020f01fa01e501c301a1017f015d013b0126011100fc00e700c600a500840063004200210000) else (if page < 17 then (0xbf03f80fe076037016c09e03e01dc001f20f607a0324170078b002000c205e02e01400410006082f81760b805782a408100070830417c0bb05c02740810007e83d01d80e105d82740f9c20b804c825812808800c70830417c0bc05c02bc15a040f106482e015a0a904400a2000e106082f81780b804f8102000c105f02ec17009f04c8102000e106082f81760b804c8102000fd07d03d01d80bb03e4001fa0fa07a037017607c9600f006002d01500900192e03700f806002f015009a000fd07a03c41b80bc05681f2c006102f01700b00500107f833c17c09f04d025811c01ee105f027c134096047007a000ff07e83d01b80bc05d81f2000fd07a03c41b80cd05d81f2c008003081780b00500107c030011408604201e00812c01e00ec06002f01680a40192f05402600b003801800a404c02000c8023b419a0c5058028012208e0084001fa0fa078838419a0bc03e6f02f814009f04d025b0417604101dc001fa0f1077033c19a0b003854828013209604a02468812408a0430213981ac0ce063821b8a04d024fe83d41cbf20f5072fe83e41ebe60b3fb079fb83cfd41e7f60eb055fd83ac197de0eb055fd83bc1d7da0eb055fd83b41d7de0ed075f3831c14fee0e7063f7839c14fde0e7063fb83bc1cfd20e7053f4839c18fee0e9073f783a41cfda0e5062fa83b41cbd20e5062fa83a41cbe40ea0730390145e60e7,0xff40f830f2c0ed50e710e0d0da90d530cf00c9a0c360bd20b6e0b170ac00a690a1209ae095708f4089e083a07d6077f072906c5063a05d70573052a04fb0497044e041203d603b30391036f034d03380323030e02f902d702b502930271024f022d020b01e901c701a501830161013f011d00fb00d900b700950073005100150000) else (0x7e03e01e009304081078a0fe066032012607efc07c02b012608102080b3fc1c20c005f024c08002100c8047a815c0ac055824f0015004101f00f00700300148098048019008fe03e01300930408104031c20b804c824c111f80f8064024c102048020fe03e015c093040810405d9c09e048023c114086fe07e0380126081020ff03f01f00930408106000f107603a01a00affc07c0380126081020f08330178093016804401bc20c805c024c11002900880270012005002080f8078038018008002200c0047003741980c005e02b012609002f01600a0040018003be01c00c004982040ff500930144001fa0f4078837013a09304801f37017809d0498247f41c209f04e824f601700990498244031f20e105c026412609100c4001fe0f6073039017c0bb054029c1270007f83d81c20cf05f02a014e0938003fc1f20f607883b81c20be05d82e01600a704981f80e10007c83d81e20e505c50018008002080f007002f01070833c13e093048d801c008003081700ae0500104b808203e01b80bc054011003c7809e03e010007c0340168f01640ae03e010007c035e20ef072033c1273a07f83ec1d603e01e00ec06401a8003801820be05e02e013c09c04c01000413c09c02e00f8078037010007c03a01a00c803b8419e0a004f824c1230007c83c41c20c905c02c0127900a804982401131804c016004001900b0023bc1620a8053824f841820be05b82c006f550127820b702080df7817c09f049824411fcc0ae054029c1270007f83e41e80e005b8260126078be050027c12608ebe03f010007d03a018409a03c016ec02e0140099049fa83a01600a90534001e20ee074034015a0918003f41e20ee074033c19a0709601c40d803c01d80bc05a024e28334193e40ef07483901560a2f80600260100079034016008203e01e00e00400190047a03041760b70520253c81de0e406782bc1459e0af051024811e084,0x15e7159e155414fe148e145213bb1365132912d3127d123411eb11a21158110f10b910560fbf0f0e0ec50ea30e320df60dba0d710d1b0c9d0c2c0b6d0b230abf0a830a1f09bb0964090d08d1086007d5073e06f50691065505fe05c205790561053204e904ad043c0400038f0353031702c0025c01f801d5018c00db009200490000)))) else (if page < 21 then (if page < 19 then (0xd805b8264126091e505e02e01520a60498223f01da0e706602b3f01980bc04e824c11801c94046016e0a803400e006e0300148080032008b0038010006102f013c09202000cc041fc0fc078830412607cfc06782f814009303e007bf01e209303e0103e010007903b01d00c205e02c0140070020e506282f0170093e907282f0170093e907382f81700b7049ff03f01f60ea049fe037017809304601f0039f80e006e8330127ce0be05c02dc126036fa06082f81760aa049f082dc13209304456027813009301b80b002f2c02680ec06002f01680a403b9c09e04e024c09c041010ca015c0ac054024c0d003701800227813809804981040433c09c04c024c08202100ec001fe0fa072037817c0b7055824e000ff07d039017c0bb05b82bc156093fe07c03c0126081020e082f81780b804080c7f41c20bc04e824c1238009802080f807003001000740320160044001fe0f6073838419e0beff07883bc1c80938003e01c20de06e0340190093fc07c03d41c80938003c41dc0e8068030015c0a804801c0061e20ea06082c4156093f805401e40ec07403401600700300148098049f008103c81d80e806803081780b805001c0082b01380930480237701780a004e824ff81f00e004982040830007b83c41d80e705801c2000fd07a03ac1760ad03e4001fa0f407883ac17607c8003fc1f40e705f02e016e09303f7282ec150093040fc038012608103e81c6400c205e02e0160092030014808002200cfe07e0300126081038fe030012608103f81c78a0e5066fc038018009304081c7a01c20df06e832418c0c4fe07c03c0180093040ff03e01260810388107f81f00f0070024c103fc0f804c024c10207100c7f03c01c009304081078a0e5064fe03e012609004081c4021b80bc056024c09a011006ff03f012609004081c4021ea0f0072824c102041,0x152814ec1496145a1404136c12fb12a4124e12121188114c111010c7108b10350ff90fb00f670f2b0ed50e710e1b0daa0d610d0b0c9a0c1c0bd30b8a0b410ab70a600a2409c0098408f908b0081907820746070a06c1066a061305bc054b050f04c6043c03f303aa0387033e02e8029f0256020d01b7016e014b00f5009f00490000) else (if page < 20 then (0x1d00e2e0ea03576b07c01e3b51d041e4072eae0f203971419c040e28338181c502701038a0c0027710175c401d71016dc401b76b07f01fbb583f00f9d58e5fc50ddbc10dbbc08db7b68d67b60d63ac0d13ab8d0fa20cbfa18cbba10cb7978c6f970c6b968c678d8bf78d0bf38c8bef7e8ba77e0ba37d8b9f6a0b03698aff3a89873089372688bf17886f0d87f7fd0f4f7e1abe4c2ffbe85a76a023011000c0044eb07d01eadc15c09e02f010406e030017808003e00ebf02000fe07a03b013c07d1c04e017007803b010007c03a0148f02780bc03e01b808003e01a00cc6013004901c008003201600a7983200910007883b01a00cf05782465804101e00b405402400e8047cc1c00d9064026280080038810407c03c01c0080023cc0d6064031c10d1804c016008203800e8064011fe0f2077839019e0a2ff07c83d81e40e106f82e01250006102f01600a003e010007c03400eff07903c41de0e40514e80f403e01e00ec05401a,0xb3d0b0b0ae60ab40a8f0a6c0a490a260a0309ed09d709c109ab09860961094909310919090108e908d108b908a108890871085908410829081107f907e107c907b1079907810769075107390721070906f106d906c206ab0694067d063f061a0590053904c8045703f303d1037a031602da0269022d01c90180011d00a000570000) else (0x2d2022009002800c00484808802400a0030012760ea03d01b80d806b02500aa5e0ea03d01b80d806b02500aa5a0ea03d01b80d806b02500aafe0ea03d01b80d806b02500aa6e0e603b01b80d0067023009a7607401e00e006402400a4bc0e803c01c00c80480149681d007803801900900296103a00f007003201200525207401e00e006402400a5c40e803c01c00c80480148f81d007803801900900291903a00f007003201200528207401e00e006402400a4740e803c01c00c8048014f487520be01f7560be01f7a43a905e00f3aa1bf82e016403801975037d05c02c8070032df06a60aa0156a4327053029004c024d5865a0a40126342fb82b805d7e0b9e0ac016658301050026804001ac985f60a004d0080035970c660c002065e31a82e8075740b4a0a204f008803d748b520a20115d02d38288045738b4a0a20116002d504b025002c014bf85aa09600b4c307a01d3811bb41c0060db86b106b03500ac054db46af06b03500ac054db86b306b015b6d1ac41ac056db06c306b015ad415f413809800e0062d315f413801cb4c57d04c0062d4047022001c008b4811c00ee5c70307303900cc064e8071507503980d4066e5c705073019b961c5c1cc066e5c7050720193961c0c1c8064e2c6ed0720193821b6c1b405ae046d906d016b6d1ac41a8054db06af06a0153581a1c19804cb005550490240024010afc5550480043ab1cb41d406a,0x10460ffc0fb20f4e0eea0e860e220dbe0d670d100cb90c620c0b0bb40b5d0b060aaf0a580a270a0309d20987093c090b08c0088f085d082b07e007950763073106e506b30681064f060405d305ae057c053004e404b20480044e040203d0039e0360033c02f002a402720240020e01dc01aa01780146011400e200b0006400320000))) else (if page < 22 then (0x13805c022009004001e00a0030013901680ac02200c805402400a0035e02741340990488233880ae04e00c005e02d00f80740235f81240900090043d01b007c03b01800b405402400d7203801900c505601a80cc06002280b2501180540260070030014809804001900b0046500a801b80c005a0290130022000ff07c83941700b705481e38811f05401a00700300148080032008cd05e028013a093ae04801b80a003e01b80c005e029010006402200eae03700f807803b01800bc05a0240070032320bb05702780dc03e01d80c005e02000f805801df80f2072030017c0b405902700640253009003c8140092037018008003e019008803ab812006e02800f807603001780b404001d008803bab1c0c1c807f037819009fc00cd05f02e015c09e04e018008002f00fcf02600bc05801f008003e01900b0038011d58e060e403501980c90006082f81780b80488102a00ec06801f00dc0640300148098048016a804800e006002d014809804001d00880380115006801e00e006002d01500a404c00cf106682f015a0aa04880b25e07401d80e006403001780b405202100efe02000fa07a03a01b007c03c01d80a8035c4080030417c0b80488102200900278124060029010004401d5007403400f007003201800a404c02400a7a03700f807803b01800bc05402600d420090018008002400c004ae04f01fc09e03e01800bc05402000f806a000fd07d03e419a0bb03e5601e807c03b01800b405402000e80680192c05600f006002d015007400b0007f83f41e80cd05e02ee580ac01e00c005a02a0088016f20ac01e00c005a02a010007403400c9e03f81f409e03e01d80bc05a02000f8076e016e0b005482901320879402a00d00300148098011e40f1077839019e0a2f907883b81d80d005878833c19a0a905102801240910426782881240910478213f81e60e006f827b880cf05d813f0015806c02080ec07002f0168090041f00f304c010407328054012407003001480980493a03f81f407c03c01d80bc05a01f00ed801c008003f81840b004f0248083e41e60f106c02e38a0c005d80ef801be0da06b033813dd40da066032c115fc0f807b83981adc80d4066032008802400a0030012d207203501980c8022b7808802400a0030012da022009002800c004,0x1a2119b2194318fa1889184a17db175e16c6166215fe1580154414a01416137112f5125e11ba116110d7104d10010faa0f200e890e0c0db60d2b0ca10c4a0bd90b4f0ad30a7c09f2099b091108ad085607f2077406ea0694063d05f405ab053b04f204b60486040903cd036902eb027a023e020e01c50189014d00de0094004a0000) else (if page < 23 then (0x11804c0160070037010007c032014a804e00f006e03001680a404c02000e8068032011a080f0076030016808003a00baa800a0030013401980a004e024411c08a04402131a17dc1800ae037010407c03c01c00b404c02000771009e041018008002200c00479830017e0b7054827c10fb80bc050027413408cf306783141600ad054826012a0910450042ec1600ad052024411602cf3054827012a091044f1015c09c01780b403e01d008da4af94006001c408203e01e00e0041800b705702780bc04101f00f006e02f015007c023e609e04c025c10d3c09802f012407c03b01b808003e01d00cf982f016e0ad0548252000f307883001700a903c0102780bc05802780f803e01900b00440111e03f816c07c03b010007c02d3804f0268104078037010007c03a01a00cf5638183cfcc182091bc03b01b807c03a0190065e02c015a0aa0520232b815804d02280f807803001780b4054026012003a580ac026811407803001680a80491c04e017007801f00e80640191e04f017807c03b010007c03a00ed006402c01500a004c0244118084ae05401a007c03b01c00dc06002f01680a401d1804c016006e02000f80640113007d03c81840920450100074033e60bc05d823411603a8003c41dc0cd05682440e1740afa0f304e00725c0ae02780f806002f015009a500a801b80c005e02d0148022e703f01e607c9482b00d603e01e00c005e02d0150098049c08d5e0f3f3070037419809cfe03f81f40ec06e02780f806002f013007f901a80c8037017809c0440120050013880c105ffc03681ac0d405701e005dc505b810006fc4019d701b80d803e01e00dc06002f01680a8053c407002f81780aa04981f80f8060be02000fa07903601ac07803bf2075039016e0a9053eec34c83681ac0d4f607703a01ce0cf06482dc152066e206c02680f006002f01680a80400110074b00d803c01800b405400c8e027009a03c0100074034014e202b80ec03801800bc04c02000f805801d7c04001f40e806c02e00f3ab1c0c0d406603247007802d0100074034005,0x179517241680161c15ea157a14d3146f141913d0134612f012a712431238122d11c9112510e9105f10160fb20f350ed10e470e220e000dab0d620cbe0c4d0be90b780b080a710a0d099d095408fd08be085a07f607c40739071406d8064e05d205af0559052905130489041803b4036b032c02bc023301dc017800ed009600570000) else (0xe284041e20ee07683a81d00e7072034019e0c506002fc1780b805b82c81600ae056029814409e04c024410c08404001b007c036d604f026012e086ee074039c1ae0cf05b829bc41da0b705782a7c81e20ed05c02c015a0a9053028b0013c093048008403b3c08003f81f40ec04f01f00ec04001f00e803a580fc056027012609003e010407802a0127083741a20be04f824f8419a0bc04f8274127b80bc04e824c119c506002dc06fdc0be05802bc15408eee05f02bc1540a604766027012008d0450213801bc0c005f027c13809a04c02580411804c0160070037010007c03a019,0x70c0570053404de04a2043203e9035202c7027e023501f901c90180013700ee00710000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1489 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<6611 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank) i else 0x200000000000000000000000000000000000000000000000020002659000018021918550444102005100001000000000004040000000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<6612 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<6612 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<6612 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<6612 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<6612 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<6612 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<6612 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<6612 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<6612 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<6612 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<6612 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<6612 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<6612 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<6612 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<6612 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<6612 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<6612 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<6612 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<6612 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<6612 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<6612 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<6612 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<6612 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 17, refAt (1472+i.val)<6612 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1489) : refAt i<6612 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<6612, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1489) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<6612, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1489
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x85841980216105e008583f5802160a2e00858405802160a2a008581a680216098e008583e2802160a020085836180216088a008583b180216076e008581d1802161546008585508021609aa008581538021604be0085812d8021616ba008583318021606ce008583a98021609b20b74803bc27a400ef0517003bc202c00ef034d003bc131c00ef04e9003bc2e6c00ef07c5003bc136c00ef0505003bc140400ef0801003bc10a400ef02e7003bc2e6400ef0301003bc0bf400ef0893003bc1eec00ef07b3003bc1eac00ef04bf003bc097c00ef025b003bc098c00ef0ba1003bc0e1400ef0389003bc01dc010b09f70042c0e64010b039b0042c05fc010b01630042c1114010b03bb0042c0edc010b03b50042c212c010b045f0042c2054010b03670042c2e7c010b07f90042c1fd4010b04c50042c0a24010b04cd0042c1e7c010b0b6f0042c107c010b047d0042c021402f7017b0103c0944040f023f038c405ee0e2a017b811c81c4202cb04f700b2c106c02cb041700b2c13c402cb07f301f44058e10160163821e8058e0fae016383ed8058e023e016383f681262023f050d024240216010a011f83848047e0e2a011f83588047e0dfa011f832f8047e0e22011f83468047e030a011f80378047e02d20ad68042c081c010b01630042c0214023f011f00b2c1b5c02cb071900b2c1c3402cb06b500b2c1b1c02cb009f00b2c033c02cb0049055d4058e0d0e016383368058e0d02016383498058e0c62016380bd8058e00ea016380b282b5a023f075d008fc0214023f0163008fc0e5c023f011f0104c019c041306b90104c1c3c04130049045d4058e0c720163832e8058e0cb2016380248058e02fa016380a98058e02c60984808fc0214023f0755008fc059c023f0397008fc048c023f0067008fc0634023f011f0104c0824041706cd0105c033c0d79020980bd8082615260209802f81aa2040f06e10103c1bac040f064f0103c1b9c040f06a30103c19ec040f017b0103c01fc040f0167056b405fe13d2017f84fb805fe09b6017f83e2805fe05ce017f81a6805fe0852017f817e805fe04c6017f812d805fe04be017f825f805fe0602017f83d9805fe0f76017f8449805fe09f6017f828b805fe1016017f828a805fe098e017f85cd805fe0a0a017f8280805fe0a1e017f8222805fe0776017f81db805fe076a017f8425805fe08be017f8262805fe0a06017f840a805fe0512017f81b3805fe0f3e017f8266805fe173e017f85b7805fe0ff2017f83fa805fe083e017f823e805fe03f2017f80bf8081e040e020981048082e0dd2020b825c819f2041302090105c1b7c041706790105c1934041706a10105c1b6c0417017b0105c021404170165056b408260412020b833a8082e0c56020b83338082e02f6020b80448082e02ce0ad68104c1e24041307550104c1d94041300850104c05c404130b050104c084c0413020b0104c047c041303970104c18ec041300cf03214081e0c960207836e8081e0cee020783718081e0db20207834f8081e0dca0207803f8081e02d2020780c282b5a03f3023300fcc091403f3024b0389405fe040e017f80fc805fe0cd2017f8342805fe0c5a017f8344805fe0d06017f803a805fe02ce017f80bf82b5a03f3076500fcc143c03f3020900fcc1ab403f3070700fcc1c2c03f306bb00fcc1b2c03f3004900fcc1e2403f301f9010fc027c158d020983b280826010a020980b8808260412021f80248087e00c6021f80348087e041a021f84ce8087e0e920b048104c1a9c041306af0104c02040c69020783b28081e0a1e020781138081e0412020780b88081e0a92020780fc8081e02f6020781038087e0456021e82a4c02140a9304b902a4c19940a9306b702a4c1c040a93004902a4c05f40a93016502a4c054c130904b980b8812e6010a04b983b2812e60eaa04b983c4812e6160a04b98109812e6041604b9808f812e6072e04b98324812e6019e064081cbc1d54072f016704c5408260eca02098287808260972020983a98082600fe0209839980826008a020980918082604160209808f80826072e020983c480826162a020981048152615e6054980fc81526019e06d28113c089c0a93068f02a4c19ac0a93068b02a4c18bc0a93067f02a4c01d40a93018502a4c05a415ad022783b28089e0a1e022782a48089e03f2022780bd8089e043e0227811381546045605518104815460e82055183c48154601fe0551833981546013e067082a4c1a440a93066f02a4c18cc0a93016702a4c01d40a93017d056b412ee0a1e04bb80fc812ee133e04bb81158081a09730645025cc19840973063d025cc18dc0973006f055640e5e0da20397806781b0200ef0ba1003bc0e2400ef0385003bc136c00ef07c5003bc0b9c00ef034d003bc10a400ef02fd003bc098c00ef025b003bc097c00ef0301003bc1eac00ef07b3003bc1eec00ef0801003bc2e6400ef09e9003bc145c00ef080b003bc145400ef04c7003bc13a400ef0505003bc140400ef03d1003bc2a9c00ef045f003bc2e7400ef0513003bc112400ef039b003bc0e5c00ef04b9003bc12ec00ef0b9f003bc111400ef09f3003bc2a8c00ef084b003bc2ba400ef0367003bc25cc00ef04c5003bc142400ef0551003bc01dc0a93059102a4c158c0a93054b02a4c16240a93058d0040c02041671007782b5801c600ee00718035801c600e20558803bc152400ef007702ba415ae0ad6058582bd816160a92058582b7816160aea058582bf8161602d2058583ad816160f12058580a98161602f6096c82b5c2e540ad7056102b5c189c0ad705f902b5c2ce40c2d055182a8815ae0bb2056b82b5816160bb6058582c282e8e0baa0ba3803582ce2174304db05d0c1f14174302e705d0c0d341743042905d0c0bf41743025b05d0c097c1743030105d0c1eac174307b305d0c1eec1743080105d0c2e64174309e905d0c145c1743080b05d0c13a417430b9b05d0c14141743050105d0c27d4174303d105d0c2a9c1743045f05d0c144c1741) (ReplayFast.packedGroup 3 0xa990104c033c041308c30104c04ac017d020781e88081e0fd6020783ee8081e1016020781a68081e098e0207821e8081e0fa2020780bf8081e1542020783eb8081e04c6020781528081e054e020782618081e05020207859b809f202ff083300bfc20b402ff07ab00bfc1e6c0f81008584f480216169a008584f88021617360085838b802160daa008580e38021202c707eb00b1c131c02c707c500b1c137c02c707cd00b1c1ea402c70b5900b1c2dac02c7079b00b1c2db402c70aab041f4021613ca0085839080216169e008585948021613aa008584e8802161396008585cd802160daa008584f480216169a008584f8802160d660085801280216165a008584de802160df2008584fa8021607a2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x18d858f806360d9e018d80fc806361532018d80be8063602d2018d84ba80636031a00428105c082c042707650109c07e404270a990109c0824042708c30109c1a5c0427063f0109c1afc042701990109c05f412e9020b83528082e0caa020b85ab8082e0dea020b80128082e02fa020b81168082e12ea020b80cb802e2041307690104c07e40413) (ReplayFast.packedGroup 0 0x18d83f3806360fc6018d83ee806360d92018d8323806360d36))))
def a0 : List (Nat × Nat) := [(56,0x1c009c04c024c04201f), (59,0x3c41da0ea07382fc16e0a90510278122036), (64,0x4c01f40f2061024811403a019), (66,0x3f81f80f307883b41d40b705602a414409e04881f007c036), (143,0x1fc0fb07903a81b40ba), (177,0x1e60cf06282ec16e0b005682a4144091), (178,0x10007c03841b80d40680320140098), (189,0x3f81f80f807002040f8041), (191,0x1e60c505e02e0152085), (198,0x3f81f00f3070030015c09e04c01f409e0490170080028008), (252,0x1fc0f807002040fa041), (259,0xfd07983c41da0cf06282ec1700ac054828812203a), (260,0x7f03e01e60e006002b813007d037010407c02f01680a804c020), (261,0x4001fc0f807983c41c00c005c02b81580a904f02600fe07d037013c09203e01780a804c020), (459,0x8c02600f20610208074032008), (605,0x10007f03e81d80d805c02780f807803b)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x139838f804e60a6a0139829e804e60a6e0139829f804e610760139809b804e60272039b82a080e6e16f2039b848480e6e140a039b850980e6e1376039b816080e6e147e039b84eb80e6e1382039b84e980e6e139a09c681ccc043c073304e101ccc027c1631039184f780e460fa2039184f680e46108a0391825b80e7a0713034501c4c1ea4071307c501c4c10a4071302e7018040e1e13d203878083827b206df0535057b40db606da036f83fd80dbe0ffe036f84ff8284206db09e101b6c1c7c06db0a1701b6c286c06db07fd0508409fe0986027f83c7809fe0f26027e8188c27a406230b1b0188c1d3414cd019b83a68066e0336031180498025a058309dd0160c0b040623031101b6c1dac06db07db0505404f60f06013d809e80db60f0a036d855480db6012e036d839480db60eae036d853e82af204b70797012dc096c107d00ed83b9803b60eea00ec819cc2854067307fb050c40c4613b20311850680c460ede02c08184c11b4057101d1827f807460a1e01d182828074603b201d1853c8074603a20309828680c260a260498817ac1fc405eb079b03eb40bbe045609ec8175c277c05d7076d0175c1dac05d709db0175c28b405d707e1050740b0613ba02c18160828aa006f04d3001bc27a4006f09ed001bc00e4006f004b00314000600e60001801b80006000208a8816fc220c05bf088101e440b0e0e9e0b7e80bec008402fb017d0161c055c058700610161c064410b902c184ec80b060fc202c183ec80b0613ba02c1850680b060eda0a0a815cc144405730801015cc1ffc057304a9015cc12ac0573050d015cc122c090d02ad844080ab609f602ad83ff80ab60fc202ad841f80ab6151602ad817580ab6079202ad83fb8108a015b00ad0156c1d14161502ab828b80aae0a2a02ab81d180aae074202ab832980aae107606508153c0f2c054f03cd03eb40a960ff202a5826680a960f3a02a5816180aaa050b04690142c1f24050b050b0142c1444050b0aed0142c12c4050b04550142c114c1005028180478218204fb0469013ec1f2404fb0987013cc144404f30469013cc12d4095d0275826f809d604ee0275819c80c7a028f07ed00a3c1fbc10c90145826880516002a014580da805160ece0145802b80516028e01448139c1f3404e704df0139c0c7c04e703230139c1ebc04e70309041f409c609aa027185c180b7a04c702790131c09cc1515025d839b80976011e025d80668025a047f0275011fc09cc107d015380a9808fe02fa08528115c27a4045709eb0115c146413dd0227859982d8a043f0a2505b14084e14460b628105c28ec16c90179852082d9202ef0a2705b1405b613be016d8505805b602ee016d80bc805b6141e016d83f0828c2029f016d00a7c053c041709df0105c282c041707890105c090c041708970105c08540417087b0105c22fc041701770105c28c4041707e10507407de0cb601f7841d8195a03d7069900f5c1a7403d7069500f5c1aac03d70755054d40666019e00a680b3c1c0c02cf083b037e4046e0dda011b841d81bc2011307550044c022402370167008dc046c033301f700f54061e0ea6018780448061e030e019980cc8046a0413022d0104c090c0ded020783798081e107606ee80b1c1d5402c7008900b1c059c110d0085838280216107606fe803bc27a400ef0517003bc202c00ef034d003bc131c00ef07c5003bc136c00ef0505003bc01dc010b02ad0042c0e44010b03870042c27d4010b02850042c0f44010b008500b1c2c4c02c70b9900b1c200c02c70aa700b1c10a402c7045f00b1c0c0402c7051300b1c112402c707b300b1c25ec02c7036700b1c212c02c7046b00b1c0b3c0979008581e880216050a008581c380216071a00858405802161736008583e2802160fba008583f58021616e2008580428058e04ba016380c68058e107e016382208058e076e016381d78058e1546016382608058e0582016381388058e09ba03108042c20c4010b082d0042c1f74010b080b0042c0d34010b04c70042c136c010b05010042c0a9c010b02a50042c0a04010b07990042c0edc010b02cf0042c2c9c010b07d70042c10c4010b086f0042c0bec010b04450042c1eec010b050f0042c11240931007784f4801de0a2e00778405801de069a00778263801de0f8a00778282801de0a020077803b802161006008583ee80216105e0085841880216169a008584fa8021613e2008581e880216010a016382888058e08a2016380b18081e031a0207810380826088a020982248082608be02098259808260862020981e0808260fae020983cc80a9a040f080b0103c0634040f04510103c1444040f03d10103c0d34040f04c70103c136c040f07a90103c21bc040f02fb0103c1f5c040f04590103c1e64040f04b30103c0f04054d018d812e8063604c607d680b1c27a402c70b4d00b1c27d402c7045100b1c0f4402c7083300b1c20bc02c707e300b1c1fac02c7051700b1c145402c7034d00b1c131c02c707c500b1c141402c7088b00b1c0edc02c703af00b1c0e8c02c70aa100b1c0a9c02c7025f00b1c096c02c70b5d00b1c263402c7036700b1c0f2402c702f500b1c128408bd008584f4802160a2e008584058021600ee0085840180216169a008584fa8021607a2008584f880216106600858417802160fc6008583f5802160a2a008581a680216098e00858274802161736008583e2802160a02008581ca80216151e008580b180216040e0085822280216010a018d844580636076e018d81d7806360746018d8551806361542018d81538063604be018d812d8063616ba018d841f80636131a018d81b3806360982018d826c8063605de018d80c68082606de020981b6809c2031b025f00c6c12fc031b04d500c6c265c031b03d100c6c2d34031b083300c6c20c4031b082d00c6c1f04031b04cb00c6c2da4031b02b900c6c0b54031b037d00c6c2a7c031b099100c6c1374031b03c900c6c2a44031b050300c6c115c031b018d0104c082c041306fb0104c08240d89) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x37f0187c1374061f08230187c0c5c061f0313018740e8e074203a384ee80e8e141a03a383b680e8e0ede0a2e81d0c1c7407430a0901d0c1dac1451039b857b80e6e140608a2809cc1c9402730723009cc281c0273052b009cc274402730af7009cc272c027309b9009cc2714027309bf051e404060e860101839e80402026705170099c1454026709fd0099c1514026705470099c27ec0267071f0099c14d40267053d0099c14dc0267053f0099c04e4026705430099c24640267088b0099c15040267013301cdc04c407370b7901cdc284c07370a0501cdc0b04073709bb01cdc275c07370a3f01cdc274c073709c101cdc2734138d0139828b804e60a2a013984fe804e60a8a013982a3804e613f6) (ReplayFast.packedGroup 2 0xeee0f4a03bb83d980eee0f7603bb84f580eee13de03bb81db80eee070603bb82c080eee071603bb800f81692026f0515009bc04dc0a2d03b783d980ede0f7603b784f580ede13de03b781c680e0a076b075d01dac042c076b024f01dac01e4076b075504c740ebe0f4e03af83d280ebe13de03af859080e0a061f0a430187c0df4061f))))
def a1 : List (Nat × Nat) := [(0,0x46013005800f8064022007), (27,0xe2047807c02000f806401c00b), (59,0xf107683a817e0b70548288122036), (66,0x7141f80f806603200f8078), (68,0x3e018008003c81d00d006102080f8078019), (86,0x4b015806c01800b405400c), (118,0x9b02d80ae04701f00e006e032), (128,0x4e817403e01d80e405401a), (141,0x7141c00cc06403000c0040), (153,0x7141f009003c0040014006), (155,0x7140ca04d), (156,0x1ac01980a2048013002000b), (158,0x2500a8033813c09004702280c0052024011004802000a), (162,0x19807102e014009a04a016808003a01a), (163,0x4001fa0fa06a831417607c), (167,0xe086b107e03801a807d03c81840a804f02680f005a020), (169,0xb002000c2058027812404001f), (177,0x7c030013008003c81a00c204101f00f0032008), (179,0x7141f80e006603200f8060), (182,0x1c10d620d4030817c0a804f), (187,0x5a804e0260038018), (188,0x5d0051027804401e), (190,0x13c06102e016009e03e010007c034011), (195,0x38018008003081780b805002080f8078019), (198,0x3901a80cc06282a4122089), (204,0x12c05601b008203c01780b404800c), (205,0x9402a00e206701b80c0052024), (232,0x12f07e83d01b80bc03881b80d806b028012806002a), (245,0xf806603001740ae05602780d804c020809004001e), (251,0x7141f00cc06402600f0018), (259,0x7141f80cc06403000f8040), (260,0x3f81c00c004081f40f2040), (261,0x1738144022), (265,0x1698130018), (271,0x169813801c), (275,0x2e803cc13801c), (277,0xe2031408a03b), (287,0x15a0a2049024411a086), (301,0x3141520a20490244114089), (302,0x9402a00d003801b80bc05a029), (305,0x1d40da06582b412208d), (312,0xe006f030017c0a104e0268130096), (313,0x7602ec1600ad0510248118086), (314,0x3b01780af056829013a091), (316,0x3fc1f40f9070837817c0b7), (318,0x7f83e81f20f207082f816e092), (319,0xcc056024c12008d), (320,0x9701b807c03701800bc054029), (322,0x2000ff07d03e41e40be05b82bc1520a2), (338,0xdf04c025c12408f), (339,0x3c41c80d4068833c18a084), (341,0x38a0c004c0214080018), (342,0xee074039c1ae0d0067833018c0af0510248114084), (348,0x7f83d81dc0e706f036817c0ba), (352,0xe046b1), (353,0x8c02600b0037010007c032014), (367,0x3c81c80de068033c1940c60578288124084), (373,0x1c10d66055), (375,0x71018a045), (378,0xe4066032018a095), (388,0x7f83b81ce0de06d02f81740b7), (391,0x1978c6a0fa07682f01640a5051026811403a), (392,0x7102e207401e00a4048014), (412,0x3971c140cc064), (438,0x74037681a80cc064), (439,0xafc0f804902400f0010), (451,0x71008203f), (452,0x1e20e705b82b4152028), (456,0x7101fa0f106082f81700b0), (460,0x6e03600f007603701800bc05a029), (461,0x2bf0240024010), (464,0x36c1abc1ac0d4), (465,0x70235783681ac0d4), (471,0x3880fa06082f0154093), (474,0x5000f207102080ec03e011), (475,0x3880fa055029413e09a), (477,0x1c407d02b01540a504980b002200f)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd300ebc223403af015b00ebc075c03a5005782298015e0a22005783dd8015e0f26005783c88015e0f1e0057822d8015e10a2005784898015e045a0057802b825ba08b70b2102424015e08a6005782888015e0f5a0057826b8015e0f7e005783dd8015e13d6005783e28015e09b6005784f78015e13da005784f48015e0a26005783f58015e0f2a0057802b8116e0a02045b822d8122e071a048b81bc8122e1642048b81c58122e06be048b82c38122e0932048b82d38122e1226048b846c8122e0b76048b82798122e077a048b81f98122e0ebe048b84938122e013e048b82f08122e0ada048b85b38122e1006048b800a8122e0a4e048b82148122e0152048b81a68122e016a048b817e8122e1686048b812f8154a08b70057022dc114c08b709ed022dc27a408b70113022dc144408b707ad022dc135c08b707bf022dc1eec08b709eb022dc1f1408b709ef022dc144c08b707eb022dc1e9c08b707a3022dc1e4c08b70791022dc1e3c08b707a5022dc1e5408b70485022dc214408b705a7022dc244c08b708d9022dc08d408b7075f022dc249c08b70b9b022dc10f408b70b13022dc200c08b708f7022dc16ec08b7036b022dc259c08b70815022dc0e0c08b7081b022dc124408b7045b0245c117c091703cf0245c0f74091705e30245c149c091701c70245c008c091708e10245c034415c9045b83f48116e13de045b84938116e0f26045b821e8116e1516045b84f58116e1736045b82dd8116e0f46045b83c88116e0f4a045b81a68116e08b6048b82938122e11aa048b82b68122e16ce048b822c8122e10b2048b82628122e0516048b854e8122e07f603c68242c1444090b09eb0242c1f14090b09ef0242c144c090b039f0242c251c090b034b0242c243c090b086d0242c21dc090b006d0242c08d4090b045702da401b613d6006d83e2801b613de006d843b801b6158a006d843c801b60916006d82d8801b60942006d8298801b615f20458802bc114c00af0511002bc1efc00af07bb002bc27ac00af07c5002bc27bc00af09ed002bc144c00af049b002bc0de400af00570036c236400db090f0036c0d2c073d005783f58015e0f2a005783d68015e13de005783dd8015e0f7e005782898015e0936005782408015e1006005784f58015e1626005784f68015e06f6005781bc8015e0a1a0057824a8015e08a6005784f48015e10ea005781f78015e00ae006d82d3801b60b6a006d8452801b6046a006d81a5816c200af09eb002bc1e9c00af07c5002bc1e8c00af036b002bc205400af0967002bc13cc00af09ed002bc27a400af0113002bc144c00af075f002bc115c00af0235002bc11f400af0459002bc121c00af0485002bc238400af048b002bc01b400af0049002bc015c095301030254c26040953009f0254c1284095305bb0254c179c0953033d01994128613d604a183e28128613de04a184f48128610f204a1845281286069605c48245c27ac091709e90245c15b4091705770245c0d2c1149048785698121e0bce048781ee81192090b05310242c149c090b034b0495411f61722047d8436811f608ca05e6822cc27ac08b309e9022cc161c08b3058f022cc0d2c1149045784f58115e0f8a045784f78115e0a26045783f48115e0fca045783ef8115e0bd6045782bd8115e10f2045785628115e128e045784368115e163e0457829b8115e15f205908229c144408a707ad0229c1efc08a707bb0229c27ac08a707c50229c27bc08a705130229c1fac08a707e90229c1f9408a707a70229c1e8c08a707df0229c1e5408a7023d0229c08e408a702330229c114c08af0619022bc16d408af092d022bc189408af0927022bc2c4c08af0803022bc10a408af0457022cc0dac08b30815022cc116408fb0495023ec119408fb0463023ec21d408fb03dd023ec2e4408fb033d023ec15ec08fb0537023ec164408fb0b67058f411660b6a045984f4811660e96045984f58116611420459826b811660f76045984f78116613da045983f4811660fca045983d3811660f46045983d0811660fbe045983d2811660a02045985cd81166163e0459847b811661536045981c18116609aa0459824881166125e045982bd8116600fe04598041811660aba04598420814da08af0625022bc16d408af09e9022bc1d2c08af09eb022bc228408af04d7022bc1efc08af07bb022bc27bc08af09ed022bc1fa408af07e5022bc1f7c08af038d022bc0de408af038b022bc164408af0499022bc126c08af0b1f022bc0fcc08af0501022bc2a6c08af006f02bd4114e13d2045383a58114e13d6045384508114e04660453811c8114e047a045382888114e0f5a0453826b8114e0f7e045383dd8114e0f8a045384f78114e13da045382898114e0f4e045383d18114e08a60457822a8115e08f6045781788115e085e0457817c8115e06d6045782d88115e071a045781bc8115e07160457824c8115e0936045782e28115e0a020457854d8115e1216045784788115e07e60950822ac27bc08ab09eb022ac27a408ab07eb022ac1e9c08ab07a5022ac1e5408ab0361022ac11ac08ab0803022ac120408ab0383022ac208c0935045384f68114e0eba045384f48114e0e96045384f58114e1142045381198114e04720453811e8114e0226045382888114e0f5a045383df8114e0f76045383e28114e0a26045383f58114e0f2a045384748114e0c36045382db8114e085e0453823a8114e08f6045382788114e07ca045381f08114e08d6045382af8114e0bee045384018114e08920453829c8114e01c2045380048114e010e0453808e8114e0246045384c58114e1676045382be8114e0b26045385c78114e04fe09788224c0f740893034d0224c11740893081f022f40b8e09ae02e383c780b8e0f2a02e3849180b8a088b009f0222c071c088b025d0222c03240501041f82c98107e0466058681f4c175c07d3088b02ea40e160f4e038583d280e1606fa038581c282a3a0783051501e0c145c0783013701e0c04c4078305ab01e0c222c0b51) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2fd81b080bf608d602fd82ef80bf60aa602fd840180bf6089202fd829380bf6001202fd813480bf605fa048b82718122e067a048b82428122e09160499823281266104e0499841280e0a091705bb0245c1d7c091704d70245c1eec091703cf0245c0f54091705e30245c2384091701c70245c008c15c9048583d3812160f4a04858411812161042038280ebc27b403af075f00ebc142c03af07ad00ebc135c03af07bf00ebc1eec03af09eb00ebc1f1403af09ef00ebc144c03af07a700ebc1e8c03af05ed00ebc115403af087d00ebc11ec03af05df00ebc13f403af02f100ebc10bc03af036b00ebc179c03af037900ebc0e2c03af01cb00ebc126c03af0ab900ebc16ec03af050100ebc178403af) (ReplayFast.packedGroup 2 0x1d7802b8075e0a1601d782298075e13da01d784f48075e022601d783d68075e0f7e01d783dd8075e13d601d783e28075e09b601d784f78075e0a2601d783f58075e0f4e01d783c88075e0f1e01d783d28075e0f2a01d782d38075e03ae02fd811780bf6046202fd82f380bf60bca02fd821780bf608ea02fd823d80bf607c202fd81f280bf606c6))))
def a2 : List (Nat × Nat) := [(43,0xe203e01580a9052824c10207f), (54,0x1c408003c01c20c105f02b015209e04981c0080030), (235,0xe203001580a9052824c10207f), (369,0x1760ac0540294126081), (450,0xe283e817e0bc05d82dc154093), (480,0x1c5056024c0ca02c), (500,0x38a0ba049813009003a), (527,0x3f018009e04982040fe01e), (546,0x5401fc0d004f01f00ec07003701800bc05a029), (548,0x8003c41d60e807082a4122070), (553,0xe202b01520a504982040fe041), (554,0x38810007e83e41ee0f407202f012607c), (555,0xe203e01c20be05e02a413809304081e008002d), (556,0x1c407082f815209e04981c008001e), (557,0x3880f806082f01580a904982040fe040), (574,0x10007703b01d00e106e82f81780b804f824c0e0040), (578,0x1da0eb05f02f0176093), (579,0x8003b81d80e807082f81780b804982440e0040)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5610250c21040a7502f9831480be613de02f984f680be613d602f981c680be606f202f982ca80be610ca02f9803780be607e6057e8178c127c05e302fd0178c140405e300570178c0bdc05e306290178c16e405e309e90178c0bb405e3074b0178c27ac05e308a10178c1eb405e304d70178c1efc05e307bb0178c1f1405e309ef0178c27b405e305130178c1e9c05e307a30178c142c05e304550178c11ec05e302f1017cc10bc05f302f90250c0dac0943090b0250c23c40943038d0250c0e2c094305610250c1654094305cd0250c01d41535049f802b8127e05ee049f82dc8127e13da049f81768127e0eba049f84f48127e0e96049f84f58127e1142049f81c38127e0f5a049f83df8127e0f76049f83e28127e0a26049f83f58127e0f2a049f82878127e0492049f81228127e11ce049f84748127e0c3a049f82178127e08f6049f823a8127e08d6049f82788127e07c2049f81f28127e1006049f82fc8127e0ac2049f82248127e0a76049f80708127e010e049f80048127e023a049f80918127e1316049f859d8127e0afe049f82ca8127e171e049f813f825e205fb02f7017ec0bb405fb0057017ec1eb405fb07bf017ec1eec05fb09eb017ec1f1405fb09ef017ec27b405fb0513017ec1fac05fb07a7017ec1e8c05fb0795017ec18a405fb049b017ec125405fb0379017ec120405fb0b13017ec200c05fb036b017ec11ac05fb0967017ec205405fb092d017ec252405fb0911017ec118c05fb0465017ec21d405fb034d017ec0cf405fb0b9100eb40bde05da02f7802b80bde0f5a02f783df80bde0f7602f784f780bde13d602f7828980bde0fd602f783ca80bde071e02f7822980bde08d202f7823680bde100602f7824280bde090602f7817b80bf611c602fd82878126a05ef07bb017bc1efc05ef02ed017bc27ac05ef0513017bc1eb405ef0057017bc114c05ef0469017bc27bc05ef038f017bc1fac05ef0795017bc11b405ef0803017bc121405ef0483017bc0bdc05fb07a5017ec1e9c05fb0383017ec253405fb04f5017ec209c05fb030d017ec137405fb09ed017ec1d7405fb09e9017ec228405fb0387017ec0ff405fb02fd024fc143c093f0245024fc23fc093f08ed024fc1644093f0b5f024fc14dc093f03dd024fc0d3408c102fd828980bf60f5a02fd84f580bf613de02fd81c780bf60fd602fd83ca80bf60f7602fd802b80bf608a602fd823680bf6100602fd824180bf60f4a02fd83d380bf6070602fd84a680bf607fa02fd81fc80bf609ea02fd818680bf609ba02fd824280bf608d202fd84f680bf605da02fd83ae80bf613d202fd845080bf6070e02fd83df80bf60f4602fd83d080bf6093602fd830580bf611f602fd82e580bf60b2602fd801280bf6019e02fd85af80bf6134202fd829c80bf609aa02fd803a80bf61082055e817bc144c05ef0505017bc092405ef049b047f40bb600ae02ed83d680bb60f7e02ed83dd80bb613de02ed84f580bb60a2602ed83f580bb60f4e02ed83c980bb60f2202ed83c780bb60f4a02ed83ca80bb605da02f782d380bde0bde02f781c780bde08a602f7823480bde08da02f7817e80bde10a202f7840180bde090a02f7824180bde070602f784a680bde061a02f7841380bde07fa02f782c380bde091602f7812080bde0f7602f782f380bde093202f7823080bde05ee0464824cc16ec093303dd024cc103409330405024cc149c0933092f024cc034409330af902b64122e0f7e048b83dd8122e093605ec8229c27ac08a709ef0229c0e3c08a707c50229c1fac08a707a70229c1e8c08a707a50229c0dac08a70b130229c120c08a703830229c209c096102fd82f280bf613de02fd84f580bf60a2602fd83f580bf60f2602fd83c880bf60f1e02fd83ca80bf608d202fd823680bf6122e02fd842880bf6100602fd82f380bf6048602fd8493825ba05db00570176c1eb405db07bf0176c1eec05db09eb0176c1f1405db09ef0176c144c05db07eb0176c1e9c05db07a30176c1e5405db0b210176c0e7c05db09470176c0d2c05db02ed017ec0dac05fb02fd0229c01b408a7061d0229c183c08a704690229c11b408a706190229c200c08a702430229c121408a704830229c126c0c3502fd84f580bf60f4e02fd859080bf60f8a02fd83d180bf60a2602fd83dd80bf6073e02fd817680bf606d602fd81a580bf600ae02fd83d680bf60f7e02fd817e8114e08a6048b82348122e0c2e048b81238122e08aa06288229c27bc08a709eb0229c144c08a707eb0229c1e5408a7090f0229c248408a7046d0229c200c08a704850229c120c08a7049b0229c185408a7024d031240bf613d602fd83d380bf6164202fd83e280bf60f4602fd828980bf60f7602fd81cf80bf605da02fd81b580bf6073a02fd856280bf613de02fd843c80bf600ae02fd83d680bf60f7e02fd83f580bf60f4a02fd83ca80bf610da02fd843b80bf6126202fd80eb80bf608d202fd823680bf6100602fd824280bf6090602fd81c180bf6129a02fd820380bf6093e02fd817e8114e0b6e04538120816d205fb0b21017ec144c05fb09eb017ec1f1405fb0ac5017ec241c05fb09ef017ec21dc05fb086d017ec21e405fb0457017ec090405fb0963017ec172c05fb0b6702c94075e0a7601d782dc8075e0b9a01d782ca8075e16ce057e802bc1eb400af07bf002bc1eec00af09eb002bc1f1400af09ef002bc144c00af07a7002bc1e8c00af0511002bc114c00af005700ebc075c05fb0b21017ec21e405fb0ac5017ec0e7c05fb02ed017ec0dac05fb02fd0245c08bc0917023b0245c1154091706150245c240c091705cb0245c21b4091708770245c164c0917057d0245c2d9c0b6d02fd84f580bf60f4e02fd80eb80bf6164202fd83e280bf60f4602fd828980bf60f7602fd822980bf6073e02fd817680bf606d602fd81a580bf6128e02fd802b80bf60f5a02fd83df80bf600da02fd830780bf6046202fd822a8186a00db09eb0036c1f1400db0b210036c0e7c00db034b0036c21b400d9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2f783d380bde0f4602f783ca80bde087a02f781ea80bde109202f781bc80bde090202f7858980bde100602f781b580bde085202f7840a8119205e304d50178c0bb405e3057f0178c0fcc125d02ed826a80bb60f4602ed83d080bb600fe02ed804180bb60ac202ed8420814ea00af09ef002bc27b400af09eb002bc27a400af0513002bc1e9c00af07a3002bc1e8400af07a5002bc1eec00af07bf002bc135c00af00570176c0bb405e308a10178c1d2c05e302f70178c16e405e3049f0178c18a405e302fd0178c140405e302f1017cc24b405f30949017cc249c05f30b9b017cc23dc05f305cd017cc2a6c05f304d5017cc0be4092303830248c12440943092f0250c15fc0943007f0250c020c0943) (ReplayFast.packedGroup 2 0x17cc27ac05f307c5017cc1e9c05f307a1017cc27bc05f307d1017cc1f0405f30839017cc136c05f307eb017cc1e8c05f30795017cc123405f30481017cc2c4c05f30803017cc0dac05f30429017cc205405f302ff017cc119405f304bf017cc13bc005902f784f780bde0fa202f784f580bde0f8a02f784f680bde0fd6))))
def a3 : List (Nat × Nat) := [(43,0x3880ac0548294126081), (54,0x7102000e106082f01580a904981c0080030), (235,0x1c407f02b815809e04e024c12007e), (374,0x3f815209303f010404201d), (376,0xfe07e83841780a904981f8082021), (379,0x7102000fd07883901c20cd054824c0f8070), (380,0xe204402000fd07d83c417c0a9052024c120070018008002200c), (553,0x1c408003fc1ec0e405e02a412607e), (581,0x8003e81d80c0052824c0f8040), (588,0xe203c41c20df06883001780ae049810005a01f)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5fa8045c16d4011705370045c184c0117008b0248c23740923000f0248c004c0923057b0248c0fd40bfd0009802b8002613d6000983e28002609b6000984f78002613da000984f4800260a26000983f5800260f22000983c7800260f2a00098248800260a1e00098119800260492000981228002611ce00098474800260b720009830e80026085e0009825a800260b9a0009806780026013e0009825b800260a760009825c80026001204cb817f8132e097e04cb825e8132e08ee04cb823a8132e06c204cb82358132e0f7a04cb841b8132e100604cb82428132e098204cb82328132e079e04cb81ec8132e07aa04cb83068132e04d204cb84708132e112a04cb826a82dca098307a70260c1e94098308270260c2094070504bd825f812f60f2204bd83c7812f607c204bd81f2809a2001305cd0004c27b40013075d0004c27a40013074b0004c27ac001308a10004c0e1c001307c50004c1e8c001307a50004c1364001303630004c0d7c001302f30004c11dc001308f10004c13c4001303e10004c1584001305f90004c021c00130009025ec0474097b0123025ec04ac097b0b3b025ec0304097b0595025ec131410b104b98217812e613d604b983e2812e609b604b984f4812e60f2204b983c7812e6115a04b98180812e605f604b981b1812e6097e04b98134812e607ca0476825bc10bc096f09eb025bc1f14096f04db025bc27a4096f034d025bc1124096f0301025bc0d8c096f08c505894124613d6049184f48124611420491802b812460f8a0491826d8124613de04918289812460fd604918248812de096604b78474812de123a04b7830d812de0c5204b78217812de096a04b7810d812de089204b781a6812de060204b781b1812de118a0b12810dc27b4043705b7010dc172c0437009f010dc1d74043709e9010dc1d2c043709eb010dc228404370387010dc14e4043700e1010dc02ac0437057d010dc12a40437041f010dc086c096f0079025bc04ac023904a984f7812a613d604a983d1812a60f2604a983c8812a60f4a04a98269812a6071a04a9842c812a6059204a98262812a612e2028a810dc27b40437075d010dc27ac043709e9010dc228404370387010dc107c0437001f010dc2d7c0437021b005e402ae0b6e00ab829c802ae01c200ab84f6802ae0b9600ab804f802ae0fbe00ab83f4802ae0fca00ab83ca802ae0b4200ab8105802ae137a00ab84e1802ae139200ab84e7802ae0e3600ab8588802ae0fd600ab8310802ae13ca00ab84fd802ae0eba00ab84f4802ae0e9600ab84f5802ae114200ab81c3802ae13de00ab83d1802ae099200ab83d2802ae09a200ab8041802ae023a00ab8094802ae025600ab85bd802ae001e00ab8254802ae15f200ab845e802ae172600ab8055812de156204b782c9812de150204b7839c812de0a0204b781c6812de10b204b780de812de098a04b780e1802f2096b07c5025ac136c096b02e5025ac0cf4060104b383d3812ce0f4204b383e8812ce106a07c08248c27b40923075d0248c27a40923074b0248c27ac092308a10248c0e1c092300570248c1f14092309ef0248c144c092307eb0248c1fa4092307e50248c1e9c092307a30248c1e84092304c90248c1f7c092307950248c24b4092309490248c2444092308e70248c1f44092307c10248c20e4092302f70248c0bc4092302390248c16d40923059f0248c27f40923061f0248c17fc0923020b0248c27ec092309bd0248c270c092309c90248c273c0923071b0248c2c44092304910259c14dc0967027f0259c0384096708e10259c127c0967011d0259c04a40967012b0259c12840967057b0259c2dec096704a90259c172409670b9b0259c0e2c096702e50259c0cf40967036b0259c24ac151104a98070812a613da04a983ae812a6070e04a984f4812a6013e04a98431812a6015604a98558812a60e7204a980d8812a6164604a981b6812a6038a08608250c0fcc1719049f83d08127e0f4a049f826a8127e0106049f815e815ea0923061f0248c167c092305b50248c27bc092307d10248c1fa4092307e50248c1e8c092307a10248c1324092307df0248c2514092303dd0248c0d340923057b0248c0bf409230b1f0248c0be4092304d50248c01fc0923084102ae40bf613de02fd84f580bf60716049e817cc27b405f3075d017cc27a405f3074b017cc27ac05f308a1017cc0e1c05f300cf017cc047405f30129017cc04ac05f30b7b024840bc613d602f183e280bc60f4e02f183d080bc613de02f183e880bc60f8202f1841c80bc605ee02f184f680bc60eba02f184f480bc60e9602f1845080bc6070e02f1826480bc60b4602f182dc80bc60c4602f1817880be60c0602f9817c80bf6128a02fd81ee80bf6069a02fd82bf80bf605fa04a1824f812860b9a04a1806781286023a04a1809481286025604a185bd81242093f07c5024fc1f94093f07a7024fc1e8c093f0b9b024fc0b94093f0461024fc0dac093f044f054441246002a049184f6812460eba049181c38124613d20491804f81246156a049184318124601560491839c812460a02049180d881246164604918230812460a060860817ec27a405fb074b017ec27ac05fb08a1017ec0e1c05fb07c5017ec136c05fb09ef017ec0e3405fb038b017ec0d7c05fb0595017ec173405fb0303017ec033c05fb04bf017ec097c05fb0561017ec00e4128502f984f780be60fa202f9817880be60b7202f984f580be60f8a02f983d380be60f4202f983e080be6107202f9817b80be613da02f983ae80be613d202f983a580be6114202f981c380be60a7602f9813f80be601c202f9808e80be6024a02f9809080be6025202f9817c80bf6071a02fd81c580bf603ae02fd81f982e3205f305b9017cc27ac05f307c5017cc1e9c05f307a1017cc27bc05f307d1017cc1f0405f30839017cc0bdc05f3053b017cc238405f307a5017cc0be405fb0383017ec137405fb0863017ec02ac05fb0747017ec140405fb0497017ec13cc05fb03f3017ec01540afd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7950132c260c04cb08030132c120c04cb04ad0132c13d404cb02650265c1f44099708fb0265c238c099708ed0265c0ff40997009f0265c0f7c099702450265c14dc09970b5f02c840f7e13da03df83ae80f7e13d603df84f480f7e114203df81c380f7e0a7203df85af8164a04cb05110132c144c04cb07950132c1fac04cb09830132c120c04cb04ad0132c12fc04cb05050132c1e9c04cb07a10132c1f0404cb04850132c24ec04cb04650132c143c04cb04ef0132c125c04cb04050132c022c04cb02510132c16bc04cb052f0132c124404cb08dd0132c021c04cb00830132c01e404cb05590132c15d404cb058d0132c099407bf03f501efc0ffc07bd04918007812460026049182ba8124607ea) (ReplayFast.packedGroup 2 0x4cb04db0132c015c04cb09eb0132c1f1404cb09e90132c0d8c04cb03010132c0d3404cb04e30132c0bfc04cb00090132c11b404cb04690132c12d404cb09ef0132c0e3c04cb05110132c27b404cb075d0132c1d2c04cb08a10132c0e1c04cb05130132c1fac04cb))))
def a4 : List (Nat × Nat) := [(4,0x7101fc0ac054824c102041), (69,0x7e83e01c00dd06002b012609003c014008203e01e00e0060008), (85,0xe203f01c20ae056024c12007f03e01c008201d), (269,0xe203f01c20ae056024c12008103f81f00e0041), (306,0x3880f707883a01c80ac054824c102041), (376,0x7102000fe07e83e01e20e105602a414809303f01f00e0041), (380,0xe204001e20d005802b00e4070026810405e02d011008003a012), (382,0x7102000fe07c03c41a00b005782a4126070), (495,0x7101f80ae04f024c12007c02f010405e02a), (584,0x7e83801ba09303000b402200d), (591,0x7c02f012608c03c0104042011), (592,0x1fa0e105e027412608c), (596,0x1c407e038415c09f04e824c12007c), (601,0x1fa0f905d82e0148093), (602,0x1e20e805b82bc1520a4), (603,0x38810007c83c81e20e10548290122070), (604,0x7102000f907883841600a9052024c120078), (606,0x1f20e106c824c120089), (608,0x1de0eb05f02f0176093)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3ed83d080fb60f4a03ed847f80fb60a1e03ed83e880fb60f8203ed81c180fb6120203ed84a680fb6129603ed847b80fb6104603ed824b80fb604ca03ed81fc80fb607fa03ed820180fb6080e03ed81f780fb607e603ed844a80fb612a203ed814f80fb6049e03ed830480fb60b2203ed82bd80fb60aba03ed82ff80fb600920b50814fc2544053f09ed014fc1d74053f09e9014fc181c053f058f014fc17f4053f0577014fc156c053f004905a840996122e0265830c8099604a2060e8045c27ac011709ef0045c00240117038f0045c1444011709ed0045c1d74011709e90045c1d2c011708a10045c0e1c011700570045c1f14011704db0045c144c011707eb0045c1e440117078f0045c1e54011705050045c09940117042f0045c0c140117042b0045c10c4011704290045c260c011708030045c120c011704b10045c12b4011703630045c0c0c011704bf0045c0a7c011702690045c1464011704610045c14fc0117008b01f6c238c07db040901f6c10341129008b82a08022e09de008b82898022e0fca008b83ef8022e0a1e008b83e88022e092e008b82028022e011603ed812880fb60a5e03ed824880fb611ba03ed826a80fb6112a03ed827880fb20a83051302a0c16d40a8308fb02a0c09440a83024502a0c1f440a8305af02a0c1014092d053f83ca814fe0012053f83f5814fe04ca053f8215814fe1306053f8289814fe060a053f8282814fe0a32053f8230814fe053e053f8288814fe13d6053f84f7814fe071e053f8214814fe1006053f8241814fe095a053f8217814fe0f4e053f83d2814fe0a7e05418287815060fa20541824b8150607060541820281506129605418070815060b5e05418128816d201c300e102a0c033c0a49053f84f4814fe13d6053f8289814fe0f2a053f8004814fe0fd6053f8132814fe0856053f84c1814fe13de053f81c7814fe0a22053f8214814fe1006053f8241814fe0962053f81b1814fe060a053f8217814fe00ae053f83e2814fe13da053f83d3814fe0f42053f849d814fe11f6053f83e0814fe019e053f81b9814fe066608ec828cc0a7c0a330265028cc0c140a3304db028cc015c0a3309eb028cc1f140a3309e9028cc144c0a330795028cc00240a3307eb028cc10ac0a330983028cc27bc0a33038f028cc14440a330429028cc200c0a330483028cc12c40a330363028cc0c0c0a3304bf028cc10bc0a330b9b028cc10d40a330485028cc23b40a3308fb028cc033c0a31029f813280a7e060a029f826d80a7e00ae029f84f580a7e0f8a029f84f480a7e0a26029f83ca80a7e0012029f83f580a7e0856029f84c180a7e13de029f81c780a7e0a22029f821480a7e1006029f824180a7e0962029f81b180a7e0606029f825680a7e085e029f828280a7e052a029f823080a7e1736029f821a80a7e11da029f847d80a7e019e053e814ac1fa4052b07e5014ac0f74052b03d1014ac0a54053f029f02a0c22641519053f8132814fe060a053f826d814fe00ae053f84f5814fe0f8a053f84f4814fe0a26053f83ca814fe0012053f83f5814fe0856053f84c1814fe13de053f81c7814fe0a22053f8214814fe1006053f8241814fe0962053f81b1814fe0606053f812f814fe097e053f8256814fe0862053f8217814fe0a0a053f84f6814fe0eba053f83a5814fe1142053f81c3814fe0f4e053f83d0814fe1276053f847d814fe11c6053f8477814fe11e6053f83e0814fe07fa053f81ee814fe0f9e053f84a8814fe08c2053f808e814fe0a02053f85cd814fe0246053f8476814fe1536053f83a3814fe0086053f84cc814fe02d2053f801c8164204cb09eb0132c27bc04cb00090132c0e3c04cb05110132c27b404cb075d0132c27a404cb074b0132c228404cb03870132c015c04cb07c50132c136c04cb05130132c1e9c04cb07a30132c12d404cb0265029fc0dac0a7f04d9029fc15040a7f07d1029fc1f3c0a7f0375029fc12bc0a7f04b1029fc140c0a7f093f029fc23140a7f08fb029fc238c0a7f08ed029fc0ff40a7f00cf029fc027c0a7f00bf029fc14fc0a87012b02a1c0d340a87011d02a1c0bec0a87025f04a84150613d6054183d38150613de0541800481506071e054183e2815060f46054181328150606d60541826c8150600ae0541825a815060a0a054182888150613da05418289815060f42054183e08150608a60541841c8150610120541841b8150611f6054184718150611da0541806781506013e0541829f8150607ba054181a6811720a7f08ed029fc27ac0a7f09ef029fc0e3c0a7f0511029fc27b40a7f075d029fc27a40a7f074b029fc22840a7f0387029fc144c0a7f07a3029fc1e940a7f04cb029fc12ac0a7f0503029fc02fc0a7f012b029fc04740a7f04d5029fc211c0a7f053d029fc09140a7f0539029fc01e40b25053d829b814f600f205908132c27ac04cb00570132c12d404cb05050132c27bc04cb00090132c0e3c04cb09ed0132c1d7404cb09e90132c1d2c04cb08a10132c0e1c04cb07c50132c136c04cb05130132c1e9c04cb07a10132c1e9404cb03630132c11a404cb03010132c0bfc04cb04e30132c0d3404cb04bf0132c09940a7b07fd029ec23dc0a7b0519029ec1f040a7b0383029ec20e40a7b0809029ec128c0a7b08fb029ec238c0a7b0465029ec13bc0a7b03d5029ec0f3c0a7b027f029ec14d40a7b0245029ec14dc0a7b049f029ec238411b9053583d0814d60f4a0535829c814d60c1605358470814d616e60535826a814d601060535815e815f20a3309eb028cc27bc0a33038f028cc14440a3309ed028cc144c0a3307d1028cc1f3c0a330375028cc23ec0a3308ed028cc027c0a3304cb028cc12b40a330451028cc13340a330245028cc14e40a33057d028cc182c0a330083028cc003c16e504cd829b813360af604cd830481336010604cd800782dca099708ed0265c238c099709ed0265c1d74099709eb0265c27a4099708a10265c0e1c099704f50265c0ff4099703df0265c0914099705370265c2d7c0b21) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xbf81c3802fe00ae00bf83e2802fe0a2600bf83f5802fe0f4e00bf83d1802fe0f2a00bf81f6802fe0a1600bf8234802fe050a00bf8259802fe15da00bf81b5802fe096200bf8257802fe08a600bf826c802fe0a0600bf83de802fe0f9e00bf823c802fe0a3200bf82e2802fe0b6200bf830d802fe019e00bf804f802fe017e053f8125814fe0256053f8307814fe023a053f81fe814fe07ca0950828cc1d740a3300e7028cc094c0a330249028cc18540a3305cb028cc16dc0a33057d028cc0ff40a3303e5028cc027c0a3300bf028cc253c0a33012b05b040fb6011603ed84f580fb613de03ed800480fb6071e03ed84f680fb60eba03ed84f480fb6114203ed802b80fb60f8a03ed828980fb60f4e) (ReplayFast.packedGroup 2 0x4c015c001309eb0004c1f14001309ef0004c27b4001305130004c1e9c001307a10004c0024011705110045c022c017f00bf0067c0dd4019f047f0067c1f04019f08ff0067c2404019f04690229402fe011600bf84f5802fe13de00bf8004802fe071e00bf8288802fe13da00bf83ae802fe13d200bf83a5802fe1142))))
def a5 : List (Nat × Nat) := [(4,0x3880ac054824c102041), (112,0x15c093048010406202d), (306,0x3e01e00e0060024c102041), (330,0x3c41be0d105f024c122089), (335,0x3880f0067033013c09c04c024c0e0041), (613,0x7101fe0fc07c037c15c093048020408202a), (614,0x7101f00ce04e024c12007802080c005a008), (666,0x3880fc07083381980bc049824011807c02080c005a008), (670,0x3e013c09304801e0082021)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b38168806ce07ea01b382ad806ce0bfa01b3801c806ce02ba01b3802f806ce0322018880c7c1714031f0af902bb405860c1e0161826a8058609ea016184358058607fe01618163805860ab601618303805860aee016183998058602ae016180078058600aa016180c78062202b307a300acc1e9402b304c500acc008c02b3001f00acc181c02b3085b02c7402e6080e00b9826a802e613d600b984f7802e6071e00b983d1802e60f4a00b9805c80566049a015982e1805660b5e0159829780566017e015982628056600460159800f805660c0a0159842d81632017f09ed005fc1d7c017f09e9005fc170c017f010f005fc14bc017f09ef005fc1e94017f047f005fc1e9c017f09eb005fc0e3c017f07d1005fc0e0c017f04dd005fc022c017f05fb005fc0fd4017f0575005fc2d9c017f058d005fc0ffc017f0605005fc0704017f0159056e402e6080e00b9826a802e613de00b983d2802e608fe00b983d3802e613d600b981c7802e60fa200b981c1802e609ba00b984f6802e613d200b983f4802e60fca00b983ef802e60b6a00b9858f802e60a6e00b98309802e6021e00b980b0802e6017200bf82c8802fe07fe00bf8163802fe0c1200bf82bd802fe038200bf801182b72017309ed005cc1d7c017307e9005cc1f7c017307e5005cc2c7c0173001f005cc0134017303f5005cc17fc011701b50586401360fd2004d83ef801360fca004d858f8013615f2057a8025c27ac009709ef0025c0e3c009700090025c1f14009709ed0025c144c0097008b0025c02fc009703750025c0dec0097004b0026c21e4009b0ac50026c0e7c009b09470026c0d2c009b004d005cc241c017300b900d9c21b40367087700d9c03140367024100d9c115c0b6900c582e5803160b6e00c582c98031615f2057c805cc27ac017309ef005cc0e3c01730511005cc248401730625005cc0934162d004d8004801360a26004d8036801360c32004d830d801360486060e8025c27ac009707c50025c27bc009709ed0025c02fc009703750025c144c009700090025c022c009707a70025c1e84009700570025c1f040097093b0025c25a4009708090025c0e3c009707a30025c1e4c009707910025c1e3c009707a50025c169c009705ed0025c2144009702410025c090c009705e70025c1794009704b50025c06cc0097004b0026c134c009b08590026c1314009b089f0026c0a2c009b03cf0026c114408c9004b82898012e0012004b805f8012e0116004b84f58012e0f8a004b83d38012e0f42004b802b8012e13de004b84f68012e06ea004b83e08012e1276004b84048012e12d2004b82d38012e0f22004b83c78012e0f26004b84288012e0bda004b81208012e0486004b82f28012e0bce004b825a8012e0366004b84f48012e0b76004b80878012e013e004b83a88012e0ebe004b82f48012e0b36004b82868012e071e004b83d18012e0992004b82c38012e03b2004b82818012e08a2004b82518012e0bc6004b81b58012e004a004b826c8012e0172004b80628012e018e004b80828012e1302004b80248012e009a004b802580bce0ada02f3814280bce08ba02f3827180bce069a02f3817980fb60a4e03ed847880fb60aa603ed847c80fb6007203ed858380fb600be03ed83b880fb603ca03ed816180fb600020afc8142c0f74050b03d50142c09fc12f101d982f3807660b4e01d984f5807660f8a01d984b48076613de01d981c7807660a2201d984f480766095601d982318076608ca01d982438076606c601d982718076609de01d981ea80766079e01d982938076612fa01d982f08076611c201d982f180766004201d9825f80766037601d9801980766016600ac80d9c179c036709ef00d9c27b40367037500d9c1294036703fd00d9c11940367049902c3402fe0a2600bf8004802fe011600bf84f5802fe13de00bf81c7802fe00ae00bf83e2802fe0f4e00bf83c9802fe0f2200bf83d0802fe0f1e00bf83d2802fe017e01b383e0806ce070601b3849d806ce0ffa01b384b4806ce11ee01b3843c806ce096a01b382f6806ce10a201b381208179a017f0513005fc0024017f008b005fc27ac017f09ef005fc0e3c017f0511005fc015c017f07c5005fc136c017f09ed005fc27a4017f07eb005fc1e4c017f0791005fc1e3c017f0795005fc1f3c017f07cb005fc0dcc017f056d005fc169c017f05ed005fc2144017f0241005fc090c017f05e7005fc1794017f00bf00d9c0d8c036700cf00d9c0c140367042b00d9c10c40367030300d9c260c036705df00d9c12b4036704f500d9c0fe4036703fd00d9c161c0367015500d9c097c0367052700d9c23ac03670b8900d9c2d9c0b75015584f68055613d2015582c3805560222015582a98055600d60b5a8067c27a4019f09eb0067c179c019f00bf0067c0d8c019f056d0067c27bc019f038f0067c1444019f07c50067c136c019f07a30067c1e4c019f07910067c1e94019f04b50067c0c04019f05bb0067c138c019f034d0067c149c019f0af90067c1164019f08590067c0ff4019f04c50067c12b4019f04510145402fe0ada00bf84f5802fe13de00bf81c7802fe0a2200bf83e2802fe09b600bf84f6802fe13d200bf83d3802fe0f4600bf81b5802fe096200bf8257802fe09b200bf8172802fe0a0600bf849f802fe08a200bf827a802fe07fa00bf82dd802fe085600bf82f1802fe0b0e00bf804f802fe021e00bf8012802fe16ce00bf805c802fe0a4e00bf8063802fe069a00bf85a0802fe05f600bf8035802fe04be05528045c27ac011709ef0045c0e3c011705110045c1f14011709ed0045c27a4011707eb0045c1e9c011707a30045c1e540117050b0045c11a401170aed0045c0dac011704530045c1364011702e50045c1ef4011707cb0045c0dd4011705bb0045c11ec0117087d0045c169c011705ed0045c12c40117009f0045c043c011704fd0045c10bc011705df0045c140c011709890045c179c011705e30045c034c011701b30045c2cc4011701550045c076403a5) (ReplayFast.packedGroup 3 0x16180c58058605fe0161825f800ba02bb05e500aec135402bb052700aec161c02bb02dd00aec007c02bb03f500aec178402bb015d046d402e613de00b98025802e608fe00b98287802e60a2600b983e8802e613d600b981c7802e60fd600b983ca802e60f8a00b98288802e6124a00b983d3802e60f4200b9802b802e60f8200b9841c802e6100600b98242802e6092e00b98279802e60f4a00b981c1802e6129a00b9827a802e6129600b98259802e6001200b984f6802e613d200b98562802e6073e00b984a3802e6073a00b981a5802e609aa00b98203802e601720161830c805860b8a016182d8805860a62016183078058602d601618087805860ebe016180ac8058602c201b382c7806ce031e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x16183d0805860f82016182838058609b60161826a80586080e016182f28058602d6016180ae8058607fe016182f1805860046016180ab805861266016180c48058609fa) (ReplayFast.packedGroup 0 0x1618293805860f22016183c7805860f26016184288058609e60161827a805860f4e))))
def a6 : List (Nat × Nat) := [(37,0x7101fe0fc05602a4126081), (38,0x3880f8057027012607801800b403e011), (69,0xe204d01e00c005e02d015008002200e), (92,0x7101fe0c105602a4126081), (95,0x7101fe0fd070037c1ba0ae04982400e206001800b404000e), (98,0x3880fc05702b013c09c04981f0060011), (103,0x38810007f83e81d00e106002a414809c04981c008002d), (170,0x1c4060027813009302f012408001d), (172,0x7f83c017c09303800bc02200f), (174,0x3f41c00dd06002f01580a104f024c12005e02c010006002f), (176,0xff07e83e01be0dd06002f01700ac05482981480a1049824010207602000e006002f), (199,0x3880f0057027012607001800b403e011), (322,0xfc07883841a20bc056027412601c)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d9822d80766121e01d984368076610ee01d68069c02e401a705130069c27ac01a707c50069c27bc01a707cb0069c2c8401a700090069c0e7c01a7034b0069c012c01a700d300ecc058403b3061d00ecc18a403b30247030b4058602c201d9830d807660462060e80b0c08bc02c3023b030a4034e13d600d383e28034e017200d385908034e13de00d383e58034e128e00d380048034e0a2600d385628034e10f200d380258034e10da00d3843b8034e00da00d380eb8034e045e00d380628240a0173004b005cc002401730057005cc27ac017307c5005cc136c017309ef005cc27b4017309e9005cc144c017305a7005cc17bc01730113005cc02e401a700d300b0c142c02c304b300b0c247402c305ed00b0c179c02c3016100ecc08c403b3042f00ecc149c03b305e500ecc12d403b305bb00ecc027c03b301ef00ecc1ef403b301d90137c0d8404df035f0137c11dc04df04bd017f407be0a1601ef84f5807be0f8a01ef826d807be13d201ef823d807be08ea01ef81b1807be097a02fe80ecc16ec03b305e700ecc17b403b305ef00ecc169c03b300e300ecc130403b3048500ecc119403b303d500ecc0f3c03b305e100ecc238403b305e300ecc06ec03b301c700ecc008c03b300ad00ecc032c017900e383d38038e0f4a00e3847b8038e12ca03828069c015c01a700090069c012c01a705a70069c02e401a705ef0069c27ac01a707c50069c27bc01a705130069c1e9c01a707930069c1e4401a707a10069c1e3c01a709130069c236401a708510069c141401a7022d0069c17b401a707d10069c1f0401a708390069c0bdc01a700d30071c09fc01c704a10071c076401c705bb0071c0e2c01c702e50071c0cf401c501d982b6807660a4e01d9841c8076613de01d983e8807660b4e01d984f5807660fd601d983d3807660f4601d983c9807660f2201d983d2807660f2a01d982708076615f201d982c380766071a01d9842c80766098a01d9814580766079e01d985538076602d201d9821a80766091a01d9847b80e0a02d3050500b4c118402d3030502324034e001200d382898034e009600d382f78034e0f2200d383c78034e0f2600d384288034e045a00d3846c8034e122600d382828034e0bda00d384f58034e0f8a00d383d38034e0f4200d3802b8034e13de00d383e88034e0f8200d3841c8034e05ee00d382f08034e0a0e00d384f48034e03b600d382d38034e017200d384f68034e0fd600d381a68034e07ba00d384a28034e05fa00d382b68034e0b7600d3800a8034e013e00d38069805a601c601698589805a60982016982428118201a7034d0069c27a401a707910069c1e3c01a707930069c214401a707510069c27b401a705a70069c1d7c01a709eb0069c1f1401a704db0069c27bc01a7038d0069c0d7c01a705870069c0c0401a703030069c012401a704fd0069c10c401a7025f0069c177c01a705530069c05a401a7006b0069c2abc03d900b982f7802e613d600b983e2802e609b600b984f7802e613da00b984f4802e60fd600b983d3802e60f2600b983c8802e60f4200b983c7802e60fbe00b98271802e6017200d382938034e03b200d381c68034e06e200d381c58034e06be00d382c38034e0f8200d382dd8034e060200d381818034e0a0e00d384028034e01a601ef827e807be04de01ef812f807be02c201ef82ef807be0aa601ef846c807be10a201ef8233807be02d201ef83a7807be128a01ef80ed807be03da01ef82b6807be03de02dd803582e0203b300b900ecc149c03b304e300ecc17bc03b309eb00ecc1f1403b309ef00ecc144c03b307eb00ecc1e9c03b3079300ecc1e4403b307a100ecc1e3c03b3079500ecc038c03b302e500ecc0b9c03b305bb00ecc034c03b305e700ecc058403b308d900ecc214403b303dd00ecc08b403b305ed00ecc1f4403b307c100ecc20e403b3080300ecc130403b304850230405860bce016184f5805860f8a016184f7805860a26016183f58058609660161825b805860bda016181188179201c709eb0071c1f1401c704db0071c27bc01c707e50071c1e9c01c707a30071c0dac01c703010071c259c01c70a890071c12cc01c7042f0071c24740bcd00b984f5802e60f8a00b984f7802e60fca00b983d3802e60f4600b98068802e601c600b982dd802e60bce00b981c5802e605ca00b9825a802e606d600b98217802e608520a888025c0024009700570025c27ac009707c50025c27bc009705130025c1e9c009707a10025c1e940097038f0025c012c017307d1005cc11fc017307c1005cc0e0c01730839005cc252c017300b900b0c169c02c305bb00b0c076402c3052700b0c034402c101d984f78076608fe01d98287807660a2601d983e88076613d601d981c7807660fd601d983ca807660f8a01d9828880766124a01d983d3807660f4201d983e080766107201d9840180766090a01d9824b8076613d201d982298076606c601d983d280766070601d984a680766094e01d982598076609b601d980ec80b7607fa02dd848b80b760bce02dd81a680b76060602dd814a8118203b304f500ecc27b403b309eb00ecc27a403b3058700ecc076405bb0403016ec0fbc05bb03f3016ec25fc05bb05e1016ec15b405bb0553016ec0054169501d98289807660fd201d983f280766122e01d98546807660bce01d981e880766069a046080b0c27a402c3079100b0c1e3c02c3079300b0c002402c309ef00b0c27ac02c307c500b0c015c02c3004b00b0c12cc02c300b900b0c214402c3075100b0c11fc02c307a700b0c1e8402c307d100b0c1f0402c3083900b0c0e3c02c3051300b0c1e9402c3038300b0c252c02c305bb00b0c169c02c3050f00b0c1fac02c3079500b0c144402c3092500b0c200c02c3048500b0c125c02c3045300b0c0d8c02c3050900b0c253402c3052700b0c058403b301b300ecc161c03b301b500ecc134403b303f500ecc09fc057901b582dd806d615f2056c80d9c1e4c0367079100d9c2264036703ff00d9c13140515) (ReplayFast.packedGroup 3 0x5a7005cc2144017305e7005cc16ec017305e3005cc161c017301a3005cc037c0173010f005cc00941679005784f58015e13d20057845080e72009707a70025c1e84009709ef0025c0024009702e30025c1f04009705070025c27a4009708d70025c1d3400970b1b0025c27b4009705130025c16e4009709130025c25240097061d0025c1d7c009707370025c2c8400970ac50025c0e74009708690025c21b4009708770025c24340097053b0025c1354009705950025c15fc009700390025c1ccc009700070025c298c0089000984f78002613d600098289800260f8a0009802b800260012004b8025802e6017200d385908034e0f9600d3843c8034e158a00d381cf8034e069600d38069807660966))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb981c1802e6100600b984a6802e6129600b98242802e609ea00b981fc802e607fa00b9824b802e6080600b98203802e607de00b981f9802e6112a00b9802b802e6017200d3814f8034e12a200d381278034e01ce00d3858f8034e0c1200d382c88034e004a09a0805cc27a4017308d7005cc1d34017309ed005cc1e4c01730791005cc1e3c0173) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4b80048012e1246004b84f58012e13d2004b82898012e0fd6004b83f48012e0fca004b83d38012e0fbe004b83d28012e0f2a004b8025802e6071e00b9823f802e6124a) (ReplayFast.packedGroup 0 0x12e13de004b83e88012e0a1e))))))
def a7 : List (Nat × Nat) := [(4,0x1c405602a4126081), (37,0x3880fd07c03c01c20b8056024c10207e), (43,0x7102000c105f02f01700a0), (113,0xfe07e03a817c0bc05d82b8158093), (176,0x1f80f0070024c10207f), (180,0x2000f107703b01a00a9), (217,0x7f837c17c0ae050027c126090), (218,0x3880c0057027012604001800b403e011)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x57b016ec0ccc05bb0083016ec0d040a6d028984f580a2613de028981c580a2609c20289828380a260b6a028983e880a2613da028983ae80a261636028983f580a260f4e028983d280a260f2a0289808e80a2602420289809480a26025e0289853080a26051202dd826e80b76070602dd824080b76091a02dd840180b7605d202dd84b380b76089e02dd819980b76066202dd847280b76068202dd826280b7609de02dd81ea80b760a6e02dd8470800c2051305b50144c218c051300af0144c130c0513001b0144c1284051305ff0144c15ec051308490144c01440513050d04c0408ee11ae023b82da808ee01b6023b839b808ee13da023b83ae808ee0a0a023b84f4808ee0e9a023b83f4808ee0fca023b83ef808ee163e023b804f808ee011e023b811d80a26023a0289854d80a26024e0289809580a260a020289812e80a2605020289859880a260c120289827e80a260a06028981e781192047709ef011dc1f44047707a1011dc1e94047704d5011dc08ec0513057b0144c0fcc0575023b84f4808ee0fd2023b83ef808ee0fca023b858f808ee011e023b84f6808ee013e023b806d808ee0e9a023b858d808ee13de023b84f5808ee0f46023b83d2808ee00de023b8564808ee0b22023b8060808ee071a023b826282162009709ef0025c0024009702e30025c248c009708d70025c27b4009709eb0025c27a4009705130025c1fac009707a70025c1e84009707950025c012c0477093b011dc1f0404770885011dc139c047707cf011dc0dcc04770375011dc0dc4047701d9011dc08ec051303870144c23fc051308fb0144c036c051309830144c12b4051304b10144c0fe4051303fd0144c0d8c051302670144c23b40513009f0144c023c051304cb0144c0f740513026f0144c2544051309550144c23c405130b310144c12fc051300c90597409be0e6e026f8282809be01b6026f81c3809be13d2026f83a6809be13da026f808e809be1536026f8093809be0a02026f812e809be09fa0464811dc012c047707a1011dc27ac047709ef011dc0024047702e3011dc248c0477093b011dc2214047701d9011dc27b4047707a7011dc1f0404770371011dc0dd404770373011dc1f3c047709e9011dc235c0477074d011dc2c6c04770513011dc1fac04770793011dc1e440477078f011dc1e54047705a7011dc21440477056d011dc17b404770241011dc1e24047705e7011dc28d404770983011dc26d4047704ad011dc12c4047709b3011dc13d4047703f9011dc0ff404770363011dc26c4047705e3011dc161c047709af011dc0444047709ad011dc297404770a55011dc099c047705bb011dc08ec04df009f0137c033404df008f0137c009404df04d50137c2cc404df00c705a04099e0f26026783c88099e09c2026781998099e170e026781a0823aa047709ed011dc161c04770049011dc27a404770111011dc178c04770737011dc1d3404770b1b011dc1e94047705bb011dc02e40477009f011dc03340477008f011dc009404770a53011dc2cc404770a1f011dc294404770ac9011dc291c134d01d98473817ba009709e90025c0024009708d70025c1d34009709ef0025c0b8c009709230025c27b4009709eb0025c144c009707a70025c1e840097050f0025c1f44009707c10025c141c0097004b00ecc037c03b305b900ecc189c03b3075f00ecc0764047704e9011dc0e3404770379011dc2c840477038b011dc165404770849011dc17bc0477023b0133c173404cf06030133c036c04cf01a30133c255c04cf006f0133c04a4023901d9828980766001201d984f780766124601d9806f807660b7201d983d3807660f4201d98171807660fa201d983e0807660a0e01d984f58076613d201d980ec8099e0476026784508099e158a026781cf8099e10da0267843b8099e067e01d6811dc1354047709ed011dc1d7c047709ef011dc1f44047709e9011dc235c0477074d011dc27ac047705ef011dc0e1c047700db011dc047404770123011dc049c0477023b0133c15fc04cf08d10133c251404cf02d30133c165404cf053b0133c158404cf00070133c2cec04cf01e904bb408ee13da023b83af808ee11ae023b82f7808ee01b6023b84f4808ee0e9a023b81c3808ee09aa023b808e808ee0252023b8093808ee0fbe023b83f4808ee0fca023b83ca808ee0b46023b8105808ee137a023b84e1808ee1392023b84e7808ee0e36023b8588808ee0e6e023b83f5808ee0c46023b84f3808ee13f6023b858d808ee0f46023b83d0808ee03de023b82b0808ee10e6023b816b808ee097e023b829d808ee012a023b84c9808ee033e023b80ce808ee014a036c80ecc235c03b3073700ecc27b403b3075f00ecc27bc03b307d100ecc27a403b3074d00ecc2c6c03b307a300ecc1e8403b307a500ecc015c03b305ef00ecc0e1c03b300db00ecc068c03b301ef00ecc158403b3087300ecc225403b304bf00ecc09b403b305f900ecc069c03b3009500ecc049c03b3011d00ecc01bc03b3059500ecc076410b101ef803f807be0e6601ef85308047203b304c500ecc27a403b308d700ecc1d3403b309ed00ecc1e4403b3078f00ecc23c403b3089500ecc12fc03b3026d00ecc099c03b305f900ecc0a0c03b301a700ecc2cf40b9901a383d08068e0f4a01a382bf8068e07e602ba806fc141401bf09ef006fc1f4401bf050f006fc27a401bf08d7006fc1d3401bf09ed006fc27ac01bf07eb006fc1e9c01bf0793006fc1e3c01bf07a5006fc1e5401bf038f006fc260c01bf047f006fc12b401bf0925006fc0e0c01bf0849006fc0fe401bf03fd006fc200c01bf094b006fc121401bf0497006fc100c01bf0405006fc101c01bf03f3006fc225401bf0465006fc118401bf0057006fc13f401bf04e3006fc0d5c01bf00b9006fc2ddc01bf04bf006fc254c01bf0127006fc034c01bf05a7006fc16ec01bf05e3006fc161c01bf010f006fc0094167900d384f68034e070e00d383ae8034e12a2011c805cc1e4c01730791005cc13140511) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x28981ee80a260682045e811dc012c04770511011dc244c04770505011dc27b4047709e9011dc044c04770009011dc235c0477074d011dc27bc047702e3011dc248c047709eb011dc144c047707eb011dc1e9c047707a1011dc1e54047708e7011dc08e404770233011dc1f44047705b5011dc1f0404770737011dc036c04770507011dc08ec0513038b0144c0a2405bb02dd0179c0dec05e7030d0179c212405e708030179c259c05e7044f0179c0b9c05e703dd0179c0d0408bd02e7829b80b9e04fe049e816ec135405bb09eb016ec27bc05bb038b016ec138405bb07d1016ec1fac05bb07a7016ec1e9405bb0795016ec0e0c05bb0481016ec123c05bb0803016ec24bc05bb02e9016ec113c05bb) (ReplayFast.packedGroup 2 0x5e705050179c1f9405e707910179c13ac05e703ad0179c0bcc05fb0465017ec22dc05fb0817041e40bce09ee02f383f580bce0fd202f383f280bce0f2a02f3821a80bce092602f3840180bce082e02f3820e80bce074a02f3827a80bce058a0400816ec27b405bb078f016ec1f7c05bb022b03ea40a260a0a))))
def a8 : List (Nat × Nat) := [(37,0xe203e01c20b8056024c10207e), (92,0xce057027812608f), (105,0x38814006002781380980498104070030), (111,0xe204001fe0fd07883901c20b805602a012607e), (209,0x7f03f41c20bc050024c0fc01c), (236,0x3f81f80f8060024c10207e), (247,0x3000e804101f00f0070032018009003a019), (285,0x1c407c03841800b8056024c102041), (307,0xf1077033817c0af055029813c093), (311,0x38810007883b81a00c005602a008203c01780b4052020), (324,0x4001e20ee074038415e091), (366,0x1c4072033018a093), (371,0xf806602f015809304801e0082021), (377,0x10007f03f41ea0f107403901c20d80680324188093)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5f900b7c0f4c02df060300b7c09fc02df016f00cbc2e340afd019582878065613de019583e580656075e0195824b80656086a093680c9c27b4032709e900c9c043c0327008f00c9c027c0327075f00c9c064c032b019500cbc065c06070b2f0181c213c060700270060408ee0a26023b84f7808ee0f96023b8590808ee13d6023b84f4808ee1142023b81cf808ee067e023b8004808ee1246023b83d0808ee05c6023b8442808ee1276023b8283808ee128e023b8562808ee0096023b846b808ee0e9a023b83f5808ee0fd2023b83f2808ee0992023b83ef808ee0f2a023b8291808ee0a42023b829b808ee0a66023b81cd808ee0a4a023b8297808ee0e6e023b84fc808ee1372023b8047808ee046e023b80b5808ee13c6023b851e808ee0a76023b84df808ee08fe023b8492808ee1306023b84e2808ee0962023b84e5808ee0a12023b84e8808ee126a023b84ea808ee033e023b80ce808ee143a03a28025c27a4009700090025c235c0097074d0025c27bc009702e30025c248c009709ed0025c27ac009705130025c1e840097004b011dc144404770113011dc08ec06070b210181c2284060707cb0181c2b140607039f0181c251c060708850181c21a40607086d0181c21dc060700570181c141c0607093b0181c1354060703050181c03e40607033f0181c0c040607095d0181c0bf4060704ef0181c0f54060703cf0181c0f64060703030196c148c065b05370196c14a4065b05250196c14b4065b01a7022240c0e11560303846b80c0e11be0303818180cb60b6a032d82a680cb60b52032d82d280cb60b02032d800f82b7a060708d70181c1d34060707370181c23840607002d0181c026c06070b2f0181c0254060705c90181c069c0b7900f984f4803e60e9a00f9858d803e613de00f984f6803e6060600f982d8803e60a6200f982bb803e60ab600f9807e803e601f2032d839b80cb6001e032d839980cb614be005a8182c1444060b09e90182c0024060b08d70182c1d34060b0b1b0182c27b4060b02350182c2434060b05b50182c14dc060b05910182c15ec060b07330182c1d7c060b07370182c003c060b00490182c297c00b5030384f480c0e0e9a0303858d80c0e13da030382d880c0e0a62030382bb80c0e0ab6030383af80c0e0e6e0303800780c0e0e66030385368218a060307e50180c1e9c060307a30180c0cfc060309370180c1ffc06030a890180c227406d5023b8025808ee0a22023b84f7808ee0012023b8171808ee1246023b846b808ee13d6023b8289808ee0fd6023b83d3808ee0f26023b83c8808ee0f42023b83c7808ee0f4a023b83ca808ee1226023b8282808ee0476030182d380c0610a20301811680c060bda030183e880c060f82030180dc80c0609c60301806e80c06019a0301829380c060b76030181ee80c0607160301817e80c0607060301818680c061006030184b380c06089e045e817ec27bc05fb09eb017ec1fac05fb0795017ec120405fb048d017ec0b14100501b98283806e613de01b982f6806e60fa201b9846b806e60b4e01b9839b806e613da01b983af806e60f2201b983c7806e60f2601b98428806e613d201b983a6806e6163601b984f5806e60fd601b983ca806e6037202fd81bc80bf6090202fd824680bf6100602fd816280bf607ba02fd81ea80bf607b202fd829380bf605fe02fd82ef80bf6115602fd82b680bf6034e02fd800580bf611e202fd804a80bf60aa602fd8399829a2058b09670162c1414058b07a70162c1e8c058b045d0162c1194058b08a70162c205406d501b98283806e613de01b982f6806e60fa201b9846b806e60b4e01b9839b806e613da01b983af806e60f2201b983c7806e60f2601b98428806e613d201b983a6806e6163601b983d1806e60f4201b98424806e60bc201b9817f806e60ada01b9800a806e6052e01b98431806e6016e01b98536806e60e6601b982a9806e610e601b9825f806e6012a01b9827e806e6034e01b980dc80b1607b205de814bc27bc052f09ed014bc27ac052f07a7014bc1e94052f04dd014bc027c052f0383014bc0e2c0b7501b982f0806e60b4e01b984f7806e60fa201b9817f806e60ada01b9800a806e60fbe01b983f2806e60fd201b983ca806e60b3601b98105806e6137a01b984e1806e6148a01b984e8806e613aa01b981d1806e60a0e01b984f4806e60f2201b983c7806e60f2601b98428806e603b601b983f5806e60bd201b984fc806e611ae01b9814b806e605fa01b98280806e6037202c580d880b16058a030180ce82b5205fb04f1017ec235c05fb05a7017ec1cdc05fb09ed017ec1d7c05fb0791017ec1e3c05fb0793017ec214405fb09e9017ec1d3405fb0b1b017ec0bf4060300a70180c069c06030a6d0180c177c060307330180c0f8c0aa502ff84a280bfe04fe04a0817ec235c05fb05a7017ec1cdc05fb09ed017ec1d7c05fb0791017ec1e3c05fb0793017ec214405fb09e9017ec1d3405fb09ef017ec27ac05fb07a7017ec1e9405fb0935017ec07b405fb008f017ec07cc05fb05bb017ec02bc05fb038b017ec137407050297816e80a5e13de029783e880a5e0b4e0297828880a5e11ae029783f480a5e0f260297817980a5e0bbe029780d380a5e05fa0297816280a5e086a0297824980a5e151602968162c1414058b09ed0162c27a4058b01130162c235c058b074d0162c2394058b04650162c16ec058b08b70162c11140bc50297828280a5e09ee029784f780a5e13d6029783f580a5e0fd2029783f280a5e0f4e029783d280a5e0f2a0297820b80a5e083a0297827a80a5e058a0297820080a5e153a0297855380a5e078a0297822f80a5e052e02ff81ab80bfe071602ff819680e0a05fb08d7017ec169c05fb0737017ec27b405fb075f017ec141405fb09e9017ec1d3405fb09ef017ec27ac05fb07e5017ec1e9c05fb07a3017ec1e4405fb098d017ec207405fb0817017ec206c05fb0465017ec0dac05fb0501017ec0e2c05fb05bb017ec027c05fb025d017ec02dc015d) (ReplayFast.packedGroup 4 0x16f84f6805be0ebe016f8289805be13de016f83e5805be1642016f84f5805be13d2016f8450805be073e016f819f805be0012016f8491805be0f42016f8171805be110a016f849d805be0a1e016f84a3805be0096016f846b805be0fd6016f83f4805be0fca016f83ef805be0f2a016f80cf805be034e016f80ce805be02de019783088065e0b3a019782f88065e13f2019781058065e13c6019784de8065e1386019784e48065e139e0197838d8065e1622019785198065e143a019785818065e0ffe0197847b8065e12ba0197858b8065e05fa019780e18065e07a6019781cc8065e036205fa80b7c07a402df000900b7c235c02df01a700b7c13f402df0b2100b7c27bc02df07cb00b7c251c02df051300b7c27ac02df09e900b7c228402df039f00b7c0cfc02df023b00b7c064c02df050500b7c015c02df04d500b7c248c02df07a100b7c0b8c02df088500b7c24ec02df004b00b7c1fac02df079500b7c08dc02df016f00cbc065c060703af0181c0654060703010181c2534060704930181c260c060704f50181c1194060704ef00c44065e13da019784f48065e021e0197846b8065e011e0197804f8065e0ebe019784f78065e08fe0197817e8065e0bf2019781e98065e079a019783018065e0c1a019780098065e1662019780658213a02df09ef00b7c1f2c02df0b2100b7c27ac02df09e900b7c228402df039f00b7c2b1402df04f300b7c065402df047f00b7c0bf402df))
def a9 : List (Nat × Nat) := [(37,0x7101f00e105c02b0126081), (124,0xe203c015809c04c024c12007403800c0052020), (183,0xe203e01e20c105c02b012608103c81a405e02d), (201,0x1c40b082b815003001780b4052011), (202,0x1c408003f41f40f106e0304162093), (220,0xe204001f00f507883901c20c005c02b015009303f81f0080030), (285,0x1c407c03c41820b8056024c102010), (331,0xe203e81800bc049810005a02b), (354,0x2000f1076039c1a00be05c02dc150093), (382,0xe204001fa0fb07a83c41c80d005f02e0150093), (383,0x3f41c20cc05e02b013a093), (384,0x3f81f00f106082f81700b705882ac150093)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f83f5800fe1306003f8258800fe0a12003f826e800fe0f42003f8171800fe0f82003f8283800fe13da003f83ae800fe070e003f84f4800fe11ae003f83a6800fe1636003f83f4800fe0fca003f83ef800fe04a2003f82e1800fe0b5e003f8308800fe0b3a003f8047800fe0e6e003f84fc800fe0416003f84de800fe1386003f84e4800fe139e003f838d800fe1622003f8519800fe0056003f8566800fe126a003f8568800fe1582003f80cb800fe09e2003f801f805ae0a5e016b8467815620057019f0015c067415a900298025800a6001a0029800e800a611b2002984f4800a600120029846b800a60e9a002984f7800a605c600298491800a613d600298289800a60fd6002983f4800a60fca002983d3800a60f26002983c8800a60f42002983c7800a60fbe002983d2800a60f2a002982f7800a60b4e002982cd800a60bd200298428800a60bca002981c7800a613060029839b800a60416002984fc800a60486002980b5800a6137a002982f6800a61386002983e8800a608fe00298522800a60f82002981c1800a60962002984e8800a60a0e002984a5800a611ee00298284800a613aa002982dd800a609fe002981d1800a6019a00298047800a6126a002980cf800a6033a0ad4800ec245c003b026502f3400360096000d84f7800360012000d8171800361246000d84f58003613d2000d8289800360f42000d8590800361142000d83e580036158a000d81cf80036128e000d8442800361276000d800680076121e001d81a98007608fe001d84a580eba001b05130006c27bc001b07cb0006c2c84001b00570006c1354001b00090006c248c001b07a10006c27ac001b02e30006c2214001b093b0006c141c001b09470006c27a4001b08a10006c0e7c001b004b0006c235c001b09ed0006c1fac001b07e90006c1f94001b07df0006c1e54001b033f0006c08ec001b000d000ec165c003b05b3000ec16d4003b05a5000ec16bc003b020b000ec27e4003b010f000ec08dc003b0a4b000ec16e4003b09c5000ec11fc003b0983000ec12b4003b0925000ec12c4003b09cb000ec0ebc003b0195000ec13d4003b0803000ec1424003b09d1000ec1374003b04f3000ec13fc003b09d5000ec0e8c003b001d0014c067c0053019d056a4007602d6001d846b80076011e001d83a68007603da001d84998007603e2001d80fa8007612a6001d801480302001b023b0006c144c001b09ef0006c1f2c001b0b210006c27ac001b09e90006c2284001b039f0006c0cfc001b00570006c251c001b00090006c235c001b074d0006c27b4001b07e90006c1f94001b07df0006c1d7c001b000d000ec2c7c003b009f000ec023c003b010f000ec007400570b3d0015c2b340057001f0015c003c005705910015c0b1c0af5001d83ef800760fd2001d83f2800760f2a001d8006800760b3e001d810580076137a001d84e1800761392001d84e7800760e36001d85888007613da001d84f4800760a26001d84f7800760f96001d85908007613d6001d845080076073e001d819f80076163e001d8087800760012001d846b80076011e001d804f800760fd6001d830f8007613fa001d84fd800760e6e001d83af800761246001d83d08007605c6001d8442800761276001d84a3800760e9a001d800e800ae032a002b823f800ae0902002b817e800ae0c4e002b8401800ae09f6002b8015805be06da016f8595805be0386016f854b805be0732016f82fa805be0362016f81e9817fa005709ed0015c1d7c005709e90015c1df4005701a10015c0e64005705f50015c071c005703cd0304400760fbe001d83f4800760fca001d83ca80076001a001d82cf800760416001d84de800761386001d84e480076139e001d838d800761622001d84f68007613d2001d82898007613de001d83e5800761642001d84f5800761142001d81cf80076067e001d858f80076021e001d80048007611ae001d804780076013e001d83f5800760c3e001d84fe8007613f6001d839b800760ebe001d811d800760a0a001d8491800760f42001d817180076110a001d849d800760a1e001d84a3800760926001d824780076075e001d818080076126e001d8288800761306001d827f8007604aa001d812b8007604b2001d800e800ae0ef2002b83be800ae015e002b81cc800ae0196002b859880722003b09ed000ec27a4003b010f000ec027c003b075f000ec0db4003b0781000ec0e64003b0281000ec06f4003b00cb000ec004c109d000d84f6800360ebe000d811d800360a26000d84f7800360f96000d85908003613d6000d84f4800361142000d81cf80036067e000d802b8003609aa000d8004800361246000d83d08003605c6000d8442800361276000d828380036128e000d80258003611ae000d83a6800360fd6000d83f4800360fca000d83ef800360f2a000d8006800760b32001d82e3800760b86001d81058007613f2001d811b80076137a001d82e680076149a001d823f800761306001d8256800761396001d81d780076032a001d82588007609ea001d84e88007609ba001d849b8007609e6001d82848007613aa001d827f800760746001d800e800ae033e002b80ce82b52003b016b000ec1cdc003b0933000ec07b4003b01f1000ec07cc003b0095000ec00ac10c5000d80048003611ae000d839b8003613da000d83af800360476000d82898003613de000d83e5800361642000d84f58003613d2000d845080036073e000d819f800360a0a000d8491800360f42000d817180036110a000d849d800360a1e000d828380036128e000d8025800360e9a000d858d800360992000d804f80036011e000d80878003602de000d85668003604ba000d859e800361582000d8395800360026000d800680076016e001d8064800761656001d801180076003a01cd805780736050201cd8280807360a0601cd80cb80736046e01cd80b580736126a01cd80ee80736039201cd80e6807a6150601e983bd806f2032f000f00cbc130c032f049100cbc2e340ae9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7a1001fc0b8c007f07c1001fc141c007f09ed001fc1d74007f0387001fc27a4007f08d7001fc1d34007f0b1b001fc1fa4007f07e5001fc1324007f07df001fc00fc02d705b500b5c167c02d7061f00b5c2c7c02d7061300b5c1cdc02d7008f00b5c023402d7011d00b5c2a6c02d7012700b5c04a402d7012b00b5c04b402d70a6100b5c2cbc02d7025d00b5c213c02d700c100b5c0a0402d700f100b5c1c9c02d7072d00b5c1df402d7072f00b5c1e04150d003f84f5800fe0096003f8014800fe125a003f84f7800fe11c6003f823f800fe0012003f8491800fe071e003f8289800fe0f4a003f83e8800fe0f4e003f81c1800fe1296003f847b800fe09fe003f8006800fe11b2003f83ca800fe003a) (ReplayFast.packedGroup 2 0x6c27ac001b004b0006c00a4001b092d0006c27bc001b08e30006c11fc001b00090006c248c001b038f0006c144c001b07a50006c1f44001b07a70006c0e0c001b094b0006c23dc001b04ff0006c0034007f08d9001fc1e54007f001d001fc1fac007f0983001fc12c4007f0509001fc1374007f))))
def a10 : List (Nat × Nat) := [(6,0x7101f00b8056024c102030), (14,0x1f00f00700300126081), (20,0x7101f00b8056024c102040), (21,0x1d58e060e403c81a80d2029), (203,0x7e838017809303000b402200d)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb583da802d611ae00b583a6802d60a2600b583d3802d60f4600b583d2802d60e6e00b5806d802d6016a016b8287805ae02d6019f81c18067e0936019f84328067e09ba019f82808067e090a019f81f98067e015e019f847b8067e0252019f84a58067e023a019f80698067e033a019f803a8067e00fe019f80438067e10b2019f81418147202d700b500b5c012c02d7000900b5c235c02d700db00b5c1cdc02d709ed00b5c1d7402d7038700b5c27bc02d7092300b5c27ac02d7000d00b5c1f0c02d709e900b5c0d6402d7035d00b5c00fc02d7035b00b5c1f1c02d707b900b5c1ed402d7074d00b5c144c02d707eb00b5c1e5402d7047f00b5c120402d7037b00b5c244c02d7080300b5c05bc02d702ff00b5c03dc02d7019d00b5c05ac033f04e100cfc113c033f033300cfc0d04033f019500cfc08e4033f057b00cfc14dc033f02e700cfc23d4033f000700cfc03a412850195846b8065601b60195839b8065613da019583ae80656070e019584f4806560e9a019584f5806560afe0195829d8065600fe0195847a80656000e019580748250a02d7038700b5c27a402d708d700b5c1d3402d709ed00b5c05ac032b019500cfc08e4033f009f02e6406760aba019d811c81582032b08d700cac036c032b073700cac27b4032b075d00cac0e1c032b09e900cac1d34032b0b1b00cac05ac032b023900cac15fc032b05cd00cac07bc032b001500cac023c032b01e70566405ae01b6016b83ae805ae0fd2016b83f2805ae0fbe016b858f805ae0af6016b803f805ae12ae016b80948047201ef05ff007bc08e40c0500b584f6802d6009600b583ae802d613de00b58004802d6124600b584f5802d6001a00b583e1802d613d200b581ac802d606ba00b5801f802d606b600b583e3802d611ae00b58289802d60fd600b583ca802d611ce00b5847f802d611e600b58288802d6130600b58255802d6096200b581fc802d607fa00b581bd802d604ce00b58476802d6013e00b58265802d607ba00b58137802d600ea00b582c9802d6048a05908025c27bc009700090025c248c009709eb0025c0034009707c30025c27a4009703590025c0d740097003f0025c0d6c009707c70025c235c0097074d0025c2c6c009709ed0025c144c009707eb0025c1e4c009707910025c1e3c009707950025c169c009708510025c154c009700b50025c17b40097022d0025c0904009705ef0025c179c009709830025c12ac009704b10025c0fe4009703fd0025c0dec009705e30025c161c009702670025c012c01ef0111007bc00e401ef05bb007bc027c01ef008f007bc2cc401ef0025007bc03dc02d70b3d00b5c078c01e100b58004802d611ae00b584f5802d6001a00b583e1802d60b4e00b5839b802d613da00b583af802d60f8e00b582a9802d613de00b58491802d613d200b581ac802d606ba00b5801f802d60f7200b583da802d60a2600b583d3802d60f4600b583d2802d60a1e00b580b5802d6070600b5814b802d6093600b58432802d60a0200b58242802d609e600b581de802d607e600b5847b802d60bc200b582b6802d60e6600b5800a802d6015200b5805a8065616860195802a806560b0e0195803e8065610b2019581418149a02d709eb00b5c003402d707c300b5c169c02d709ef00b5c002402d7092300b5c27a402d7035900b5c0d7402d7003f00b5c1ee402d707b500b5c235c02d709ed00b5c144c02d707eb00b5c1e5402d7047f00b5c120402d7091300b5c17bc02d7080300b5c044c02d7016f00b5c178402d702ff00b5c15b402d7016b00cac140c032b044f00cac16ec032b009f00cac0334032b095700cac032c0501016b84f5805ae001a016b83e1805ae0a26016b84f7805ae0f72016b8004805ae1246016b84f4805ae06b2016b81ae805ae007e016b823f805ae1226016b80b7805ae0bc2016b82d3805ae0f6a016b817f805ae0ada016b800a805ae0f8e016b82a9805ae0e66016b84f6805ae06f6016b846b805ae0e6e016b83af805ae0f22016b83c7805ae0f26016b8428805ae06b6016b83a6805ae1636016b8025805ae02d6019582dd80656109e0195804f80656011e019585368065603ce0acc80b5c002402d708d700b5c27ac02d7000d00b5c1f0c02d709e900b5c0d6c02d7035900b5c169c02d709ed00b5c27bc02d7037b00b5c012c02d7092300b5c0d7402d7003f00b5c1ed402d7051300b5c1ee402d7047f00b5c244c02d7016f00b5c0bfc02d7056d00b5c1cdc02d707c700b5c154c02d7074d00b5c138402d70b8700b5c0ccc02d704c500b5c0d0402d7052700b5c001c02d7016b00cac0254032b009b00cac2384032b007d001a405be0a1e016f81f78215202d7000900b5c235c02d709eb00b5c003402d707c300b5c27a402d7035b00b5c0d6402d705a700b5c27b402d709ef00b5c0dec02d7004b00b5c1fac02d7079500b5c248c02d7048100b5c200c02d704fb00b5c11fc02d7091300b5c141402d707df00b5c1f9402d707e900b5c166c02d7020b00b5c26f402d709c300b5c291402d709d100b5c275402d703a300b5c17a402d709f900b5c1cdc02d7075f00b5c1f1c02d7055300b5c1e4402d7078f00b5c1e4c02d7085100b5c0d7402d7003f00b5c1d3402d70b1b00b5c144c02d704fd00b5c069c02d701e700b5c00ac02d7042300b5c177c02d700a500b5c0e9402d703d900b5c099c02d7046500b5c234402d7050100b5c15b402d700af00b5c1ccc14d9004b82718012e019a004b8199816ea007f0513001fc1fac007f0793001fc1e44007f078f001fc1e54007f08d9001fc0074007f0029001fc17bc007f0851001fc1794007f0983001fc090c007f04b1001fc11fc0bd900298289800a60fd6002983ca800a6125a00298471800a613060029823f812c2001b09ef0006c0024001b09230006c235c001b09eb0006c144c001b07a70006c1e94001b004b0006c00a4001b092d0006c238c001b038f0006c1f44001b047f0006c0e0c001b094b0006c0034007f00d5001fc036c0b49) (ReplayFast.packedGroup 3 0x4b82d88012e071e004b84c18012e08d2004b81b58012e0956004b82588012e1196004b84098012e1192004b84638012e09ea004b81fe8012e06ea004b81748012e08ee004b82d68012e09c6004b81ab8012e0b02004b82d28012e07ca004b82018012e004a004b84d08012e11a609508006c27bc001b00090006c248c001b09eb0006c27a4001b05130006c1fac001b07950006c0034009703590025c0d740097004b005ac02d402d705b500b5c23ec02d7024f00b5c08e402d705b100b5c16e402d7098300b5c11fc096100b584f6802d6009600b583ae802d6070e00b584f7802d6001200b58491802d613d600b58006802d60f8600b584f4802d606b200b581ae802d6007e00b583e3802d60f72))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7005ac1ccc016b03ff005ac2134016b0043005ac16b4016b0b31005ac0174016b00fd002c4012e13de004b84f58012e001a004b83e48012e0012004b81718012e0966004b82db8012e0a16004b84918012e13da004b84f48012e0a26004b83f58012e0f4e004b83d18012e0f2a004b84508012e0466004b81258012e0492004b82dc8012e0b5e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x9ed005ac27a4016b05a5005ac043c016b09ef005ac169c016b07cb005ac2c84016b0057005ac1354016b0ac5005ac148c016b08d7005ac1d34016b054d005ac22cc016b) (ReplayFast.packedGroup 0 0x5ac159c016b))))))
def a11 : List (Nat × Nat) := [(6,0x1c407c02b0126081), (20,0x3e01ec0f1072038017c0bb04982040fc041), (31,0xf807b03901c00c005f02ec126081), (37,0x3880ac049820408202c), (90,0x7102000ff070037c1700ae05602a013809804981700b004001e00c0058026), (123,0x3f81f00cc0498204098041), (183,0x4001fa0f4078838419a0bb), (202,0xe203f81800a804e026012609003f010405a019), (206,0x3f81f00980498204082018)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4b30002c17b4000b02310002c1794000b07eb0002c17a4000b09f90002c278c000b01fd0002c1d7c000b09230002c1fa4000b07e50002c1324000b07df0002c154c000b07330002c011c000b05270002c03a4000b05870002c0124000b00390002c01ac000b016b0002c00140147078b0051c1e34014702030051c28540147099d0051c0174014700690051c0b0c01470b530051c22e401470a0f05174001600d6000584f4800160072000584f6800160092000583998001602260005839b800160ebe000583a6800161636000585388001614be000585318001614ca0005854a8001613020005858080016008a0005845d8001601460005800282bfa02d7006b00b5c27a402d7003900b5c27b402d7004900b5c1ccc02d70b1b00b5c22c402d7006300b5c080c14c900e984f7803a613d600e98006803a60f9200e98004803a605c600e98259803a60bda00e98118803a60bca00e984f6803a613d200e98089803a611ae00e98025803a60e6e00e983af803a60e9a00e9858d803a60f4600e983d2803a609a600e98167803a610b200e98457803a6050600e982f1803a60b7600e980e3803a6013e00e98066803a6073200e98140803a604020a6e8023c15b4008f05530023c1ccc008f09e90023c235c008f074d0023c27ac008f07a30023c1e44008f078f0023c1e94008f04c70023c0374008f007d0023c003c008f00070023c24c4008f026b0023c2694008f016b0023c134c008f08590023c1314008f0acf0023c00d4008f00e90023c011c0089016b82b6805ae0aa6016b8399805ae13da016b84f4805ae0f46016b83d0805ae0f4a016b82c3805ae05c2016b8024805ae0072016b8524828e2016b0009005ac235c016b004b005ac1cdc016b09ed005ac1d7c016b09ef005ac27ac016b000d005ac1f24016b02e3005ac12cc016b09e9005ac1d34016b0b1b005ac144c016b07a1005ac1f2c016b0ac5005ac0e7c016b0947005ac2214016b0057005ac141c016b04d5005ac02d402d7033f00b5c058402d7086900b5c21b402d7087700b5c03e402d7090300b5c05ac033f022f00cfc164c033f055f00cfc15f4033f004900cfc1ccc033f000f00cfc297c00b5016b84f6805ae0ebe016b858d805ae0ac2016b82ca805ae0afe016b8399805ae0092016b8007805ae14be005a80b0c058402d7061700b5c18a402d70247030e402d60a2600b584f5802d6001a00b583e4802d613de00b583e5802d600ae00b5826a802d6128e00b581cf802d6158a00b58004802d605c600b58259802d613d200b5846b802d60e9a00b583d3802d60f4600b58071802d606a600b583ff802d612de00b5844e802d606d600b58284802d6016a016b843b805ae058e016b8168805ae02d6019f80478067e0322019f81188067e0ac2019f829d8067e0b2a019f800f8067e00720b0680c8c27a40323055900c8c14bc0323058d00c8c007c032300390583402d613de00b584f5802d6001a00b583e4802d6001200b58171802d6096600b58289802d60f9600b581cf802d6158a00b584a3802d606a600b584b7802d600ae00b58025802d6016a019181658064605b2019180eb8064602d601918118806460a5e019182ba8064616ce058c805ac144c016b09eb005ac0034016b07c9005ac27bc016b07cb005ac0e7c016b0ac5005ac0024016b0947005ac0d4c016b0505005ac0b8c016b04b3005ac038c016b04c1005ac1214016b07a1005ac2214016b07a7005ac1e8c016b07ff005ac2274016b036b005ac11c4016b0465005ac25bc016b0507005ac235c016b004b005ac1cdc016b09ed005ac1d7c016b09e9005ac1d34016b0b1b005ac02d40323016b00c8c0644033f023100cfc1584033f053b00cfc15fc033f000700cfc1ccc033f0a6905974064611ae0191839b8064613da019183af8064613d2019183a6806461636019182ac806460a5e019182ba80646000e019183998064614d20b2e80b5c170c02d7023102e6402d613de00b583e5802d6073e00b58562802d606a600b5802b802d609aa00b584f6802d613d200b58436802d607aa00b581e7802d607b200b58209802d603ae00b5805a805ae0a9e016b82df805ae0ad2016b82c1805ae0a4a016b82e0805ae120a016b80c282d2a016b09ed005ac27a4016b0113005ac22ac016b00b500b5c14b402d7051f00b5c2ab40a3900b584f6802d60ebe00b5846b802d613d200b58470802d611be00b58427802d6016e0b2e8025c27bc009709eb0025c0034009707c90025c0024009702e30025c12cc009709e90025c235c0097074d0025c27b4009705130025c16dc0097004b005ac169c016b0b21005ac1f2c016b0ac5005ac0e7c016b0057005ac148c016b04d5005ac02d402d705b900b5c044c02d7022f00b5c08c402d705b100b5c16bc02d7033f00b5c21a402d7086d00b5c21dc02d705a500b5c153402d7058100b5c256402d7056700b5c001c02d7073300b5c007c02d7004900b5c011402d700670031402d60a2600b584f5802d6001a00b583e4802d613de00b58025802d60b4e00b583e5802d6164200b5802b802d609aa00b58562802d60a4600b584a3802d6073e00b584f6802d6001200b58171802d6096600b582db802d60ec200b58285802d6124600b5846b802d613d200b583d3802d60f4600b58288802d608d200b581b5802d6114e00b58465802d6102600b58255802d605d200b5823b802d609ea00b582d2802d609e200b58205802d6021e00b582d7802d602ea00b5805a805ae058e016b8168805ae0b02016b84ac805ae0a9a016b800f805ae000e0ad6805ac27ac016b07c9005ac27bc016b05a7005ac1f2c016b0b21005ac015c016b0511005ac11a4016b039f005ac1e9c016b07a3005ac0dac016b08a7005ac12ac016b040b005ac16bc016b09ed005ac27a4016b05a5005ac043c016b04f1005ac13d4016b04d9005ac1354016b0ac5005ac148c016b0567005ac02d402d702cb00b5c0f9c02d7058100b5c16a402d7001f00b5c2d0402d7015f00b5c064410b9) (ReplayFast.packedGroup 3 0x580048001605c600058259800160bda00058118800160bca00058025800160a16000584918001611ae00058289800160fd6000583d1800160f42000583ca80016000a00a382678028e07ca00a384668028e055e00a3844a8028e0a4e00a384558028e059a00a3806e8028e085a00a381ec8028e0b0e00a380da8028e08ee00a3823a8028e11ca00a382358028e0f7a00a382428200a000b056d0002c1e54000b059b0002c082c000b09bd0002c270c000b0a450002c2744000b09d50002c0024000b08d70002c012c000b07370002c27bc000b02e30002c27ac000b000d0002c1f24000b0b1b0002c1e9c000b09e90002c1d34000b09ed0002c044c000b0a5b0002c295c000b09ab0002c293c000b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa983e7802a609a200a982f6802a613da00a983af802a60fd600a983f4802a60f4200a983d2802a615d200a9815e802a6057600a982f0802a6098600a98279802a6037600a98102802a6042200a98053802a6015200e98271803a6052e00e98244803a6104a00e9841082a92014703e50051c0b4c1129000584f78001613d600058006800160f92) (ReplayFast.packedGroup 0 0x2a613de))))
def a12 : List (Nat × Nat) := [(2,0x3880f106002f815809c04982040fe040), (35,0x32c0e203841800be05602a0138098049810005a011), (37,0x1c4056024c10202c), (81,0x1f20e105c0274132093), (84,0xe203f81f80f907883401800ac050027412607a03a010005a024), (90,0xe203f81820be056024c102040), (176,0x1fc0fc0780380126081), (181,0x1c404f027010207d01f00f007002400f807403200e), (200,0x3880e0057027813009304801d80c003801800bc04c020)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe98205803a608f600e98283803a60a1a00e9827d803a609b200e9846b803a60e6e00e983af803a613d200e983a6803a6163600e983f4803a60fca00e9807480416153a0105859880416151a0105806480416019601058082805c614de01718163805c604ba0171854b805c6109e01718057805c61302017183be805c6035201718028805c6035e017182bc805c60aca0a848074c27ac01d307a70074c27bc01d3038f0074c1f2401d307a30074c11a401d3036b0074c0ba401d30ac50074c27b401d305110074c249401d303750074c0e7c01d303530074c015c01d3050b0074c204c01d304770074c206401d304ab0074c207401d307930074c1e4401d300e900b8c0b1c02e300dd00b8c1314051900e984f5803a613de00e981c7803a60a2200e98234803a60f4e00e983e4803a60f4600e981b5803a6103200e98255803a60a1600e98409803a608ee00e984f6803a6124a00e981ba803a600ae00e98205803a6158a00e9823d803a60a0e00e9846b803a60e6e00e983af803a613d200e983a6803a6163600e983f4803a60fca00e98074805c6151a01718296805c60ae601718435805c6001e017182ab805c6109e01718399829b201d309eb0074c1e9c01d309ef0074c0e3c01d307c90074c1e8c01d304690074c0dac01d302e90074c2b1401d309ed0074c144401d309250074c0dd401d3039f0074c0d4c01d3096f0074c206401d304ab0074c142c01d308130074c11dc01d300570074c102c01d304d50074c11ec01d305070074c143401d304d90074c1d7c01d309e90074c235c01d3074d0074c0ffc01d308b30074c0f9c01d300e900b8c140402e301bb00b8c0b1402e303cb00b8c14ac02e3058b00b8c2d9c0ae100e9846b803a60e6e00e98057803a6016e00e98108803a6152e00e98102803a60ade00e980b8817c201bb040b006ec13c401bb07e9006ec1f9401bb07df006ec0b1c01bb02d1006ec2a3401bb03eb006ec0f3401bb02c5006ec0f1401bb097b006ec0ecc01bb03b105c64033613de00cd84f68033613d600cd8006803360f9200cd800280336071e00cd8289803360a2200cd800480336124600cd8234803360f4e00cd83d18033606d600cd846580336124a00cd81ba80336103200cd82558033605d200cd827d80336103a00cd826c80336009600cd83af8033605c600cd82598033611ae00cd84f4803360fd600cd83f4803360fca00cd83ef803360f2a00cd82cd803360bd200cd82f6803360b7600cd81058033613f200cd804f80336019a00dd808780376137a00dd84e180376148a00dd84e88037613aa00dd81d18037601ba00e9807480686166201a18060806860bc601a182628068607fe01a182c380686003e01a182938068611a601a181fc806860bc601a182f6806860a2601a182f280686048e01a182f38068607a201a1816280686078a01a181d88258201d300cd0074c1cdc01d3074d0074c032401d300cb0074c097401d300af0074c1df401d301af056a4037613da00dd84f48037613d600dd83d38037613de00dd800280376071e00dd8006803760f9200dd83d18037608d200dd81b580376001200dd8491803760a2600dd84658037605d200dd82dd80376021e00dd846b80376009600dd806680376013e00dd817180376096600dd82f6803760a1600dd84098037608f600dd8283803760a2200dd8492803760a1a00dd823b80376103200dd82558037609b200dd839b803760ebe00dd83a680376163600dd82b680376016a00dd82f280376048e00dd82f38037601ba00e981ff803a60bc600e98598803a6019600e98082803a614de00e98427803a600a20980806ec15b401bb09ed006ec27a401bb05bb006ec043c01bb08d7006ec033401bb009f006ec1cdc01bb09eb006ec1fa401bb07e5006ec161c01bb0a8d006ec06d401bb0049006ec149c01bb0af5006ec0f4401bb05010162402d609ea00b581fe802d607c200b581f2802d602aa05de8002c0024000b08d70002c012c000b07370002c27b4000b075f0002c27bc000b09eb0002c0034000b07c90002c0b8c000b04b30002c27a4000b074d0002c2c6c000b07eb0002c1fa4000b07e50002c1e9c000b07a10002c1f7c000b07950002c0014016b04e9005ac0e34016b0371005ac0de4016b0b21005ac0e2c016b035f005ac0ddc016b0587005ac1f04016b0297005ac166c016b05e9005ac17b4016b05ef005ac2474016b05bb005ac141c016b020b005ac27e4016b01fd005ac08c4016b05e7005ac0334016b008f005ac26f4016b09a3005ac1794016b09c3005ac26dc016b0a45005ac26d4016b09d1005ac26cc016b09d5005ac26c4016b03a3005ac26bc016b09ad005ac2964016b0a55005ac294c016b0a51005ac26a4016b00b5006ec15b401bb0049006ec2afc01bb0af5006ec070c01bb01c5006ec06dc160500b582dd802d60b0e00b5846b802d60e6e00b584f5802d60f9200b584f4802d60f4600b583c9802d60f2200b583c7802d609a200b58142802d6014600b58054802d60aa600b5816a802d6007200b58293802d6146e00b58003802d6003e00b58135802d6051a0a208002c0024000b08d70002c012c000b07370002c27bc000b09eb0002c0034000b07c90002c0b8c000b04b30002c248c000b05130002c1e9c000b07a10002c02d4000b05ed0002c17bc000b091d0002c07f4000b02310002c179c000b05e50002c001401bb04d1006ec1f3c01bb0285006ec1f0401bb0507006ec02a401bb02d5006ec0afc01bb0527006ec037401d3019f0074c0b2401d1019f84f58067e0f92019f84f78067e0fd6019f83d38067e0f46019f83ca8067e1006019f80718067e08d6019f817480daa01d309eb0074c1f2401d309ef0074c1fa401d307e50074c1e9c01d307a30074c1e4401d307a50074c1ffc01d304850074c130401d30aa50074c119401d303570074c10b401d304710074c11cc01d3030d0074c263401d3036b0074c107401d303830074c0cbc01d304f50074c100401d308290074c2a740789) (ReplayFast.packedGroup 3 0x4b0074c1cdc01d3075f0074c27a401d3074d0074c1e4c01d307910074c03a40343052500d0c170c0343017500d0c0414034305c100d0c0ffc0343058300d0c05c40343056900d0c0374034304c50146405c600920171800782ada020b05c30082c2b14020b05250082c1354020b04f50082c2c6c020b09ef0082c1fa4020b07e50082c2a74020b01570082c2a34020b085d0082c21ac020b02c70082c29ac020b054f0082c1ccc0ad100e984f5803a60f4e00e984f7803a6071e00e983e4803a60f4600e98234803a606d600e98174803a6158a00e984f6803a60a2200e98492803a606ea00e981cf803a606a600e984b7803a60a0a00e9840c803a6095600e98285803a6102600e9823b803a600ae))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x38f0074c1e8c01d304690074c0dac01d309230074c144c01d308cb0074c0ba401d300cd0074c2b1401d309ed0074c144401d309250074c0dd401d309470074c0e7c01d303530074c25bc01d308190074c12ac01d3050b0074c204c01d304770074c015c01d3040b0074c135401d3047b0074c141c01d304f10074c143401d3081d0074c235c01d3) (ReplayFast.packedGroup 1 0x74c27bc01d309eb0074c003401d307c90074c002401d302e30074c12cc01d307a70074c001401d3))))
def a13 : List (Nat × Nat) := [(2,0x3880fe056024c102040), (90,0x3880ff07c83841be0d9060024c08001d), (102,0x3880c0056024c102040), (110,0x8003f01e20ee073837c1b20c606082f81780b805b82b01500a104e824c11c04e), (116,0x710158093040810007c02a), (130,0x7102000e006f830417c0b8057028412607402e016009e04001e00e005c024), (184,0x2b00f403e01d80c005a02a010007c03a011), (207,0x3880fe07e03e41d40e405f02f0158093)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5182a78014607ca05c2800bc130c002f09eb000bc0034002f07c9000bc1e9c002f07a1000bc27bc002f0009000bc0b8c002f07c1000bc141c002f004b000bc235c002f0005000bc036c002f09e9000bc2284002f0387000bc1cdc002f09ed000bc1d7c002f04b3000bc1d34002f0b1b000bc144c002f00170028c003c00a300150028c014400a709810029c027c00a705c50029c149400a705bf0029c0f5c08c9005180978014614e20051802980472009f08d70027c1cdc009f075f0027c029c009f084f0027c1404009f05c50027c1194009f04630027c0aa406ad004180258010600120041846b80106000a0041806d8010613d6004184f4801061142004181c3801060e6e004184f6801060ebe00418006801060f92004183a6801061636004183d1801060f420041809480106016e0041853680106023a0041857780106152e0041804680106097e004180208013e0566004f82ac8013e07c205548013c27bc004f09ed0013c03f4004f09eb0013c0034004f04690013c142c004f05130013c1f24004f04770013c1e9c004f07a10013c0024004f02e30013c1f04004f05070013c012c004f08d70013c0014004f00db0013c27a4004f08a10013c0e1c004f07370013c1d7c004f04b30013c1d34004f0b1b0013c1e94004f04c30013c006c004f02bd0013c005c004f057d0013c1404004f024b0013c02bc004f05750013c04a4004f03fd0013c0f9401a5001b80288006e009e001b853080472002f0513000bc1e84002f07a5000bc0af4002f057d000bc15dc002f024b000bc1194002f040902ba4000e13d6000380068000e0f92000383d38000e0f42000384f78000e0012000381718000e0f82000382838000e00960003846b8000e000a0003806d8000e13d2000384508000e070e0003839b8000e13da000383af8000e0a16000383a68000e12460003858d8000e0a26000383d18000e09920003826a8000e023a000380938000e0252000380958000e025e000385308000e00c2000384318000e015e000382618000e0036000383958000e01f6000382888000e08d2000381b58000e09b2000384658000e1026000385778000e012e0003854b8000e09f6000381748000e124a000380e78000e0efa000382868000e0352000384c08000e035a000383988000e00a20003800b8000e0006002780138041614fe010580608166201f7004b007dc002401f708d7007dc001401f700db007dc27b401f7075f007dc27a401f7074d007dc27ac01f708a1007dc0e1c01f704d5007dc047401f70129007dc1cdc01f70061007dc02bc01f70501007dc218c01f7000d007dc1f2401f707a7007dc1e8401f709ef007dc0b8c01f707c1007dc141c01f70b1b007dc298401f7012f007dc049c01f704b3007dc248c01f70513007dc1e8c01f708e9007dc247401f7019f007dc130401f700fb0082c0dac020b04710082c03a4020b04d10082c0144020b09810082c07fc020b061b0082c2e4c020b03dd0232403a611d200e98289803a601d201058119804160c3a010582bf80416050a04648074c186c01d3057d0074c0a1408c9006184f6801860096006183af8018600120061846b80186000a0061806d8018613d2006183a68018613d60061845080186070e0061826a80186023a0061809380186001a006183e4801860f4e006183d08018613de00618171801860f820061839b80186096600618491801860a26006183f5801860f46006183d2801860f2a0061826e80186013e0061807e80186070600618030803a6019a00e98401803a6090600e98242803a6098200e98474803a6123a00e9807d803a606d600e98198803a6066600e980748041608e20105814380416051e0105816480416059a010581a7804161262010582328041607aa010581ec804161156010580828065604660195829c8065611be05348082c27ac020b09e90082c2284020b019502b0403ee13d600fb83e4803ee0a1600fb84f4803ee11ae00fb83a6803ee09b200fb81b1803ee012e00fb854b803ee09fa00fb823b803ee082a00fb81f0803ee08ca05f28074c1f2401d307a70074c1e8c01d307930074c1e4401d3036b0074c0cc401d303330074c11c401d3028f0074c23ac01d3034f0074c0f3c08c900cd83e4803360f4e00cd83d18033608d600cd817480daa00c309ed0030c012c00c3075f0030c002400c308d70030c001400c300db0030c27a400c3074d0030c27ac00c308a10030c0e1c00c304d50030c047400c3012f0030c27bc00c3000d0030c1f2400c302e30030c12cc00c3050b0030c248c00c30b1b0030c144c00c307eb0030c1e9c00c307a30030c1e5400c305cb0030c08cc00c3024b0030c092400c305cd0030c170c00c305c50030c11a400c308b50030c260c00c3036b0030c200c00c304ab0030c204c00c3040b023b4001600120005846b8001600960005839b8001613da000583af8001613de000584f580016001a000583e48001605c600058259800160a16000584f4800160e9a00058491800160a26000583f5800160fd2000583f2800160f4e000583d1800160fbe000583ca80016000a0061828880186071e006182348018606d60061826c8018611960061840c8018610260061827d8018605d2006184928018609560061823b8018608f6006182868018606ea0061827a8018609e20061828380186019a0061856280186073e006184a38018600ae006181a98018609aa006182058018612de0061807d8018601d20061839a80186013e006180528018601fa00618105801860b8e00618292801860b86006184de8018613f2006180ba80186149a00618082801861396006182e08018613a2006181ff8018613aa006182c18018607460061856a80186036e0061810280186041a00618107801860422006180308068615de01a180138029a01f704d5007dc2b1401f709ed007dc1d7c01f708d7007dc27bc01f709e9007dc044401f7010f007dc03ec0343058300d0c14940343086b00d0c0b1c0343054f00d0c2df40ad1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8cb000bc2064002f0813000bc0ba4002f0925000bc12ac002f0477000bc1434002f04f5000bc0104002f00170013c1414004f02530013c0924004f03550013c1854004f05cb0013c0ff4004f03e10013c1024004f03e50013c027c004f084f0013c0f7c004f04c3059f4005e13d6001780068005e08d2001782858005e0a26001783e48005e08ee001783d38005e0f42001784f78005e0012001781718005e0f82001782838005e00960017846b8005e000a0017806d8005e13d2001784508005e070e0017839b8005e13da001783af8005e0966001783a68005e1636001780278005e004e0017800b801460a02005184bd8014615ea0051857480146013e005182b4801460b96005180f7801460496) (ReplayFast.packedGroup 2 0xbc000c002f09eb000bc0034002f07c9000bc1e9c002f07a1000bc27bc002f0009000bc0b8c002f07c1000bc141c002f004b000bc235c002f0005000bc036c002f09e9000bc2284002f09ed000bc1d7c002f04b3000bc142c002f0923000bc144c002f07a3000bc1e3c002f0511000bc11a4002f036b000bc1364002f))))
def a14 : List (Nat × Nat) := [(1,0x71017c0bc0560284126081), (2,0x1c4056024c102040), (11,0x7101fe0be05e02b0126081), (13,0x6001d008203e01e00e0064030012007403600d), (102,0x1f20e705f02dc15e093), (116,0x7f03f01dc0ec07402f015809304081c008201c)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9e90007c2284001f00030007c1f34001f05130007c1fac001f07950007c1f1c001f08f10007c12fc001f000f0028c0b5c00a302b70028c22ac00a300510030c142c00c300530030c247400c3005b0030c10b400c303d90030c22b400c304770030c138c00c3046b0030c24e400c308030030c0d840981005b830e8016e0466061a8029c142c00a709ef0029c27ac00a707a70029c1e8c00a7038f0029c11a400a7036b0029c11dc00a7081304654014613de005184918014611ae005184f6801460eba005184f4801460e96005184f5801461142005181c3801460006005183e6801460f4e005183d080146127600518476801460f820051806a80146011e0051826b80146023a0051809380262001f09eb0007c1f1c001f09ef0007c248c001f00030007c144c001f07eb0007c1e54001f08950007c0034001f00410007c0f8c001f08e70007c23fc001f038f0007c260c001f05050007c0f74001f03490007c00ec08bd000584f7800161246000580018001613d600058289800160fd6000583ca8001609aa000580028003e001e005183e38014611e20051844a80146001a005180208014604da0051847380146071e0051801d8014611fe005181ee80146130608908025c1fac009707950025c0d24009709830025c0f7408bd003b827e800ee12ce04328007c27bc001f09eb0007c1e8c001f07a50007c009c001f054b0007c0e3c001f03fd0423400360f8e000d847880036112a000d8136822aa000b04d50002c27ac000b00790002c0014001b051b0006c1f1c001b08f10006c2254001b026d04554001600de000582698001609aa000584f7800160006000583e68001613d6000583d0800160f4a0005800280036048a000d80048003612a2000d813b80af2001307a50004c1f1c001308cd0004c15ec00130277057d400160f4a000582af800160afa0005813b82bea000709ef0001c27ac000709e90001c144c000700090001c235c000702e30001c0034000707c90001c12cc0007004b0001c0014000708a10001c000c001f038d0007c0e2c001f038f0007c23a4001f091d0007c003c00770233001dc086c0077041f001dc186c007705cb001dc0f7400770017001dc135400770075001dc0104004d001784f68005e013e0017806d8005e13d6001784f48005e1142001781c38005e0ebe001783a68005e023a001781378005e02560017828180a02001f09eb0007c0034001f07c90007c1e9c001f07a10007c27bc001f00090007c0b8c001f09ed0007c000c001f03710007c1f04001f05070007c27a4001f00050007c2284001f04b30007c0e3c001f091d0007c23a4001f038b0007c0e34001f004b0007c235c001f00db0007c0e1c001f07370007c1d7c001f074d0007c2c6c001f05130007c1654001f05cd0007c1874001f009f0007c003c002f0017001dc07bc00770075001dc0a140077011d001dc09bc0077012b001dc140c0501000f80028003e13de000f84f58003e001a000f83e48003e0012000f81718003e0966000f80018003e071e000f84748003e0716000f81c68003e004e000f84668003e014601d68001c27ac0007000d0001c1f24000709ef0001c0024000709230001c27b4000705130001c1e9c000707a30001c000c001f03750007c003c00770511001dc11a400770925001dc232c06d5000f80018003e0f7a000f80258003e0012000f846b8003e000a000f806d8003e13d6000f84f48003e1142000f81c38003e0e6e000f84f68003e0ebe000f84f78003e001a000f83e48003e05c6000f82598003e0a16000f83a68003e0a26000f83d18003e0f42000f84748003e001e003b8013800ee07ca003b8157800ee0082003b823a800ee097e003b826a800ee09fa003b808e800ee024e00948007c27ac001f09e90007c0014001f08a10007c27bc001f000d0007c1f24001f00090007c0b8c001f04b30007c2474001f08e90007c000c001f07cf0007c012c001f08d70007c036c001f03870007c1cdc001f09ed0007c1d7c001f074d0007c248c001f0b1b0007c144c001f07eb0007c1fa4001f07e50007c1324001f07df0007c1e54001f00170007c08cc001f09e50007c1884001f05a10007c186c001f057d0007c27ec001f020b0007c07bc001f07330007c01fc001f071f0007c26f4001f011d0007c270c001f01250007c04a4001f012d0007c2dec001f09c90007c273c001f071b0007c2c44001f000f001dc218c007700af001dc2ad400770b93001dc005400770501001dc1dfc007703dd001dc0b1400770a11001dc200c00770a17001dc13fc007701df001dc024c007701bd001dc03c40077003b05404003e0afa000f830d8003e13da000f83af8003e13de000f84f58003e0fd6000f83ca8003e013e000f807e8003e0b96000f802d8003e1612000f80668003e001e005183008014610060051829c8014607aa0051821b801460896005181a081182002f004b000bc0024002f08d7000bc0014002f00db000bc27ac002f09e9000bc2284002f0387000bc1cdc002f09ed000bc1d7c002f09ef000bc0034002f07c9000bc0b8c002f04b3000bc1d34002f0b1b000bc18a4002f057f000bc07bc002f0733000bc01fc002f0201000bc080c002f011d000bc0494002f0129000bc0164002f00fd00574000e0096000380048000e11ae000380028000e01b6000384f58000e13d2000384508000e070e0003839b8000e13da000383af8000e13de000380068000e0f92000381718000e0966000383a68000e12460003858d8000e0f4e000383d18000e0f42000383d28000e0f82000382838000e00060017800b8014611d20051848e80146033e005183ff80146090a00518260801460082005180138014603de005180748014609fa005182388014606d60051826c80146113a0051847a80146012e0051809380146023a0051803a80146009e0051829d801460b2a0051814182162009f07a30027c1e94009f02330027c107c009f05390027c0a0c10b1004181f282252004f055f0013c08cc0ac1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x25f0030c0d8c00c304dd0030c0dec00c304cb02574014613de00518001801460f9a005183d3801460f42005184f5801460f8a005183d4801460f82005184f480146114200518289801460a160051841b80146001e0051848e80146004e0051802d80146119a005181a2812e2001f09eb0007c1444001f046902294001613d6000584f4800161142000580018001613de00058289800160f4e000583d18001611ae0005849180016000a000f80078014611e600518013801460a9e005182af801460f9200518234801460a22005181c78014600a60051806a801460492005181b5801460ab600518465801461032005184098014609560051802580146081209388007c27bc001f09230007c27ac001f) (ReplayFast.packedGroup 2 0x2c27bc000b00030002c1f34000b04df0002c27b4000b09eb0002c27a4000b05130002c1e9c000b07a10002c001400c307c50030c1ea400c307c10030c014400c308e70030c23fc00c3093b0030c23cc00c305110030c0e3c00c303450030c25a400c3043b0030c23c400c308930030c0c9400c3))))
def a15 : List (Nat × Nat) := [(1,0xe202b0126081), (2,0xe203f01c20ae0498204082018), (4,0x1c20bc05b82b413209304881e0038018), (6,0x38416e0a80500264126090), (7,0xe204001fe0f907202f0152093), (11,0x7102000f106802b015004101780b4052020), (19,0x3f81f80980498204082018), (29,0xf807483901900be05c02dc150093), (32,0x1f20e105c0280132093), (37,0x2000ff07883a01c80e1056824c122070), (39,0x3f01c20c005f02bc12608103f810403c010), (40,0x1c407e03e41c20a90498204082018), (41,0x1c408003fc1f20e406c02e0150093), (45,0x3f81f80f004982040e0041)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe98314803a6015e0624806dc001401b70079006dc01fc01b70733006dc27bc01b70923006dc014401b704cf006dc27b401b7075d006dc27ac01b709e9006dc228401b70003006dc144c01b7078f006dc036c01d301d90074c180c01d307c90074c05cc01d300550074c267401d304c30074c004401d305950074c14ec01d302cf0074c0d2401d308ad059f4036e0f4600db83d28036e071e00db80578036e0bfe00db80b98036e00aa00db84ce8036e002200db82c88036e0a6e00db81fe8036e059e08468057c1e54015f07eb0057c260c015f038f0057c1414015f07a70057c1e8c015f07c90057c11a4015f036b0057c231c015f08cb0057c0ca40589007984f7801e6124600798282801e600a200798001801e613d600798289801e60fd6007983d3801e60f46007983ca801e60afa00798122801e60466007982bd801e60afe007983e4801e6071e00798234801e61306007981b5801e6118e00798465801e6065202c48021c27bc008709230021c235c008700510021c0014008709ed0021c1d74008709e90021c1d2c008709eb0021c2284008703870021c000c008707cd0021c144c008704ef0021c0f54008703cf0021c0f7400870043003cc02bc00f30245003cc08cc00f30079006dc027c01b70087006dc001c01b7011d006dc023401b70121006dc048c01b7002f006dc131401b700b7006dc036c01d305730074c008401a500db846b8036e000e00db82678036e13d200db83a58036e13d600db84c58036e002200db82788036e0bfe00db83018036e0f9200528069c27bc01a709eb0069c1e8c01a707a50069c15a401a705630069c0e2c10b100b78268825e2015f05390057c1804015f060b0057c021c015f00070057c2dcc015f04c30057c0044015f097902be4010e00a2004381ee8010e07b2004381e78010e11ae004380028010e13da004383ae8010e13d2004383a58010e13d6004384508010e070e00438021802be0a7200af82fb802be0c1600af8043802be004600af8561802be0242011c8021c235c008709e90021c023c008700510021c0f74008703cf0021c13bc008709ef0021c248c008700050021c133c008709ed0021c1d740087074b0021c27ac008708a10021c0e1c008705130021c0914008702330021c027c008700870021c23d4008700070021c0474008707470021c0484008701230021c00bc008700430057c008c015f04f10057c1824015f060d0057c1f2400a5009f81ee8027e13de009f84f58027e0fd6009f83ca8027e0a6e009f829d8027e0132009f81c78027e08d2009f84c18027e081204aa803cc13bc00f308d7003cc27b400f3075d003cc27a400f3074b003cc27ac00f308a1003cc0e1c00f30793003cc1e3c00f304c3003cc2e1400f30079004fc24bc013f040f004fc0264013f0087004fc001c11b9009984f5802660a6e0099829d802660f920052803cc13bc00f308d7003cc27b400f3075d003cc27a400f3074b003cc27ac00f308a1003cc0e1c00f304d5003cc105400f3008d003cc14dc00f3053b003cc1f2400a50051800280146099e005184f6801460eba005184f4801460e96005184f5801461142005181c38014613de00518001801460f9a00518289801460fd6005183f4801460fca005183d3801460f46005183ef801460f2a005184748014611c60051803c801460a22005181c78014608d200518285801460f92005184628014606d60051844d80146001e00518029801461196005184c18014608e60051846b8014609e2005181f58014605d2005182558014600a20099806a8026600ea009982778026607a6009981ed80266079a009985468026603660099826a8026605b6009982688026612f20099826180266011a0099829780266049605388046c001c11b900758282801d6112209388002c27bc000b00030002c1f34000b09eb0002c144c000b0005003ac23a400eb08e3003ac144400eb0469003ac1f2400eb0079003ac01d4011b08c50229401d6000a0075803c801d60a0a007584f5801d60f4e007584f7801d611d2007581c7801d611c6007583e4801d60f4600758234801d606d6007584f4801d6114200758001801d60a260075846b801d6124600758465801d612ce00758174801d6103200758028801d601aa0075803a8023611220938803cc01e4011b061b0046c094c0c2900798125801e60492060e803ac001400eb08e3003ac144c00eb09eb003ac1f2400eb08e9003ac27bc00eb0923003ac014c00eb0079003ac0f9c00eb08d7003ac1e9c00eb038f003ac1e8c00eb0469003ac0dac00eb08cb003ac0ba400eb0051003ac035400eb050b003ac259c00eb047b003ac1efc00eb09ed003ac144400eb0925003ac0dec00eb075d003ac27a400eb074b003ac228400eb0387003ac000c00eb07cd003ac137c00eb07a1003ac01d4011b03210046c2d24011b03290046c0d44011b02a10046c0a8c056500758277801d600f2007583d1801d60f4200758261801d600ea008d814c80236053a02b2803cc156400f3024b02af401d611ae007583d1801d60f4200758455801d605660075826a801d600ea00798125801e60a72007982fb801e6001608dc803ac14bc00eb05f1003ac002c11b9005182e580146049605c28002c27ac000b09e90002c2284000b09ef0002c000c000b07cd0002c144c000b07eb0002c1e9c000b07a50002c1e54000b00050028c0c1c00a3038b0028c0e0c00a30051003ac248c00eb0061003ac1f2400eb00cd003ac200c00eb0483003ac247400eb0027003ac016c00eb08f1003ac233400eb033b003ac22b41155006184f7801860f4a00618001801860f9a006183d38018613d6006181c580186060e006181c18018609c2006183f5801860f2a006184738018611fe006182418018613060061819d8018610060061817480cca00a309ef0028c000c00a300050028c0c1c00a307cd0028c137c00a309eb0028c1fac00a307950028c1f1400a307a90028c014400c303350030c0b9400c308ff0030c2e640649) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x51001ac27bc006b07a3001ac1e94006b00e9001ac036c006b0233001ac1804006b0b09001ac03f4006b0049001ac107c006b038d001ac2164006b04c5001ac0304006b05cb001ac013c006b0283001ac001c006b0011001a4030609c200c180478030201d309ed0074c1d7401d309e90074c1d2c01d309eb0074c228401d303870074c001401d3007f0074c047401d3012b0074c049401d307330074c27bc01d309230074c235c01d300510074c1e8c01d307a50074c142c01d302450074c239c01d300610074c180401d3038f0074c23b401d30b090074c023c01d300fd0074c012401d300c10074c164c01d304c5042c4036e13de00db84918036e00a200db80018036e13d600db82898036e01b6) (ReplayFast.packedGroup 2 0x13e0a0a004f80018013e13de004f84f58013e0a26004f83f58013e0f2a004f81c58013e0676004f80308013e019a004f82308013e08960802801ac27b4006b075d001ac27a4006b074b001ac27ac006b08a1001ac0e1c006b0005001ac010c006b0079001ac01fc006b011d001ac04ac006b0121001ac0494006b0733001ac235c006b))))
def a16 : List (Nat × Nat) := [(2,0x3880fc0498204082018), (26,0x3880fc078833015009c0498204082030), (33,0x1c407e03c41a20a80498204082030), (39,0x3880fc07883b01c80d0057824c102041), (40,0x3880fc070024c102041), (48,0xe203f01f00e4057824c102041), (58,0x2000f107703a01a00c005702b4150030), (60,0x3880fc078834015009c049820408201c), (70,0xc0048014008203e01e00e0060029010006402200c), (76,0x388100072036015009304801f80f0010), (79,0x7102000f107203841a20a804981f80f0010), (87,0x10007f83e41e20e407083401760b705682a012607e), (91,0x1f80cc05e027412608c), (96,0x9700f806e03001780a805200e), (105,0xe2038413809304700b803c01c)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5130028c27ac00a309ef0028c000c00a300050028c00d400a3043f0028c016400a306270028c24b400a304f70028c143c00a307cd0028c27b400a307eb0028c1e5400a304dd0028c0ddc00a3037b0028c0c2c00a303070028c126c00a304970028c173400a307b90028c20e400a304f30028c0fcc00a308030028c016c00a3040f0028c104c00a30b910028c225400a3005100ce4016e12ce005b82828016e08ba005b81a280b1200a3057f0028c188c00a304c90028c01440b2900598287801660f9a005983f5801660f4e005983d2801660f2a0059828880166071e0059823f8016607060059824d801660616005983dc801661072005984928200a006b0005001ac143c006b09ed001ac1d74006b09e9001ac1d2c006b09eb001ac2284006b0387001ac27bc006b0003001ac1f34006b0513001ac1fac006b07a7001ac1e84006b07a5001ac1e54006b0035002cc244c00b3001d002cc144400b3038f002cc11fc00b30383002cc137400b3030b002cc0c1c00b30059002dc2acc00b70857002dc126c00b70443002dc0c5c00b7094d002dc200c00b707c1002dc0fe400b703fd002dc11b400b707c5002dc0fcc00b707c7002dc254400b704b1002dc235c00b7029f002dc140c00b7024f002dc039c00b70b61002dc172400b7012b0140401660a2200598289801660fd6005983ca801660f720059848080166124a08028028c27b400a300490028c01fc00a307330028c1d7400a309e90028c1d2c00a303870028c016400a308b10028c017400a300690028c040c00a300250028c2e0400a3099b0028c260400a307770570400d6000a00358287800d613da003583ae800d613d6003584f4800d61142003581c3800d613de00358001800d60f9a00358289800d60fd6003583c7800d60f2a00358285800d60f9200358259800d6106a003583d4800d60f620035822a800d608f60035843e800d608f200358494800d609e200358401800d612ce003581c6800d606f2003581c5800d6071e0035824d800d610ca00358485800d6063a0035818c800d609e6003581f9800d6082200358207800d607ca0035859f800d612a20035801a801460ab6005182e2801460b1e005182bb801460a620051802480146003e08b0801ac2544006b074b001ac08f4006b0b61001ac1584006b057f001ac1654006b012305c04001613d6000584f4800161142000581c38001613de00058001800160f9a000584f6800160a26000583d3800160f4600058002800d6099e00358028800d6006a005b847f8016e0f92005b802d8021e0a22008781c78021e08d2008781b58021e001e008784918021e00a6008784658021e07c20087840c8021e09560087827a8021e07fa008782018021e0816008784978021e12a2008780438027e0492009f82be8027e0bee009f85ad8164a010f04cf0043c27b4010f09e90043c17cc010f058f0043c2d6c0aed000f84f58003e0f92000f82858003e15da000e802dc247400b500358028800d6000a00358267800d613de00358001800d60f9a003584f5800d60a26003583f5800d60f4e003583d0800d60a0a0035801a8021e0f8a008783d48021e068a008783e08021e009e008780308021e12760087825b8010a00c305050030c25a400c3043b022e4013e0f4e004f83d08013e13d6004f83e28013e0f82004f826d8013e0f22004f83c78013e07b2004f81ee8013e0086004f849d8013e12d2004f817d8013e097e02688021c142c097100358028800d613de00358289800d611ae00358491800d6006a004380728010e0086004f81ee8013e0a72004f81228013e0466009e8021c235c008700350021c0354008709ef0021c248c008700030021c1f34008709eb0021c1fac008707950021c036c0087038b0021c0184008700cd0021c013c008704850401400d613de00358491800d611ae00358028800d6000a003584f6800d60eba003584f4800d60e96003584f5800d61142003581c3800d60006003583e6800d60a2600358021800d6006a0087803c8021e016e008782618021e015e008780038021e010e00e985b9803a6023a00e98091803a6024e00e984bb803a609fa00e98074803ee127e00fb845b803ee0c1a00fb81198182a01d305050074c119401d3031b022f402be000600af801a802be13de00af83e6802be00a200af803c802be016e00af813b802be008600af8491802be13d600af8289802be0a7200af8122802be046600af829b802be015e053a803cc0fc400f3027b05c6400d60086003584f7800d612460035846b800d60a0a00358002800d613da003583ae800d613d2003583a5800d613d600358450800d6070e00358001800d60a26003583f5800d60f2a0035803c800d600fe0035808e800d6024600358093800d6006a00e98220803a601d200fb8473803ee130600fb859a803ee08ca00fb827e803ee12ee00fb8003803ee0a7200fb8122814da01d308d70074c27a401d300430074c27bc01d309230074c000c01d300350074c110401d3004f0074c036c01d3008f0074c27b401d3075d0074c1d2c01d309eb0074c228401d303870074c001401d300790074c01fc01d3011d0074c049c01d301230074c141401d300510074c1f3401d304df0074c144c01d307eb0074c1e5401d307c90074c03a401f70233007dc03ec01fb02c5007ec200c01fb030b007ec130401fb0acb007ec119401fb0539007ec13f401fb000704bb403ee11ae00fb8267803ee0f9a00fb826f803ee071a00fb81bb803ee0b2600fb8565803ee007200fb8578814e201d307c90074c235c01d304cf0074c1f3401d304df0074c02bc01d300e9007dc0e3401f70377007dc165401f70acb007dc00e401f70af1029d403a6088200e9846b803a60a0a00e983e6803a609be00e983f5803a60f2a00e98162803a6100600e98185803a6098200e98565803a608ca00e9829d803a609fa00e98003825da01b709ef006dc248c01b70051006dc000c01b709eb006dc144c01b708ed006dc172c01b70233006dc02bc0b99) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x51802c80146125a005182878014613da005183ae8014613d2005183a5801461142005181c3801460f9a0051826f801460fd6005183d0801460f4a005183ca8014600a2005d802e8021e10be0087824b8021e0f7e008783dc8021e1072008781bc8021e0902008781928021e0642008784018021e09c6008781a28021e0692008782618021e00b60087846b8021e0a76008782778021e07aa008781ec8021e00d2008782fc8021e09a20087815d8021e00160087826a8237200bb0051002ec144c00bb09eb002ec27bc00bb0003002ec001400bb0035002ec10fc00bb0059002ec24b400bb050f002ec1f3400bb09ed002ec1fac00bb0795002ec0fbc00bb03f3002ec01a400bb07b7002ec1ec400bb07bf002ec24a400bb049b002ec200c00bb0379002ec016c00bb005d0043c2e440b29005d80018017613de005d83e680176006a005d800280176087e005d8028801760a26005d84f58017600b2005d84968017607de005d81f98017600d2005d83d8801760f6e005d83f5801760f4e005d83d2801760f2a005d81c1801760902005d802e8200a00d304df0034c1e4c00d3078f0034c0c9400d303210034c0d241709005d82898017613d6005d84f7801760006005d800280176006a005d821f8017600b2005d84968017607e6005d82bf8017613da005d80248017600de005d81f78017601ee005d83ae8017613d2005d802d80176079e005d8207801760826005d830680176112a005d85a88067200a3) (ReplayFast.packedGroup 0 0x1460a26005184f58014613de0051800180146000a0051801a80146087e))))
def a17 : List (Nat × Nat) := [(2,0x1c407e024c102041), (7,0x7102000ff07c82f0152093), (26,0x1c4078024c102041), (33,0x38810007c83c41c20b00548290126090), (39,0xe204001f80f107083441780b00548290130093), (40,0x3880f804982040fc041), (44,0x8003fc1fa0ec05d82dc15a093), (45,0x2000f1076039c1a00be05c02dc15a093), (48,0x10007883941a00bc05c02c015a093), (52,0xf107603301780ad0550290138093), (60,0x1c20cd05e02b413a093)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5928072c173401cb022f02e54017600ba055e806ac007c01ab08d7006ac27a401ab008f006ac27b401ab0111006ac1d3401ab0057006ac135401ab050b006ac27ac01ab07a7006ac1e8c01ab0007006ac00e401ab0b07006ac142401ab036b006ac227401ab07ff006ac259c01ab0965006ac11dc01ab03af006ac13c401ab04dd006ac213401810065806c80196000a006582898019613de006580b08019610ee00658001801960f9a006584368019610d20065856280196013e006584f480196073e006581a18019611ae006583a68019600ae0065826a80196066e006584a38019613da0065830d801960c3a006582e2801960ab6006582c7801960aee0065806a801960226006580038019600720065800f801960e660065810c8019615c600448017c27bc005f00030017c036c005f05130017c1f34005f00350017c0364005f00050017c0e7c005f03430017c248c005f08d70017c015c005f04d50017c0cdc005f09470017c2b14005f09ed0017c27ac005f09e90017c1e9c005f07a30017c1444005f04690017c014c005f036b0017c13c4005f08a70017c12ac005f04f50017c102c005f00e50017c186c005f060f0017c14c4005f05c50017c0564005f01750017c043c005f00e90017c163c005f00fb0017c156c005f02d10017c0f9c005f05770017c17cc005f0b410017c002c005f015f0017c0194005d00e98298803a609ea00e98435803a607fe00e982ad803a60c0e00e98003803a602ae00e98017803a60316085c8072c144c01cb09eb0072c00d401cb00d90072c036c01cb00030072c27bc01cb07cd0072c001401cb039f0072c0cdc01cb03430072c1e9c01cb07a30072c11a401cb036b0072c227401cb00510072c1efc01cb00570072c248c01cb00530072c144401cb08a70072c12ac01cb040b0072c13d401cb09ed0072c12c401cb037b0072c1ffc01cb04d90072c13c401cb09e90072c235c01cb074d0072c135401cb09470072c2b1401cb00e50074c14e401d305cb0074c043c01d300e9007ec164c01fb086b007ec0ffc01fb055f007ec182c01fb0007007ec070401fb0023007ec2134017500e984f6803a613d200e98087803a609e200e9846b803a609aa00e98269803a6003e00e9807d803a60abe00e98168803a607ce00e982be803a60bee00e985a0803a6034a00e98005803a6013a0aa88072c13d401cb09e90072c000c01cb05130072c27bc01cb07cd0072c036401cb00050072c0e7c01cb03430072c235c01cb074d0072c248c01cb00570072c135401cb03370072c251c01cb0ac50072c27b401cb02470072c06fc01cb05c30072c14bc01cb010f0072c03a401cb058d0072c007c01cb00fb0072c156401cb02d10072c2b6401c900fb8267803ee000e00fb801c82b5a01d305c30074c235c01d3086b0074c0ffc01d305590074c181401d300070074c070401d300230074c2134017500e7826982b6201cb04df0072c1e4c01cb078f0072c111c01cb0b8501904036e006a00db806c8036e000a00db84f78036e000600db83e68036e13d600db82898036e0f4e00db83d18036e0bda00db82f38036e123600db848e8036e048e00db82348036e001e00db82f28036e06d600db84918036e00a600db84658036e103200db82558036e080600db82058036e016a00db8497815b201b30005006cc27bc01b309eb006cc2c8401b3038f006cc24740bcd00d580b080356000a00d584f780356000600d583e68035613d200d5828980356158a00d584a38035600ae00d584388035610d200d584368035609aa00d5802e80356010e00d5801c80356013e00d58057803560b8a00d5811781732015f09e90057c1d34015f008f0057c007c160d009f8481814c2010f058f0043c08bc0b29005d82ad80176045e05608028c142c00a3046b0028c259c08f500358285800d6000a003584f7800d60006003583e6800d613da003584f5800d613d200358289800d60fd6003583ca800d60a1e00358259800d6106a0035826b800d60f52003583d8800d608aa00358494800d611ae0035823d800d610fa00358401800d60e9a0035827e800d6084a003584b3800d606f200358590800d60716003581c7800d609160035855c800d60bbe003582f3800d60b76003582f7800d60a02003582f0800d601b200358047800d60396003580ad800d6152e003580ea8074a000b09ef0002c000c000b07cd0002c27ac000b05130002c1fac000b07950002c0014006b050f001ac00d400a30051002ec142c00bb07c9002ec12cc00bb0835002ec1ec400bb0455002ec24a400bb047b002ec10941005005182898014613d6005184f78014600060051800280146006a0051821f8014600b2005182878014613d2005183a5801461142005181c3801460f9a005184f680146125a00518028801760472005d802e8021e07de008781f98021e01ee008780438027e0f6e009f83dc8027e00d2009f81bd8126a010f08a10043c1d2c010f005d0043c0fcc010f03ef0043c10fc010f075d0043c1f34010f07eb0043c1e9c010f07a10043c1e54010f0087004fc1f04013f0069004fc20e4013f04dd004fc0ddc013f030b004fc0c1c013f0803004fc1724013f005b004fc0f3c013f03dd004fc2e44013f0609004fc14dc013f0591004fc061416bd0087802e8021e07e6008782bd8021e087e008782878021e0eba008783e68021e0fd6008783ca8021e0f7e008783d48021e0f62008784948021e09360087846b8021e1006008781bc8021e00b6008782778021e07b2008781ee8021e1722008782fa8021e0a6e008785cb8021e0016008780088021e01ca08dc802ec10fc00bb050f002ec1d7400bb07cd002ec137c00bb07eb002ec1e5400bb085f002ec125c00bb07bf002ec1ee400bb0839002ec0de400bb0481002ec0dec00bb0325002ec0c8400bb0803002ec138c00bb0345002ec0d2400bb04c3002ec016c00bb08d7002ec14dc00bb04ef002ec0f5400bb03d9002ec01a400bb05f5002ec234400bb000b002ec14f411b9) (ReplayFast.packedGroup 3 0x8988074c1e8c01d307930074c1e4401d307a50074c216401d3009f0074c0f7401d304c50145403960a0a00e583e6803960fd600e583ca8039600c200e5806d80396100600e5821c8039609820460806dc141401b707a7006dc1e8c01b7046b006dc109401b7036b006dc206408bd009f82828027e0fd6009f83ca8027e079e009f80308027e154e009f822f8027e154a009f84b38027e08720802802ec27bc00bb07cd002ec2c8400bb034701cf400be006a002f8002800be13de002f8001800be0f9a002f8289800be01b2002f806d800be158a002f81cf800be128e002f81a1800be066e002f80178017602c2005d804f8017610d2005d84368017600ca005d802e8039601ca00e9806a803a6010e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xe983ca803a601d200fd82f2803f6046200fd80ba803f60bde00fd8234803f6001e00fd8462803f606d600fd84c1803f600a600fd844e803f6096200fd8255803f609e200fd8212803f600a200fd8286803f606f600fd827a803f608c600fd83df803f60a0e00fd8280803f6169200fd8102803f6042a00fd80c4803f609aa00fd80d9803f60526) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xe98017803a600ba00e982c3803a613d600e984f7803a601ca00e98277803a613da00e9801a803a612de00e983b0803a60a0a00e983e6803a60fd600e983d3803a60f46) (ReplayFast.packedGroup 0 0x3a60a2600e98001803a6000a))))))
def a18 : List (Nat × Nat) := [(2,0xe2024c102041), (23,0x3880f907802e0126081), (26,0x3880fd07c82e0126081), (40,0x8003e41e80e705f02e016e093), (46,0x7102000f106082e015a040), (50,0x1c407f03f01e00c105c024c102070), (67,0x3f81e009e04982040fa01e), (79,0x8003e41e20e106782f81780b805b82c015a093), (87,0x3880ae03b00c005e029010007c02c011), (106,0x38810007f03f01f20c105f02f01700ae0540260126030017807c032011), (108,0x3880fc07802fc126081), (109,0x2000f9078839c1a00be05c02dc160093), (114,0x4001f20f106802f81760b805b82c015a093), (115,0x1c00cd05f02e015c09c030010005e01f), (116,0x1c407c82f81700b0057024c10201e), (125,0x2780bc05801f00dc05202000f806402200e)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4df001ac1fac006b0795001ac17b4006b043f001ac1184006b045d001ac2224006b080d001ac0c94006b0803001ac1efc1251002f8002800be13de002f8001800be0f9a002f826f800be13da002f84f5800be13d2002f8289800be0fd6002f83f4800be0fbe002f83ca800be0a16002f801a800be005e003d84b7800f600ba003d801e801ee09d2007b81c6801ee0716007b81c7801ee06c2007b81bb801ee0bde007b8462801ee0462007b82f2801ee0016007b81a4801ee1596007b82f0801ee00be007b82b6801ee02e6007b81fb801ee00f6009f81918027e064e009f821c8027e0f7e009f84018027e084a047a803dc017400f705e5003dc0d2400f708ad003dc177c00f703dd003dc161c00f707eb003dc1f9400f70791003dc1e5400f704c3003dc01ec013f04f5004fc0614013f041b004fc178c013f0291004fc2a9c013f03c3004fc2244013f081104c6401ee0b0e007b84f6801ee13d2007b80aa801ee169608cc802fc09dc016d000b802e8002e0bde000b82dd8002e0b0e000b84f58002e13d2000b82938002e003e000b80218002e11ae000b80478002e01ae000b80058017e0bc6005f80e38017e030a005f805d8017e164a005f80638017e01d6005f802f801ee09aa007b8039801ee008205528005c0174001705bb0005c149c001700430005c235c001700d70005c27bc001709e90005c1fac001707950005c2a7400170aa700054010e0f52004381a28010a001703cf0005c1e44001707930005c16ec001705870005c149c0017001f0005c0a34001707e50005c235c001700750005c023c001704fd0005c10b4001704250005c177c001708ab0005c26340017000b003dc23c400f703c3003dc2aa400f70553003dc13d400f7009d003dc01cc00f70039002f400f60a26003d8001800f6000a003d8017800f600ba003d801a800f612de003d84f7800f60f9a003d84f5800f60fd6003d83f2800f60f4e003d83c9800f60f22003d83d2800f60f2a003d801e801ee09c6007b81a2801ee0676007b8194801ee0692007b8491801ee00f6009f82f78027e0462009f82f28027e013e00e9854e803a6079e00e98553803a600b600e9803a803a6100600e98216803a6061600e984c6803a6070600e98414803a6078e00e981e2803a607f600e9826280a32013f005d004fc17bc013f09ed004fc27a4013f05bb004fc043c013f08d7004fc023c013f0527004fc25bc013f09ef004fc1f34013f09eb004fc1e8c013f0793004fc1e44013f07a5004fc178c013f01c7004fc008c013f00bb004fc0a2c013f00c3004fc0064013f005b004fc0414013f085902c3400660a4e001982778006607aa001981ec800660bbe0019800580066158600198019800660032009f82618027e12f2056c803dc144c00f70003003dc001400f7002f003dc017400f7003d003dc0d2400f70527003dc0cec00f705bb003dc27bc00f70345003dc248c00f708d7003dc0ca400f704e3003dc00d400f7096f003dc1f3400f704df003dc27b400f709eb003dc1fa400f707e5003dc144400f70469003dc03f400f70925003dc113400f70053003dc12ac00f7005b003dc014400f7037b003dc13c400f704f5003dc102400f704ef003dc1efc00f705e5003dc0c8400f70175003dc130c00f7007b004fc178c013f0a8d004fc008c013f01b3004fc1354013f085d004fc062c0061007b827a801ee0a4e007b81ff801ee079a007b82c3801ee0bbe007b803d8247a007b0513001ec000c007b0005001ec00bc007b005d001ec00d4007b096f001ec1414007b050b001ec27bc007b07cd001ec27b4007b09eb001ec1fac007b07e9001ec1f94007b07a7001ec1e8c007b00e5001ec03a4007b04d3001ec040c007b05bb001ec0484007b07fb001ec1ffc007b046b001ec1094007b0051001ec0dac007b0477001ec1efc007b0b13001ec2064007b04f1001ec235c007b003d004fc17bc013f0925004fc231c013f04ab004fc0dec013f05e5004fc2a34013f04f5004fc2d24013f0175004fc0f44013f03cd004fc130c013f0527004fc177c013f007b004fc035c123d003d8090800f60ffe003d83f5800f613d6003d83fd800f60f4e003d83d1800f608d6003d81b5800f61626003d846b800f60a16003d8289800f6005e003d8212800f608ee003d8278800f60006003d8002800f600ba003d8081800f60b76003d84f6800f613d2003d8074800f60222003d8269800f613de003d8072800f609de003d801a800f612de003d83e6800f60462003d82f2800f6115a003d804f800f607ba003d825e800f607ca003d82f1800f60a4e003d846f800f60aa6003d80e3800f60042003d80c2800f616aa003d806b800f6007a0ae68090c144c024300030090c00140243002f0090c0174024301030090c16ec024300e90090c27ac024309ef0090c0394024300350090c25bc024307cd0090c03f4024305ef0090c08c4024305e50090c027c024303dd0090c178c024305270090c0414024307a9002140416038e010584f68041613d2010580888041613d6010583d3804160f460105846b80416113a010580478041601ae010581b5804160a120b248081c03a4020704d30081c144c020709eb0081c27bc020700030081c00bc020700e50081c00140207005d0081c00d40207096f0081c1f34020707a70081c1e4c020707910081c1e94020703070081c0334020703830081c03f4020705ef0081c2594020702310081c1304020705e50081c2e240207009f0081c0f7411d500e98289803a613d600e984f7803a6000600e98017803a601ca00e98002803a600ba00e9801a803a612de00e983e6803a609be00e983d3803a60f2600e983d0803a60f1e00e983d2803a60b0e00e980748040e060e010380668040e07060103807e8040e0bde010384b28040e04620103821c8040e0bca010381918040e07aa010381ee8040e1722010385c28040e09a20103816480aea01fb09ef007ec27ac01fb07a7007ec1e8c01fb0469007ec003c01fb08c5007ec232c06d5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xe983e6803a6109200e981ea803a606f2005a8063c16ec018f09e90063c2344018f03f30063c161c018f092f0063c1354018f02d30063c02bc018f003902a94027e087e009f83e68027e0616009f84948027e0902009f83df8027e1092009f824b8027e07e60068803dc001400f705eb003dc000c00f709ef003dc27ac00f70513003dc179400f708d9003dc090c00f705ef003dc17b400f7043f002c400f60006003d81a4800f6000a003d8017800f60a26003d802e800f60bd6003d8282800f613de003d83e6800f613d6003d83f5800f60f2a003d81ee800f600c2003d801a800f6045a003d82f7800f6071e003d84c1800f60096003d8230800f612ce003d821c8200a006b0505001ac1f34006b) (ReplayFast.packedGroup 2 0x1d309eb0074c27b401d309ef0074c017401d305ed0074c03a401d7043f0075c016401d705ef0075c1f3401d7056d0075c01a401d707bf0075c1ea401d7048b0075c217c01d703790075c016c01d703cf0075c0f6401d704130075c2e4401d705e30075c177c01d7000d0075c161c01d7018500aa403a6087e))))
def a19 : List (Nat × Nat) := [(5,0xe204001fc0f907883901c20b805702b413c09304801f408003e), (12,0x2200fc07883841a20c005e024c12004f02000c005200e), (23,0x1c407c82e0126081), (26,0x4001e20e406803001760b0056824c0f8040), (30,0x7101e20e105c024c122081), (33,0x1c408003e41e20e105682a4126090), (47,0x3f01980bc0568274126091), (61,0x7101f00f10700300126081), (79,0x10007e83c41d60e105d82b412607c), (99,0x1c407e83841800bc057027412607602000c0052011), (116,0x1c408003c41ce0e105c02b415409c04982400f8040), (126,0x38810007f83e41e20e605f02f0170093)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f8002800be0bde002f8063800be1006002f83e4800be06ba002f801f800be0bd6002f83e3800be0f72002f83e6800be0a26002f83d3800be0f4a002f8282800be0482002f8027800be1566002f823f800be10ae002f816e800be0706002f84a6800be0962002f81f9800be09ea002f81fe800be1112002f840b800be0ada002f848a800be02aa05de800fc0014003f0003000fc27bc003f09eb000fc144c003f07eb000fc1e54003f002f000fc00f4003f005b000fc007c008b05eb0022c179c008b09130022c013c008b02350022c0e3c008b047f0022c031c008b092504014007e007a001f80178007e000a001f84f78007e0006001f83e68007e13da001f84f48007e0a26001f85908007e158a001f81cf8007e128e001f802b8007e0686001f819b8007e09aa001f846b8007e0e9a001f80328007e013a001f84878007e10d2001f84368007e10ee001f80248007e0c4e001f82ae8007e0b22001f82bd8007e0c32001f829b8007e0b92001f80898007e0396001f801c8007e0e66001f800f80116000e0045857180112009300050024c27bc009300030024c1f34009305130024c2c840093002f0024c00f40093039f0024c01940093009d0024c243c0093086d0024c21a4009303430024c235c009300570024c1354009303370024c251c00930ac50024c27a4009300490031c08d400c701db0031c14c400c705c50031c163c00c700af0031c00e40ab50049801780126007a00498289801260006004984f7801260f9a0049859080126000a004981cf8012600ca0049804e80126121e0049830e801260356004984f68012613d200498001801260a26004984f7801260f9a0049859080126000a004981cf80126066e0049803280126013a004982e680126021e00498562801260a76004981a18012611ae004983a68012600ae0049826a80126128e004980178012610d2004984368012610ee00498486801260b2a004982bf80126003e00498003801260072004980248018e15d60062804ec27bc013b07cd004ec27ac013b047f004ec0164013b031501d7401ee1636007b84f4801ee0072007b85c0801ee03ca00f08032c27a400cb00030032c144c00cb09ef0032c1f3400cb0b210032c001400cb039f0032c0d0c00cb08d70032c1d3400cb00570032c135400cb03370032c251c00cb005b0032c00f400cb002f0032c27b400cb09eb0032c1fac00cb07a10032c1e5400cb093b0032c221400cb04d70032c019400f7061b003dc189400f705cb003dc08d400f7024d003dc06ac00f7010f003dc023c00f70629003dc185400f70097003dc031c00f70869003dc21b400f70877003dc027400f70803003dc157c00f70593003dc15f400f7046d003dc250400f70039003dc012400f708bb0305401960f42006584f58019613de006580178019600b60065849d80196110a0065826b8019613d200658001801960a26006583e68019616420065800280196073e006581a18019611ae006583a680196066e0065856280196007a006584f6801960ec200658032801ee0c32007b829b801ee0b92007b8490801ee021e007b8434801ee10da007b843b801ee0aba007b82c8801ee0af6007b800f805aa00cb09ed0032c1d8400cb07a10032c27ac00cb09ef0032c00bc00cb005b0032c24ec00cb08850032c135c00cb09e90032c000c00cb05130032c1f3400cb0b210032c001400cb039f0032c0d0c00cb08d70032c1d3400cb03370032c2b1400cb003d0032c090400cb02430032c019400f70531003dc171400f7060f003dc056400f7010f003dc21a400f7086d003dc21dc00f7055b003dc163c00f7016b02bb4016e007a005b80178016e000a005b84f78016e0006005b83e68016e0a26005b83d38016e0f42005b84918016e0f62005b83e08016e1072005b806c8016e009e005b81a180e7a009f05eb0027c179c009f024102f6400f6005e003d8002800f60006003d8289800f600ba003d82f5800f600f6003d801e8013e00b6004f81168013e01d2004f821d8013a01d309ef0074c017401d305ef0074c27ac01d3038f0074c031c01d305eb0074c016c01d3050f0074c27a401d307510074c141401d307cd0074c1fac01d307a70074c1e8c01d307a10074c1e5401d309830074c24ec01d308030074c1f0401d3046d0074c259c01d304d70074c1ea401d304ab0074c006401d304f50074c0ff401d303190074c110401d3031d0074c117c01d300b70074c0f6401d304090074c103401d3056d0074c177c01d308ab0074c0ad402a900c783e68031e0f4e00c783d28031e061600c7824180e0a003308d7000cc149c00330505000cc118c00330465000cc138c0033033b000cc0f3c003303d9000cc16ec003305e3000cc177c0033008f000cc008c003300190063c026c152d004f84f58013e13de004f82898013e0006004f80028013e00ba004f80178013e0bd6004f803d8013e007a004f802d8013e045a004f82f78013e071e004f82878013e0a0a004f83e68013e09be004f84f68013e13d2004f83c98013e0f1e004f827c8013e12d2004f84918013e0f62004f84b58013e0842004f81a28013e1126004f822e8013e064a004f818f8013e06c6004f81ea8013e009e00c781bd8031e170a00c781698031e095e00c782048225200b7005d002dc27bc00b707cd002dc27ac00b709e9002dc1fac00b70795002dc17b400b7043f002dc016400b705ef002dc076c00b7009f002dc016c018f08030063c13e4018f09690063c1ec4018f096b0063c20e40841005b802e8016e13d6005b84f78016e0bda005b821f8016e00b2005b82f78016e0f9a005b84f68016e018e005b81bb8016e06f6005b802d803a6092e00e981e7803a607b200e98209803a6081e00e985c8803a607e600e982f1803a60bbe00e9844a803a60b0e00e982b6803a6030a01548063c0174018f05ed0063c10fc018f05270063c27bc018f07cd0063c137c018f00e90063c21d4018f07bf0063c0c94018f04e30063c0d14018f033b0063c031c11ad) (ReplayFast.packedGroup 3 0x2f81ae800be007e002f846b800be000a002f82f5800be0f8e002f82a9800be06b6002f8272800be0006002f83e6800be13da002f8289800be0fd6002f83ca800be0bde002f8063800be1006002f84a0800be0bc6002f8017800e60bce003984c1800e6095600398258800e609ea003981fe800e608fe003981bd800e60b0e00398133800e602220039801c800f60b76003d8047800f6004a003d801e801160ada0045803c8011600be004582938011600e60045806b8011601f6004580f2802ba007b09ed001ec27a4007b0111001ec01ac007b0b41001ec019c007b00f3003d400be0fd6002f83ca800be13de002f84f5800be003e002f83e2800be1246002f8001800be13d2002f81ac800be0f86))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7cd0002c0014003f001f0017c1edc005f07b90017c1f0c005f07c50017c0d64005f035d0017c1f24005f05eb0017c248c005f003f0017c00bc00730511001cc08b400730913001cc17b40073043f001cc05bc00730867001cc21d40073037b0034400be13de002f84f5800be003e002f83e2800be1246002f83e4800be0f86002f84f4800be06b2) (ReplayFast.packedGroup 0 0x705130001c27a4000709eb0001c27b4000709ef0001c000c000b))))
def a20 : List (Nat × Nat) := [(1,0x710126081), (12,0x10007e03c41dc0ec07403841800bc05682a012609002000e006e024), (39,0x3f01f00f0060024c102040), (78,0xe204001fe0fd06082c415a093), (99,0x1fe0eb05f02ec15a093)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa01001ec1194007b0143001ec1404007b043f001ec169c007b02ff001ec2384007b056d001ec1d9c007b003d0022c1f14008b0b9b0022c257c008b05bb0022c23dc008b03850022c0284008b050d0022c29dc1615003d8282800f608ca003d8280800f60f4e003d83d2800f611ae003d849c800f60e6e003d81c5800f6014e003d81bf800f60446003d828680872004b00030012c007c004b07df0012c1f94004b07e90012c1e54004b059b0012c082c004b09bd0012c270c004b0a450012c2744004b09d50012c0e8c004b09f50012c244c004b05ef0012c2364004b05ed0012c173c004b00110012c1784004b01370012c284c004b078f0012c145c004b07d70012c1f44004b07eb0012c2a9c004b03cf0012c17a4004b09f90012c1414004b09f10012c144c004b09450012c2304004b056d0012c161c004b003d0012c2a24004b07ff0012c109c004b0a010012c117c004b08910012c0a24004b034d0012c169c004b05bb0012c235c004b07670012c0054004b00250022c0284008b07370022c02c4008b00cb005e400f60006003d84fa800f61182003d82c3800f60bda003d83e8800f6128a003d82b6800f6003e003d83ef800f60fca003d83f4800f60f2a003d82cd800f60416003d84de800f61386003d8522800f613a2003d84ea800f60746003d809b800f61426003d82e7800f60fd6003d8553800f6079e003d82f4800f613f2003d84f8800f60a2a003d8289800f6007a0045821f80116086a004582d380116100600458500801160ece0045827d80116074a0045821380116161e004582118011605120045846b8011609b2004582dd801160e6e004580128011601420b46801ec1fac007b0795001ec2a9c007b0505001ec1e9c007b07a3001ec05a4007b0465001ec2654007b0427001ec200c007b089d001ec249c007b07b901b3400460fd6001183ca80046154e001181e7800460a0a00118001800460a26001183d3800460f460011844580046087a001180b780046111e001180b4800460f720011827e8004608660011840980046101e03668002c142c000b09130002c000c000b09f50002c1fac000b07950002c007c000b0aa70002c1f7c000b07e50002c1fa4000b059b0002c082c000b09bd0002c270c000b0a450002c2744000b09d50002c0e8c000b05ef0002c08b4000b05ed0002c2364000b03cf0002c0784000b02370002c17a4000b09f90002c1414000b09f10002c145c000b05150002c144c000b0b1d0002c1d44000b046f0002c0014002305d30008c1f4400230011001ec13b4007b088b001ec10f4007b0849001ec05bc007b03ef001ec210c007b088f001ec177c007b050d001ec141c007b093d001ec138c007b04fd001ec04c4007b04f5001ec0fec007b03bf001ec2b6c007b0587001ec0ee4007b0119001ec130c007b021d001ec0884007b0229001ec07b4007b04f1001ec0504007b013f001ec105c007b04d5001ec0a6c007b002d0293400460bda001182e9800460fa20011800180046163a0011800f800460fbe001183f2800460fd2001183ca800460b360011810580046137a001184e180046148a001184e88004613aa001181d18004613ea001181e7800460fd6001182f48004613f2001184f1800460bde001184f8800460a2e0011828a800460a26001183d3800460f1e001183d2800460bc2001183eb80046026e0011809a80046142a0011856d8004600720011801e8004606fa001181bf8004609ba00118274800460626001182dd800460726001184688004607f600118460800460ada00118293800460022004580118011602a20045802280126017a004980618012600620049826a8012600fa0049820c8012607c605528022c138c008b00d10022c00d40b4d003d82f0800f60ba6003d83e8800f60fd6003d83ca800f6154e003d81e7800f60bde003d8282800f60f4e003d83d2800f60a1a003d8240800f61006003d827d800f6074a003d8213800f60846003d822f800f608ca003d826c800f609c6003d8280800f6087e003d82d3800f605fe003d82b6800f60ece003d800a800f6007a0045827480116022e004581c080116065605ba801ec0874007b0223001ec0894007b00a7001ec1cfc01dd003983f4800e60fca003983ef800e60302003980c1800e6141e0a2e800fc2424003f0919000fc177c003f083b02f0400160bda000580018001613ea00058489800160bde0005846c80016079e0005828980016000a001f80178007e0bc2001f800f800e61076003984848177a005f043d0017c2124005f03ef0017c1ef40939001f80018007e13ea001f83f58007e0f2a001f85538007e0bde001f80898007e0e76001f85478007e163a001f83ef8007e0fca001f83f48007e0b36001f81058007e137a001f84e18007e148a001f84e88007e13aa001f81d18007e0bd2001f84fc8007e13c6001f82828007e13e2001f828b8007e0a2a001f82898007e0f1e001f82f08007e0fae001f809b8007e026a001f85098007e15b6001f80178007e02d2001f82328007e003e08d68017c1fac005f05e90017c27e4005f05010017c10fc005f04350017c169c005f0a010017c1d7c005f00a50017c050c005f01fb0017c29ec01fd001f850a8007e0226001f839d8007e0fbe001f83f28007e0fd2001f81d18007e09fa001f82138007e143a001f80498007e01de001f81128007e14e6001f843f8007e0276001f8507828ba000b05ef0002c044c000b073b0002c000c000b0a8f0002c2c74000b07df0002c1f94000b07e90002c1e54000b059b0002c082c000b09bd0002c270c000b0a450002c2744000b09d50002c0e8c000b09f50002c244c000b08d90002c0f3c000b07eb0002c17a4000b09f90002c278c000b05050002c27c4000b05130002c1434000b011f0002c1ff4000b07ff0002c10d4000b08250002c05a4000b04650002c235c000b04fd0002c10cc000b088b0002c1784000b01370002c2b6c000b0a1d0002c024c000b00ef0002c0894000b0a730002c052c0439) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x258553800960bda002582f78009611b2002581e7800960a0a00258289800960f4e002583d2800960ba6002583e880096002200258012800f6007a004584018011609020045821a80116013e004581be8011602d20045823080116061a0356801ec149c007b0003001ec27c4007b05ef001ec1e54007b059b001ec082c007b09bd001ec270c007b0a45001ec2744007b09d5001ec1454007b0517001ec1784007b0135001ec007c007b07eb001ec17a4007b09f9001ec278c007b0137001ec2854007b0039001ec1f7c007b07e5001ec1fa4007b03a3001ec284c007b078f001ec1f5c007b05d3001ec1f44007b05cf001ec27d4007b0aa7001ec0f3c007b0505001ec144c007b07ff001ec109c007b) (ReplayFast.packedGroup 2 0x1e11ae000782938001e02a2000780038004e00460013819d8004e0b4e00138009800860e6e0021804a8008601360021801980086005a00218010800f600fa003d82c3800f611a2056c8011c235c004705bb0011c008c007b0091001ec02ec007b00c90554400960b9e00258489800960006002584fa800960fd6002583ca80096003e))))
def a21 : List (Nat × Nat) := [(2,0x3f818009304081e4080037), (3,0x1fa0f107083001620a804982400dc068033813c09a04001f00e0060019), (8,0x7e83e01e20e4070833c19a0bb05b824c102036), (15,0x1c50728300126040), (18,0xfe07c030012608103e01d80dc04001f00e806c030), (23,0x4001fa0fa078838419a07c), (28,0x1c10d5e09303f817c0a804f)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x70008c1ffc002304270008c27fc002304650008c050c002305010008c10fc002305b90008c1d8c002300250008c15fc002300150008c0044004700230016c13a4005b00330016c1774005b07d10016c00b4006300310585400ce09d2003383ca800ce0b4600338105800ce137a003383d1800ce0f4a00338085800ce0212003382ca800ce149a0033814382162006300b30018c16e40063002d0018c138c006307a70018c1e94006305dd0018c0dfc006303810018c1434006308f70018c29dc006303410018c0534006301490018c00c40a75002d83d3800b60f4a002d826e800b6014a002d81c081772004b07d3017f4008e0b72002383b18008e0f2a002382d18008e138a002384df8008e147a002384dc8008e09c6002381058008e137a0023800a8008e00220023808e8008e0252002385858008e014e002380508008e0e6e002385268008e067a08d68008c1e8c002307a10008c1324002304d50008c01fc002300830008c15840023039b0008c0f8c0023026101584001e0fbe000783f28001e0fd2000783f58001e000a0007811c8001e0c46000784f38001e13f60007838f8001e0006000782858001e01ee0007809b8001e1426000781d18001e13aa000784e88001e1396000783ca8001e0b46000781058001e137a000784e18001e1392000784e78001e0e36000785888001e14220007847e8001e13ea000784898001e125a000781e78001e11ce000780098001e09c6000785538001e048a000782828001e13e20007828b8001e0a2a000782898001e0f4e000783d28001e10060007850b8001e086a000780b48001e08ca0007846b8001e09fa000781d48001e075600078003800460bba001183e88004609020011804f8004606fa001181bf800460b720011826e80046061a00118274800460e6e001183b180046168a001182e68004601960011804882cc2000f08d70003c138c000f00030003c27d4000f050b0003c244c000f00050003c24b4000f03cf0003c239c000f02450003c08e4000f02510003c1d54000f05130003c1d74000f00070008c2e2c002301070008c024c002301dd0008c1cec002300ef0008c04b4002300f50008c0474002300970008c1354002307370008c1064002304170008c16e4002303fb0008c0fcc002303490008c2e5c0afd000783ae8001e1226000784738001e086a000783f28001e15120007807b8001e09c6000784968001e0a26000783d38001e0f46000782e88001e12b6000780ce8001e000e001180088008e06ce002383da8008e0f6e002383dc8008e092a0023824d8008e09e6002381f98008e1056002382bf8008e00d20023803f8008e0e66002382dc8008e023a0023800a8008e024a00548008c235c002304e30008c13640023089d0008c0cec002303410008c16e40023053b0008c1cdc11e9000782e88001e0f2a000782d18001e0416000784de8001e0f4e000783d18001e0f4a000782748001e0216000780848001e06ca000782ca8001e149a0007819782162000b050b0002c244c000b05050002c000c000b09f10002c27d4000b05170002c144c000b07eb0002c1fa4000b07e50002c1e9c000b07a30002c1e3c000b07df0002c1e54000b059b0002c17a4000b05ef0002c082c000b09f90002c2364000b022d0002c26f4000b03cf0002c17b4000b09c30002c2914000b09d10002c2754000b03a30002c007c000b0aa70002c0014000f05cf0003c004c000f04e30003c0084000f0a130003c2b6c000f00070008c13a4002302170008c0044004707d70011c008c004b08030012c2a24004b04350012c0da4004b03650012c05a4004b04650012c1ed4004b07b90012c2274004b032f0012c0e9c004b049b0012c249c004b08290012c174c004b03c90012c0454004b03fb02c34008e0bc2002382e78008e0fd6002382f48008e13f2002382828008e0f4e002383d28008e0ffe002382138008e12be002385008008e08ca002383da8008e0f8a002380a18008e0a020023821f8008e05fe0023846b8008e0b4e002382b68008e0e6e002383b38008e002a002380538008e14ee0023826e8008e014a002381c08174a002307eb0008c1e5400230aa70008c0f3c002305050008c000c002305130008c1fa40023088b0008c10f40023088f0008c00bc002300110011c05a4004704fd0011c047c004707ff0219400860a2e0021828a80086026e00218098800860bc2002184458177a002707eb0009c1e5400270aa70009c1414002700030009c145c002705130009c1e3c002707df0009c117c002704610009c210c002704350009c1f5c0027042704014001e000a000782858001e1226000780018001e13ea000783f58001e0f2a0007800f8001e154e000783ef8001e0fca000783f48001e0b36000781058001e137a000784e18001e148a000784e88001e13aa000781d18001e0bde000781168001e0bda0007846c8001e079e000782f48001e13f2000784f18001e03c2000782828001e13e20007828b8001e0a2a000782898001e0f1e000780128001e151e000780038004e0ffe0013827d8004e023e001380178004e0bc2001383eb8004e026e0013809a8004e084e0013850a8004e16060013801c8004e08ca001380a18004e03f6001382808004e087e0013810e8004e0b4e00138052829d2000f00030003c142c000f05ef0003c0784000f022d0003c0014000f00250003c2a3c000f05cf0003c244c000f09f50003c1fac000f07950003c007c000f0aa70003c1f7c000f07e50003c1fa4000f059b0003c082c000f09bd0003c270c000f0a450003c2744000f09d50003c0e8c000f05ed0003c2364000f03cf0003c17a4000f09f90003c278c000f05050003c27c4000f05170003c144c000f07a70003c1e8c000f08030003c2a24000f04350003c05a4000f04650003c1184000f08d70003c13f4000f04330003c0eac000f07590003c222c000f095b0003c1784000f05530003c04dc000f0a1d0003c001c002708c10009c2654002703950009c227406c9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x7e90003c1f94000f07950003c0014000f02390003c168c000f020b0003c26f4000f09c30003c2724000f09cf0003c1c6c000f0b110003c1fac000f06230003c279c000f09fb0003c000c000f09f50003c142c000f09130003c24b4000f03cf0003c239c000f02450003c1d54000f05050003c27c4000f05170003c1454000f05130003c2a9c000f00130003c138c000f00070008c13b40023088b0008c10f4002303ef0008c223c0023002f0008c17e4002301690008c24f4002304fd0008c04c4002308d70008c0fec002303bf0008c10cc00230a110008c1654002303b90008c1ffc002304c30008c27fc0023011f0008c1f440023016f0008c1ee4002300110011c0054004700230016c0d24005b00790016c22ac005b08f10016c0b8402c9002382dc8008e0ec60023839b8008e023a002380948008e014e002383c38218a002b04d5000ac01bc03450011827480046021a0011801d81742000f00030003c27d4000f050b0003c244c000f00050003c24b4000f03cf0003c239c000f00130003c138c000f07eb0003c1e54000f0aa70003c1f7c000f07e90003c1f94000f02390003c168c000f020b0003c26f4000f09c30003c2724000f09cf0003c1c6c000f0b110003c188c000f09e70003c27ec000f071f0003c1d54000f05050003c27c4000f05130003c23f4000f00f70003c04dc000f0a130003c2844000f03a30003c2754000f09d10003c272c000f09c50003c26fc000f0a3d0003c26e4000f) (ReplayFast.packedGroup 0 0x3c1f7c000f))))
def a22 : List (Nat × Nat) := [(2,0x1fc0c004982040f2040), (3,0x1fc0e4060024c102079), (9,0x7e83c41c80d006782c0126081), (10,0xfe07e838417809303f010404201f), (16,0x1c5060024c0ca040), (18,0x1fa0e106602b013a093)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2380088008e000e002382f88008e107605fa8008c17cc0023083b02fe4001e08a2000781e781192000b00030002c0014000f02390003c001c002309090008c246411f9) (ReplayFast.packedGroup 0 0x2382898008e1232002384038008e1016))
def a23 : List (Nat × Nat) := [(2,0xfe060024c102079), (3,0x8003fc1e20ec074038419e070), (8,0x38a0f00660320126070), (17,0x38a0ff072833c1900c504982040e0060)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1490 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1490 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1490 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 23, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1490 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<215) : outRef i%2≠0 → outRef i/2<1490 ∧ newAt (outRef i/2)=i := by
  by_cases he0_2 : i<128
  · by_cases he0_1 : i<64
    · have h := routePg0 ⟨i-0,by omega⟩
      rw [show 0+(i-0)=i by omega] at h
      exact h
    · have h := routePg1 ⟨i-64,by omega⟩
      rw [show 64+(i-64)=i by omega] at h
      exact h
  · by_cases he2_3 : i<192
    · have h := routePg2 ⟨i-128,by omega⟩
      rw [show 128+(i-128)=i by omega] at h
      exact h
    · have h := routePg3 ⟨i-192,by omega⟩
      rw [show 192+(i-192)=i by omega] at h
      exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<215 → wantedMask (newAt (0+i.val))=get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<215 → wantedMask (newAt (64+i.val))=get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<215 → wantedMask (newAt (128+i.val))=get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<215 → wantedMask (newAt (192+i.val))=get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<215 → wantedMask (newAt (256+i.val))=get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<215 → wantedMask (newAt (320+i.val))=get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<215 → wantedMask (newAt (384+i.val))=get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<215 → wantedMask (newAt (448+i.val))=get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<215 → wantedMask (newAt (512+i.val))=get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<215 → wantedMask (newAt (576+i.val))=get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<215 → wantedMask (newAt (640+i.val))=get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<215 → wantedMask (newAt (704+i.val))=get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<215 → wantedMask (newAt (768+i.val))=get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<215 → wantedMask (newAt (832+i.val))=get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<215 → wantedMask (newAt (896+i.val))=get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<215 → wantedMask (newAt (960+i.val))=get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<215 → wantedMask (newAt (1024+i.val))=get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<215 → wantedMask (newAt (1088+i.val))=get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<215 → wantedMask (newAt (1152+i.val))=get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<215 → wantedMask (newAt (1216+i.val))=get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<215 → wantedMask (newAt (1280+i.val))=get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<215 → wantedMask (newAt (1344+i.val))=get4 s24 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<215 → wantedMask (newAt (1408+i.val))=get4 s24 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 18, newAt (1472+i.val)<215 → wantedMask (newAt (1472+i.val))=get4 s24 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1490) : newAt i<215 → wantedMask (newAt i)=get4 s24 i := by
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
theorem oldPg0 : ∀ i : Fin 64, outRef (0+i.val)%2=0 → outRef (0+i.val)/2<6612 ∧ wantedMask (0+i.val)=rootMask (outRef (0+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg1 : ∀ i : Fin 64, outRef (64+i.val)%2=0 → outRef (64+i.val)/2<6612 ∧ wantedMask (64+i.val)=rootMask (outRef (64+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg2 : ∀ i : Fin 64, outRef (128+i.val)%2=0 → outRef (128+i.val)/2<6612 ∧ wantedMask (128+i.val)=rootMask (outRef (128+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg3 : ∀ i : Fin 23, outRef (192+i.val)%2=0 → outRef (192+i.val)/2<6612 ∧ wantedMask (192+i.val)=rootMask (outRef (192+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldEq (i : Nat) (hi : i<215) : outRef i%2=0 → outRef i/2<6612 ∧ wantedMask i=rootMask (outRef i/2) := by
  by_cases he0_2 : i<128
  · by_cases he0_1 : i<64
    · have h := oldPg0 ⟨i-0,by omega⟩
      rw [show 0+(i-0)=i by omega] at h
      exact h
    · have h := oldPg1 ⟨i-64,by omega⟩
      rw [show 64+(i-64)=i by omega] at h
      exact h
  · by_cases he2_3 : i<192
    · have h := oldPg2 ⟨i-128,by omega⟩
      rw [show 128+(i-128)=i by omega] at h
      exact h
    · have h := oldPg3 ⟨i-192,by omega⟩
      rw [show 192+(i-192)=i by omega] at h
      exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.H1 := by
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
