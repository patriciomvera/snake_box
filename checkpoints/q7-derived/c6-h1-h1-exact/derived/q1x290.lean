import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H2_R2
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
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x6b85ac40a345c40a7029317f9ae06b0c57708681ad1ee01eb1ed01e91ec5ac20520569052818a17e811917d813504d8209050413b05f017f092c24a05e410a07702d90b482d1041810507641d800f4253093824d027c09e07441ce07341cc06141910608181026409802500ff03f80fa else 0x6cf1b266c29ae517346102e04609183cb803c504611198c33117846930d845f353446430b5b3b6c95b096bedae46b1c2aa2d282b60ac02f22dd5b246c21afa6b8dac608c0b0d08e023509a8b3007e4c8a07dcc8407d4c806c1daf96b89ac50578aff0580b790490b722dbc45010d5af8) else (if page < 3 then 0x6c41b026ba9ace49e4a2b28a4a2728952874a2128a27b09ee27bc9e549649eb4b289ed4bd48dd48148e148208dc4ac48e0481c8df4bcc7671dac76d11f847b11e920211f447c49391b746d913f48251b346e51944654f182750e186cf5b276c2dafd6b987c332447bd1f08c903f6cc8e else 0x6d45b466cbdb146c19aee6b4903b40d503340c931c4c75bbd6ecdb626d69b506d15b2e6c4db056bb5ad14055011403d00d3facff03fa8fef3fc8f2c3cc1bb16d39b436cb0e533948e5038a8e3538dce2938e12664eecd6e35c0d6d35d520f35bd38235cd3b93128c4e3141b4d6d09b2b)) else (if page < 6 then (if page < 5 then 0x37e1875595d65834a0d3e34b4d2a587d61e587562031e18b062ad8a73074c1c61618556150b6361e587161b0b2428c4a305f5168e5a3578d5e316835fc16925f457d05a2d78926a09b65f548995861643560d60057fd66259582ca59516405815619583560605bc1706f05bb46d8db5b else 0x697d8cf635989f62959c562899c1629136060758216089a284c59806602d7df68ad2d55ea19be5af56bf66d59db48f91f547e19c966fd185460d99c42e90c960599145fe58de5ebcffc3ffcffb3ff97623ce58fa3968e5b5a998955a918c75aad6a0622d8dc5ab988e63118c337d0e02) else (if page < 7 then 0x4c392ea4a51210470ce8438ecd763258c542e18b3a29749f12388774158c30809e81a7533d4cc65c997365d9a4b65d197765e5a4e69e997565e197a693da7b65ed4c253054bf52f9a4a527149a526da4168f9a4265119436515463518545e517da69699da85647992050458ea63a58ec else (if page < 8 then 0x2660994264098a260496a255892924608f4224088d222488421f887621b0856212c82120407ed1f6c70d1c287051bec6f31b746c21a50685197864c103840b101c4020fe83f00f9c3de0f503c40e943950dc435e0d2033253214a551d144150e141d4f7d3d14efd3af4e6d3894db1322 else 0x75410c03f40f902900970245c13700d475512d44550ad42950953f44fc13ec4d0d33d4cdd3334cb522d47a51df45f517b45e116842950a04259091422d07f41c90694180dee37acde63788ddc3744db83688d1c3460d133438d0833f0cd03294af72bd4af22bb4ad82b20aa72a6499d)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0x5cd593a5f658c964e5911625d9105d0d86465418606175859615d7275b716d35b496f05749554546d2b34add3875084c9347013932cd93834e00ae82b9d3854e047c71f192c616dd2b24be52cf4b252b53f708d0357c75d31005b82ce4b322cb8b2c2a30a7e29f45aa02b85a807e81db else 0x59e8a1c5bb81e551f414e5be4a1958d47795cf45c751716f851ec9c4514182e5d1021c51742193584a2a43110b652150c330790b8085149618982312d2ca1b40d0a2840d8e51422918408dd75f316503954eda5a6965a866759a6e69b188066b588269818376979a55694573c5cd8001) else (if page < 12 then 0x6fedbfa6fe1bf76fd9bf46fcdbf26fb9bed3c7502f15e4733159ca1a55cce43285ca180a682071ddce2034bd0c258dd9421e48155044075351fd0a15ca972b58e17285ced73304cc60a5ba57125bb17385b8d6f452c172e5c4153063acc1f51f16eb59e05725becff5649d67c288857c else (if page < 13 then 0x6870499125c015004c00a009c01a005cc6b2d4c79a1684594163059516245871620e0535090cc432c8e329e4a784bad3634a612c549208ad1ca53754e313924de92f14bc12a847f000910a13b64ed402e4629189507d42064d8fcd6438f0a53194a47065c127015c047005bff6ff9bfc else 0x3c8d374316cc57176125f0350487349477a1e309dd4f6c5d30530788316937610bcd3a05890ad1754d483544b3c52195f705601570a00c2842fcd304dc90af172857e08d8d3517310b00a74b3f0af50ae35405c302a401002ac227082182855e42035f5c16563d126e2bf17cf5fad5bc))) else (if page < 16 then (if page < 15 then 0x63c4c274dcd6032c19132075c57030a99153f398913f98d6258ecd4b28d08c310c900a01108d104119ee22ed23c0810d4616f186708d08b3285873627585c81d44780088015315f4b49059d4472c019583a64fed2738c293908b4352e4b4261c1a0e2d04e300abc46d08e457609f00b2 else 0x40f17203c890145c00d475c0970d3ce971c0dcc3982c2d8531e050b538bd459659596e4bf01d60a45a7d10c56a209fd4d95c61676431843709f57295c196e80ac95f439816fd48e08d65c509f5321573060357130a1c45311b972d5bc509f52b94a6391972c253d47e5eb970e683da10) else (if page < 17 then 0x1188cc558d09b534dcd384040dd80788113226026e09b52c14ffc0324dbc1cf514937007c8fe251456fa402cdf35b848881ef97165c5d67459b8d3f5ba8dfb2de836202a89c25b9025462416f50bcca2d5c315775cfc8bc58cd70b5c157075c056753801703315570825249a63f60e01 else (if page < 18 then 0x59f814201ec25734e572263990ed38656fe09bc1e31c994af109d70426cd73e5aa570f59dc0455c741a93554c34516d71f0120d974dc4d982c3cdfd37f173951101aa5c90b155c8d4625ce8d193f853fb45a8ca434989be385ccc605e16f75c648632d016e721017090b949a722911f9 else 0x1c1c5c556e05b94d4e51a8e104328e0f1cdd40c421c2211ce83bd4e354310d30d7230f0dff70501943188e3304f09f85bf0b0a0ae8c580454288308046a17589b238c844c5bfc43429710c70b602da3960a5b59f567f3184c15)))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 1 then 0x720364111819300120004047803b0152002c008801b010201f404480310026006406d803700e6049c02680d1016e0234028802501aa01ec1108049013603240338033005203040258043002e003400a801d004e00d401e802d010600fc00f804100aa01dc08280a100a6000c034800700c2011c0078021 else 0x5f8005)
  (v >>> (15*(i%64))) &&& 32767
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x1080320088042002804200ac042010804201080050074042010800301080420108042010800b001c025010802900640200008042006000c003801100e003f00b001200700300108010010801b004c0240108000003401400d002e005c01500bc035000401600d803b0010040001803a else 0x1080420108042010804201080420108042010804201080420108042010804200b403e010802301080280108042010801e0108042010801a01040420108042009c042010804201080420108037010804201080080108042007c0420108042010804200e402601080310108042003c033) else (if page < 3 then 0x10804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804200a8042010804201080420108042010804201080420108042010804201080090108042 else 0x1080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804200f00420108042010804201080420108042)) else (if page < 6 then (if page < 5 then 0x108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804200f402101080420108042010804201080420108042010804201080420108042 else 0x1080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042) else (if page < 7 then 0x1080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042 else (if page < 8 then 0x1080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042 else 0x1080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0x1080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042 else 0x1080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042) else (if page < 12 then 0x1080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042 else (if page < 13 then 0x1080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042 else 0x1080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042))) else (if page < 16 then (if page < 15 then 0x1080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042 else 0x1080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042) else (if page < 17 then 0x1080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042 else (if page < 18 then 0x1080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042 else 0x1080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042010804201080420108042)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0x11f08cc7c2231e04f00f804001f00d005801d1e04f017807c02000f806802d1e04f017807c02000f806801d1e04f017807c02000f805801d7c03e01b00bc742331d088c7013805c01e008003a01a00a47013805c01e008003a01400646813405a00f00700360120055b01d807c037d807c03600bb603b00e806fb00e806c017d807c03a01b8c84463009801c008003201600a00223009802c00e004001900b00523009802c00e004001900a0023201700a8026b80dc032017dc032017003ee01f00c805e20090018008002200e006002220090028008002200e00600222009002800c004001100700322009002800c004001100700222009002800c004001100600228804401a009a201100780268804401e00dc402200f006c401e00d004de01f007801ef00f803c0173c05e011007cf00f804401f7807c02200fbc02200f003fc02200f003de011007802fe011007802e1808c026007002000d0050012680b402200d9a01d0088036d00e804401b6804401a005e804401a005b403a00d005cd00880340176804401a00be804401a00bc4052011004c9014806401324032011004d2019008802648064012005a4032009002e4022009002c900c802400f48064012007c8044012007,0xe450e2f0e190db50d510ced0c890c5b0c450c2f0bcb0b670b030ad50aa80a7a0a4d0a200a0a09a6094208de08b208840857082a07c6076206fe069a0636060805da05ac057f0553052604f904cb049d04700443041703ea03be035a032c02fe02d102a40278024b021d01f001c401970169013b010e00e000b300870059002c0000) else (0x9b84b66e1299b847e6e1199b01d807c03801b80c804c016b703b80dc02f6e07701b809edc06e02700bdb80fc06e017b701f80dc04f6e07701c80df880c4052011e20310168047880c405a029c405a029008f101880bc023c406202f014e202f0148047880c405e02dc405e02d008e202f01680a65e12d9784a65e11f9784765e1199784465c0ae01f00c005e02a013003a5c0ae03700f806002f015009a5c0ae03700f806002f015003a5c0ae03700f806002f013003b780bc05600fde02f015809e5a12996847e5a11d9684665a1119602b007803001680a804800c9602b00d803c01800b40540249602b00d803c01800b405400c9602b00d803c01800b404800cda02d0158037680b4056025d603b015802f580ec05e02bec05e02b005eb01d80b4057d80b405600bec05e02d015ca423f2908eca423329088ca015003801800a404c0240044a015006801c00c00520260124a015006801c00a404c0240046701b80bc04fb80bc04e007ce037014809f701780a404f8404201f008c201f00c80463e11d,0xc240c0e0bf80be20bcc0b680b390b0a0adb0aac0a7d0a4e0a2009f209c409970969093b090e08e008b308860870085a0844082e08180802079e073a06d6067206440616060005ea05d405be05a8054404e0047c041803ea03bc038e03600333030502d802ab0295027f0269025301ef018b012700f900cc009e0071004300160000)) else (if page < 3 then (0x58423f6108ed8423361088d801c008003081780b80580285801c008003081780b80580105801c008003081780b80500105801c008003081780b00500105801c008003081700b00500106102e81640a3840be059028e102f81740a3fc0be05700fff02f816c03ffc0c205f00fe102f813c03ffc0c205f027e102f815c03ffc0c205f02be102f816c03ffc0c205f02dfd02e815403bf40ba055026fd030817403bf40c205d026e102e815403bf40c205d02afd02e816c03bf40ba05b026e102e816c03bf40c205d02de102c8124033840b205500ce102c815c033c40c2051008f10288134023840a204d008f1030814409bc40a204f008e1028813c023c40c2051027ef028813c0977c0a204f025d1027812c08ff40da05d026ed0288134097ac0b604f025e102c8144093a40b2051024ff01f80ec06ff80ec06e01ffc076037017cec25b3b094cec23f3b08ecec2337607b01d806eec0f603b015dd80ec05601bbb01f80ec0377603f01d80aeec0f603d01ddd80f407602b,0xbbb0ba50b8f0b790b630aff0a9b0a3709d3096f0941091308e508b70889085b082d07ff07d107a307750747071906eb06bd068f06610633060505d705a9057b054d051f04f104c3049504670439040b03dd03af03810353032502f702c9029b026d023f021101e401b701a1018b0175015f0149011a00eb00bc008d005e002f0000) else (0x2fe12fbf84b6fe129bf847efe11dbf8466fe111bf03f810007f03d01d80dc03ebf03f810007f03d01d80bc03ebf03f810007f03d01b80bc03ebf03f810007f03b01b80bc03efe077037817ff81ec0de05fbe85c6fa161be84eefa137be84befa12dbe84a6fa11fbe8476fa119be8446f80fc04001f40f407403600f2f80fc04001f40f407402e00f2f80fc04001f40f406c02e00f2f80fc04001f40e806c02e00f3f81ec0b603bfe07b03580efe81ec0b603bfa07b03580eff81f40f603bfe07702b80dff81dc0ce037b88586e212fb884b6e2129b803c010007103701b00a0030b803c010007103701a00a0030b803c010007103601a00a0030fe06f02780bff81bc0ce02ffe06f03580bf881bc09e02ffe07103780bff81c40de04ffe07103781afe81b409a02dfa06d03280b7881b409a02dfa07103680b7e81c40da04de206d03280b7e81c40da065e206d03580b7e81c40da06bd206502480a7881a40ca029e206903380a6c212fb084b6c2129,0xb7a0b640b4e0b380b220b0c0af60ae00a7c0a1809b40950092208f408de08c808b2089c08860870085a0844082e08180802079e073a06d606720644061605e805ba058c055e0530051a050404ee04d80474041003ac037e0350032202f402c60298026a023c020e01e001b201840156012800fa00cc009e00700042002c00160000))) else (if page < 6 then (if page < 5 then (0x3b817c0b005782a811c02eef05782ac14f5e0ab053823ec415e0a7047de02c015a0aa0520230059d80bc05802b41540a40167602f01600ad0550230059d80bc05682a814808c0167682b414a08db1056829411b5a0ab0528236c415a0ab046f502b81580ab0510228055d60bb05782afac1760ad055dd82bc15a0abe805c02c01520a604400a3a01700b00548290110028e905882a414bd20a90538296c41520a7052f302b81500a7051021804dce0b7057829f9c16e0a9053db82bc1520a7e405602a014a0a20420093801800a104f0260120020e006002841380980480083841820a104ef0828413a091c10508274123c20a104e82670414209d04cd08274132091e1060828413f820a104f82478414209f04ee0828413e09da104f82741234209f04e8266f814009f04d025811c01ede05f028013e09a04b007b841ba0a104ede028013a09a04a0230039ba0a104e823744142091047d0824411e089d1048823c11b620910478237bc19e0af047ef833c13e08fae04f024011e08a043003b3c15e09f047d7827c12208fa104e824411b9a0ad04e82373415a091046d6827412208da804c02401120860420023201300900448218108008bf85f6fe161bf84eefe137,0xe1a0dc40d950d660d370ce10c8b0c350bdf0bb00b810b520b230acd0a9e0a6f0a4009ea099409650936090708b108820853082407ce0778072206f306c4069506660637060805d905aa057b054c051d04ee04980442041303bd038e035f0330030102d202a30274021e01ef01c0019101620133010400ae00580042002c00160000) else (0x1fe0f1077839fc41da0cd056fe83c41da0adf90748324153f20f107482a7e41e20e9064fc83a41ca0a9f90748394193f20e907382a6000e106f03701b00d00307083641a20a1e106e8364143c20df06c8287841be0dd06cff03801be0da06b02780bdfe0df067827ffc1c20df04ffe837419a09d8083e41c20d9e006c83581a80c804c0163e41b20c904cfc83841b20c9f10688334123e20d10678247c41a20cf064f8834419e0cdee06f034019e0ca047013bb01a00cd065031011804cec06e034019a0ca0460133ac19e0cd065fc83a41b20c9e806c03401920c60440123a01b00d00648310110048e7067832418f820be05e02e01600a00204001820be05e02e01600408083041620a1ff05f82ec16f7e0bb05b827efc1760b7057fd02f81780bb05902a8135f60bb05580efec17e0bb01ddf82ec15603bfb05e82ec077ec0be05c02dc1640a604b7b82dc14e0378083c41820b1f005882b81580a804800c3c01800b105602a0120030f105882a4123e20c105882a7041620a9048f883041620adc105882b4123620ad0548247041620ad054f883041620afc105882bc123820b105782a7c41620af056e082c415e0adbe05802bc1540a604700bbb817c0b005782a814c02e,0xe350e060dd70da80d790d4a0d1b0cec0cbd0c8e0c370c080bd90baa0b7b0b250af60ac70a980a680a1209e309b409850956092708f808a2084c07f607c70798074206ec06bd0667061005e005b10582055304fd04ce049f0470044103eb03bc038c033602e002b102820253022401f501c6019701680139010a00db00ac00560000)) else (if page < 7 then (0x1ba05dd902ce881473409b9604bb1018d780beb405b5602ba9014d3809e9404b420219f00fce807664033260138f007c68036240130107f03f01f00f00700202020fe07e03c01c00c00404041e20e1060c041f20e1060c041f20f1060c041f20f1070c041fa0e1060c041fa0f1060c041fa0f9060c041fa0f9070c041fa0f9078c041fe0e1060c041fe0f1060c041fe0f9060c041fe0f9070c041fe0f9078c041fe0fd060c001fe0fa07b03b817c07e8003fc1f40f606f02f80fd0007f83d81dc0de05f01fbfc1f40f6077037817c07e8083fc1f60df8003f41f40ec06e02f00f9fa0fa07a03b01b80bc03e4001fa0f4076037017807c8083f41ea0ddfd07d83b41bb0107e83ec1bbfe0fb07582eff41f60eb05dff83f41f60bb8003e41ec0f407402e00f10007c83d81e80d805c01e3e41ec0f407403601700788003e41e80e806c02e00f10107c83dc1d3f20f707a83a6020f907b83d7e41ee0e705bff83e41ee0b78003c41dc0ec07403400e1fe0ef06782bfc41de0cf057f883bc1ce0af,0xbf90be40bcf0bba0ba50b900b7b0b660b510b3c0b270b120afd0ae80ad30abe0aa90a940a7f0a6a0a5509fe09a709770947091708e708b708870857082707f707c7079707670737070706d70680062905d2057c054c04f5049f0448041803e903b9038a035b032c02d5027e022801d101a101720142011300e4008d005e002f0000) else (if page < 8 then (0x7e027812607c00f7c027812607800f4f024c0e601ef004f024c0e001ee004f024c0c001ecc04f024c09801ec004f024c08001eae04f024c05c01eac04f024c05801e9e049808c03dfc09c04981f8039f809c04981f0039f009c04981e0039380930398073c01380930380073801380930300073381380930270073201380930240073001380930200072b81380930170072b013809301600727012602300e4f027012601e00e7f026012607e00c7e026012607c00c7c026012607800c78026012607000c70026012606000c66026012604c00c60026012604000c57026012602e00c56026012602c00c4c024c0460189e04c024c03c018fe04982400fc010fc04982400f8010f804982400f00109304801cc021e009304801c0021c009304801800219c09304801380219809304801300219009304801200218009304801000215c09304800b80215809304800b00212609001180427812609000f00427012609000e00426012609000c0043fc0fffa07dfb03dfb81dfd40ebe2071ef037f681b7ac0d7d2069e7033f28197840c3be05f,0xc830c470c0b0bdc0ba00b640b280aec0ab00a740a450a0909cd09910962092608ea08ae0872083607fa07be078f0753071706db069f0663062705eb05af05730537050804cc04900454041803e903ad0371033502f902bd02810245020901da019e01620126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (0x9600d005ce00f003dc012007f004801e50068016a009002e802400bc58e07a60d0bfc0fc04981f80f9fc0f804981f80f1f80f804981f00f1fc09303f01cff012607c039fc024c0f0073fe078024c0fc070fc078024c0f8070f8078024c0f0070fe070024c0fc060fc070024c0f8060f8070024c0f0060e004981cc0c1e00e004981c00c1f00ce04981e009df00cc04981e0099e00cc04981c0099fc0c804981f8091f80c804981f0091f00c804981e0091c00c80498180091fc0c004981f8081f80c004981f0081f00c004981e0081800930398103c01800930380103801800930300103381800930270103301800930260103201800930240103f815c09303f00bbf015c09303e00bbe015c09303c00bab81260730177802b81260700177002b81260600176602b812604c0176002b81260400177f02b012607e0167e02b012607c0167c02b012607801656024c0e602cf0056024c0e002ce0056024c0c002cc0056024c08002cae056024c05c02cfe04981f8047f809303e008fe0126078011f8024c0e0023cc049813004780093020008eb812602e011d6024c058023fe04f024c0fc01e,0xd2c0d0b0ceb0ccc0cae0c8e0c6f0c510c390c210be50ba90b6d0b3e0b0f0ae00aa40a680a2c09f009b409780949090d08d108950859081d07e107a50769072d06f106b50686064a060e05d20596055a051e04e204a60477043b03ff03c30387034b030f02d302a40268022c01f001b401850156012700f800c9009a006b003c0000))))) else (if page < 14 then (if page < 11 then (if page < 10 then (0x354127fa0bd05dde82ec13b7a0bb056e082f4177f20b905bdc82dc153820b905bfa02f01700b20520253d414bea0bdbd052f282b414bca0a9052d682a414b660939b049cb824e541274609393045c9821e4c10bd40ca055fa07502afd03a8197a81cf681ac057b40d604bde069033e50228097a81b40cbd40d2065ce023ca023e6065d6065be05b00ddd02d806ef81640af740aa015ea05d02af302df302bdb02bf302afd01e80efd01d8077d01d80b7901b8067901b80a7a8057a8097280b404b94052025b4052025ac0473808e5011d500c80572015002f40320159602b005ec01e00b,0x71e070906e706c506a30681065f063d061b05d205bd05a805930571054f052d0518050304ee04d904c404af049a0485046404430422040e03ed03cc03ab038a0369034803340320030c02f802d702b6029502740253023f022b0217020301e201c201a201820162014e013a011900f800d800c500b2009f007e005f0040001f0000) else (0x6782ec16e0a004f824c12300070030417c0bc05c02781380980200083fc1c20c104f824e3809c02e00f004001d00a002e000fd07a037019a0bc05c02a012607c8c02600b002000c8058011de0b1054029c127f80e004001f40f407403081700b005001e0082020ff05f02f01760b005782a812608eb083f013808003e81e80b803c01000740355501271e02f016c07c03b010007c02df20f607283601920b803c7302b81500a7049c001fe0fd07a03801780bb04e024c0f96004001840b804f026808003f0007f83e41e80e005b8260126078f207783a41c80ab0517a03041760b705202523807d03080f004001d00a0032000f907b03d01920b803c4001f40c205e02800f004001d00a0032f807d03d01d00e206101e00b6c008003081780b80500104001820be05d82e015e0a90204001c20c105f02ec17009d0204001fa0f4076038417609d03e70830417c0bb05c02bc152040f106482e015a0a904400a2000e106082f81780b804f81023803c01000740340140064001fa0fa07a03b017607cc0050827c12604000e00625803c01800b40540240064b80dc03e01800bc0540268003f81e80ec06102f01600a003e0105f80fe07a03b01c40de05e01f58010006102f01600a0020bf02000fe07a03b017807d7004001c40d806802800c3c018008a04302100e0040e806c03341920c604401225803c01d80c005e02d01480337817c0a004f826812d2f07e02b010007d03d01b007803001680aafc0fe04001fc0f406903380fb981ac0ce063821bf41ea0e5f907a8397f41f20f5fb075832fec1de0ebfb07683af9c18e0a7f7073831fbc1ce0a7f7077839fc81d40e6072028bac1cfd60e5e7072f9824f6c127ae093,0x138b133512aa126e120a118c113510f910620fe40f590f410edd0e870e4b0dcd0d690cf80caf0c660c020bab0b2e0aca0a730a0f09ab094708e4088e082a07d3077c072606cf067805fb0597054004e90492043c03e60382033902ae024a020e01ec01ca01a8018601640142012000fe00dc00ba007e00690054003f002a00150000)) else (if page < 12 then (0x1970c6b968c678d8bf78d0bf38c8bef7e8ba77e0ba37d8b9f6a0b03698aff7e04001fc0fa06e02f00ec06f7e04001fc0f407602780fa3809c02e00f007602000f80740291e04f017807c037010007c0340198c0260092038010006402c014e004001fc0ec071030816009e03e0105c02dc15e0a90520244111f80f004001f40e8071037018409a03c0187e02000fa07403881840bc04d01e0082000fa07a03881840bc04d01e00825c11e05b82b80dc03e01b80c005e02000f806801d10038813405e02000880380197c08e01fc0fa06101d808003a01abf01fc0fa07a038817807c02ff1066830415a0aa04600b3841820be05c02b4152040ee05d82c015e0a60474001fa0fa07c83701773a03d00f807803b015006a5011805b82a00d003801b80c005202000c80223003801b8080032014008801ec00e004001840bc04f02480800330107f03f01e20c104981f3f01e209303e01039418a0bc05c024fa41ca0bc05c024fb817c0b0057829811dd20e705f02e016e093fe07e03ec1d4093fc0700374198093a804800e0060029013009004001100700300115809e04c024c06e02c00bfe83841820bc04e824e000ff07d03901bc0be05b82ac127c20cf06082f813e093fc07c03d41c8093dc05e028013a093e405602a014a0938003fc1f40e705f02e016e09303f7c83b41ca0bc049f502b81580ab049e7027812008f045021a000f107603a01a00afa804980a2000fd07d03d01cc0be05d82bc14a09303e7f833c15e09f049ee02f013a093048c600c205701c00dc04001900a4001fe0f6073039017c0bb054029c127fe0f907b03941c20be05d82e014209301dc001f20f60788394171c20cf04f824c1236007002000c205c02b81400411c04e01f40b603c01d808003a014,0x143d1425140d13f513dd13c513ad1395137d1365134d12e91292122111b0114c10cf10790fef0f720f020e5d0df90d880d240cce0c780c2f0be50b8e0af60a920a2109ca098e0952091608cd08840848080c0775071f06d60665061c05e005a4056804f704bb047f043603ec03ca033f030302c7026301e5015b011100d500710000) else (if page < 13 then (0xfe07c03dc1cc0d6f403e01e00ea07203201680ac0540097203501980c805a02b0150044012e406a03301900440120050018009c80b405602a008802400a0030012500a802200e006002a012005001800969011004801400600246c04401200500180090d01100480140060024b41d407a03701b00d604a0154741cc07603701a00ce0460134741b407a02f01700b604a00d5f41a807402e01600aa04400a5f40e803c01c00c80480149781d007803801900900297f03a00f007003201200523e07401e00e006402400a4640e803c01c00c80480148e81d007803801900900298d8bf20ae0175fa2e882b0059978c6a0c002065c3198300081748b4e0a204f008803d748b520a20115d02d38288045c10db20e006d01800b5c08dda0e00306da35783581a805602a6d836183580adab8d320ce0275a82bf82700396a0afe09800c72e38183981c806603274038a83a81cc06a03372c38b83980cdc58dda0e403270436d83680b5c08db20da02d6c234c83500a9ac0d0e0cc026580048022810c084008002800c004afc5550480043ab1cb41d406ae8071707501aabf022810c0840050018009a20cba0c802468632d8320091da8e820f203975707901cb880bae200eb880b6e200dbb583f80fddac1f807ceac72fe286edd60689d5c687d1065fd0c65dd0865bcbc637,0xf480f0c0e8f0e200db10d420cc50c7b0c310be70b830b1f0abb0a570a0009a9095208fb08a4084d081b07e907b707850739070706d506890657060b05d905a70575054304f704ab04790447041503e303b1037f030c02da02a80276021d01eb01b901870162014c01360120010a00e500c000a80090007800600048003000180000) else (0x5f810007f03d01c40ce03e01bf5638181a80cc064be04b010007d03d01c407803001680aa5807103280f006002d0154d80de06701f00e006e03200b75638181c40de064027f202d015804401900a8048014006e406002e81680ac0540260070025d80bc05682a412208c01671026c11e02b80e004c02000f806adc10007f03d01b807c03c01d80dc06002f015006afc08003f81f40dc05e01d807fab1c5c1ca07f03881be000fe07a037019c07c03701900a402d7f04c02000fa07a03600f007002000c8058011e80d803e01d80c005a02a012006afe08003e81e80d803c01800b4055d58e060e403f81c40de06494046015009801c00c0052026010006402c011e5066830415a0a904e80b2500a801b80c005a02901300230417c0b80548274122040e204d80fe06701f00e005e016e202000fe07d03880f806002f016cb00e206501d80bc05bf40e206e01f00ec06002f01680a404d0007e839419a0bc04e81f30413a09a04c82338817d05401a00700300148080032008e2047c15006801c00c005202000c8022b812006e02800f806e03001780a4040019008803afc173c1d00e705c02dc1600ad01478830417c0bc05c0280081d60cd05e02ec1600ad04600b3ab1c0c1c806a0330192000c105f02f01700910205401d80d003e01b80c8060029013009002d3808003e81d00b603b01000740295006801e00e006002d01500a404c00cf106682f015a0aa04880b2000fe07a03b01b807c03801b80c804c016e204001820be05c02440815c07a01f00f007603001780a804c01a0075402000fa07a038819407803801800a404d2e05701c40d603e01d80c005e00ec105f02ec1700a905002440817c09602000fa07a03880f007602f016c001fc0f407602f00f804001f00d005a3809c01e008003a01a0088017901c40da066016808802400a0030012580ac01e00c005a02a0088016b013807501e00c005a02a010007403400c880240092030010004401c00cf2073039019a0bc05d82c015a0a40517383241700b705482901112005001e00c004001d00d005002200e0067883341600ad0548276500a803400c00520260047c83c41dc0ec06802c3880cf05d813e500a802480e00600290130093f01c00dd06d0350139c00df06d035819c09eea06d033819608a,0x1a1f19bb197c18fe18a7184317f71788171916c3165215ae154a14fe148113e9137a130912b0121811c2115e110810a410330fe90f6d0f160eda0e5c0dde0d3a0cc70c710c0e0bc20b6b0ae10a7109f4099e091408bd083307a9073806d5065705da057604fa0496040c03a8032b02d5024b020201ab0162013200ce0085003c0000)))) else (if page < 16 then (if page < 15 then (0x3880fd078830417c0b805878839c16e0ad05480a3a01bb40d40660326602b0126090046ca015007103380dc06002901271018a045e2047807c02000f806401c00b8c02600b0037010007c0320149701b807c03701800bc054029ff07d03e41c20de05f02de000fe07d03b01b00b804f01f00f0077e20ed05b82bc153fc0fc078830012607b02000eef80fc04001f40f406501e00b7b817c0b005782a811dc403f81f40e203001780b7801bc0c005f027c13809a04c02580416007002000fa06102f016004001da804e00f006e03001680a404c02000e8068032011be03f010007d03601840aa03ce405a02a00dc04401900b80280097c07e02000fa07a02a80f003b2e01f00dc06002f015003800ffc0e006f83681ac0ce8e01840aa03b00f8077b81bc0cf066831811c04e8802400e2061018007c02200e00671025c07103380f806002f016df823c0fe05d82780fe071037018407c03b00f806402d9e0be05802bc1540a6f005602000e206e036014007803001680900191c03e815407803b010007c03b0007f03e81c40c205e02680ec0413c09802f012407c03b01b808003e01d00cdf81fc08003f81e80ae03e01b807e3c07f02d80f807602000f805b8010007d03d01840aa05001e00800330007f03d015c07c037010007c0357807603700f807403200c8c02600b0037010007c032008e005d827010007f03b01840bc05c02c00f807602000e80525c0ae02780f806002f015009a500a801b80c005e02d0148023b5840418207c03c4a415806b01f00f006002f01680a804c024e2030417fc4019df010007f03e81c40ca03be2038015c080038818006002f00fd701b80d803e01e00dc06002f01680a80530007f03e81d80e206e028013407c03b0184a015007103280e00600290137f83f41f20f607702f817607e9402a00d006501c00c0052026f2075039016e0a9053eec34c83681ac0d4a804001c40ca05002680e006002901375638181c40de064017d702000e206e036014007c030017809801d7004001c40dc06b02680c00232c03600f006002d01500323809c02680f004001d00d0052200c105c027413409904b024006002000c004401d5009801c00c0052026010006402c005,0x194618ef18a61867182b17c717a4174016dc1678162215a51569150614a214591402138513141270120c119d113910d5108c10420fec0f7b0f170e650e1c0d850d210cb10c270bb60b520ad50a650a1009ac08ee088a082607e7075c0739072306cc065b05d1054704e30480041c03d30394031702cb024101dd01860122007d0000) else (0xed47410bf03f81e00ae049820007dc407f83ac15a093e0617e07903c010007f03d01a80ce03e01bf2e38185f01e40f0073039010007d03d0198079c407f83901780af054824fab1c0c38812e07201c40da03e01800bc05bc407b02bc152093e203fc1fa0f9054824f880ff07883041700ad01bfc03dc1d60be05d82b41272d078839419a0ac049824006002f01500a4048010e204001e20cc06082a012609001800bc05a01096013407803001680a8049e20eb05d82c015a0a48f02780fe05701f00dc04001f00d6082f81700b004f8274081d00dda071037819005f0007c83d01b00c905481e2000fd07c83a01c20c9060c001fa0f907403601837c07e02000fa07a0360172b812006e02800f806002f016808002200e005d702780dc05e01f00c005e026010007c02c00ee0a0f28f02780c204f01f008003e016008f7033c17c0b705782a41235009003401400700300148090040019008803b88093040f102000ff07e83041620ad049fe03301780ad04e824c123c408003c41820b805681038810007f03f01f20c105f02f01700ae0540260126030017807c0320119e02f016007c037014808003e019008803a000f907a039c17c0b805b824f8810007f83e41780a9049f083341780ad04e824e5c03e01b80c005e02a014803bf01980bc04e824c1190007883b81d00d006002b815a0a80187102000ff07c83901b00b8054024e000fc07883b81ce0df06c83181820be05e02e016e0ac054028413a093047013b880ff07c83841be0d9060024c08001de203f81f80f9075039017c0bc056024f880e0057027813009304801d80c003801800bc04c020e203e81800bc049810005a02be203901980c5049f102000c105f02f01700a0fe07e03a817c0bc05d82b8158093e204d01e00c005e02d015008002200ee203e015c09c04981e006002d00f8047880fc05702b013c09c04981f0060011ef07582f81780bb049fe83e41760b8052024e000fa076030014a09303e01038810007f83d81c80bc054824c0fdc407f02b815809e04e024c12007ee204001c20c105e02b01520930380100061da0eb05f02f0176093e2038417c0a904f024c0e004000f7102000fd07c83dc1e80e405e024c0f9c407d02a814a09f04d7101f40c105e02a8127c08d5e0da06b03536c1abc1ac0d4,0x1a4419d119941907186d18161789174c170216ab165515b0151814c11478140713b11365130e12b7126d1216117f10e810d0105f10090f720f4f0eeb0e950e3e0d580cce0c6a0c130bca0b660b1d0a9f0a2e092e08b008320780071c06df06880618059c051e04a00457040e03aa033902c8023d01f40183010500bb007100320000)) else (if page < 17 then (0xba01c409703e015c09303f01e00d406401f00c005e02a008f102f80bc05802bc15a09304601f40b803c0167e03c417c0bc05d82c015e0aa049823ae8027812601ee203d81c80be05802b41520930165f8056024c0597c04001f40e605c01e7101f00e6054824c0f00700174b007803b01800b4048011005c7807c037010007c034011003ee02ec13a0930460073f81b80bb04982400fc02d006fc037017609304801e005a00dd6209302b741078024c0e1ab81fe0df049813805e0220078018009f009303c01a80cc0648f027807c02000f805801a00be820f804981e3f812607e03501980c93a09601e807c03c01d80c005a024005df81fc08003f81f40ec06e01f00ee000ff07c83d81d00e605f02ec1700a8053824c0f1fe0f907b03c41cc0be05d82e01500a7049eaf0e205f012607d03601840ac03ce202bc152093048822005d9a0bb0500274127f00bb056028012609003c0072f812c05d82000fa07101e00ec06002d00dfc83a817c0bc05b82bc15a093e203e815e0ad049de02b414009d0498247880ae050027c126090ec05d82bc15a0a90167f038017c0af050027c127f80cf05f02f01760af055029813e0930175c02b412609104400dc05e027b003801780ad04e824c12008003e81780b00200084a015003801800a404c011002f102fc11e07f038015c09e04982400ae03e010007ff01c00bc0500274127fa0bc04e824c0c002d0088037c41ca0b705782a7c41d80e406802f81760b005782a414c093ae0560278126090016003f880c004f82701300930480238041c407f83e41e20a9049f101f20f106802c01520930446da358824ef811c07e02ec13808003e817007803b012808003bc4070827c12608ee203f41f20f1054824f880ff07c83c41780a9049f101fa0f9078839019a0a9049f101f20f105782a4127c407c83c41580a904e824c123c407c83c415e0a904980bbe41d00e505e02e0152093e204b01f20f005602a412607e03280f006002f01680ab880fd07d83e41c80a9049f560e205f01f80f004f024c0fe07403300f003dc406f027c12608e00f5f01f808003f81f40e806c01e00ef1a02b812602e,0x188c17cb173316b61684161315e11597153314cf146b142213bf135c133713051285123c11d811a6115d10df106e0fc90f3f0ecc0e750e390dd60d4b0ce80cab0c620c180bcf0b790aef0a8c09e7098308de0895083207f6076c071606a5065b05f705d2052d04f004a6044f03eb03a1033d02e6029001de018700ed00a300320000) else (if page < 18 then (0xe203c01c80c105682a41260918802400e2061018008002200e0045d00e204b012609001800b40520270026ae07e82ec12602d0088037880fd06082bc15a0930167101fe0fd06082bc127c407e83c41820afe2024c0837e07f02000fe07a03380f806e02fe203f01f40f907402f015e0ac054824ff81fa0bb04982400fc02d006cb815c03e01d80c005e026008802ee80260126018e203fc1fa0f607882b812607eba00930480043f41ca0bc05c02a41277403880de049824403d738127c4078833c15e0aa048f101fe0fd055024ff419a0bc04e824c123740afc12804980dc06002d0148064014004fd07582f81760ad049dd009402a012607103280e006e0300120034015d00e2a1c409603f41d40e604981c40cc03c01800b78812e03881ac07c03001780a7fc1fa0f907402dc0f1c407c839415a093ba009301b80a404e00a0027102fc0fe07e83ec1f20e806e82bc12609103f81e007c02ed5e09303501980c9c40bf03f81700af055029812609103f81e807c02e9601c40d603c01d80c005a024e807302f81760b805802bc1520a604980bb9817c0bb05802bc1520a6052824c05dc407f83f41f20e7049f101fa0f907883a01c809303e01e2bf04a015009301c00dc06002d0130044015c407e83ac15e093e204a01f20f0074839c12607001c00c0049c407c839c15e093fd07c83d81e20e805c01e3e41e20ea074824f880fe07e03a815e09303e00b2fc0fe04001fc0ec06e03580f8077e20ee07603a01920af04881c2d007803801a40cc0640247f83ec1d40be05e02e016e0b005782b415409301700b3880ff07502c015e0ad0498230059c405702000fe07d02780c005e02000fdf810007f03e819c07c03b01b80bf8817c05782b413a09304881f407802cafc093014806401e00a004f101fe0f9053024fe41ca0bc05b82b4127ab81b80bb056824c09801cbe04a015008003e81e80ca03c01c00c0052026dc06682ec15a09d049eb034387102f80ad04e824c0fa07a03a00f0039c407f839c152093ba01c4049817c03600fba01c406f024c11c01eba009c049807357033012604c,0x180817a4173316b3165a160315b9157c155914e8146a140713961364130012ce12851239122111d7119a115110c4107b0fe10f3a0ed60e8d0e500df70d380cf90c540bf00b660ae90a9f0a2e09a1096408d9089c0846080a07a6073506d2067b05ca055904db046a03ec03930356030d02b4021c01d3013900fc00b0006400320000) else (0x7101fa0fa07c83801b40d406603001780a5050027412608d030817009a0400168090019c407e83e81f20f105e02b0127c40b003e81800ad0500274127c4070830014009d049f101800a004e824c06202f016f10126079f006002b012604001880bf880e106082c0081e00ac050827412604001880bf8809c04c01f40c205801c008003e01d00cf883b81d80e807082c00e1f809303e01c00811c01d807c03a01900646013005801c00dc03e01d00cdf02f01700b004982400c00400086af0e205f012607d03d01d00e2066db61c40be03f01c009303e81d2e8030414209300e0043ab1c0c0fa06d03300b7880fe07e030015e09303a01ac060029e203fc1820b005782a412602ee80703afc1c40be824c0f407401e00e006002f0150098048009e204b81e20e8056824c0dc03001780ab8817e07f03f01e20c004981d80c802f8803f01c009304801f00e20300100030011c407f027813009304801f80ec03001780a4041c407c03ac1820ae05682a01272c07e02b0126071033019007603001680a8049d58d5e12e04981c40d406401f00dc06002f0074b015807d03280f006002d0154b807c03701800bc054011003d7e0e202b812603801780b4052026008803b880f107202b4126028e203c41c80c004980c405e011e203f810007f03b019c0bc038017805b880de067830012609100f6af0e205f81fc09303f81e80ec064017f1015c08003f81e80ec03001780b405202000f8047880fd06082b4152093e202b80ec03001780a404001f00c8047880c0057024c120061010ff83f41820be05e02dc160040ff06002f8126040017804401fc407f037812607e017804401fc407f83f41e00c105702a01260900184f02601260900308087880fd07c030415c0a8050024c123c407b83c015a0a904982465c0ae038819c07c03701800bc055c407f03e01ee0be058024c110028,0x156f145513f1138d134312df12bc1266122911c6113b10e510a9105f0ffb0f8b0f180eb20e660e1a0d9c0d380d200c6c0bee0b700ae50a4d09e9095108b7085307ef0762071806b4063605df055f04ba047003f2039b033802d5027101f301aa013900e200710000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1203 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<7196 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6MidBank) i else 0x100000000000000000000000000000000000000000000000002600000104101001100000212008200000000002100020010000201000001000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<7197 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<7197 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<7197 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<7197 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<7197 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<7197 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<7197 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<7197 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<7197 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<7197 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<7197 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<7197 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<7197 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<7197 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<7197 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<7197 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<7197 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<7197 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 51, refAt (1152+i.val)<7197 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1203) : refAt i<7197 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<7197, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1203) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<7197, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1203
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x223830a8088e0dea022380cf8088e086e022382218088e0b220223818d8088e0612022381f98088e0882022380e78088e0ace0223824c8088e06fa0223816b8088e0ee203c48110c0584044306190110c127c044303970110c13fc044305030110c1404044308dd0110c17c4044305f70110c23c4044306530110c1814044306090110c1e0c044305050110c10f40443061d0110c1854044304d70110c1354044304d30110c108c044301190110c0274044302210111c16540447049b0111c021c0447052b0111c1acc044700bd0111c0354044701170111c076c0447072b0111c1edc0447076f0111c1cb4044705c70111c11e4044704810111c0e3c044704c50111c10dc044702230135c14bc04d7071903864088e11e20223830a8088e0b2a0223824d8088e0922022383438088e0866022381c48088e12b60223821f8088e0c360223827d8088e0722022381678088e0446026b81cc809ae0686026b845b809ae0b3a03068111c1854044705950111c126c044704910111c1a1c044706190111c127c044704ff0111c140c044705010111c2374044705f10111c17dc044708f10111c194c044706050111c1824044707830111c14140447043d0111c1874044704070111c186c044704fb0111c256c044707c90111c0d7c044704410111c223c044709410111c228c044701cb0111c19cc0447037f0111c20cc0447058f01d4408860c32022184788088608460221804e808860c2a0221808c8088602c2022181b8808860c360221815580886072e0221827f808860a06022182808088611ba022182f8808860bee02218329808860c0a02218304808860f060221828280886087a0221830e808860c2e022184ad80886087e0221827a8088609f6022183e4808860446022181d4808860442026b821d809ae05ee026b840c809ae102e026b8406809ae0882026b8221809ae0f56026b81c5809ae04d6028384a080a0e011a0283844d80a0e0352028380ff814ea04d706190135c027404d706150135c046404d7049f0135c1f2404d707070135c1b7c04d701db0135c23bc04d707650461408860c32022184788088608460221804e808860c2a0221808c80886093e022181b8808860c360221815580886072e0221830b8088612b60221821f8088609ea022183e4808860442026b8406809ae1012026b8220809ae0ec2026b80cb809ae0886026b8293809ae112a026b8487809ae06d600c88111c18640447009d0111c05840447049f0111c0dc4044703970111c185c0447095b0111c23c40447043f0111c13d40447061b0111c13ec044707c90111c135c044704d50111c134c0447058f0111c20440447037f0111c14bc044702210111c2034044708090111c1104044701970111c1f5c044701db03834088612b60221847880886087e0221830d808860a0a0221826c8088605de02218179808861012022182868088608820221818f808860ec2044280b0c0dc402c3095b00b0c23c402c3043f00b0c0584044304230110c0364044309590110c035c044303a90110c20440b29016181ba805860c320161830d8058605560161830b8058612b60161847880586087e0161827a8058609f6016182708058609b6016181b980586115e016180b0808860b2a022183f980886049e0221845e80886117602218187813ba02c3095b00b0c23c402c3043f00b0c22bc02c3037500b0c186402c3061b00b0c0aac02c302ad00b0c05dc02c3036700b0c13ec02c307c900b0c185402c3050100b0c135402c300e300b0c039402c303a900b0c10ec02c3023d00b0c163c02c3024500b0c08cc02c308db00b0c0f1402c3037f00b0c10e402c303f300b0c10dc02c3052300b0c013c02c3011b00b0c0584044302210111c16c40447087b0111c0b4c0447035d0111c088c04d700750135c05fc04d705c10135c05d404d704330135c0df404d702f50160408860c320221830a8088611e2022180bb808860466022181f98088602360221830d80886055a0221846d80886086e022181228088608720221827d808860b1e022181bf8088606e6022181b38088612b60221821f808860f920221846b8088606360221818e80886086a02218221808861156022182b080886040a08c480bbc185c02ef095b00bbc23c402ef043f00bbc13d402ef061b00bbc13ec02ef036300bbc186402ef061500bbc141402ef04db00bbc137c02ef04d900bbc212c02ef05a300bbc08a402ef043500bbc0dfc02ef035b00bbc257c02ef082f00bbc147402ef079700bbc0da402ef026b00bbc0e5c02ef02ad00bbc0aac02ef031b00bbc0c7402ef032100bbc0c8c02ef07bd00bbc143402ef038500bbc232402ef04e500bbc16e402ef041500bbc1de402ef059500bbc0c6402ef031300bbc0e5402ef02a300bbc0df402ef01770110c0dd40443095d0110c0394044304230110c10ec044302830110c08840b2d0177830c805de11e20177820a805de093e0177830a805de08860177808e805de08720177846e805de0be2017782fb805de0ca601778302805de0c120177830b805de12b60177821f805de09ea017783e4805de0f0e01778211805de11820177841d805de03fa01778102805de07e601778056805de02c6017780cc805de02ee0913821d8244e06f6059683c3c18640f0f049f03c3c246c0f0f01fd0295409ae12b6026b8478809ae087e026b830b809ae09ea026b830d809ae09f6026b84af809ae105e026b83cb809ae0872026b81b1809ae09b6026b826f809ae0452026b81ad809ae1096026b821a809ae12ca026b820a809ae041a026b8271809ae04d60787842181e1e12c2078781d481e1e1226078782ca81e1e0f0e096782118259e02f20967809b8259e07e60967806e8259e0062004884b2c256c12cb08f104b2c10fc12cb061704b2c13d412cb061b04b2c13ec12cb095f04b2c20bc12cb079704b2c0da412cb043904b2c0d8c12cb04db04b2c137c12cb022904b2c0d6c12cb05a304b2c0dfc12cb084b04b2c10d412cb04ff04b2c140c12c9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5f10111c17dc044706530111c1814044706090111c1e0c044705050111c10f40447061d0111c183c044706170111c13d40447061b0111c13ec044707c90111c1acc044707190111c1a1c044706d70111c0e24044706fd0111c18f4044704330111c0d640447038b0111c063c0447059d0111c16ec044702230135c06c404d7066d0135c0dec04d703770135c0afc04d702d50135c10e404d7013b0135c04d404d703a90135c10d404d7021301644088e03b60223805b8088e072e0223827f8088e0a06022382808088e11ba022382f88088e0bee022384788088e0ca6022383028088e0c12022383c18088e0a0a0223821e8088e0c3a0223830b8088e12b60223821f8088e09ea022383e48088e0c36) (ReplayFast.packedGroup 2 0x44704d70111c134c044708f10111c13540447052f0111c1854044705950111c1244044701610111c18640447049f0111c0dc4044700b30111c02f4044707770111c06d40447049b0111c256c0447043f0111c0884044708af0111c0e5c044701770111c0d9c044704ff0111c140c044705010111c23740447))))
def a0 : List (Nat × Nat) := [(176,0x7101f60c004e824c06202d), (187,0x1c4060028013a093), (272,0xe203ec1800ae04e824c05a00c), (273,0x7101f60f006002a013a09301680a804c00c)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x558478801560ca600558302801560c12005583c18015612b60055821f801560c360055827d801560f920055830b801560c2a005582828015609ae0055826a8015609a6005581108015606e6005584578015600aa00a18407802860fe600a1829780286072a00a1818480286088600a1808e8028601da00a18050802a6044600a98220802a6032e00a9805480936040e024d80ed809360ff6024d805680936092a08c28054c1864015300a10054c18540153011d0054c127c015303710054c0e5c015307c90054c0674015300a90126c1bfc049b01fd00564088e0c2e0223827a8088e11c208088054c18640153049f0054c185c0153095b0054c23c40153043f0054c13d4015307c90054c186c015303690054c125c015300a90111c1e5c044708030220403b60c2a00ed830c803b611e200ed8221803b6023a00ed824f803b606e200ed81cb803b60c2e00ed84ad803b6087e00ed827a803b60f9200ed830d803b601da0223837f8088e03fa022381038088e01660223837d8088e06d2022383cb8110201db06190076c127c01db04ff0076c140c01db05010076c237401db05f10076c17dc01db08f10076c194c01db06050076c182401db07830076c141401db043d0076c187401db00ed0111c1c1c044706f90111c063c0df900ed830a803b60c3200ed8478803b6088600ed808e803b6072e00ed83e4803b603fa00ed80ed803b603e200ed80cf8067200ab095b002ac23c400ab043f002ac088400ab08af002ac058400ab0619002ac127c00ab0371002ac186c00ab02ab002ac0e5c00ab0177002ac0d9c00ab04ff002ac140c00ab0501002ac237400ab05f1002ac17dc00ab0653002ac181400ab0609002ac1e0c00ab0505002ac10f400ab061d002ac183c00ab0617002ac13d400ab04fb002ac1f2400ab0615002ac165400ab0491002ac03b400ab0193002ac110c00ab00550111c0474044700b30111c060c044701db0111c04140447019d0111c12dc0447038b0111c18f4044708ab0111c16cc0447051f0111c1674044703990111c0d0c0447054b0111c165c044703130111c0c9c044704390111c0dec0447037d0111c0dfc02dd010581b8804160922010580598041603fa0105824d8041601120105829281aca00ab08f1002ac256c00ab043f002ac186400ab061b002ac0aac00ab0221002ac22bc00ab00ed002ac064c00ab0443002ac165400ab0491002ac185400ab049b002ac058400ab049f002ac0dc400ab0397002ac1f2400ab0105002ac028400ab00550111c02b4044701fd0111c02f4044701db0111c0674044700890111c14940121019d830c80676093e019d81cb8067609fe019d8281806760a02019d846e806760be2019d82fb8067611e2019d8329806760c0a019d8304806760f06019d8238806760a0a019d821e806760c3a019d83e4806760c36019d831c806761186019d831480676063a019d83b28110200ab0619002ac028400ab095b002ac23c400ab043f002ac22bc00ab04ff002ac140c00ab0501002ac237400ab05f1002ac17dc00ab0653002ac181400ab0609002ac1e0c00ab0471002ac141400ab043d002ac187400ab061b002ac0154033b063900cec2504033b062900cec0c740881005581c6801560c360055830c80156020a005584788015612b60055821f8015605560055845780156032600558221801560b2a00558248801560c2a0055824d8015602c2005581cb8015602ee005581b3801560c2e0055827a8015609f6005583e48015601120055802a806760732019d828e80676063a019d81a1806760a96019d8455806760b2e019d818980676064e019d821c8067606f6019d81be8067606fe019d80b780676040a019d80c0806760a4a0090802ac185400ab08f1002ac256c00ab043f002ac186400ab061b002ac0aac00ab08af002ac064c00ab0443002ac06ec00ab0595002ac022400ab038d002ac041400ab0491002ac058400ab0371002ac0e5c00ab0617002ac13d400ab0407002ac13ec00ab0363002ac1f2400ab04e1002ac137400ab04db002ac134c00ab04d9002ac110400ab019d002ac10d400ab05b3002ac142400ab0519002ac146c00ab024d002ac13bc00ab0393002ac0154044705e90111c088c04d704370135c0a9404d702cd0135c0c3404d7030f02cb401560c320055804f801560c3600558082801560b2a00558248801560c2a0055824d80156093e005583e4801560e460055826d8015606be005580fd80156040200558103801560cc20055836b8015601ee005580e68015608f60055823a8015600aa026b8257819d20447095b0111c23c40447043f0111c1f24044705e90111c14cc044704370111c0e04044702cd0111c0b2c0447027903454064e0c2e0193827a8064e0c360193844a8064e061208508076c165401db04910076c256c01db08f10076c10fc01db02210076c22bc01db01610076c186401db049f0076c0dc401db03970076c13fc01db05030076c140401db08dd0076c17c401db05f70076c194c01db06050076c182401db07830076c1f2401db061b0076c185401db05050076c135c01db04d50076c134c01db052f0076c03b40327010500c9c0284032701930111c1ddc044701fb0111c02f4044707fb0111c02b4044704430111c065c0447031b02204064e0c320193824f8064e06e2019381cb8064e09fe019382818064e0a020193846e8064e0be2019382fb8064e11e2019383298064e0c0a019383048064e0f06019382388064e0a0a0193821e8064e0c3a019383e48064e0c360193831c8064e1186019383148064e03260223818e8088e015a022382208088e03b607648076c165401db04910076c088401db03730076c058401db06190076c127c01db03710076c186c01db02ab0076c0ab401db03970076c185c01db095b0076c23c401db043f0076c13d401db07c90076c185401db00b30076c07f401db02230076c0dac01db00f30076c03b404d708950135c110c04d701f10135c230404d7038f0135c0a740501) (ReplayFast.packedGroup 3 0xa9830c802a6023a00a981bc802a611ba00a982f8802a60bee00a98478802a60ca600a98302802a60c1200a983e4802a60a0a00a983e8802a60a0600a98280802a609fe00a98103802a60bd200a98299802a6086e00a980b1802a602ae00a980ad802a6059a00a981f9802a60c6a00a98164802a60a7e00a98323802a60eea00a98267802a6027e00a982448199a014306150050c18640143011d0050c0e640143049f0050c23c4014307c90050c065c014307610050c1dac014307d70050c108c014304370050c081c014305330050c0e04014301630050c0fcc0143021704024015602c20055830c80156093e005581b880156072e0055827f801560a06005582808015611ba005582f8801560bee))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x86b0050c08ac014304390050c0dfc014301610050c127c014303710050c0e5c014306170050c256c0143043f0050c13d4014307c90050c1384014304db0050c02840157043b0055c02a40157019d0055c072c015701cd0055c02ac01db03930076c13bc01db05a10076c204c01db04230076c23bc01db01a90076c023401db01ff029d402a60c2a) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x51b0050c145c0143038b0050c1424014306150050c1864014308f10050c110c0143011d0050c01540143035b0050c186c014304fb0050c1ed4014301770050c0d8c0143) (ReplayFast.packedGroup 0 0x14303990050c16cc0143))))))
def a1 : List (Nat × Nat) := [(42,0x7101f60c004e824c05a00c), (80,0x3880fe07d839818009d04981f40ec02d), (84,0x1c40be83c41d80cd065030014209304601fc0fa07a03b01840b801c), (130,0x1fc0a804001fc0f406701f00f006e03001680a805200c), (201,0xe203fc1f20f107302f8150093), (206,0x1c40be03ec1cc0c004981a80cc02d), (273,0x7101fa0fb07c82f0152093)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x61700cec02ac033b02a300cec0e54033b04e100cec186c033b04fb00cec136c033b095b00cec23c4033b043f00cec13d4033b04ef00cec0da4033b059500cec0284033b05b300cec145c033b051900cec1864033b044300cec0474033b044100cec0154033b041500cec0aac033b02ad00cec05dc033b036300cec1f24033b00a900cec10e4033b022b00cec1ee4033b086b00cec10d4033b026d00cec0674044300e90110c04e40443071b0110c068c0443028102114067612a2043a8054c0e54015306150054c16540153049b0054c0284015305b30054c146c015305170054c142c015306190054c23c4015304430054c0474015304410054c128c015306170054c256c0153043f0054c186c015304fb0054c0154015304150054c224c015302ab0054c0ab4015303970054c05dc015304ff0054c140c015305010054c2374015305f10054c17dc015306530054c1814015306090054c1e0c015305050054c10f40153061d0054c183c015303630054c1f240153019d0054c10d40153088d0054c08440153037f0054c09cc015303750054c03b4015301610054c04ec0153043b0054c0a1c015300a90110c108c044301cd0110c021c044304cd0110c18f4044309350110c06a4044301fb0110c07fc044300c30110c0104012500ed830a803b60c2e00ed8151803b6072a00ed830c803b611e200ed8221803b6023a00ed8220803b611ba00ed82f8803b60bee00ed8329803b60c0a00ed8304803b60f9200ed830d803b6040a00ed8076808860bd2022182998088608460221821b8088602c60221841c80fca033b061500cec1864033b011d00cec23c4033b044100cec128c033b08dd00cec17c4033b05f700cec194c033b060500cec1824033b07c900cec1414033b07d100cec140c033b050100cec13fc033b014f00cec04dc033b016100cec0814033b01e300cec14cc033b01cd00cec055c033b015b00cec133c033b063503234058607060161830c805860946016181b38058611ba016182f8805860bee01618478805860ca601618302805860c12016183e4805860a0a016183e8805860a06016182808058609fe016182c1805860aa2016180b18058602ae016181f9805860c6a0161829f805860e6e06468076c185401db05950076c021c01db049b0076c186401db04a30076c1f2401db02050076c060401db01e30076c223c123500ab82ca802ae014200ab82d9802ae0a2e00ab828c802ae0a1600ab8478802ae088200ab802a802ae082a00ab830c802ae0c3600ab8155802ae055a00ab80bb802ae06ce00ab830b802ae12b600ab821f802ae09ea00ab827d802ae0f9200ab8270802ae09ba00ab8152802ae063200ab818a802ae0aca00ab816d802ae06aa00ab81be802ae087200ab8143802ae0d1600ab83b1802ae04e600ab81bd802ae06ba00ab8112802ae06b600ab8108802ae075200ab821a802ae029e00ab80b7802ae02f200ab8024802ae0026004a8050c185c0143095b0050c23c40143043f0050c186c014304fb0050c0154014304150050c224c014306190050c0aac014308dd0050c17c4014305f70050c194c014306050050c1824014304f50050c1f24014306150050c1414014304d70050c1354014304d30050c13640143051d0050c0c6c0143031d0050c088c014304430050c21140143050d0050c16540143011d0050c108c014303870050c0c2c014305b50050c1ef40143049b0050c021c014308ad0050c0d14014303210050c14bc014304390050c163c0143088d0050c037c014301a30050c0ea4014304350050c04ec0143070f0050c230c014308cd0050c06dc0e11005581cb8015602ee005581b3801560c2e005584ad8015611e20055821f8015609ea0055830d8015609f6005581b1801560f920055830c801560c2a005581b88015600aa00a181ad8028610d600a181bf80286045600a1821c80286014200ab8220802ae0a3a00ab83cb802ae063600ab8111802ae064200ab816e802ae088600ab82d0802ae086a00ab808e802ae0b7200ab8012802ae063200ab8189802ae075200ab81ca802ae06fa00ab8119802ae07e600ab80b1802ae03de00ab8102805d20143061b0050c0d8c014300550050c0d6c0143086b0050c0dfc014301610050c18640143049f0050c0dc4014302ab0050c0e5c014304ff0050c140c014305010050c2374014305f10050c17dc014308f10050c194c014306050050c1824014307830050c14140143043d0050c18740143095b0050c10fc014304fb0050c1f24014303990050c0284015705070055c142c015703870055c22bc015707ab0055c2504015704230055c2224015707d70055c0274015705950055c076c01570491005840286073200a1830d8028606c600a1802a8028606b600a184358028606fe00a180b0802860c3200a1824f80286055600a181cb8028611ba00a182f8802860bee00a18478802860ca600a18302802860c1200a1830b8028612b600a1821f8028609ea00a1827d802860f9200a1830a802860a0a00a182708028609ae00a1826a8028609b600a182698028609b200a18050802ae063e00ab8286802ae070a00ab828f802ae0b7200ab8277802ae101a00ab81b4802ae0b2a00ab80c9802ae0a5e00ab80cb802ae0fae00ab80ec802ae03b600ab83bb802ae117e08c28050c0e64014300550050c0584014306190050c127c014303710050c0e5c014308dd0050c17c4014305f70050c23c4014306530050c1814014306090050c101c014306170050c18540143056b0050c1364014304430050c16cc0143011d0050c0e2c014305190050c145c014300a10055c0e54015700eb0055c03cc015701bd0055c06ec015708650055c0674015708c30055c182c015701d90055c076c015701e10055c1254015709290055c181c015708570055c0274015706550055c108c015705f90055c1fcc015705f30055c1654015706870055c1934015708d10055c1c54015704330055c17b40157043b0055c0e24015708b50055c22940c55) (ReplayFast.packedGroup 4 0x2ae0c2a00ab82ca802ae093600ab8050802ae0b6600ab828b802ae11e200ab8221802ae088200ab830b802ae12b600ab821f802ae0c3600ab827d802ae00aa00ab820a802ae112600ab830c802ae055a00ab81cb802ae02ee00ab81b3802ae06c600ab83e4802ae09aa00ab8269802ae0156011f82768047e0726011f813a8047e04e2011f81ba8047e06b6011f81098047e0422011f81d48047e086a011f83d28047e01da011f821c8047e0482011f811b8047e078a011f81f98047e001a011f81058047e024e011f80e98047e03a2011f83638047e0e62011f80228047e023e020d81be8083606f6020d815f810ca024f04a30093c200c024f012700e6406760c2a019d830c80676023a019d82518067606c6019d83e480676040a019d80f1806760e76019d84328222a01db06190076c23c401db04410076c128c01db07c90076c053c01db01370076c073401db01e300b0402ae014200ab82d9802ae0a2e00ab8478802ae088600ab802a802ae082a00ab830c802ae0c3600ab8155802ae055a00ab81cb802ae02ee00ab81b3802ae0c2e00ab84ad802ae087e00ab827a802ae09f600ab83e4802ae015600ed80ce803b6075200ed83e2803b60b1e00ed8106803b6048a00ed8119803b60d6200ed81bf803b604e600ed821c803b607e600ed81aa803b606ea00ed80b1803b6062600ed80768088606fa017480cec1854033b))
def a2 : List (Nat × Nat) := [(42,0x3880fb060027412602d), (80,0x3880fd07d830013a093), (84,0x7101fc0fb07b830015009d0498184048011), (85,0xe203f81f60e806002a013a093), (118,0xe203f01800a104981fc0f40740308134038011), (147,0x17c07e02000fe07d03d01d009a03b), (176,0xe205801800a104981fc0fa07a03081700a001c), (206,0x34387102c20fe056827412607f03e81e80e801f)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8f10009c0284002704410009c185c0027095b0009c10fc0027061b0009c13ec002700550009c1054002708930009c1864002702ad0009c0e5c002704f50009c1f24002704e10009c135c002704d50009c136c002704d30009c110c002705b30009c145c002700130047c0db4011f04e30047c20f4011f09230047c13bc011f02750047c09c4011f04230047c14bc011f03930047c0dd4011f02910047c0844011f01a30047c0ea4011f04350047c049c011f01950047c04e4011f01e500d84004e0142001382d98004e0a16001384788004e08860013830c8004e0882001382518004e00aa0013820a8004e0c36001381558004e072e001380bb8004e06ce0013846e8004e0be2001382fb8004e0ca6001383028004e0c2e001384ad8004e087e0013827a8004e09f6001381b18004e0c2a001382708004e09ba0013826d8004e0b2a0013824d8004e0156001381c48004e023e001382778004e06d2001381068004e0026008f81f98023e0462008f81198023e0a7e008f811b8023e0752008f821c8023e0152008f80068023e054a008f81b58023e0aca008f804780896012e022580fd8089604420225807a80896037a0225802d8089610ca0225824c8222a044308f10110c0fcc044306150110c18640443011d0110c1f24044305330110c17a4044303810110c10dc0443021704024004e09c20013830d8004e09f60013826d8004e0c2e001384ad8004e11e20013821f8004e09ea0013808f8004e09de001381b48004e0156001381c48004e0c2a001382ca8004e09360013830c8004e08860013808e8004e0556001381cb8004e02ee001383e48004e09ba001381108004e0872001380b18004e044a001381e28004e047a001381d48004e0152001381528004e06d6001381258004e01ea001382998004e03f6001380478004e002600908125c0284049705b30125c142c049706190125c186c049702ab0125c185c0497095b0125c23c40497043f0125c13d4049704dd0125c1384049704fb0125c136c0497011f0125c13bc049703690125c0884049704390125c05dc049702250125c0f140497023d0125c0ea4049700a90125c0a94049705650125c0dac049704430125c058c049703650125c0834049700ab0125c0e24049705950125c145c049705190125c18540497011d0125c1104049704a30125c0154049704150125c224c049702ad0125c0e5c049703670125c13fc049705030125c1404049708dd0125c17c4049705f70125c194c049706050125c1824049707830125c14140497043d0125c18740497060f0125c0d8c049707c90125c1c8c0497024b0126c09cc049b07630126c0844049b035d0126c10d4049b00750126c053c049b01370126c05fc02c1024b81ba8092e050e024b835b8092e037607f88112c23c4044b04430112c0884044b04390112c058c044b03650112c0834044b06150112c1654044b049b0112c0284044b05b30112c142c044b06190112c1104044b04a30112c185c044b095b0112c10fc044b061b0112c13ec044b00550112c1054044b08930112c0ab4044b03970112c05dc044b03670112c13fc044b05030112c1404044b08dd0112c17c4044b05f70112c194c044b06050112c1824044b07830112c1414044b043d0112c1874044b060f0112c1f24044b03610112c013c044b024b0112c1f14044b08990112c1ac4044b04230112c1fe4044b01bb048f40886041a0221830a808860b2a0221824d808860142022182d9808860a160221830c8088611e20221822180886023a02218220808860c2e022184ad80886087e0221830d8088609f60221802a80886082a0221844980886072e022180bb8088606ce0221827f808860a06022182808088611ba022182f8808860bee02218329808860c0a02218304808860f060221828280886087a0221830e808860c1e022183e4808860e460221812080886048a022183dc80886078a022181d480886086a0221800680886009e02218093808860932022182668088600b60221831e8088601f20221837b81b92041b06150106c1654041b049b0106c0e5c041b01770106c0d9c041b08f10106c074c041b02210106c10e4041b02410106c08dc041b02450106c0834044b03c50112c0fcc044b03a90112c0034044b004f002d4088603b202218270808860c360221827d8088609b60221830b8088612b60221847880886087e0221827a80886023e022182778088606d2022180558088607120221830a808860b2a0221824d808860142022182d9808860a32022182858088608860221830c808860556022180bb8088606ce022181b18088609ba022181108089607e602258119808960a7e022581d480896001a0225805480896011e022581b580a92044301d90110c081c044301d70110c1854044305950110c126c044306190110c04740443061b0110c0aac044302ad0110c0e5c044307c90110c185c044304e10110c1374044304d50110c1364044303650110c058c044301ef0110c0e54044300f30110c03d4044302a50110c0954044300910110c01d4044303730110c0dd40443035d013f40836040e020d80eb808360c2a020d830c8083611e2020d822180836023a020d80bb8083606ce020d846e808360be2020d82fb808360ca6020d8302808360c12020d83e4808360a0a020d83e8808360a06020d82808083609fe020d812080836046e020d81e28083607e6020d824480836009e020d839c808360e76020d831a8191a023f00ab008fc0e24023f00a1008fc16cc023f0517008fc142c023f08f1008fc110c023f0441008fc0154023f0415008fc1864023f061b008fc0aac023f02ad008fc0e5c023f0177008fc185c023f095b008fc10fc023f04f5008fc13ec023f07c9008fc1384023f04dd008fc135c023f04d5008fc134c023f04ed008fc0e4c023f030f008fc09d4023f0271008fc0a94023f0375008fc084c023f0211008fc1594023f03a9008fc10d4023f0287008fc049c023f052f008fc0794023f0195008fc04e40a61) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5110054c13d4015305b50054c128c015301770054c2374015305f10054c17dc015306530054c1814015303630054c0ce4015307b30054c1ec4015307bd0054c0bac015303930054c25140153081f04454023e0b2a008f806e8023e0c32008f830a8023e0232008f824d8023e12b6008f84788023e087e008f844a8023e06d6008f82518023e09fe008f82818023e0a02008f846e8023e0be2008f82fb8023e0ca6008f83028023e0c12008f83c18023e0a0a008f821e8023e0c3a008f830b8023e09ea008f83e48023e03b2008f80ee8023e0f6e008f80528023e0dfa008f83548023e0e2a008f82498023e0316008f821d8023e0126008f82198023e0672008f80068023e0f62008f816b80f120027) (ReplayFast.packedGroup 2 0x15303970054c185c0153095b0054c23c40153043f0054c186c015304fb0054c0154015304150054c224c015300a10054c1104015300130054c1414015307fd0054c2254015307130054c1864015302ab0054c2114015304230054c13640153050d0054c0e1c0153090f0054c023c015305950054c03740153))))
def a3 : List (Nat × Nat) := [(9,0x3880fe07d830013a093), (71,0x1c40be83fc1c80c0054024c0fa07a03300bc02200e), (84,0x7101f60f10600274126011), (272,0x1c40bf030015e09303f81e80ec01e)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa981d4802a6086a00a98119802a611ae00a981f9802a6088200a980b1802a6037e00a982f5802a6040e07d68050c23c4014300550050c110c014301a30050c0e44014301770050c08ac014304390050c185c0143095b0050c10fc014304f50050c1f240143061b0050c18640143049f0050c1d84014304410050c1e5c014302dd0050c0da4014304350050c0664014301350050c1f9c014301b500d8401560026005580bb8015609fe00558281801560a020055846e801560be2005582fb8015611e200558329801560c0a00558304801560f060055828280156087a0055830e801560c1e005584ad80156087e0055830d8015609f6005583e4801560c320055830b801560c2a005582708015609ae0055826a8015609a60055826f8015607360055815a801560612005581578015606de0055802a802860fe600a1840b80286111200a183f880286084600a1829780286088200a1808c80286094600a1804780286082a00a182cd802860a1200a180cb8028612aa00a18050802a6015200ab81bf802ae021a00ab83eb802ae0a4e00ab80ed802ae0e9200ab8405818f2015306170054c256c015308f10054c10fc015303090054c004c0153061b0054c0ad40153039b0054c13ec015304df0054c1384015302af0054c0154015307f30054c22240153008f0054c166c015307990054c0cbc015303810054c1054015306190054c1fc4015304410054c128c015306150054c108c015301190054c1eec0153033b0054c135c015304d30054c1354015308170054c14bc0153036f0054c05dc015303670054c1f24015300a10054c0dfc015300a90055c0ea40157023d0055c08cc015703c50055c0fcc015705e50055c02ec015701d70055c02c40157049700e4402a611e200a9821c802a60c3200a9830a802a6084600a9808c802a612b600a9821f802a6112a00a981b5802a60c2e00a9830d802a6056a00a983e4802a6121e00a9809d802a6019200a980c2805ca014308f10050c186c014304fb0050c256c0143043f0050c0154014308890050c023c014304150050c1864014307f10050c1104014304a30050c1854014306170050c0c24014307f30050c108c014301190050c004c014304df0050c1384014302b50050c0abc0143036f0050c22540143036b0050c0d8c0143058f0050c21ac014303a90050c0d6c0143090f0050c02bc014300d500644023e0c2e008f82828023e09b2008f84498023e0ffa050c802ac256c00ab08f1002ac10fc00ab0895002ac0dac00ab0013002ac186c00ab04fb002ac137c00ab04e1002ac185c00ab02b5002ac0abc00ab0309002ac0e6c00ab0177002ac0d9c00ab04ff002ac140c00ab0501002ac237400ab05f1002ac17dc00ab0653002ac181400ab0609002ac1e0c00ab0505002ac10f400ab061d002ac13d400ab07c9002ac186400ab0615002ac135c00ab04d5002ac134c00ab0595002ac126c00ab008f002ac108c00ab0565002ac01540143050b0050c0e1c014308b90050c14440143059f0050c040c0143059b0050c11040143032f0050c0ce40143033b0050c0704014303810050c14bc014304390050c1bf4014300df0050c1334014307190050c0644014305db0050c0764014304350050c07240143037f04464023e0b2a008f80098023e0c36008f827d8023e09be008f82708023e0c2e008f815a8023e055e008f81b78023e12b6008f84788023e087e008f81848023e112a008f81cd8023e02ee008f81b38023e09ea008f83e48023e0c32008f82828023e09ae008f826a8023e09a6008f826c8023e115e008f84218023e04fa008f81328023e0326008f820a8023e065e008f819a8023e0e2e008f82868023e0a5e008f824f8023e0922008f81c08023e0676008f82208023e0a3e008f82dc8023e01ca008f80cb8023e0872008f818a8023e0162008f81be8023e0306008f829a8023e02ea008f809d8023e06fe008f82c780ea200ab0615002ac165400ab049b002ac256c00ab08f1002ac10fc00ab0895002ac0dac00ab0013002ac186c00ab04fb002ac137c00ab04e1002ac185c00ab02b5002ac0abc00ab0309002ac0e6c00ab0177002ac0d9c00ab08dd002ac17c400ab05f7002ac194c00ab0605002ac182400ab04f5002ac1f2400ab0619002ac135c00ab04d5002ac134c00ab0423002ac159400ab0119002ac142c00ab0387002ac22e400ab0511002ac167c00ab059b002ac110400ab032f002ac0ce400ab033b002ac128c00ab0381002ac14bc00ab0439002ac176400ab00df002ac10d400ab06a9002ac223400ab08c3002ac0dfc00ab08cd002ac063400ab01dd03eb4004e11ba001382f88004e0bee001384788004e0ca6001383028004e0c12001384ad8004e087e0013830d8004e09f6001383e48004e0c320013830b8004e0c2a001382828004e09ae0013826a8004e09a60013826c8004e072e001381568004e05560013802a8004e082a001384498004e0142001382208004e0946001380098023e112a008f83fe8023e06d6008f83898023e108a008f82868023e0b2a008f82118023e070e008f824d8023e0232008f8047802a6075200a983e2802a60b1e00a98358802a606fe00a98297802a601be00a98354802a6118600a98466802a6031a00a980ee81f5a011f06190047c1854011f08f10047c185c011f061b0047c0aac011f00550047c1054011f04fb0047c256c011f043f0047c004c011f07fd0047c2114011f04230047c0464011f05050047c224c011f08950047c1c4c011f05950047c126c011f04d90047c1434011f03870047c0dac011f00a10047c1104011f04a30047c0e5c011f04ff0047c140c011f05010047c2374011f05f10047c17dc011f06530047c1814011f06090047c1e0c011f043d0047c1874011f04f50047c1f24011f04d70047c1354011f04d30047c243c011f00dd0047c023c015300a90055c14bc015706a90055c251c015708c30055c1c34015703930055c0634015707bd0055c1c2c0157033b0055c04ec0871) (ReplayFast.packedGroup 3 0xab830a802ae0c3200ab808e802ae06ce00ab846e802ae0be200ab82fb802ae0ca600ab8302802ae0c1200ab83e4802ae0a0a00ab83e8802ae0a0600ab8280802ae09fe00ab81c0802ae02c600ab80ab802ae02b600ab81f9802ae0c6a00ab829f802ae100a00ab8323802ae06ba00ab809f802ae018a00ab80c2805ba015308f10054c0154015304430054c108c015301a30054c0e44015304390054c1854015306190054c0474015301770054c0d9c015307c90054c02a4015701b10055c06dc015701b90055c0314015701730055c0d74015703810055c058c0157080501f9402a611e200a9802a802a6088600a980bb802a60c3600a9827d802a60f9200a9830c802a60c2a00a9809d802a6026a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xaf809a802be075200af821a802be046600af8377802be11ae00af81f9802be0b2a00af8220802be02c600af8374802be03fe076e8055c23c4015704390055c108c015706150055c1864015704430055c0474015703670055c1f24015706170055c02ac015f01730057c0814015f01850057c07ac015f00f30063402ae11e200ab821c802ae0846) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xa1830a802860c3200a1802a80286088600a1808e802860c3600a1827d8028606c600a183e480286034600a18050802a6082a00a98054802be071a00af8055802be0276) (ReplayFast.packedGroup 0 0xa184788028602ee00a1811580286087200a18113802860846))))))
def a4 : List (Nat × Nat) := [(9,0x1c407d830013a093), (42,0x1c407f830013a093), (71,0x7101fe0f907302f015a093), (80,0x3880dd06002b813a093038817006002a), (85,0x1c407f03801800ae050824c0dc05c02800c005401c)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6530026c1814009b06090026c101c009b05050026c1f44009b05030026c1404009b04ff0026c1364009b00670026c0194009b06350026c207c009b060b0026c181c009b06550026c17e4009b05f30026c1934009b05ed0026c0304009b00750026c059c009b06470026c1224009b00070026c013401d7005d002d4001e09ae0007826a8001e09a600078003803ae000206248060c135c018304d50060c134c0183007d0060c03440183004d0060c1d4c018300070312402fe11e200bf8211802fe075200bf81f9802fe006200bf830a802fe0c3200bf808e802fe0c2e00bf84ad802fe087e00bf827a802fe00f600bf803e802fe01a200bf8089802fe0d2e00bf8026802fe018a00bf83db802fe0b8e00bf8219802fe06b200bf80d1802fe0b2a00bf824f802fe087600bf82a3810520143061b0050c0d8c0143086b0050c0d6c014308f10050c13ec0143058f0050c0ea4014306150050c1864014300550050c110c0143011d0050c004c014301770050c0d9c0143095b0050c10fc014307c90050c185c014304e10050c137c0143036f0050c042c014301090050c0274014302af0050c1054014302b30050c224c0143088d0050c0fcc014304350050c00c4014300a1005fc10e4017f0241005fc0f14017f004f005fc01ec017f007d005fc1754017f004d005fc10ec017f000d049140286070600a180b180286026e00a18050805ca008308f10020c108c008306150020c1864008300550020c110c0083011d0020c004c008301770020c0d9c0083061b0020c13ec008307c90020c185c008304e10020c137c0083022b0020c10e400830041005fc0dbc017f010b005fc0424017f02af005fc0acc017f03f3005fc058c017f00bf0060c07b4018301f90060c1794018300770060c0f14018300310060c08f4075100bf8478802fe0c2e00bf830d802fe09be00bf8270802fe06de00bf8157802fe056600bf81f9802fe12b600bf821f802fe0c3200bf804e802fe082a00bf8449802fe014a00bf8084802fe020200bf8085802fe0c2a00bf808e802fe09fe00bf8281802fe0a0200bf846e802fe0be200bf82fb802fe0ca600bf8302802fe0c1200bf83c1802fe0a0a00bf821e802fe0c3a00bf83e4802fe034600bf80d4802fe017e00c18060803ae087600eb837e803ae00ee00eb8057803ae124600eb804d803ae03ae00eb8220803ae06da00eb824d8223a0143017f0050c0814014300770050c030403d9004184788010602ee00418115801060872004182118010600aa004182218010600260041827f801060a06004182808010611ba004182f8801060bee00418329801060c0a00418304801060f060041828280106087a0041830e8010612b60041821f801060c360041827d8010606c6004183e4801060c320041805080106087600418057801060882004183b380106008200eb8251803ae02c200eb8055803ae03c600eb80d3803ae035200eb83eb803ae039a00eb826081bf2015f061b0057c0e64015f051d0057c258c015f03430057c0bec0a81004180578010609fe00418281801060a020041846e801060be2004182fb8010611e200418329801060c0a00418304801060f060041802a801060886004182118010603520041828280106087a0041830e80106034e0041837e8010603560041821b801060206004181c280106071e004181bd8010601420041821d8010602ee004181158010608720041830a801060c320041808e8010606ce00418203801060f920041830b8010609b200418220801060b62004183b38010609460041826680106039a004180e980106040e004180f18010603ba004180f0801060a66004180ba801060b8e004180758010601e60041807a80106037a0041809080106019200418432801060866004181ae80106090200418305801060c0e0041832a801060bf2004182f9801060c9a004182f6801060082011f81718047e0e9a011f81658047e057a011f816281432008303670020c0d8c008304d70020c1354008304d30020c08c4008302330020c14fc008303a90020c00bc00830041008fc1894023f0487002d4040e11e2010380bb8040e04560103821c8040e00aa010382218040e11ba010382f88040e0bee010383298040e0c0a010383048040e06c6010383e48040e0e460103830c8040e0c2a010382828040e0fa2010382818040e0a020103827f8040e0702010380b18040e02ae010380ad8040e02d6010380f38040e07e60103848e8040e0c6a0103829f8040e0752010383238040e093a0103809b8040e0912010382688040e086a0103816e8040e0882010382518040e039a010383328040e098606668057c23c4015f00a10057c10ec015f01770057c08ac015f04390057c108c015f06150057c1864015f00550057c110c015f011d0057c0d9c015f08dd0057c17c4015f05f70057c194c015f06050057c1824015f03630057c1f24015f06170057c1414015f07d10057c140c015f05010057c13fc015f00a90057c0e04015f015f0057c058c015f01570057c056c015f016b0057c10dc015f03f30057c2474015f06350057c08c4015f053f0057c2014015f03a90057c191c015f049d0057c0d74015f01370057c1224015f00c50057c10d4015f00cd0057c07fc015f02dd0057c0164015f04410057c03d410a900a98478802a6084600a9830a802a60c3200a98221802a6023a00a9827f802a60a0600a98280802a611ba00a982f8802a60bee00a98329802a60c0a00a98304802a60f0600a98282802a6087a00a9830e802a612b600a9821f802a60f9200a9830b802a6015200af8063802be0ede00af8079802be011a00af82ca802be03d600af840c802be05ee00af8103802be088200af83b3802be126e00af83eb802be128204148054c23c4015304390054c1854015306190054c110c0153011d0054c185c0153095b0054c10fc015304f50054c1f24015301ff0054c0614015301eb0054c07b4015301750054c0e54015307670054c0df40153051d0054c0d0c062d) (ReplayFast.packedGroup 3 0x1db0075c10d401d7088d0075c24a4082900c1825180306023a00c182e3803060dd600c180f080306034e00c180d4803060fae00c180e680306098206fc805fc23c4017f0439005fc108c017f0443005fc068c017f013b00554013611e2004d8211801360082004d8050801360c36004d81b18013610d6004d81ad8013609f6004d82c78013600aa004d8221801360026004d80bb8013606ce004d84ad80136087e004d830c801360c2a004d812080136046e004d81e28013607e6004d802780136009a00bf805f80306037e00c1822080306068a05c88026c23c4009b03a90026c0fcc009b00310026c1854009b03c50026c013c009b049d0026c1864009b011d0026c2374009b05f10026c17dc009b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa98057802a6087200a98221802a606ce00a9830b802a6071600a980d3802a6015600a98054803b6026e00ed80b1803b6086a00ed81f9803b6111a00ed815981e8201d706190075c23c401d704410075c128c01d7061b0075c13ec01d7058f0075c0ea401d700550075c110c01d701770075c0d8c01d707c90075c133401d701cd0075c03b401d7) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xa9827d802a612b600a98478802a6087e00a98009802a606c600a980bb802a600aa00a98020802a60b1e00a981d4802a6084600a98050802a6009a00a9805f802a60876) (ReplayFast.packedGroup 0 0x2a60c36))))))
def a5 : List (Nat × Nat) := [(3,0xafc09300c8044014009), (32,0xe203741800ae04e824c0b8030), (38,0xe203841800ae04e824c0b8030), (80,0x1c406e030013a09302e00c005e02b), (84,0xe2030015c09d04981ac0b8030), (87,0x7101fa0fa07c83c4178093), (95,0x1c407f03801800ae050824c0e205c01800a8038011), (96,0x1d58e060fc05b82000fe07d03d017007603701800bc05401a), (117,0xe203f01b80c004e824c0f4065030817006002a)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa9820a802a60c2a00a9830c802a600aa00a98221802a6023a00a9827f802a60a0600a98280802a611ba00a982f8802a60bee00a98329802a60c0a00a98304802a60f0600a98238802a6087a00a9830e802a60f9200a9826e802a609ae00a9826a802a609a600a98297802a60dce00a98072802a6011a00a98054802ae036a00ab805e802ae0eee00ab837e802ae031e00ab80e2802ae114e00ab8336802ae036200ab80f6802ae072a00ab81bb802ae025600ab81bd802ae070200ab8152802ae086e00ab813d802ae04fa02ca8054c23c4015300130054c0104015308430054c10540153061b0054c13ec015306170054c256c0153043f0054c13d4015308af0054c1414015304d90054c137c015304e10054c0ac4015302af0054c09940153050d0054c16e40153080d0054c1654015300e50054c136c0153051f0054c13bc015303690054c18640153049f0054c0dbc015303630054c02cc015300b10054c1f9c0153035b0054c065c015304350054c21ac015302dd02204023601ca008d830c80236093e008d830a8023603f6008d80fe802360eee008d845f81bf2008301770020c256c008308f10020c10fc0083061b0020c13ec008306190020c185c008304d70020c1354008304d30020c108c008300410046c0dd4011b008d0054c14bc015309590054c037c015300db0054c0384015308930054c1654015303a90054c138c015309050054c084c015302770054c0aa410ed008d80208023611e2008d82118023612b6008d821f80236011a00a981d4802a601b200a98490802a6119204148046c186c011b04fb0046c256c011b08f10046c10fc011b00130046c02bc011b00410046c0dd4011b04230046c05dc011b058f0046c0914011b02130046c16c4011b008d0054c1054015308110054c035c0b29008d8169802360c2e008d827a802360c36008d830c802360a0a008d82708023609ba008d826c8023606e2008d84498023605fa008d8358802360d7a008d8345802360552008d8286802360616008d828880a92008308f10020c108c008306150020c1864008300550020c110c0083011d0020c004c008301770020c0d9c008308dd0020c17c4008305f70020c194c008306050020c18240083095b0020c10fc0083061b0020c13ec008303630020c1f24008306170020c1414008307d10020c140c008305010020c1384008304ff0020c137c008300410046c0dfc011b058f0046c21ac011b03a90046c0d6c011b008d0054c0dbc0153010b0054c04240153009d0054c0abc015304150054c0acc0153088d0054c0fcc015304350054c1cd4015300a10054c10ec015300af0054c1104015301470054c054c01530635032340286006200a1830a802860c3200a1808e802860c2e00a180d1802860baa00a1803e80286019605d68046c186c011b03630046c0104011b037f0046c21ac011b035b0046c23c4011b04fb0046c163c011b03a90046c108c011b00550046c110c011b00130046c185c011b095b0046c10fc011b04f50046c1f24011b06190046c135c011b04d50046c134c011b008d0050c14bc014301a30050c0284015304410054c1474015307970054c1724015303290054c0da4015303450054c0e340153026f0054c10e4015304150054c04ec0153049f03a14028611e200a1802a80286088600a180d1802860c3600a1827d8028606fe00a182c780286075200a1830a802860c3200a1808e8028611ba00a182f8802860bee00a18329802860c0a00a18304802860f9200a1830b802860a0a00a183e8802860a0600a182808028609fe00a1825180286037e00a18368802860dd600a1820a80286096600a18446802860c6a00a1821a80286027200a180a9802860e3600a180de8191a011b061b0046c0d8c011b00410046c0dfc011b086b0046c0d6c011b04fb0046c163c011b08f10046c108c011b06150046c1864011b00550046c110c011b011d0046c004c011b01770046c0d9c011b08dd0046c17c4011b05f70046c194c011b06050046c1824011b04070046c256c011b043f0046c1f24011b05050046c1f44011b05030046c1364011b00af0046c1104011b07670046c128c011b004d0046c0234014301a70050c230c014303850050c1334014300a10054c076c015301e10054c171c015304b30054c18d40153081f0054c182c015306070054c1954015305f90054c17cc0153064d0054c17b4015300a90055c248c01570929020a402a603b200a9830a802a606da00a9824d802a6010e00a98249802a6127200928050c23c4014304410050c1334014306190050c128c014300550050c110c014307c90050c186c014307650050c049c014304150050c22340869008d8478802360752008d81bf802360846008d830a802360c32008d822180236023a008d84ad80236087e008d83e4802360c2e008d8282802360fa2008d8281802360dd6008d8259802360c6a008d840f802360c16008d8303802360caa008d82fc802360be6008d80468028603fe00a180658028603da00a181c080286110e00a18024802860d2e00a181bd8028602d200a1821980286087200a1816a80286069a02ec8046c1364011b08f10046c101c011b064d0046c17b4011b06150046c1864011b04430046c0474011b04230046c1f24011b06170046c1bac011b095b0046c10fc011b04d70046c1354011b04d30046c0314011b076f0046c249c011b04810046c221c011b05950046c1894011b01ed0046c0bdc011b01fd0046c24dc011b069b020a4013611de004d80d480136011a004d80ff814ea008308f10020c108c008306150020c1864008300550020c110c0083011d0020c004c008301770020c2374008305f10020c17dc008306530020c1814008306090020c256c0083043f0020c186c008304fb0020c0d8c008307c90020c0104009b058f0026c0ea4009b00a10026c0134015304390054c02fc0153043b0054c02bc015307670054c03ac015300a90055c230c015708ef0055c06a40157008d0055c07fc0a75) (ReplayFast.packedGroup 3 0x73808e801ce09fe00738281801ce0a020073846e801ce0be2007382fb801ce0ca600738302801ce0c12007383c1801ce0a0a0073821e801ce0c3a007383e4801ce0e46007383e8801ce03e200738299801ce0442007380b2801ce00e600bf831a802fe0dee00bf8323802fe0dfa00bf8267824fa015706150055c1864015708f10055c110c0157011d0055c1f240157073b0055c06f4044100a98270802a60c3600a9827d802a609b600a9830b802a612b600a98478802a6087e00a9827a802a6008200a98457802a60a0a00a9826c802a6002600a9826f802a6056200a98157802a604ca00a98286802a60a3e00a98277802a606d200a982dc802a6101a00a982ca802a6070a00a981b7802a61086))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5f70039c194c00e706050039c182400e707830039c141400e7043d0039c187400e706170039c256c00e7043f0039c13d400e701fd0039c03fc00e701170039c076c00e705c70039c02ac00e70073005fc0e54017f01bb005fc0c64017f0941005fc0d34017f084f021c401ce015600738478801ce08820073830a801ce09360073830c801ce0886) (ReplayFast.packedGroup 1 0x39c186400e708f10039c1d9c00e704410039c127c00e706150039c110c00e7011d0039c13fc00e705030039c140400e708dd0039c17c400e7))))
def a6 : List (Nat × Nat) := [(32,0x1c406002b813a093), (38,0x1fc08003f81e80ce03e01b80c005e02a), (57,0x71025a0fe07e03d01e20e806002bc12606401800b4054029), (70,0xeac7030e205fc15007103200b4052024), (80,0xe202b80fe07102680c005e02000f806802200c), (84,0x1c4078030013a093), (85,0xe205f81fc0c0057824c0f4057)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5c70034c12d400d306710034401ce11e200738009801ce0c2e00738278801ce0e4a0073830d801ce09f60073835f801ce06ce00738123801ce046a0073811f801ce048600738013801ce0082007381a7801ce0f860073830a801ce0936007381b6801ce12b6007383e4801ce0e460073830c801ce06be00738039802a607da00a981fd802a607e200a981f7802a6077a00a98200802a6010e00a9824f802a6013a00a98248802a6001a00a98044802a60e0200a98049802a6009a00a9804b802a6017a00a98069802a601fa00a98393802a60aea00a98058802a610de00a98493802a601ee00a9833c802a606fa00a981ca802a6033600a9818b802a60a3a05bc8039c23c400e700130039c185c00e704f10039c1c9400e7061b0039c13ec00e706bf0039c0d9c00e702470039c08d400e7023f0039c090c00e700270039c010400e7034f0039c1f0c00e706150039c126c00e7036d0039c01cc015303810054c058c015304310054c1084015303d10054c2434015300870054c1f04015304910054c0034015308eb02d7401ce11e200738009801ce0c2e00738278801ce0e4a0073830d801ce09f60073835f801ce06ce00738123801ce046a0073811f801ce048600738013801ce0082007381a7801ce0f860073830a801ce0936007381c8801ce0f920073830c801ce0a0a007383e8801ce0a060073826b801ce09aa00738269801ce09b200738039802a6006200a98016802a6005200a98413802a6080a00a981e1802a6086200a9824f802a6001a00a98044802a600aa00a982f2802a60ad200a98084802a60c6a00a9840f802a60c1600a98303802a60c0200a9832c802a60be600a98326802a60bda00a98312802a6090e00a9834d802a6016e005a8044c23c4011306190044c0e5c011301bf0044c02bc0b790073830c801ce0c2a0073803a801ce01a200738039802260782008981e180226013a07b68039c01d400e7009b0039c01fc00e706150039c126c00e7036d0039c23c400e707c90039c186400e706170039c003400e707bf0039c1b6c00e706c50039c0df400e700870039c0e2400e704310039c1f6400e700550039c06fc129d0041830a8010609360041830b8010609e2004183928010612b600418478801060f920041830c801060a06004182808010609fe0041826c80106081a004182168010610b60041822b8010607fa004181e680106076e0041808c80106010e0041849d80106006200418027801060f0600418304801060c0a004182ff801060bf2004182f9801060c9a004182f680106124a0041820e80106052a004183e1801060fde004183bf8010608d6004182df80106037e004180b18010600aa00748013c004c004f07250013c23c4004f06170013c13c4004f061b0013c13ec004f06bf0013c090c004f023f0013c08d4004f02470013c0d9c004f03910013c256c004f07c90013c1864004f06150013c140c004f05010013c135c004f04d50013c134c004f04ff0013c1364004f08f30013c0a34004f094f0013c0ae4004f034f0013c0cfc004f040d0013c216c004f04570013c0ff4004f03cd0013c0edc004f046b0013c24ec004f011b0013c058c004f004f0013c1274004f01bf0013c1e0c004f06090013c1814004f05ff0013c17e4004f05f30013c1934004f05ed0013c0104004f036d0013c009c00e700550039c179400e700750039c1f3c00e700650039c0d7400e7002d0039c114400e706250039c0c0c00e707010039c0dac0b95005581b680156093a0055803f801560136005580fc801560db600558079814ca008303730020c0e440083095b0020c186c008306170020c135c008304d50020c134c008305950020c21c4008307f30020c093c0083082b0020c1da4008303010020c2404008308290020c16dc008303590020c0824008302cf02cc4009e09fe002782818009e0a02002784ad8009e00260027830b8009e09e2002783928009e11e20027830d8009e09f6002781468009e0572002781a78009e10b60027849d8009e0f060027830a8009e0d7e0027811f8009e079a0027811a8009e07fa002780278009e067e002782358009e048e0027822b8009e02c60027830c8009e0236002781218009e076e002784798009e06ce002781b18009e01c6002780068009e083a002784218009e04c2002782d98009e10f60027828b8009e06ba002781398009e00ea002781ad8009e044e0027803e8009e11220027809b8012a0027061b0009c13ec0027095b0009c23c4002706170009c1414002705030009c1384002704d70009c137c002704d90009c10fc002704f50009c05dc002700130013c0104004f02b10013c22bc004f08430013c0abc004f04150013c0994004f050d0013c1674004f05b90013c16ec004f080d0013c1654004f00a90013c02bc004f0027002ac0dd400ab00e3002ac0ea400ab058f002ac091400ab0213002ac16c400ab0379002ac0b4c00ab068b002ac0b2400ab030303404009e00aa0027830c8009e0152002784788009e0c360027827d8009e12b60027821f8009e0026002780578009e0ece002782208009e0c2a0027830b8009e09ea002780208009e115e002782828009e09b20027826f8009e09c2002781588009e055e002781328009e0a1a002782dc8009e101a002782ca8009e09360027826d8009e0a3e002782778009e06d2002781c28009e10860027820a8009e093e002781b78009e08860027808e8009e02ee0027827f8009e0a06002782808009e11ba002782f88009e0bee002783298009e0c0a002783048009e0f060027821e8009e0c3a002782038009e06c6002783918009e06be002780398009e0166002780588009e0fce002781ad8009e1282002784358009e0376002780448009e06fe002781158009e08720027805f8009e03f6002781008009e0406002781028009e01260027807b8009e10ae002780b08009e08e6002780218009e08f6002783378009a017f0615005fc1864017f011d005fc1f24017f0533005fc058c0441) (ReplayFast.packedGroup 3 0x69835f801a606ce00698123801a6046a0069811f801a6048600698013801a60082006981a7801a60f86006983e4801a60c2a0069807a801a60b5a00698034802a6077a00a981e8802a6078600a980448246200d300130034c1c9400d308f10034c185c00d304f10034c186c00d304fb0034c1afc00d3023f0034c08d400d303670034c091c00d302430034c009c00d300410034c0d3c00d307c30034c185400d305ad0034c124400d306190034c127c00d300f10034c03d400d3036d0034c0d8c00d307c90034c0d7c00d304df0034c003400d3004f0034c014400d306d70034c0fb400d303f10034c100400d301fb0034c02f400d301150034c027400d300890034c07bc00d3069b0034c21bc00d3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x61b0054c13ec015306bf0054c0d9c015302470054c08d40153023f0054c090c015300270054c01040153034f0054c1f0c015306150054c126c0153036d0054c105c015303f70054c0f24015304270054c12440153000d0054c021c015307c10054c00c40153082d02d7401a611e200698009801a60c2e00698278801a60e4a0069830d801a609f6) (ReplayFast.packedGroup 0 0x54c23c4015300130054c185c015304f10054c1c940153))))
def a7 : List (Nat × Nat) := [(9,0xe2030013a093), (19,0x1c407882bc13a093), (32,0x1c407c03c41c00c1057027813009304800c0052020), (42,0x47c16e09804001fc0f405e01f00dc060029010006402c011), (52,0x3880fe078827412603e01800a402e011), (57,0x7101fc0f104e824c0c203e01800a402c011), (68,0x7101f20f105e024c0fe07b), (84,0x1c407f03c413a09303000c0052011)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xeb81b3803ae112600eb8034803ae00e600eb83e4803ae0a0a00eb8281803ae0a0200eb8270803ae09ba00eb826c803ae0a1a00eb82d9803ae061600eb83c2803ae054a00eb8134803ae0ae600eb828a803ae0f6a00eb8075803b6076200ed81d3803b6077600ed81dc803b602c600ed844e803b605c600ed83a680eba01d7061b0075c0d8c01d706170075c004c01d704f10075c1c9401d708f10075c13ec01d702b90075c16cc01d707850075c09a401d7086b0075c0dfc01d7036f0075c224c01d705050075c136401d7050d0075c1ef401d703930075c036c01d7082f0075c0d9c01d700690075c009c01d707c90075c186401d700e10075c200401d704270075c10c401d704290075c10bc01d705ff0075c058c01d701bf0075c04ec01d706050075c06740aa100e1830b80386002600e18278803860e4a00e18478803860c3600e1827d80386057200e181ba8038601b600e1841780386047e00e182ca80386004e00e1830c803860c2a00e183e080386006200e181e48038607a200e181e580386079e00e183db8038602c600e180df8038603fe05d0806dc0d440a9900d780348035e00e600d7830b8035e002600d782788035e0e4a00d7830d8035e09f600d781b18035e12b600d784788035e09b600d7826f8035e07fa00d784978035e01ae00db84ab8036e048e00db82a68036e045200db81a08036e04d200db82d981e1201af04ff006bc140c01af0501006bc256c01af085b006bc24ec01af0783006bc182401af0605006bc17fc01af05f9006bc17cc01af0595006bc10b401af0027006bc117401af00df006bc185401af0087006bc126c01af0013006bc186c01af04fb006bc0d8c01af08dd006bc17c401af05f7006bc17f401af0603006bc11bc01af0711006bc20bc01af0457006bc0d9c01af023f006bc090c01af0943006bc0f3401af013b006bc00c401af000d006bc1b0c01af08fd006bc1f7c01af0095038c401a606e200698013801a60c2e00698009801a609e200698392801a60c360069827d801a612b600698478801a60f920069830c801a609fe00698281801a60a020069846e801a60be2006982fb801a60bfa00698301801a608de00698388801a609c20069826d801a6122e0069836a801a609c6006982e6801a609de006981c9801a6008200698216801a610b60069822b801a6076e0069822e801a608d2006982d2801a601c200698251801a6070a0069836c801a60fbe006982ee8113a008304e10020c186c008304fb0020c136c008306170020c004c008304f10020c138c008304ef0020c1c94008308f10020c0a3c008302b90020c0dc4008308930020c0c3410ed0027830b8009e0026002782788009e0e4a0027830d8009e09f6002784ad8009e11e2002783e48009e0c320027830a8009e09fe002782818009e0a020027846e8009e0be2002782fb8009e0bfa002783018009e08de002783888009e0c1a002781c88009e0d7e002781b38009e048e0027811a8009e047e002781218009e004e00418039801060082006981ba801a60efe0069815c801a6129e006981a7801a6067e00698216801a610b60069822b801a607fa006981e6801a6076e00698235801a600620069824e801a6009e0069806e801a601b2006980b1801a6037e0069803a801a60b2a0069820e801a601f6006980fc801a60efa00698271801a60da6006980f6801a60fca006980d3818ea008300130020c1c94008308f10020c185c008304f10020c186c008304fb0020c1afc008302350020c009c008300730020c090c0083023f0020c091c008303670020c256c008307c90020c1864008306150020c1384008304db0020c010400d302950034c1f0c00d307ef0034c1dfc00d3034f0034c11ac00d305bf0034c01a401af042d006bc115c01af03fd006bc0f3401af03b7006bc058c01af01bf006bc165401af0031006bc013c01af04e3006bc1a3c01af0075006bc13bc01af044f006bc075c01af03930093401060026004183928010611e20041830b8010609e20041830d8010609f60041835f80106046a004180138010600e60041812180106047e004181238010606ce004181c88010612b6004183e4801060c320041830a80106008200d7814c8035e0efe00d7815c8035e129e00d781a78035e067e00d782518035e085a00d7822b8035e07fa00d781e68035e076e00d7820e8035e08d600d783d08035e006200d7804e8035e009e00d780b18035e037e00d781c58035e00ea00d780268035e10be00d7805d824a2008300130020c1c94008308f10020c185c008304f10020c186c008304fb0020c1afc008302350020c090c008300270020c02a40083023f0020c091c008303670020c140c008305010020c165400830041006bc01a401af034f006bc0e6c01af0895006bc0c2401af0851006bc0bfc01af08e5006bc0cc401af0587006bc145401af0683006bc1ec401af068903d7402a609ae00a9826a802a606ba02188034c23c400d300130034c185c00d304f10034c1c9400d3061b0034c13ec00d306bf0034c0d9c00d302470034c08d400d3023f0034c090c00d300270034c010400d3034f0034c1f0c00d306150034c126c00d3036d0034c01cc00d307c90034c186400d300bf0034c182c00d306070034c180400d305fb0034c17d400d304d70034c135400d3035f0034c134c00d304d90034c01a4015303b10054c0e9c015303a50054c0e840153039d0054c0e8c015303b50054c0eec015300870054c02740153049f0054c013c015307010054c058c015300890054c02a401af0003006bc193c01af05ef006bc18b401af0037006bc01940d5500bf8282802fe0fa200bf8281802fe103e00bf8432802fe094e06348054c013c015304910054c127c015300870054c126c0153036d0054c1b5c015300970054c026c015301fb0054c02f4015301150054c016c015305690054c01d40153073b0054c215c015300390379401ce0c320073830a801ce02360073808c80fc200d300a90034c01a400e5) (ReplayFast.packedGroup 3 0x737007dc182401f70569007dc04f401f70635032340386004e00e18039803860b2a00e18009803860c3600e1827d8038611e200e18392803860c2e00e182788038601b600e1841780386047e00e181218038601da00e1815c8038606ea00e181b3803860c2a00e1824d803860c3200e18043803860f8200e180188038601c200fb8498803ee0f5200fb81e5803ee079e00fb8084803ee02c600fb803b803ee03f205d08076c185401db049b0076c1f2401db07230076c0ecc01db03a70076c0e7401db03bb0076c021c01db004f0076c068c0d5d00eb830b803ae002600eb8278803ae0e4a00eb8478803ae0c3600eb827d803ae057200eb81ba803ae01ae00eb806d803ae105e00eb8121803ae0152))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6150070c141401c307d10070c140c01c305010070c138401c304dd0070c13fc01c300eb0070c142c01c302630070c159401c307850070c0a9401c303970070c0e5401c300ed0070c038401f70801007dc109c01f703c3007dc10c401f70429007dc10bc01f705ff007dc013c01f70163007dc04ec01f704a3007dc181401f70055007dc14e401f7) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x61b0070c13ec01c302b90070c0dd401c300d70070c036c01c3082f0070c090c01c3023f0070c0d9c01c300690070c165401c300730070c009c01c307c90070c186401c3) (ReplayFast.packedGroup 0 0x70c185c01c300130070c13c401c307250070c23c401c3))))))
def a8 : List (Nat × Nat) := [(19,0xe203c413a093), (32,0x3880f905682a413a093), (52,0x3880ae05682a413a093), (57,0x1c4057027812603f), (84,0xae04f024c12008f), (95,0xd62093), (107,0xe203f01f00ae056827813a093), (109,0x7c83841820be05d82e013a040), (112,0x38810007f03f015c0ad04f027412601f)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd782048035e019200d7816e8035e01aa092c8034c00dc00d300270034c004c00d303630034c256c00d308f10034c1f2400d3061b0034c185400d305030034c140400d304ff0034c136400d3040d0034c10b400d3085b0034c0ff400d308490034c117400d3041d0034c0edc00d309550034c24ec00d303670034c091c00d3023f0034c1c7c00d300310034c1e0c00d303cd0034c182400d3004f0034c181400d305ff0034c17e400d305f30034c193400d305ed0034c01a401af074b006bc23f401af00170003401a609fe00698281801a60a02006984ad801a610b60069849d801a60f0600698304801a60c0a006982ff801a60bf2006982f9801a607fa00698216801a600620069830c801a6013a0069824f801a600e60069803e801a6016a00698065801a600ea0069837c801a60d4e006980b1821fa006f0073001bc009c006f0013001bc1c94006f061b001bc13ec006f095b001bc185c006f0069001bc1654006f0037006bc16ac01af08d3006bc00e401af042d006bc117401af0457006bc037c01af008f006bc242c01af046b006bc068c01af03fd006bc009c01af095b006bc117401af03b7006bc04ec01af042d006bc037c01af0615006bc021c01af0617006bc004c01af04f1006bc137401af04df006bc021401af0031006bc1b0c01af00c3006bc0f3401af00cb03814023e04860840801cc13c400730505001cc136400730347001cc224c0073051d001cc1ef40a190037830a800de00d2003782ca800de093600378039800de004e0037830b800de002600378278800de0e4a0037830d800de09f600378478800de017e00378305800de0c0e00378300800de0bf6003782fa800de09ae0037826a800de09a60037826c800de01ae0037806d800de105e003781b3800de047e00378121800de011e0037815b800de067a00378070800de01ba003784a4800de0766003781d3800de073a003781d1800de07760037806f800de010e00378027800de0c9e003780b1800de034600378380800de0bde003783e9800de00720037801b818b201bb0027006ec01a401bb061b006ec23c401bb0013006ec1c9401bb0617006ec13c401bb00d7006ec036c01bb04fb006ec20bc01bb0367006ec08fc01bb0243006ec023c01bb033d006ec038401bb0595006ec01cc01bb07c9006ec186401bb0615006ec141401bb07d1006ec140c01bb0501006ec13fc01bb00dd0075c200401d704270075c0f0c01d704310075c10a401d7042f0075c17fc01d7004f0075c058c01d701bf0075c03a401d7013b0075c128c01d706050075c015401d705d90075c1cdc01d706090075c15a401d704250075c18d401d7088d0075c191c01d7037f0075c20c401d7020502c140376002600dd830d8037609f600dd841780376047e00dd81b3803760b2a00dd8013803760f9200dd830c803760c2a00dd804380376006200dd806e803ae01d600ed81e4803b607a200ed81e5803b6079e00ed80b1803b6034600ed8374803b603fe00c28075c165401d700dd0075c00c401d706150075c021c01d7049b0075c185c01d700130075c13c401d707250075c186c01d704fb0075c138401d704dd0075c013c01d709150075c0e5401d702a50075c159401d7050b0075c16cc01d707850075c0dbc01d707b70075c033401d700d3036d403860c2a00e182ca80386093600e18039803860f9200e1830c80386017e00e18305803860c0e00e18300803860bf600e182fa803860a0a00e18281803860a0200e1827f8038609b200e181f68038607f600e181fb8038607e200e1843c80386074200e181fc80386077a00e183288038607fe00e18200803860c3a00e18043803860be600e1806e80386027600e182f680386094600e180df803860bf200e18354803860bfe00e18070803ae0c0a00eb83c181822011f00130047c186c011f04fb0047c23c4011f07250047c185c011f04f10047c035c011f00db0047c20bc011f02430047c08fc011f03670047c1854011f00690047c1654011f049b0047c01cc011f00270047c1f24011f00bf0047c182c011f06070047c1804011f05fb0047c17d4011f05050047c140c011f05010047c13fc011f04d90047c0ae4011f03750047c023c01d703ed0075c0fec01d703f70075c0fc401d708790075c0e8401d703f90075c0ef401d706510075c0ffc01d7061d0075c021c01d705f30075c04ec01d705ed0075c17e401d705ff0075c181401d706090075c1e0c01d700e10075c1c6401d701890075c064401d701b300d6403860c2a00e182ca80386010e00e1824d803860f9200e1826b8038609aa00e18269803860e1a00e1836180386005e00e18015803860c4a00e1841980386036600e1806980386035e00e1846680386030e06fc8047c185c011f00130047c13c4011f07250047c23c4011f061b0047c13ec011f02b90047c0dd4011f00d70047c036c011f082f0047c090c011f023f0047c0d9c011f08930047c1854011f00690047c1654011f049b0047c01cc011f00270047c256c011f07c90047c140c011f05010047c0384011f039b0047c2254011f03090047c157c011f008f0075c1ec401d7036b0075c15cc01d703310075c0e4c01d703870075c167c01d7037d0075c0e0401d706830075c0e5c01d706890075c03ac01db03b30076c0e9c01db039d0076c0e8c01db03b90076c20d401db004f0076c1c0401db017b0076c05fc01db01e30076c1cc401db00750076c251c01db00030430403ae002600eb830d803ae09f600eb8478803ae0e4a00eb830b803ae09e200eb806b803ae01b600eb8417803ae047e00eb81b3803ae00d200eb82ca803ae00e600eb8013803ae0f9200eb830c803ae0c2a00eb8075803b6006200ed83df803b6079200ed81e5803b6079e00ed809d803b6094600ed82ec803b60ae200ed81e3803b606fe088c8075c01a401d705950075c0d8c01d706190075c185401d700bf0075c200401d703c30075c10bc01d705ff0075c003401d704a30075c181401d707310075c074c1115) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x4f10000c01a4000300db0000c1f240003071f0000c04ec000300310000c0214000300370000c01cc000303630000c1864000300bf0000c182c000306070000c1804000305fb0000c0d7c0003074b0000c23f40003035b0000c11cc00030001000cc21ac0033037f000cc006401bb05f3006ec195c01bb05f9006ec127c01bb0025006ec005c01bb05ff006ec181401bb0609006ec18bc01bb02dd006ec035c01bb00d1006ec061401bb00d5006ec077401bb0075006ec01ec01bb016f006ec160c01bb0159006ec211c01bb013f006ec119401bb040f033b4035e09fe00d782818035e0a0200d783c18035e127600d7830c8035e013a00d782828035e0e9200d783538035e019200d780628035e118600d781b58035e034600d7825c8035e112a00d783098187a0033061b000cc0d8c0033035b000cc21ac0033037f000cc000400330473000cc1f240033071f000cc04ec00330031000cc021400330037000cc01cc00330619000cc1854003300bf000cc1414003304d9000cc035c00330403000cc106c00330875000cc19340033061d000cc17e4003305ed000cc17fc00330007000cc181400330019006ec1dcc01bb0609006ec18bc01bb00d1006ec05fc01bb01d7006ec0b7401bb06a7006ec24ac01bb0583006ec107c01bb0191006ec128c109d00d7826b8035e09aa00d782698035e09b200d7804e8035e004a00d7800b8035e0c4a00d782f68035e0c9a00d782458035e097600d782468035e097a) (ReplayFast.packedGroup 0 0xc18540003004f0000c186c000308f10000c004c000307250000c185c0003))))
def a9 : List (Nat × Nat) := [(0,0x1c408802b813c09d04982400e2030017807c032011), (27,0x3880ae056827813a093), (28,0xfd07c83a81820be05e02dc15a093), (52,0x7101f00ae04f0274126090), (71,0x1820bc0568274126091), (107,0x357871025c0f9057024c0e203e01800bc05a00e)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4183f08010612ae0041830d8010609f60041815c8010600020041801b80106004e004184ad801060f920041830c801060a0a00418281801060a020041826d8010609fe004181fe8010607f60041843c8010607f2004181d08010607ee004181a380106067a0041830e801060be60041809d8010607fe00418200801060bf200418251801060bfe00418302801060c12004183c18010608e20041802080126009200cb81f78032e01ce00cb80cb8032e00d200cb83d58032e0a3e00cb83738032e0ab600cb81b481d0a00d302650034c1e640ec50049800080126002600498392801260c360049827d801260c2e0049813080126108a004983cc81d8a008306150020c23c4008300130020c1c94008306170020c13c4008307e10020c186c008304fb0020c0aec0083023f0020c0ef40083049d0020c0004008300370020c0e84008300270020c0fe40083095b0020c0ff4008303670020c135c008304d50020c0d74008305990020c0124008303710020c0984008308450020c010400d307450034c1e3400d305950034c0dac00d302750034c03a400d3000d0034c0da40b5d0049847880126002600498392801260c2e00498278801260fc20049830d8012609f60049815c8012612b6004981fe80126068e004981ff801260c320049819e801260802004980df801260c2a0049808e8012609460049800080126006e004981d08012612ae004981fb80126004e004981fc801260276004982828012607f60049830e801260576004981b3801260f92004981f78012601ce004980cb801260092006980f9801a6016a006980e8801a60dfe00698056801a6092e0806801bc0a2c006f0243015d400060c2e000180098000609e200018392800060c360001827d8000606c6000184788000609ba0001826d8000609be00018000800de06ca003783f0800de046a00378114800de107e0037810f808ba000300270000c185c000300130000c13c4000307250000c186c000304fb0000c0d8c0003095b0000c23c4000304ff0000c140c000305010000c2374000305f10000c17dc000305fd0000c180c0003046f0000c1c44000304db0000c137c000300730000c00dc000300010034c090c00d306d50034c0aec00d302290034c165400d303750034c0d6c00d300690065c216c0197045d0065c1074019709070065c11a40197042d0065c18640197049f0065c18540197049b0065c021c0197009d0065c1acc019706cd0065c06240fbd00698009801a611e20069830d801a609f60069830b801a609e200698392801a60d7200698121801a601b6006981a3820ba000300370000c01cc000300270000c1f24000300690000c0004019703f10065c0e84019703f90065c0fbc019700d90065c032c01a300d1006ac0ffc01ab06d10200400060c360001800980006006e000180188000611e200018392800060c2e000182788000600d20001806d8000600e6000180138000609f6000183e4800060c320001830a800060a0a0001800080356085600d5840080356082600d5821380356078600d581d380356085200d5830e803560bfe00d5824f80356121200d58073803560c0a00d580658035601a200d5830480356085e00d583d080356086200d580df80356032e00d581c58035602c600d5800c80356021200d582f2803560e6a00d580eb8213a00330197000cc1864003301bf000cc13fc00330503000cc140400330783000cc127c003307c9000cc185400330505000cc1b7c0033073b000cc1fec0033084f000cc1bf4003301db037c40006006e00018013800060c2e000180098000609e200018392800060c360001827d8000611e2000180008006606ea001984aa80aea000300690000c00dc000300730000c009c000300cb0000c0344000300d50000c000400330019006bc117c01af00d7023040006006e000180138000600020418806bc186401af01bf006bc128c01af0027006bc01cc01af0037006bc01a401af00cb006bc034401af00d5006bc004c01af0725006bc186c01af04fb006bc1e8401af038b006bc1f2401af0615006bc13fc01af0503006bc140401af08dd006bc17c401af05f7006bc17f401af0603006bc11bc01af0711006bc027401af0019006bc013401af0863006bc1dec01af0929006bc076c0ec900d583e480356074a00d581d980356077200d5836880eea01a300270068c185c01a300130068c13c401a307250068c186c01a304fb0068c23c401a3033d0068c1eec01a3029f015c4032e004e00cb830b8032e002600cb82788032e0e4a00cb830d8032e09f600cb84788032e09c200cb826e8032e073200cb81a38032e0a3a00cb83cb8032e057200cb814f8032e04ae00cb84708032e0f1202a48000c186c000300130000c00dc000300310000c0f040003000101d2400c609be0031811f800c60d920031842581de200330001000cc00c40033061b000cc23c400330013000cc1c9400330617000cc13c400330069000cc036c003307c9000cc1c7c00330085000cc00dc00330073000cc0d8c00330619000cc1854003300bf000cc182c00330607000cc1804003305fb000cc17d4003304dd000cc135c003304d5000cc134c003304df000cc13640033049f000cc02740033079f000cc0064019700d10065c032c01ab00d5006bc077401af074b006bc1c0c01af069b006bc0d6c01af0017006bc0efc01af03c7006bc21ac01af064f006bc0b7401af063f006bc0f3c01af0625006bc211c10d90019830c80066013a00198009800660c360019806b80066019200198062800661102001981b58006603460019842580066112a0019811f80f42000300310000c186c000308f10000c004c000307250000c185c000304f10000c01a4000300db0000c1f240003071f0000c0214000300370000c01cc000306190000c18540003004f0000c00040033007d000cc02d4003300cb000cc01d40033007b000cc1a9c00330163000cc0424003300c9000cc240c0033036b000cc225400330859000cc1b3c0841) (ReplayFast.packedGroup 3 0x61b0024c13ec009308f10024c1c94009306170024c13c4009302bb0024c08fc009303670024c255c009300010024c00dc009300cb0024c012401a303cf0068c0034126500cb822d8032e07a200cb809d8032e001a00448024c065c009306190024c127c009300b30024c076c009301fd0024c18540093011b0024c009c009303630024c1f24009308dd0024c17c4009305f70024c17f4009306030024c11bc009305050024c140c009305010024c0d7c009304ff0024c06fc009308030024c1b840093073b0024c072c009304cb0024c133c009300670024c1874009306310024c1bc4009306450024c04ec009306330024c1d0c0093019f037e4010611e200418009801060e4a0041830b8010609e2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x49811f8012606ce004983f08012612ae0049800080126006e004983e48012606be004983bb80126009200d181d880346074600d181da80346073a00d181dc80346077600d180b180346009e00d183a380346032e00d180df803460ad200d180cf803460eb200d1839d819ea009306190024c127c009300b30024c02d4009300410024c004c0093) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4980ed80126017a004980fe801260176004982ca801260c2a0049802080126023600498009801260c360049827d8012611e200498392801260c2e00498278801260576) (ReplayFast.packedGroup 0 0x1260c320049824f801260166))))))
def a10 : List (Nat × Nat) := [(0,0xe202b813a093), (12,0x3ab1abc3880fe078024c0fe07d03881a80c203e01800b405401f), (24,0x3041760ac04e8264126090), (27,0x6082f81780b80578274122040), (32,0x3880b004e824c03c00c), (36,0xe203f81f80b005602a013a093038819009803001680a804800c), (52,0x7582f81780bb05802bc12608e), (101,0x11007f038013009304801f80e2030014808002200c)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x37006bc0dcc01af095b006bc24f401af033d006bc165401af0457006bc11a401af0491006bc1d2c01af0197006bc02d40159004b84788012e0026004b84ab8012e0c2e004b82788012e0e4a004b830d8012e09f6004b815c8012e0002004b801b8012e06e6004b80138012e12b6004b830c8012e06b6004b80208012e01ae004b81ae8012e009600df806f80386127a00e1819e80386066e00e182ca8038608ba00e1820e80386076e00e1822b8038608d200e1806880386092200e1824f803860e9600e180cb80386016a00ac806fc012c01bf00d7006fc0d7401bf0619006fc185401bf035b006fc010401bf011b006fc004c01bf061b006fc13ec01bf08f1006fc1c9401bf0617006fc13c401bf02bb006fc08fc01bf0367006fc1f8401bf0957006fc0ae401bf0001006fc00dc01bf0027006fc256c01bf00df0070c0d1c01c3045d0070c107401c303b70070c115c01c303cd0070c11ac01c300e70070c1d2c01c3004f0070c058c01c3007d003a4037e11e200df830d8037e09f600df80098037e0e4a00df830b8037e09e200df80008037e006e00df80258037e0ef200df81bc8037e09aa00df83f08037e09ae00df806b8037e0b3200df810e8037e06ba00df81ad8037e008200df815d8037e047e00df81b38037e12ae00df815c8037e06e600df80138037e0f9200df830a8037e09c200df826d8037e06ae00df80248037e0a1200df81328037e0f0a00df81408037e072e00df81b58037e049e00df82ca8037e0b4200df824d8037e01a200df82778037e072600df806e8037e083200df81d98037e079600df82488037a01bb0615006ec165401bb049b006ec186401bb011b006ec037401c300e10071c105c01c705ad0071c108401c7074b0071c058c01c7007d003a403860b2a00e1824f80386092200e1806f80386079200e181e7803860e9600e180e88154a01bb03a5006ec0ec401bb03b9006ec127c01bb0553006ec124401bb0197006ec076c0159004b80008012e09aa004b84788012e0026004b83928012e0c2e004b82788012e0fc2004b830d8012e09f6004b801b8012e09ae004b806b8012e0b32004b810e8012e06ba004b81ad8012e0082004b815d8012e047e004b81b38012e12ae004b81b98012e004e004b83e48012e0c32004b81b88012e1086004b81308012e11ee004b81088012e072e004b81408012e049e004b82ca8012e01b2004b83fe8012e01ba004b80258038601d200e181d880386077200e181dd80386075a00e182518038602c605d88025c117c009704530025c0ecc009703cb0025c11840097044d0025c04dc0097000d0025c058c0097014f0025c012c01c3017900b9403760c3600dd827d80376000200dd81308037606e200dd8009803760e4a00dd830b8037609e200dd84218037611ee00dd806c803760f1a00dd813a8037606d200dd83fe803760c2a00dd81b98037609aa00dd8478803760fc200dd801b8037609ae00dd806b803760b3200dd810e80376050200dd8127803760b2a00dd824d8037606d600dd81cb80376042200dd81ae8037606b600dd802080376057600dd811f8037606ce00dd84ab80376004e00dd806e80386076600e181e580386001a05ae806ec185401bb0595006ec126c01bb07c9006ec186401bb00dd0070c037c01c303b10070c0ee401c303bb0070c0eb401c304a30070c058c0bb100df8006816ba01bb07c9006ec186401bb03c9006ec0f3c01bb03d1006ec0f1c01bb04a3006ec058c0bb100d981b88036606e600d98450816ca01af0617006bc004c01af04f1006bc1c9401af08f1006bc186c01af04fb006bc0ae401af0001006bc01a401af00d7006cc0dc401b30843006cc098401b308f7006cc15bc0b6500d7830d8035e09f600d780098035e0e4a00d780008035e00d200d781ad8035e008200d784788035e0c2e00d782788035e057600d7811f8035e06ce00d784ab8035e006e00d781b98035e004e00d784ad8035e0c2a00d782818035e0a0200d7827f8035e0ef200d781bc8035e009200d7842d8035e08ba00d7820e8035e076e00d7822b8035e079a00d7849d8035e01ce00d7809d8035e009e00d783c18035e0c1200d783028035e0bfe00d782fc8035e0be600d7806a8035e0b2a00d783f98035e049e00d7849e8035e0cfe00d78287816da01ab0615006ac127401ab036d006ac003401ab0045006ac017401ab0095006ac02d401ab06db006ac016c01ab0487047d401260c2e004980098012609e2004983928012611e20049830d8012609f60049815c8012600020049801b80126004e004982828012609b20049845780126068e0049819e801260a1a004982d9801260b7200498476801260b2a004980248034601a200d580718035601ca03b28068c0e9401a300e9020c401260c2e004980098012609e2004983928012611e20049830d8012609f60049815c80126068e0049819e801260b6600498000801260a0a0049826c80126115e00498286801260b7200498476801260b2a0049826d801260a3e004982ad8012606d2004983c28012606de004981c2801260c320049830a8012600820049808d8012605760049811f8012606ce004983f08012612ae0049801b80126004e004983e4801260fa200498281801260a020049827f80126009200d1843a80346115200d1820b80346078200d181d280346083200d182d680346084200d182fc80346094600d180df80346027600d180b180346001a00d182ff803460e6e00d1802a80346008a00d18302803460e7200d180f9803460c1200d1831a803460e7606468024c1854009305950024c126c009306190024c01040093011b0024c004c0093061b0024c13ec009308f10024c1c94009306170024c13c4009302bb0024c08fc009303670024c255c009300010024c00dc009300270024c1f240093049f0024c02cc009300b70024c07f4009300bd0024c012401a3045f0068c114c01a303b30068c0f2c01a304610068c06fc01a301630068c013c01a306db0068c03cc03dd) (ReplayFast.packedGroup 3 0x595006ec0dbc01bb05cb006ec124401bb000d006ec14f401bb036b006ec02f40dad00d780738035e008200d7830d8035e06c600d780258035e10d600d784788035e002600d784ab8035e0b6200d781bc8035e09f600d783928035e0c2e00d782788035e057600d7811f8035e06ce00d783f08035e057200d780008035e006e00d781b98035e004e00d783e48035e09c200d7826d8035e01ae00dd81ab80376009200dd82848037604ca00dd83cc803760f0a00dd814080376072e00dd81b580376049e00dd806e8037e0b4200df81c9813ba01af00e7006bc186401af049f006bc010401af08f1006bc004c01af0957006bc185c01af04f1006bc1c9401af061b006bc13ec01af02b9006bc000401af))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8f1006bc004c01af0957006bc16c401af0379006bc13ec01af0725006bc185c01af04f1006bc0aec01af023f006bc0ae401af0001006bc0dcc01af0027006bc256c01af07c9006bc186401af0615006bc127c01af00e7006bc035c01bb035d006ec00cc01bb0069006ec012401bb03cd006ec0d5c01bb0451006ec24f401bb056f006ec0c1401bb) (ReplayFast.packedGroup 0 0x6bc010401af061b006bc0d8c01af004b006bc21ac01af))))
def a11 : List (Nat × Nat) := [(36,0x1c407c83a81600ac04e824c09800c), (37,0x1c4058027412608d), (104,0x1e00ac0498240062029), (106,0xba01c404c024c12005001800b405202000c805802200c), (107,0x3880fc05802b013a09303880b402200c), (108,0x7e03ec1d40be05e02e016e0b005782b4154093)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3570070c16cc01c307ab0070c16e401c308ed0070c165401c3049b0070c038401c704030071c195c01c704170071c0f0401c705ad0071c108401c7064d0071c058c01c705ed0071c05cc01c706250071c05ec01c70487002d4038601ba00e183e480386004e00e1847880386002600e184ab803860c2e00e18278803860e4a00e1830d8038609f600e1815c8038601ae00e181ae80386008200e1801e80386006600e1801d8038601be00e181ab80386000200e18034803860b6600e183d5803860b7200e18476803860b2a00e1826d803860a3e00e182ad8038606d200e183c28038606de00e181c280386007e00e1801480386005a00e180248038606c600e180258038610d600e181bf80386057600e181b3803860c3200e1830a80386093e00e1800f8038601c200e380588038e125a00e380cb8038e0eee00e3822c8038e08da00e380c08038e02c605508070c165401c300490070c000401c300270070c004c01c307250070c1f2401c306150070c0d7c01c301b50070c02f401c306d70070c1ddc01c3036b0070c123401c305b70070c0e3c01c301b10070c065c01c30465034e4037e009200df806e8037e0c2e00df80098037e09e200df83928037e11e200df830d8037e09f600df815c8037e000200df81b98037e12b600df830c8037e0c2a00df849e8037e067a00df82b78037e0b2a00df820e8037e08d200df82288037e06de00df82488037e093e00df80cb8037e060a00df80588037e0b9600df805e8037e06d606d6806bc012401af00dd006bc004c01af061b006bc13ec01af08f1006bc1c9401af0617006bc13c401af02bb006bc08fc01af0367006bc255c01af02b9006bc000401af0037006bc0dcc01af0027006bc256c01af0619006bc185401af00d7006fc24f401bf033d006fc165401bf041d006fc115c01bf03cd006fc126c01bf00d1006fc124401bf000d006fc127c01bf013b006fc1f2c01bf08fd006fc061c01bf0189006fc02d401bf08bf042f4035e0c3200d7830a8035e023600d780248035e008200d7806e8035e0c3600d781b18035e009600d784358035e06fe00d780098035e09f600d784788035e0e4a00d7830b8035e09e200d7815d8035e047e00d781b38035e0fc200d784ab8035e057200d780008035e006e00d780138035e0f9200d7827f8035e0a0600d782808035e11ba00d782f88035e0bee00d782fe8035e0c0600d782378035e0e2200d782828035e09c200d7826d8035e06ae00d784578035e00fa00d783248035e08aa00d7820b8035e08b200d781e48035e08b600d7830e8035e093e00d780738035e032e00d780df8035e009e00d783078035e0fae00d780eb8035e040e00d780ed8035e00f600d7837f8035e021200d780588035e125200d781b48035e0c7a00d7828f813ba00fb0619003ec185400fb011b003ec1f2400fb061b003ec185c00fb0505003ec140c00fb0501003ec13fc00fb04d9003ec04ec00fb0077003ec0f4400fb0421003ec184c00fb0411003ec119c00fb046d003ec013c00fb049f003ec039c00fb0017003ec187c00fb093b003ec1e0c00fb0609003ec181400fb05ff003ec17e400fb05f3003ec193400fb05ed003ec001c00fb08fd003ec01f401af00b5006bc074401af0847003d401de0236007780b1801de02e6007780bf801de040a0077803a801de00ee00d7807a8035e021a01ee8024c0104009300dd0024c186c009303630024c012c0093086b0024c0dfc009300130024c13ec009308f10024c1c94009306170024c13c4009302bb0024c08fc009303670024c1f84009309570024c0ae4009300010024c00dc009300270024c256c009307c90024c1864009306150024c140c009305010024c135c009304d50024c134c009304ff0024c13640093045d0024c218c0093040b0024c117c009304190024c114c009303f90024c0ecc009303cb0024c0cf40093093b0024c128c0093001f0024c005c0093011b0024c12740093004f0024c1184009307830024c058c009301bf0024c1824009306050024c17fc009305f90024c17cc0093064d0024c17b4009306250024c00b4009300750024c01fc009301d70024c170c0093049900e64010601ba0041830d8010606c6004180258010610d600418478801060026004184ab801060b62004181bc8010609f600418392801060c2e004182788010605760041811f8010606ce004183f08010605720041800080106006e004181b980106004e004184ad801060c320041830a8010600820049808d8012601ae0049822e8012608a6004981d98012607960049819e80126009200df824e8037e009e00df82308037e04ca00df83cc8037e00d200df80b18037e050200df81ae8037e00ea00df81b58037e049e00df803f8037e013600df82ca8037e01a206da806bc186401af0615006bc010401af011b006bc037401af061b006bc0d8c01af004b006bc21ac01af08f1006bc004c01af0957006bc16c401af0379006bc0dfc01af04fb006bc1c9401af0617006bc13c401af02bb006bc08fc01af0367006bc1f8401af02b9006bc000401af0037006bc256c01af07c9006bc035c01bf03a5006fc0edc01bf03b1006fc0e7401bf03b9006fc127c01bf033d006fc012401bf004f006fc065c01bf03bb006fc01a401bf0163006fc06fc01bf035d006fc01d401bf01d700e5403760c3600dd81b180376009600dd84358037611e200dd80098037612ae00dd82d880376000200dd830b8037609e200dd83928037609f600dd81b880376108600dd8130803760d7a00d8806bc186401af0615006bc010401af011b006bc186c01af0363006bc012c01af086b006bc23c401af0013006bc255c01af05b1006bc0de401af037f006bc13ec01af0725006bc185c01af04f1006bc0aec01af023f006bc0d9c01af07e1006bc0ae401af0001006bc256c01af07c9006bc035c01bb041d006ec105c01bb05ad006ec0cf401bb0049006ec04ec01bb0421006ec01a401bb0163006ec0d7401bb0075006ec05fc02e5) (ReplayFast.packedGroup 3 0x3b80cb800ee01ce003b800f800ee002e003b8200800ee0bda003b808e800ee037e003b8312800ee000e003b80e5800ee00a2003b80e8800ee03ca003b80f1800ee03be003b847e800ee0362003b82a8800ee08fa003b80f4803da006700410019c03740067061b0019c0d8c0067004b0019c21ac0067037f0019c004c006704fb0019c23c4006707250019c185c006704f10019c0aec0067023f0019c0d9c006707e10019c255c006702b90019c0004006700270019c1f24006706150019c02fc0067060b0019c181c006706010019c17ec006704d70019c1354006704d30019c1364006700d70019c0d740067003d0019c00b400670033001dc00a40077003f001dc00ec00d30069006fc037c01c3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3384ab800ce057200338000800ce006e00338013800ce12b6003383e4800ce0e460033830c800ce0c2a0033805f800ce0c1600338303800ce0c02003382fd800ce0bea0033826b800ce09aa00338269800ce09b200338019800ee07fa003b81f6800ee07ee003b81de800ee07fe003b81f7800ee067a003b8328800ee0276003b824e800ee0946) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x33806e800ce0c36003381b1800ce009600338435800ce06fe00338009800ce09f600338478800ce0e4a0033830b800ce09e20033815d800ce047e003381b3800ce0fc2) (ReplayFast.packedGroup 0 0x338024800ce0082))))))
def a12 : List (Nat × Nat) := [(25,0x3880fc0580274126011), (36,0x3880fc0580274126070), (59,0x3f81c00bb05b827810007f03081700a003b01b808003e00e), (62,0x1c407f03f01c00ac04f026012609003881840b802000f804401c00d), (110,0x3880fc05802b413a093)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4b83928012e0c2e004b82788012e006e004b81428012e0062004b81ba8012e004e004b830a8012e0a0a004b82818012e0a02004b826b8012e09aa004b82698012e09fe004b826c8012e0c26004b82308012e07a2004b82088012e08ce004b830f8012e0276004b80278012e1276004b83c18012e0c12004b83028012e0bfe004b82fc8012e0be6004b83268012e01aa004b82f68012e10d2004b800f8012e002e004b81bf8012e0c4a004b8016801f2009300010024c22bc0093061b0024c004c009308f10024c13ec009307250024c185c009304f10024c00dc009300330024c0a14009300310024c0a240093095b0024c157c009308950024c0c240093051f02c5400f60026003d8019800f60076003d830d800f609f6003d81c1800f6105e003d815b800f611e2003d8392800f60c2e003d8278800f60002003d801b800f6050a003d8018800f60512003d84ad800f6083a003d8457800f6007a00498210801260abe0049844a8012606120049828f8162a007b0013001ec0004007b0033001ec0a14007b0875001ec17e4007b05ff001ec1814007b0609001ec1864007b003b001ec107c007b04a3001ec009c007b0419001ec04ec007b061b001ec23c4007b04fb001ec1c94007b0617001ec13c4007b0037001ec00c4007b0365001ec1854007b05ad001ec0f04007b0383001ec046c007b0289001ec1654007b0375001ec1f24007b0505001ec1f44007b0503001ec1404007b04ff001ec06fc007b0163001ec1cdc007b0055001ec1ce4007b0635001ec191c007b01bd001ec04f40a71003b830c800ee0c2a003b808d800ee0c36003b8009800ee11e2003b827d800ee0e4a003b830b800ee09e2003b8000800ee006e003b8019800ee050a003b8018800ee0512003b8013800ee12b6003b83e4800ee0a0a003b826c800ee0732003b82d5800ee1166003b847a800ee0082003b801d800f6083a003d820b800f60842003d8457800f6068e003d828e800f60f2e003d801e8012602c600498286801260b26004982dc80126072e004983ec801260632004981be80126072a05388020c02140083008301e4400ee0026003b8000800ee0066003b8144800ee0b2a003b8248800ee11ea003b8459800ee0c36003b827d800ee0b56003b81cc800ee0c32003b830a800ee0236003b8013800ee0c2e003b8278800ee0e4a003b84ad800ee0f92003b827f800ee0a06003b8280800ee11ba003b82f8800ee0bee003b82fe800ee0c06003b8237800ee0e22003b8282800ee09b2003b8020800ee00760049822b801260c920049822a8012608a60049845780126068e0049828e801260f2e00498238801260c3a00498286801260b260049837380126070a004982dc80126072e00498046801260632004981ca807c2008300130020c0004008300330020c0a24008305950020c1244008306190020c127c008308f50020c22cc0083061b0020c13ec008305ab0020c23c4008307250020c185c008304f10020c00dc008302850020c00c4008303750020c009c0083095b0020c1854008304ff0020c140c008305010020c2374008305f10020c17dc008305fd0020c180c0083046f0020c1c440083060d0020c14140083046b0020c1184008308eb0020c184c008304670020c22bc008300cb0020c187c008300950020c02d4008307770467400ee12b6003b830d800ee09f6003b8009800ee0c2e003b8278800ee004e003b8000800ee0066003b8144800ee007a003b8459800ee0b56003b81cc800ee0c32003b830a800ee0236003b82ca800ee11e2003b8392800ee006e003b8142800ee0062003b81b1800ee0f92003b8282800ee09c2003b826e800ee09aa003b8269800ee09b2003b80b1800ee0076004180b88010602e6004181be8010606fe00418435801060b46004183bc80106056e00418365801060aee00418286801060a3a00418129801060b6a004181e680106054a0041800680106028200418289801060416004182968111a007b0399001ec04ec007b0137001ec1174007b044d001ec0d1c007b051d001ec0b740aed003b8000800ee1166003b81cc800ee0c2e003b8009800ee09e2003b8392800ee0c36003b827d800ee12b6003b83e4800ee0a0a003b826c800ee040a003b80bc800ee0076003d8457800f6068e003d828e800f60f2e003d8286800f60b26003d82dc800f6072e003d818c800f6072a0532801dc004c00770001001dc00cc00770289001dc16540077061b001dc23c4007704fb001dc1c9400770617001dc13c400770037001dc0a1400770031001dc0dd400770027001dc256c00770503001dc1404007704ff001dc216c0077045d001dc0f340077093b001dc04ec0077000d001dc1e0c007708f90022400ce11e20033830d800ce09f600338009800ce0e4a0033830b800ce09e200338000800ce006e00338013800ce06c6003384ad800ce0f920033830c800ce09b60033815c800ce12ae0033815d800ce0fc2003381b3800ce009600338435800ce06fe00338019800ee11ea003b816e800ee068e003b8192800ee0642003b81fe800ee08ba003b81db800ee089e003b822b800ee08d6003b82ad800ee0f0a003b8421800ee0272003b80b1800ee06d2003b81b7800ee083a003b80b9800ee093e003b8073800ee004a003b80c1802ca0067061b0019c0d8c0067004b0019c21ac0067037f0019c004c006704fb0019c23c4006707250019c185c006704f10019c0aec0067023f0019c0d9c006707e10019c255c006702b90019c0004006700370019c256c006707c90019c1864006706150019c1414006707d10019c140c006705010019c13fc006700dd0019c012400670033001dc0e94007703a1001dc0edc007703b1001dc238c0077039d001dc0ee40077049f001dc046c0077033d001dc17cc0077004f001dc065c007703bb001dc17e400770163001dc06fc007705ff001dc072c00770605001dc075c00770207001dc078c00770609001dc1ce40077073b001dc05d400770635001dc04fc0c8d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x69836b801a6030205508016c00f4005b00130016c0004005b00330016c0a24005b05950016c186c005b08f10016c13ec005b07250016c185c005b04f10016c00dc005b02850016c00c4005b03750016c009c005b095b0016c1854005b05030016c1404005b04d70016c1354005b04d30016c13fc005b04d90016c1034005b085b0016c1174005b03cd0016c24ec005b013b0016c013c005b000d0016c1e0c005b06090016c1814005b05ff0016c17e4005b05f30016c1934005b00d50016c17b4005b001f0016c005c005b06250016c2354005b002d0034c025411f9004b801e8012e0706004b801d8012e06ca004b80098012e0002004b80198012e0512004b82ca8012e0c36004b84788012e09f6) (ReplayFast.packedGroup 2 0x698009801a6000200698019801a60512006982ca801a6001a0069830d801a611e20069827d801a60e4a0069830b801a609e20069801b801a6050a00698018801a606ea006981b1801a60f920069830a801a601aa006981ad801a6003e0069800b801a610d600698463801a606fe))))
def a13 : List (Nat × Nat) := [(22,0xe203e013a093030808003e011), (25,0xe202c013a093), (29,0x3880fd04e824c03e011), (30,0xe20274126061016008003e011), (32,0x1c0098049808403e011), (36,0x7102000ff07c838013a093), (37,0x1c407f027412607e030808003e011), (52,0x2e8071013a09303081780a002d010006402c011)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d830d800b609f6002d8009800b60e4a002d830b800b609e2002d8000800b6006e002d800f800b6076a002d827f800b60a06002d8280800b611c6002d82f9800b60bf2002d82ff800b60c0a002d8304800b60f06002d849d800b60c3e002d8019800b6050a002d801d800b6046a002d81d0800b6007e002d81d8800b6056e002d84ad800b6076e002d8024800b60776002d80b1800b60062002d81ce800b606ce002d8144800b606c6002d83e4800b60fa2002d82a8800b602e2002d81bf800b6027e002d809e800b610d6002d8323800b60ef2002d831a800b60286002d8308800b60a3a05768012c11c4004b06150012c013c004b06190012c046c004b049b0012c186c004b06170012c05ec004b017f0012c0814004b01810012c1714004b07470012c0624004b06e7036e4007e0026001f80198007e0c36001f84788007e09f6001f83928007e0c2e001f82788007e0002001f801b8007e050a001f801d8007e056e001f811a8007e06ce001f801f8007e0512001f82ca8007e0062001f81ba8007e004e001f81b18007e12b6001f83e48007e0c32001f830a8007e017e001f83058007e0c0e001f83008007e0bf6001f82fa8007e09ae001f826a8007e09a6001f826c8007e005a001f81fe8007e07da001f81fc8007e07ee001f81de8007e07de001f80248007e0ca2001f809d8007e001a001f82008007e0bda001f801e8007e008a001f847e8007e06b6001f80128007e003e0069800b801a610d6006981fa801a60c4a006981bf801a605ba0069823e801a607fe0069836b801a6032e006980df801a603b207d6801ec00b4007b0013001ec186c007b08f1001ec13ec007b0725001ec185c007b04f1001ec0004007b0037001ec00cc007b0285001ec00ec007b0235001ec21e4007b05f3001ec17e4007b05ff001ec1814007b0609001ec0a24007b0595001ec0fbc007b0491001ec1864007b049f001ec00c4007b03bd001ec0034007b0027001ec0fe4007b0367001ec1854007b049b001ec0dd4007b005d001ec0254007b00b5001ec1714007b0777001ec22fc007b01890461400ee09f6003b81b1800ee09b6003b826f800ee1096003b83bc808a2005b003f0016c186c005b00130016c23c4005b04fb0016c1c94005b06170016c13c4005b00010016c00dc005b00330016c0a14005b00310016c0104005b00130016c00cc005b003b0016c186c005b04fb0016c00fc005b082f0016c0adc005b08f10016c1c94005b06170016c13c4005b00010016c00dc005b02850016c00c4005b095b0016c13fc005b05030016c1404005b08dd0016c17c4005b05f70016c17f4005b06030016c11bc005b07110016c1414005b002d001ec115c007b0649001ec1154007b093b001ec187c007b0049001ec184c007b03c9001ec004c007b0001001ec00cc007b0289001ec1654007b000d001ec1854007b004f001ec0a14007b002d001ec00fc007b0417001ec00f400d3003b0034c116400d301970034c124400d306190034c127c00d3011b0034c126c00d3061b0034c23c400d304fb0034c1c9400d306170034c13c400d300370034c00c400d303750034c1f2400d307230034c237400d305f10034c17dc00d305fd0034c180c00d3046f0034c141400d307d10034c140c00d305010034c13fc00d3039b0034c06fc00d306e30034c1cec00d3004b0034c18c400d306450034c192c00d301650034c01540ad1004b82678012e0912004b83328073a007f0013001fc0004007f0033001fc0a14007f08f1001fc186c007f04fb001fc1c94007f0617001fc13c4007f0037001fc0d8c007f095b001fc091c007f00db0424400f6004e003d830b800f60026003d8278800f60e4a003d84ad800f611e2003d830d800f608ba003d806d8114a005b003b0016c1864005b06150016c046c005b03650016c004c005b00010016c00cc005b02890016c1654005b049b0016c186c005b08f10016c13ec005b07250016c185c005b04f10016c00dc005b02850016c00c4005b03750016c009c005b07c90016c0e0c005b082f0016c0adc005b003d0016c127c005b04910016c00b4007f0049001fc012c007f0163001fc01a4007f013b001fc117c007f03cb001fc06fc007f004f001fc0154007f0075001fc01e4007f003f003ec042400fb00b3003ec02dc00fb01fd003ec02f400fb06db003ec03cc0a65006981c1801a6002600698019801a600760069830d801a609f600698417801a6056e00698016801a6009200698025801a602c60069801e801a611e200698392801a60c2e00698278801a600020069801b801a6050a00698018801a6004e006983e4801a60c3200698034801f60796007d8473801f6079e007d82f9801f6032e007d80df801f60bf2007d82ff801f60c0a007d8304801f600fa008382a88020e03c607d6803ec186400fb01bf003ec004c00fb0001003ec00cc00fb0289003ec165400fb0491003ec127c00fb0615003ec046c00fb0285003ec0dd400fb0363003ec1f2400fb061b003ec141400fb07d1003ec140c00fb0501003ec13fc00fb037f003ec052c00fb0143003ec21ac00fb0635003ec0d6c00fb0647003ec02b400fb01fd039d401a6070600698009801a600660069801d801a60c360069827d801a6105e0069815b801a6005a00698024801a60096006980b1801a6007a00698000801a60512006982ca801a611e200698392801a60c2e00698278801a6006e00698142801a60062006981ba801a6004e006983e4801a60c2a00698282801a60fa200698281801a60a020069827f801a6009e00698034801f60be6007d82fc801f60bfe007d8302801f60c12007d83c1801f61276007d8431801f600fa008380b88020e02e60083809f8020e027a008383238020e0c6a008382558020e0286008383088187a00fb0615003ec013c00fb0163003ec186400fb011b003ec0d9400fb049b003ec186c00fb0617003ec05ec00fb017f003ec081400fb0181003ec1b6c00fb0079003ec1d1c00fb00f3003ec04340a6d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x2582808009611e20025830d8009609f600258009800960e4a0025830b8009609e20025800080096006e0025800f8009611c6002582f9800960bf2002582ff800960c0a00258304800960f060025801980096050a0025801d80096046a002581d080096007e002581d880096056e002584ad80096076e00258024800960776002580b1800960c2a0025801880096073a00258027800960a0a002581da800960c3a0025830c80096023600258013800960766002581d28009606ce00258144800960b2a002581ba800960f92002583e880096004a002d8016800f602ea003d809f800f6027a003d8323800f60c6a003d80e3800f600ce003d82b4800f60d42003d804d800f601e606d68016c00cc005b03750016c004c005b00010016c0a24005b05950016c186c005b08f10016c13ec005b07250016c185c005b04f10016c00dc005b02850016c00ec005b03670016c08d4005b001f0016c0e84005b003f0016c0ec4005b00270016c0ecc005b00310016c0e74005b02b70016c256c005b03b70016c0124005b05050016c0ed4005b061d0016c0eec005b04ff0016c140c005b05010016c238c005b05f30016c17e4005b05ff0016c1814005b06090016c1e0c005b00250016c00b4007b0163001ec1854007b004f001ec1864007b011b001ec0e94007b0491001ec127c007b0363001ec0dfc007b016d001ec21ac007b0731001ec0d6c007b007f001ec02dc007b0079001ec04240a79002d8282800b611e2) (ReplayFast.packedGroup 0 0x25827f800960a06))))
def a14 : List (Nat × Nat) := [(15,0xe20274126011), (18,0xe20274126008), (29,0x1760ac0500274126090), (31,0xe2038413a093), (37,0x3f010007d03d01b00aa03c01c00c8048019)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3381eb800ce07b6003381f4800ce09f200338392800ce11a600388013c0e0c004f03650013c0d84004f00010013c256c004f08f10013c186c004f06190013c185c004f002d0013c0f9c004f03d70013c0f6c004f07250013c13e4004f04f50013c15f4004f00010013c0f5c004f095b0013c0f9c004f05030013c0e0c004f04ff0013c0e64004f06850013c1f24004f061b0013c1864004f05010013c0d3c004f033d0013c0f8c004f00270019c0fac006707830019c1cfc1121002d8251800b6090a002d80a88179a004f095b0013c24ec004f085b0013c0004004f07c90013c1864004f06170013c1854004f05050013c0f5c004f03e50013c0fac004f08930013c1874004f07210013c1b740bd5001f80eb8007e0176001f81c18007e06ca001f81b08007e0002001f84ad8007e11e2001f83e48007e0c36001f830c8007e0c2e001f824f8007e003e0027802f8009e07ce002781ed8009e11060027827a8009e0e4a0027827b8009e0be6002782be8009e0bf2002781a38009e004a0027842380fa2003f0619000fc127c003f01d7000fc01fc003f0383000fc0d94003f0359000fc1854003f049d000fc0d84003f0001000fc256c003f08f1000fc1f24003f061b000fc185c003f00bf000fc182c003f0607000fc1414003f0503000fc1404003f04ff000fc007c004f05950013c13cc004f00270016c0e44005b002d0019c17cc006705f90019c17fc006706550019c1814006707250019c13dc006706090019c15f4006707830019c24ec0067085b0019c0d1c0067033d0019c00c4006701970019c213c006704a90019c16340067061f0019c1264006708030309400c610b6003181a3800c60a0a00318394800c608ca061e8016c185c005b05950016c13cc005b06190016c127c005b01f90016c01fc005b00810016c1854005b011b0016c0d94005b049d0016c0d84005b00010016c256c005b08f10016c1f24005b061b0016c2374005b05f10016c17dc005b05fd0016c180c005b046f0016c1414005b07d10016c140c005b05010016c13fc005b08830016c1214005b07330016c1cf4005b074f0016c179c005b058d0016c0084005b06310016c0544005b01450016c238c005b06450016c18d4005b06330016c191c005b093b0016c1824005b085b0016c1814005b06210016c194c005b02f90016c1c94005b04f70016c1ae4005b02970016c097c005b07290016c0cf4005b024f03ff4009e0c2e002782798009e00fe002780408009e0706002781b28009e0c2a0027824e8009e06c2002780008009e12b6002784788009e0c360027830c8009e11ba002782f88009e0bee002782fe8009e0c06002782378009e0a0a002783e88009e0a06002782808009e09fe002780128009e0bf2002782f98009e1106002782428009e0e9e002783828009e0bce002782c68009e0c62002780a88009e028a002783228009e129e0027831a8009e0c660027827e8009e11c2002783238009e1276002784408009e10b60027840a8218a003f0619000fc127c003f007f000fc0204003f0383000fc0d94003f0615000fc1274003f0361000fc0004003f095b000fc1c8c003f035f000fc000c003f0009000fc1244003f001f0013c0094004f05f90013c17cc004f08830013c1214004f07330013c1d3c004f05e70013c197c004f058d0013c006c004f01510013c0514004f04cb0013c0e4c004f06770013c12ec0cf9002580008009612b600258478800960c360025830b80096017e00258305800960c0e00258281800960a020025827f800960bfe0025832a800960c0a002583928009609e20025827b800960c12002582be800960f060025849d8009610b6002581a78218a003f0491000fc0db4003f0619000fc127c003f00bb000fc026c003f0383000fc0d94003f0361000fc0004003f095b000fc23c4003f061b000fc185c003f0615000fc02fc003f060b000fc181c003f0505000fc140c003f0501000fc13fc003f0777000fc22fc003f001f0012c0094004f05f30013c17e4004f05ff0013c1954004f06050013c1c94004f04f10013c13dc004f06090013c15f4004f07830013c230c004f093b0013c12e4004f085b0013c187c004f033d0309400960922002581b6800960c320025824f8009601360025803f8009601020025830a80096093a002580008009612b6002583918009606be0025844180096090a00258399800960e9e002582f3800960cbe002582c6800960036002580a880096028a0025826580096072600258468819f2003f0619000fc127c003f00bb000fc1244003f08bf000fc026c003f0615000fc0db4003f0777000fc0dc4003f01d7000fc01fc003f0081000fc1274003f0001000fc256c003f0723000fc0d7c003f0013000fc1824003f0605000fc17fc003f05f9000fc17cc003f0883000fc1214003f0733000fc1d3c003f05d3000fc179c003f065f000fc1634003f001b000fc0514003f04cb000fc0e4c003f08d1033e4004e12b6001383e48004e0c360013830c8004e0c2e001382828004e0a06001382808004e09fe001383c18004e11860013849d8004e070a0013825c8004e0e420013842d8004e0c3e001382d08004e0c220013827a81e5a0003095b0000c23c40003061b0000c1864000306170000c1854000300bf0000c182c000306070000c1804000305fb0000c17d4000304d70000c1354000304d30000c1364000304fb0000c004c000307250000c13c4000300270000c0004003f0037000fc00cc003f0375000fc0a14003f0289000fc00c4003f0595000fc00fc003f003b000fc0d9c003f0235000fc0adc003f001f0012c0e94004b03a10012c0edc004b03b10012c0ecc004b08e30012c0e8c004b039d0012c127c004b04910012c046c004b00490012c17cc004b064f0012c0eec004b05f90012c17bc004b01630012c17fc004b06050012c1824004b00250016c000c005b00090016c18b4005b009f0016c0194005b05e50016c026c005b00bb0016c1ddc005b08bf0016c1be41185) (ReplayFast.packedGroup 4 0x6607060019830a80066009e0019830c800660236001981b28006606b2001981b0800660002001984ad8006611e20019830d800660c2e0019805f800660c1600198303800660c02001982fd800660bea001982828006609ae0019826a8006609a60019826c80066003e0019803a8006600f20019823c8006602120019802f8006600ca001981f38006607ca001981ed800661106001981ea8006609ea0019830e800660e4a0019827b800660be600198327800660afa001982fc800660c82001981a380066069e0019819e800660bfe00198012800660c4a0019844b80066000e001981f48006607d600198302800660016001982ca80066073e001983048006607ba0019817c80066052e001984068006604be0019847f800660e260019832b8006607160018800fc0e0c003f0365000fc1854003f049d000fc0d84003f0001000fc256c003f08f1000fc186c003f0619000fc185c003f08dd000fc17c4003f05f7000fc17f4003f0603000fc11bc003f0505000fc1f44003f0503000fc1404003f04ff000fc0204003f007f000fc075c003f01f9000fc007c004f0027001ec00cc007b04a1001ec1214007b074f001ec179c007b058d001ec18c4007b0145001ec1914007b0635001ec18cc007b0647001ec24ec007b0609001ec216c007b0605001ec13d4007b0653001ec1c94007b04f7001ec00c40af900338000800ce12b600338478800ce0c360033830b800ce07ce))
def a15 : List (Nat × Nat) := [(0,0x71013a093), (9,0xd5e1c40be02b015009303f81c40d4066), (12,0x1c404981840bc030010007c032009), (18,0x31a87101c009e04c024c0e0020), (22,0x11c04e01f40c203b010007c03a019), (24,0xe82101060824c0f8078), (25,0x1c404981f005801c)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2981a8800a60e4a0029827b800a6013600298327800a60d5a00298320800a6073e00298003800a6001a0029803c800a600ca00298014801d60b2a00758251801d6037e0075803d801d60a92007582e6801d60176007580eb801d607b2007581eb801d60d46078e8002c0064000b06150002c013c000b03650002c0d84000b095b0002c23c4000b061b0002c185c000b04850002c00fc000b0005003ac01a400eb0725003ac13c400eb009b003ac11ac00eb0341003ac1ab400eb03b7003ac003400eb0595003ac152400eb05cd003a4026e11e2009b84ab8026e0c36009b827b8026e0c2e009b82788026e0e4a009b81a88026e0f46009b83568026e013600ad81848021201370617004dc13c401370725004dc0004013708f1004dc186c013703bb004dc003401370595004dc1524013705cd03c8402160c2e0085826e8021609c200858152802160c360085830c802160f76008582c4802160ae6008583d88021605ce03308034c256c00d308f10034c186c00d306190034c185c00d308dd0034c17c400d305f70034c10fc00d306530034c110c00d304f50034c0ad400d3033b0034c0c2400d300690042c1eec010b04eb0042c0a9c010b03170042c1eb406650069830b801a606120069819d801a609ea006984ad801a6017e00698305801a60b2a00698008801a60c460069816a801a60ace07b08005c185c0017095b0005c23c40017043f0005c110c001703090005c186c001702b50005c13d4001705050005c1364001704fd0005c1c5c001708cb0005c2364001705b902ae4001606c20005830a80016009e0005800c80016090a0005801f800160c320005802f8001609420005808d8001606ca0005824e8001611e20005805f800160c16000583038001611ba000582f8800160bee0005826b8001609aa000582698001609b200058034800160ca600058203800160caa00058302800160bf200058304800160be600058326800160bda0005804180016010200058219800160bc60005800580016000a008580388021600fe008583128021610ba05428041c18640107005f0041c18540107011b0041c0004010707c90041c1414010707d10041c140c010705010041c13fc010701bf0041c007c010707350041c019c0107063503234020612b60081847880206087e0081816a802060c2e0081827a802060c36008182208020609fa008181a2802060a3a008182ab8020606260081817881e2200d303610034c185400d3004f0034c006400d304850034c00fc00d3095b0034c23c400d3061b0034c185c00d307250034c13c400d304f70034c255c00d300490034c1ab400d300690040c01e4010303b90040c0edc0103051d0040c01f4010305950040c0044010303ab0040c1f6c010305570040c0bc40f11007d828e801f60c36007d83cb801f612b6007d8470801f604b6007d83c480c6200f30725003cc186c00f304f7003cc185c00f304f1003cc1e8c00f308f1003cc255c00f30365003cc000400f3095b003cc003400f30595003cc152400f305cd003cc1e6c00f30075003cc088c00f305c9003cc1e5c00f3051d003cc0ba400f3025b0189401d60002007584ad801d60f3a041c8034c1c9400d306170034c13c400d308f10034c185400d3004f0034c121400d303610034c006400d3003f0034c012400d306ad0034c186c00d304f70034c186400d3005f0034c128400d3011b0034c000400d307c90034c141400d307d10034c140c00d305010034c13fc00d301bf0034c007c00d307350034c18d400d300670034c191c00d306090034c181400d305ff0034c17e400d305f30034c238c00d3000d0034c165400d305490034c173400d308010034c21d400d3078f0034c027400d301a303754019e0732006782508019e0e82006780ea81d52009306190024c017c009304a10024c18540093011b0024c00040093095b0024c1f24009308dd0024c17c4009305f70024c17f4009306030024c11bc009305030024c1404009304ff0024c0d440093034b0024c216c009304690024c24ec009301bf0024c007c009306330024c1cd4009306450024c18c4009307410024c07540ea9003f830c800fe00be003f8250800fe0c2a003f808d800fe06ca003f8000800fe12b6003f8478800fe0f92003f830d800fe0c2e003f827f800fe0a06003f8280800fe11ba003f82f8800fe0bee003f82fe800fe0c06003f8237800fe0e22003f8282800fe0fa2003f821c800fe08ae003f8324800fe08aa003f8392800fe09e2003f827b800fe1276003f830f800fe0afa003f8394800fe068e003f819e800fe08b6003f80df800fe0e6a003f800f800fe0c96003f8322800fe0c62003f83a0800fe03aa0754800fc1284003f0165000fc15a4003f008102c04006606ca001981b0800660002001984ad8006611e20019830d800660c2e0019846e800660be2001982fb800660bfa001983018006608de00198282800660fa200198281800660a020019827f8006607060019800c8007e02b2001f80b18007e02ba001f831a8007e003e003f8013800fe007a003f8318800fe0c8e003f8322800fe0c12003f8319800fe0c0a003f849d800fe0ca6003f8018800fe0e4a003f8278800fe09ee057c801ec1854007b049d001ec0d84007b0619001ec04fc007b074f001ec01c41295002781b08009e06ca002781c18009e003e002782828009e0fa2002782818009e0c6a0027830a8009e093a002780008009e12b6002784788009e0f920027830d8009e0c320027830b8009e11ba002782f88009e0bee002782fe8009e0c06002782378009e0a020027827f8009e0946002780a88009e12a6002780168009e027e002780ea8009e0c62002783238009e10e6002783228009e0c12002783198009e0c0a0027849d8009e0ca60027842d8009e0c3e002783928009e09e20027827b8009e0c260027819e815f2003f0001000fc256c003f08f1000fc186c003f0617000fc0f9c003f03db000fc0fac003f04f5000fc1c94003f04f7000fc0cf40af9) (ReplayFast.packedGroup 3 0x1780008005e1106001782f98005e0bf2001782ff8005e0c0a001783048005e0f060017849d8005e0062001780df8005e0946001781f38005e069e001781f18005e068e0017830a8005e023a001781cd8005e0a0a001781f28005e0c3a001783078005e0c360017827b8005e0e4a001783e48005e07ae001783d58005e002e0029804f800a6032e00298285800a60dbe00298383800a60dfe002980ed81fe20033035102a2400160002000584ad8001611e2000583e4800160c360005830c800160c2e0005830a80016017e00058305800160c0e00058300800160bf6000582fa8001609b2000581b28001602360005802780016003200058002800a607ce002981f0800a607b6002981ea800a609ea))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xbf000bc182c002f0607000bc1804002f05fb000bc17d4002f04d9000bc0f54002f064f000bc1904002f095b000bc0f9c002f061b000bc13dc002f0617000bc13c4002f0359000bc0034002f000f000bc001c002f0595000bc0f74002f02f9000bc2034002f00170014c0a3c005304e3012e4005e0c32001784ad8005e09fe001782818005e0a02) (ReplayFast.packedGroup 0 0xbc0004002f))))
def a16 : List (Nat × Nat) := [(2,0x710126030010007c032009), (5,0x1c407e830012607e), (11,0x388101060824c0fe03000e0064022009), (12,0x7c83841820be05e02e013e040), (15,0x2700fe07d02d80f807602000f807402c014), (19,0x38809303f01f40c205a02b008003e019), (30,0x38806102a807c03a019), (31,0x3880e004c024c0c002000f807402c014), (36,0x7102020e1060824c0fe02000f807402c014), (51,0x4001f40f405501d808003e01d), (52,0xe2038418009303f0074032009), (62,0x38810007e83e41780b805882a412607c), (64,0x3880e1064830012607c), (65,0xd5e1c404981fc0fa02000f807402c014), (66,0x1c408003fc1f20f607082f81780b8058828412607e)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa7808e8029e073600a7800b8029e090a00a782508029e000a00a781ac8029e000200a783e48029e017e00a783058029e0c0e00a783008029e0bf600a782fa8029e09ae00a7826a8029e09a600a7826c8029e06a200a781a38029e069e00a7803d8029e07da00a7843c8029e07f200a781fb8029e07fe00a783288029e0be600a780a88029e037e00a782f68029e0bf200a782ff8029e0c0a00a783048029e015a00a7832c8029e109a00a782ca8029e000600a780048029e0c4a00a780308029e0af200a780888029e03aa00a780fb8029e0b8e00a783908029e0dfe00a780538230a015b04ff0056c140c015b05010056c0e6c015b08f10056c186c015b04f70056c185c015b04f10056c1c94015b06b90056c0d44015b007b0056c21e4015b05f30056c17e4015b05ff0056c1814015b06090056c1e0c015b00bf0056c182c015b06070056c1804015b05fb0056c17d4015b04d90056c0fb4015b06510056c17b4015b06190056c0d1c015b03ff0056c06fc015b03f70056c0544015b05050056c0fec015b061d0056c0d3c015b03f90056c1f24015b06150056c135c015b04d50056c134c015b07610056c0fbc015b08930056c23fc015b05950056c000c015b00090056c1894015b00610056c028c0181009b84788026e0c36009b827b8026e0c2e009b82788026e0e4a009b835c8026e068e009b81cd8026e06a2009b803d8026e07fe009b81a78026e07f2009b843c8026e0c2a009b830c8026e023a009b83e48026e017e009b83058026e0c0e009b83008026e0bf6009b81498026e0516009b832b8026e0da203f0803dc1c9400f7061b003dc185c00f70503003dc140400f704dd003dc137c00f70239003dc15fc00f707510116401960c320065800b8019609420065830d8019609ee0065830b8019609e20065839280196000a006584ad8019611e200658281801960a020065826e8019609be00658032801ee0d72007b803c801ee08d6007b8200801ee06a2007b811c801ee0afe007b83a8808b200f308f1003cc186c00f304f7003cc185c00f304f1003cc1c9400f306b9003cc256c00f30619003cc185400f3033d003cc0cdc00f3033f003cc0ff400f30469003cc117400f30239003cc0aec00f306a5003cc15fc00f30293003cc0a2c00f30595003cc114400f3041d003cc10b400f301a5003cc065c00f30119003cc02740e390065830c80196002e00658250801960c360065827b801960c2e00658278801960e4a006580028019606c2006580008019612b600658478801960f920065805f801960c1600658303801960c02006582fd801960bea0065826b8019609aa006582698019609b200658032801e60742007981db801e60746007981dd801e600320079819e801e6112a00798184801e60c9e007981d8801e60572007983dd801e60abe007982b9801e6066a007982f7801e60b2a0079828f801e60a3a00798198801e6072e00798001801e60012007983d8801e60772007981c0801e60c5a007981be801e602a200798030801e60ada075c8032c005c00cb04850032c186400cb04a10032c186c00cb04f70032c185c00cb04f10032c1c9400cb00050032c256c00cb08f10032c141400cb05030032c140400cb04ff0032c136400cb000d0032c165400cb0065003cc11ac00f30401003cc184c00f30411003cc119c00f30019003cc187c00f3045b003cc24ec00f30783003cc182400f30605003cc17fc00f305f9003cc17cc00f3064d003cc17b400f30007003cc005400f30061003cc01d400f302b9003cc153c00f30299003cc10c400f30461003cc00ac00f3013b0348401d60c3200758250801d60a86007580be801d609fe00758281801d60a0200758282801d608ce00758309801d60c3e0075849d801d60f0600758304801d60c0a007582ff801d60bf2007582f9801d611e200758392801d60c2e00758278801d60c360075827b801d612b600758235801d608020075800c801d608b6007583e4801d6068e007581a7801d608da00758230801d602a20075809d801d602e600758348801d60702007581ae8221200cb00170032c121400cb06190032c128400cb00050032c256c00cb07c90032c140c00cb05010032c13fc00cb04d90032c019400eb033d003ac0d0400eb0337003ac0cfc00eb040d003ac216c00eb0457003ac11a400eb045d003ac24ec00eb013b003ac1e0c00eb0609003ac181400eb05ff003ac17e400eb05f3003ac193400eb05ed003ac001c00eb0015003ac018400eb0555003ac1a4400eb0381003ac0d74110900658006801960b2a0065800b80196090a0065830c8019609420065830d8019609ee0065830b8019609e20065839280196000a006584ad8019611e200658281801960a020065827f8019609b20065815c801960a9e006583dd80196051e0065814c80196085a006582068019610b6006581fe80196083a0065822e801961276006582bd801960042006583c18019608ae0065830480196027600658302801960bfe006582fc801960be600658326801960bda006580038019600c20065801581a42002f061b000bc13dc002f0617000bc13c4002f0725000bc0004002f095b000bc23c4002f03e7000bc005c00cb03eb0032c0cf400cb07bb0032c1ab400cb05950032c0034073d001780008005e11e2001783928005e0c2e001782788005e0c360017827b8005e12b6001781f38005e000a001781e98005e0032001781f08005e017e001783058005e0c0e001783008005e0bf6001782fa8005e09b2001781ea8005e0c9e001783208005e0c320017830a8005e07360017808e8005e0052001781cf8005e001a001780038005e002e006582ca801960572006582a7801960532006581478019607b2006581f18019607ae006580d18019600560065809d81f52005308f10014c1c94005306170014c13c40053061b0014c13dc0053095b0014c0004005303e70014c0f4c005300190014c140c005305010014c1374005304df0014c08e40053057f0014c1d440459) (ReplayFast.packedGroup 4 0x56c029c015b06150056c1864015b00650056c0474015b039b0056c005c015b04850056c1284015b06170056c13c4015b07250056c0d64015b095b0056c140c015b05010056c1384015b04dd0056c13fc015b04d90056c1034015b085b0056c0edc015b093b0056c0034015b000f0056c1e0c015b05950056c111c015b06090056c1814015b05ff0056c17e4015b05f30056c1934015b05ed0056c001c015b00150056c0184015b05430056c02e4015b00cf0056c0444015b00ad005ac11a4016b0917005ac1074016b086f005ac0da4016b0693005ac19fc016b02a5005ac1fcc016b036b005ac23a4085900ad827f802b60a0600ad8280802b612b600ad842d802b6127600ad83c1802b60c1200ad8302802b60bfe00ad82fc802b60c2a00ad830c802b6023a00ad81cd802b60c3600ad827b802b60e4a00ad81cc802b6037e00ad82e3802b606de00ad804f802b6014600ad83c2802b610ea00ad8216802b60b6600ad83f681fca014f06150053c1864014f00650053c0474014f039b0053c186c014f04f70053c185c014f04f10053c1c94014f00050053c256c014f08f10053c1f24014f06b90053c029c015b03fd0056c08e4015b007b0056c1afc015b02bb0056c0d2c015b045d0056c0a4c015b028b0056c11a4015b041d0056c1b44085900a784788029e0c3600a7827b8029e0c2e00a782788029e0e4a00a7835c8029e0c2a00a7830c8029e00ca))
def a17 : List (Nat × Nat) := [(11,0xe203041260300100070032009), (20,0x7101fc0c1049824403c01c), (50,0xe2030412607e0180080032009), (58,0x7102020fe060824c12007e018008003c01d00d005002200c), (60,0xe203fc18209304880f006001e), (61,0xe203f81c00c104f824c12201e), (77,0x1c407c830416209304881fc06001e), (83,0xe203041260910180080032009), (86,0xe203e01820930180080032009)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdf82718037e10c600df83b08032201bb0615006ec186401bb011d006ec186c01bb04f7006ec185c01bb04f1006ec1c9401bb08f1006ec1f2401bb028f006ec0a6401bb00c9006ec1b4410c500d7830d8035e09ee00d7830b8035e09e200d783928035e11e200d7800c8035e0b9a00d783c58035e07e200d783b080fba01ab00bf006ac182c01ab0607006ac180401ab05fb006ac17d401ab04d9006ac0fb40ca100c981f780326003204168059c022c0167000f0059c0d64016700ad0059c0014016700170059c0194016700a70059c02d4016700bb0059c02dc016705950059c1864016701bf0059c1214016704a10059c186c016704f70059c185c016704f10059c2374016705f10059c17dc016705fd0059c1414016704d90059c0544016700430059c1824016706050059c1884016705ff0059c0be4016705f90059c20040167080d0059c02cc019305590064c0084019300230064c21d4019308810064c0a3c019304e30064c1b040d2900b381cc802ce0c3200b38250802ce0f9200b38270802ce09b600b3805c802ce03aa00b380e6802ce092e00b381c9802ce09de00b38271802ce10ea00b38010802ce013a00b28021c0544008706190021c06fc008703990021c18540087011d0021c1284008707c90021c1414008707d10021c140c008705010021c1384008704db0021c13fc008707830021c010c019301d50064c07dc019300cb0064c21cc019307d70064c0734019306350064c1874019303930064c1334019300630064c055c019306690064c13bc019305330064c131c019304e50064c06ec0d75004381c18010e0c32004380df8010e0c2a0043808e8010e090a004382508010e0002004383e48010e0a0a004383e88010e0a06004382808010e09fe004382ac8010e0b0200438021803260c6a00c9839b803260c8e00c980ad80326027a00c980de814e2011703590045c02b4011700050045c005c011700650045c029c011700b50045c02ec011700b70045c1864011701bf0045c0e64011706150045c0474011704850045c12840117061b0045c13dc011706170045c13c4011707250045c1274011708f10045c1f24011700bf0045c182c011706070045c1804011705fb0045c17d4011705050045c1f44011705030045c1404011704d70045c1354011704d30045c13fc011704d90045c0e84011708e30045c0e8c011703b50045c0e9c011700190045c17cc0117064f0045c1874011703b10045c17e4011705ef0045c0544011705ff0045c1814011706090045c1e0c011700bd0045c0294011701090045c018c011706350045c032c011705590045c11cc0117062d0045c022c019304790064c032401ab00cd006ac077401ab058d006ac1d540c8d00cb81cc8032e090a00cb830c8032e094200cb830a8032e093a00cb83e48032e0a0200cb827f8032e00e200cb80ea8032e0b1a00cb83aa8191a014b04ff0052c140c014b05010052c1e0c014b06190052c06fc014b03990052c1854014b011d0052c1284014b00010052c1f24014b06170052c01b4014b00c10052c0754014b01f70052c0294019701cd0065c226c019704cd0461402f6037e00bd81cc802f600c200bd80518030201770619005dc06fc01770399005dc18540177011d005dc1214017704a1005dc186c017704f7005dc185c017704f1005dc1c940177049d005dc0004017708f1005dc1f24017700bf005dc182c01770607005dc1804017705fb005dc17d401770505005dc1f4401770503005dc1404017704d7005dc1354017704d3005dc13fc017704d9005dc003401770003005dc0024017703a1005dc238c017703a3005dc0064017705f3005dc193c017703b1005dc17e4017705ef005dc0544017705ff005dc18b401770605005dc018401770579005dc182401770071005dc0444017701d5005dc1634017705c7005dc1d5401770483005dc191c01770635005dc055c0cd100b7830b802de09e200b78392802de11e200b7830d802de0b2a00b782a7802de051200b783f9802de049e00b781888097a016b00ad005ac029c016b0065005ac005c016b0617005ac13c4016b0005005ac0d64016b00b5005bc02dc017703b9005dc00340177000f005dc165401770449005dc0a240177024f005dc0be404bd00b78457802de0c2a00b7830c802de023a00b78242802de0c3600b7827b802de0c2e00b78278802de0e4a00b78000802de12b600b78478802de0f9200b78282802de09b200b781a3802de0a3a00b78479802de116600b782a7802de0a1a00b782ca802de0b3a00b782dc802de001a00b78008802de064e00b783ec802de063200b781d0802de076600b781d5802de06fe00b781be802de05aa00b781ca802de076200b782f0802de0e5e00b781d7802de070200b7810b82012016b00ad005ac029c016b061b005ac13dc016b0617005ac13c4016b0725005ac23c4016b00b5005bc10bc016f03a7005bc0d1c016f000d005bc0ae4016f007d02ca402d6015a00b58053802d6002e00b58242802d60c3200b58250802d60c3600b5827b802d60c2e00b58278802d60e4a00b58002802d611e200b58282802d60a0600b58280802d609fe00b5826c802d6016a00b781dc802de07fe00b78308802de0b7a00b7822f802de081e00b78232802de003200b7830f802de08b200b7849d802de027600b783c1802de0c1200b78302802de0bfe00b782fc802de0be600b78326802de0bda00b78003802de002a00b78030802de00560690805ac1864016b04a1005ac186c016b04f7005ac185c016b04f1005ac1c94016b08f1005ac02fc016b060b005ac181c016b0601005ac17ec016b05f5005ac1384016b04dd005ac135c016b04d5005ac134c016b04d9005ac0d1c016b0797005ac1474016b02b9005ac0da4016b07bd005ac01f4016b0595005ac1594016b000d005ac000c016b0009005ac0a94016b03a3005ac1e24016b064f005ac2324016b05ef005ac0e94016b029f005ac18b4016b009f005ac006c016b053d005ac1fac0fd1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x607000bc1954002f05f9000bc17cc002f095b000bc10fc002f04f5000bc0f6c002f0359000bc1f24002f0619000bc1854002f039b000bc0474002f0043000bc1d44002f07ab000bc238c002f0799000bc1f34002f0423000bc1b44002f0863000bc0a6c002f02d104104003e000a000f81ac8003e11e2000f830d8003e0c2e000f827f8003e0a06000f82808003e11ba000f82f88003e0bee000f82fe8003e0c06000f82378003e0e22000f83928003e09e2000f827b8003e002e000f80328003e014e000f80568003e016a000f805d8003e0b2a000f805b8003e0116000f8007802ce016600d7806b80376084e00dd832480376088a00dd849d8037605f200dd806e8037e057200df812e8037e069e) (ReplayFast.packedGroup 2 0xbc0e64002f000f000bc23c4002f04e3000bc1054002f04e5000bc13a4002f04dd000bc185c002f061b000bc0014002f03f3000bc0acc002f0361000bc0004002f04df000bc1d7c002f0439000bc13fc002f0503000bc1404002f08dd000bc17c4002f05f7000bc194c002f0605000bc1824002f0783000bc24ec002f00bf000bc182c002f))))
def a18 : List (Nat × Nat) := [(7,0x7101820930180080032009), (11,0x7101c00a9052824c0fe07d0180080032009), (82,0x756357871012607f03e817006002f0100074034014), (91,0x7101f20c1057824c110028), (94,0x75638182dc10007f03e817007603701800bc03a00b), (100,0x3e41820be05e02e0158093030010005801e), (101,0x1b68d5e1c408e824c0fa07a030808003a019), (106,0x2d3827812601e)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd8355800360b8e000d80aa800360292000d80788003601e6000d8087800360406000d831a8003600b2000d80f780036096206468004c1864001308f10004c00040013000f0004c0f6c001300610004c0014001303f30004c000c0013081b0004c0d74001304850004c12840013095b0004c10fc001304d70004c1354001304d30004c0854001302170004c0ea4001304370004c0034001300150004c1654001306910004c204c0013013302974000e09b2000384788000e001e000382038000e017e000383058000e0c0e0003832a8000e0bf2000382f98000e0c9a000382f68000e11ba000382f88000e0bee000383298000e0c0a000383048000e0c2e0003830d8000e000a000381f98000e0566000380008000e07b6000382428000e0c32000382508000e0c2a0003824e8000e06c2000383e48000e0a0a000383e88000e0a06000382808000e09ba0003826b8000e09aa000382698000e09fe0003826f8000e0872000383af8000e07020003800b8000e0b2a000380068000e0006000980048006e11c6001b83128006e00c2001b80328006e0036008b82208022e0d0a008b80a88022e0af2008b80388022e0172008b80be8022e03aa008b82c68022e02e6008b83ae8022e109e008b81bd8022e027e008b81c68022e0c8e008b831a8022e128a008b80e18022e092e008b83348022e06ee008b80928022e08fe008b82418022e086a008b829e8022e058e008b81078105200370619000dc23c400370001000dc0f6c00370061000dc128400370617000dc256c0037043f000dc13d400370723000dc186c003704fd000dc1e5c003708b3000dc0da400370845000dc10540037001b0045c027c011706990045c196c0a850065847880196001e0065800b801960b2a006580088019608660065826c80196080e0065805f801960c1600658303801960caa006582fc801960be600658326801960bda0065826b8019609aa0065826980196001200658001801960c4a0065826e801960c2e0065830d80196000a006581f9801960566006581b08019600020065826f801960ebe0065821c8019609fe00658281801960a020065846e801960be2006582fb801960ca600658302801960c12006583c1801961276006581ed80196090a0065830c801960942006584ad80196087e0065827a80196087a00658391801960c2a006581af8019608460065808c80196010e006580518019600ca008b82218022e0116009181cc802460f2e0091828e8024606d2009180488029e0a7600a780d38029e034600a780d48029e118600a784318029e070a00a7817a822da012304850048c1274012300cf0048c0334012300d30048c198c012305790048c1634012300910053c0514014f014d0053c12fc0cf90065830c8019611e2006582118019601460065830a801960232006580008019607b600658250801960736006581708019600160065821b801960882006583968019602a200658067815e2002f04dd000bc185c002f061b000bc23c4002f0005000bc003c002f03f3000bc0acc002f0361000bc0004002f04df000bc1d7c002f0381000bc10e4002f03db000bc1214002f0619000bc1284002f095b000bc10fc002f04f5000bc0d64002f07c9000bc1854002f04d7000bc1354002f04d3000bc005c00cb07970032c110400cb01510032c0194014f04230053c0464014f008b0053c110c014f08950053c0b84014f08230053c0dac014f04370053c14bc014f01a50053c04bc014f05510053c05f4014f01850053c01b4014f0109029d4022e0c32008b830a8022e0232008b84788022e0002008b80078022e07b6008b82208022e02a2008b826c8022e080e008b805f8022e0c16008b83038022e0caa008b82fc8022e0be6008b83268022e0bda008b827f8022e0a06008b82808022e11ba008b82f88022e0bee008b83298022e0c0a008b83048022e0f06008b82428022e0942008b82828022e087a008b830e8022e093a008b83e48022e0c36008b830b8022e0fa2008b826b8022e09aa008b82698022e037e008b80528022e017a008b80848022e00c6008b831a8022e0196008b82ac8022e08e6008b83128022e08f2008b83a98022e019a008b80ee8022e0b1a008b83aa8191a00cb06170032c186c00cb02b30032c256c00cb08f10032c10fc00cb04f50032c000400cb07f30032c177c00cb03090032c092410750017826e8005e0c2e0017830d8005e11e2001780028005e001e001781f98005e0566001781b08005e00020017826f8005e0ebe001781c08005e07b6001782428005e12b60017821f8005e06b2001782818005e0a020017826b8005e09aa001782698005e09d2001782768005e06d2001782718005e09ca0017800b801960882006583f880196103200658111801960ea20065829780196043600658412801960086006581b982132008708f10021c1054008707a70021c186c008704df0021c1384008702af0021c1854008706190021c11040087000b0021c0474008704ff0021c140c008705010021c2374008705f10021c17dc008706530021c1814008706090021c1e0c008700010021c0f6c008704a10021c14140087043d0021c1874008707c90021c185c008704230021c166c008701a30021c1e34008703290021c0dfc008700430032c14ec00cb07f50032c03cc00cb00b10032c07f403d5004382508010e019e004380ff8010e00da00438086807b2002f000f000bc23c4002f04e3000bc1054002f04e5000bc13b4002f04e9000bc1374002f0617000bc186c002f0005000bc0fcc002f02b3000bc0d84002f0001000bc137c002f075f000bc0e04002f0439000bc256c002f043f000bc13d4002f03db000bc1f24002f0619000bc1854002f04d7000bc1354002f04d3000bc005c008704430021c2254008703090021c0b84008707bb0021c208c008707f70021c0dac008702590021c0c54008704370021c0cb40087052f0021c108c0087037d0021c0694008707a70021c04640087075d0021c0614018d) (ReplayFast.packedGroup 3 0x5f30004c1934001305ed0004c185c0013095b0004c10fc001304f50004c0d64001307c90004c0024001b00070006c238c001b08df0006c1614001b02150006c0e04001b04370006c108c001b01ab0006c17ac001b01ff0006c0314001b00c30006c0274001b0837020a4002611e20009800080026001e000981ed80026000600098034800260c32000980df80026000a000981f9800261036000981ae800260c2a0009808e8002607360009846e800260be2000982fb800260ca600098302800260c12000982428002609420009828280026087a0009830e80026093a000981b0800260f920009830b800260fa200098281800260a020009827f8002600c200098004800360846000d805180036014a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd83cb800360a3a000d81a2800360866000d83de800360022000d82ca8003611c2000d8111800360a1a000d83c681e52001308f10004c00140013000f0004c0fcc001300030004c206c0013035d0004c1854001306190004c0004001303db0004c01a40013011d0004c1364001304070004c02fc0013060b0004c181c001306550004c17e40013) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x384788000e0c360003830b8000e0a0a0003826c8000e000a000380078000e087e000381f98000e09ea000381598000e000600098004800360882000d80408003609fa) (ReplayFast.packedGroup 0 0xe12b6))))))
def a19 : List (Nat × Nat) := [(1,0x3880930180080032009), (33,0x3880fe07d03d01c80c005f02f015c0ac04981f00e205e0180090040014)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x361002cc12ac00b30581002cc1ad400b3061f002cc01c400b30393002cc184c00b30057002cc0cf400b30309002cc0df4062d000d8001800360c2a000d824e8003606c2000d80008003612b6000d8478800360f92000d830d800360c32000d830b8003611ba000d82f8800360bee000d8282800360fa2000d8281800360a02000d826e8003609fe000d826f80036087e000d832980036087a000d81ed8003609ea000d8302800360c3a000d825080036090a000d8304800360f06000d8006801660882005980078016607e6005981598016600860059802d8016600ae0059807a8016601e2005980298016600a2005981be8016600b20061822180186003600618184801860872006183af8018602a20061809f80186070200618170801860c8e0061821b801860c6a00618031801860b020061835a80186038600618334801860ada0061804c80186092e006181c980186099a006180918018602e6006182af80186062a0061837e80186025e0061809480186025a0061819c80186071200618458819aa00b308f1002cc110400b304d9002cc101c00b300bf002cc182c00b30607002cc195400b305f9002cc17cc00b3064d002cc17b400b308dd002cc17c400b305f7002cc194c00b30605002cc182400b30619002cc000400b303db002cc128400b307c9002cc1c8c00b30505002cc1f4400b30503002cc140400b304d7002cc135400b304d3002cc13fc00b301bf002cc016400c306350030c191c00c301550030c1d5400c304cf0030c075400c306650030c15e400c3006b0030c11dc0c490059830c80166037e0059846e801660be2005982fb8016611e200598329801660c0a00598304801660002005981ed8016609420059828280166087a0059830e80166017e00598305801660c0e0059832a80166029200598031801660b02005980528016603ee0059811082002008708f10021c1104008704ff0021c140c008705010021c2374008705f10021c17dc008706530021c1814008706090021c1e0c0087093b0021c0004008703db0021c1214008706190021c1284008706150021c1274008707c90021c1c8c008705050021c1f44008700710021c03e4008701d30021c07d4008705810021c18d4008700170021c006c0087039b0021c0474008701bf0021c1d54008706470021c02ac008700530021c06f4008704230021c246c008700f70021c0e14008707650021c1c84008700870021c10540087092304314006e12b6001b84788006e087e001b80088110a002f0505000bc1f44002f0503000bc1864002f08f1000bc0004002f03db000bc1284002f0485000bc01c4002f0581000bc18d4002f017b000bc185c002f061b000bc0acc002f08dd000bc17c4002f05f7000bc194c002f0605000bc1824002f0361000bc1f24002f0501000bc1374002f04ff000bc137c002f0439000bc1d7c002f0151000bc0e04002f0175000bc04fc002f013d0323400460c2e0011818480046112a0011830d8004605660011827a800460c320011826e8004609be0011819d8004605be00118294800460eda00118198800460b1200118153800460a22001183c98162a001f08dd0007c17c4001f05f70007c23c4001f06530007c1814001f06090007c0004001f03db0007c1214001f06190007c1284001f095b0007c10fc001f06150007c1274001f03610007c1414001f07d10007c140c001f05010007c13fc001f004f0007c017c001f00830007c016c001f04430007c01c4001f007f0007c03e4001f08950007c1d04001f05810007c0dac001f06350007c1bb40c8d000d846e800360be2000d82fb8003611e2000d8329800360c0a000d8304800360002000d81ed80036090a000d830c800360942000d830b8003612b6000d821f8003609ea000d8001800360c2a000d824e8003606c2000d8391800360c36000d8282800360fa2000d8281800360a02000d827f800360f2e000d80058003606d2000d808e80036001a000f81f98003e009e000f802f8003e00b6000f80388003e00fe000f832e8003e0bce000f83f18003e0e72000f82568003e0c6a06468006c186c001b04fd0006c23c4001b00010006c0f6c001b04850006c256c001b043f0006c0d84001b06170006c1374001b04df0006c0acc001b00090006c1d7c001b03810006c003c001b00110006c0014001900118005800460736001184ad8004611e20011821f800460c2e0011827a800460c36001183cb8004606d20011828e8004609fa001181cc800460a0a0011826b8004609aa001182698004609b20011828680046063a001184598004611a600118057800460086052e8007c256c001f08f10007c10fc001f06170007c13d4001f061b0007c1e5c001f03690007c1474001f00010007c0f6c001f04850007c000c001f06150007c1274001f03610007c1384001f04dd0007c0c2c001f05b50007c0a94001f03150007c0dac001f02510007c0df4001f05950007c015c001f009700494003611e2000d821c800360c2a000d830c800360016000d808e800360736000d84ad80036087e000d830b8003609ea000d830d800360f2e000d81b48003609fa000d827f800360a06000d82808003611ba000d82f8800360bee000d8329800360c0a000d8304800360f06000d8238800360a0a000d821e800360c3a000d80008003607b6000d83e48003609ae000d826a8003609a6000d81c2800361192000d82dc8003611c2000d820a800360b2a000d80068003e0686000f82978003e011a000f83738003e03da000f80f58003e038a000f80dd8230a001b051d0006c13f4001b03990006c0c9c001b03130006c0c64001b037f0006c0df4001b03950397400260c2e0009830d800260566000981b2800260a3a0009827e8002607320009827a8002612b6000982828002609ba0009826f8002609b2000981a2800260f7a00098002800260a820009819380026063a00098286800260b72000981898002605d200098172808b2000b05050002c1364000b059d0002c1e340a19) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4a30032c0e6400cb061b0032c13dc00cb06170032c13c400cb07250032c000400cb08f10032c1f2400cb05050032c1f4400cb05030032c0cf400cb08950032c0c2400cb07a30032c0ae400cb07bb0032c0dac00cb00850032c165400cb064b0032c024c00cb0151040e401860a0a006183e8801860a060061831a8018612b60061827f801860a02006183c18018612760061842d801860f020061830d80186001a0061827b801860c2e00618278801860e4a00618001801860c2a0061824e8018606c2006184788018600b60061802b8018600a60061832380186094a0061809f801860c3e00618325801860c26006184ab8018606a20061818480186010a07a2802cc121400b304a3002cc13c400b3) (ReplayFast.packedGroup 2 0x59824280166001a00598001801660c2a0059824e801660002005984ad801660f920059830c801660c2e00598282801660a06005982808016609fe005983c0801660f060059849d8016610b60059802c8018600c20065803880196012e006580e98019600ca008b83098022e08ce061e8032c186400cb))))
def a20 : List (Nat × Nat) := [(2,0x3e41da0e605f02f0176093), (4,0x3880fd07c838413e093), (6,0x3880c004980c0040019), (7,0xe2030012607d010007c032008), (8,0x7101fe0f9070827c12607e), (11,0x1c408c838018009f04981f4040019), (13,0x3880e1060027c12607e), (33,0xe204641f80c004f824c040019), (44,0x6af0e2024c0fc07d018008003a019)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x35846e800d60be2003582fb800d60bfa00358301800d608de00358388800d609ae0035826c800d6006a0051842d8014607fa005181f38014608d20051849d801460af60051825080146090a0051847a80146066e005184888014606360051846c801460ac6005183e3801460c920051803c8014606de00518133801460a420051820e80146076e005183c6801460b5200518010801460656005181708014606fe005182288014600d6005180988014600de0044801ac186c006b000d001ac13dc006b0617001ac13c4006b0725001ac000c006b0615001ac1274006b0361001ac0004006b08f1001ac1f24006b033d001ac2254006b0309001ac1e8c006b02b9001ac1ab4006b07bb001ac0214006b0573001ac0194006b0717001ac0cc4006b037d001ac0fa4006b03b9001ac16f4006b045f001ac1164006b0381001ac1214006b013b001ac015c006b017b00b8400560c36001580068005609ee0015830b8005609e200158392800560006001581b0800560002001584ad8005611e2001583e4800560c32001582808005609fe0015825180056002a003581f3800d607a6003581f5800d600320035819e800d6112a00358184800d600f2003581f0800d600ca0035815c800d60f76003581cf800d606fa0035816c800d60586003582b9800d610a600358198800d6115e003581c0800d605c2003581ec800d607be00358098800d6006a005180b88014602f20046800ac1864002b04a3000ac0e64002b061b000ac0034002b04f7000ac000c002b0615000ac1274002b0361000ac0004002b095b000ac1f24002b0617000ac13fc002b0503000ac1404002b08dd000ac17c4002b05f7000ac17f4002b0603000ac11bc002b0711000ac136c002b04d9000ac1214002b0059000ac1824002b0605000ac17fc002b05f9000ac17cc002b0879000ac014c002b0149000ac018c002b0581000ac1ad4002b01c3000ac01c4002b0099000ac0444002b01d5000ac0e4c002b04cd000ac072c002b005b000ac015c002b055b000ac03bc002b00f1000ac0144002b037d000ac171c002b036f000ac123c002b04c9000ac1e14002b064d000ac17b4002b0015003ac01e400eb057b003ac0c7c00eb08e3003ac019400eb085b003ac189c00eb0637003ac139c00eb04e5003ac107400eb075b02ca4005606fa00158242800560c36001580068005609ee0015830b8005609e200158392800560006001584ad8005611e20015826b8005609aa001582698005608d60015800c8005608b60015803d800560282001581dd800560896001580308005600ea0015800e80056002a06248030c0c4c00c307dd0030c0e2400c3068d02ca4014e00b2005383048014e0c0a005382ff8014e0bf2005382f98014e10f2005382428014e0c36005380068014e09ee0053830b8014e09e2005383928014e00060053830a8014e093a005381b08014e12b6005384788014e11ba005382f88014e0bee005382fe8014e0c06005382378014e0a0a005382818014e0a020053827f8014e00c2005380388014e00b60053802b8014e00a6008b80458024608d6009183098024608ce0091800c802460c3e0091822d8024612760091809f802460c6600918322818c20117037d0045c0d840117095b0045c2374011705f10045c17dc011705fd0045c180c0117046f0045c140c011705010045c13fc0117057b0045c01940117085b0045c115c0117093b0045c04fc011706330045c19140c610065830d8019609ee0065830b8019609e2006584ad80196067a006583dd801960abe0065828f81ec200c300590030c182400c306050030c17fc00c305f90030c17cc00c308790030c121400c306190030c128c00c3061b0030c003400c304f70030c185c00c304f10030c000c00c306150030c127400c303610030c256c00c300610032c01e400cb057b0032c238c00cb00650045c016c011700570045c0df40117008b0048c0cf4012307bb0048c157c0123051f03d84022e090a008b830c8022e0946008b80008022e12b6008b830a8022e081a008b82318022e08ae008b80a88022e0ab2008b809f8022e0af2008b800e81d5a00cb05030032c0e6400cb00010032c13fc00cb000d0032c15ec00cb06850032c016400cb06090032c181400cb05ff0032c17e400cb05f30032c238c00cb04850032c186400cb04a30032c256c00cb061b0032c185400cb04d70032c135400cb04d30032c136400cb00cd0032c01940117040d0045c115c0117064d0045c0544011705590045c17b40117006d0045c15e40117035b0045c219c0117001d0045c041c011701090045c18940117041d0045c249c011707fd0045c10b401170285044f4019603a60065806680196012e00658006801960af60065802c801960c1200658302801960bfe006582fc801960c32006582518019607320065830d8019609ee0065830b8019609e2006583928019600060065830a80196093a006581b0801960002006584ad8019611e2006583e48019611ba006582f8801960bee006582fe801960c060065823780196067a0065844a8019606120065815c801960f76006582af8019606d6006582ca801960ae60065828f8019601260065836b801960662006582c580196103a0065843a8019605c2006584578019602a2006583f7801960c86006584008019608a60065801a801960232006580d28030a00c300590030c182400c306050030c17fc00c305f90030c17cc00c308790030c121400c306190030c128c00c303990030c186c00c3000d0030c13dc00c306170030c13c400c307250030c185400c3049d0030c000400c3095b0030c23c400c305030030c135c00c304d50030c134c00c304ff0030c136400c3046b0030c104400c300190030c193400c3045b0030c1a1400c3007b0030c17b400c301510030c156400c303bb0030c21a400c3006d0030c15e400c3035b0030c007400c304210030c041c00c301090030c189400c305c30030c033400c301d30030c249c00c308010030c0a1410f9) (ReplayFast.packedGroup 4 0x6b0615001ac0054006b004f001ac1864006b011b001ac0d94006b0617001ac0034006b04f1001ac1c94006b0003001ac1274006b0361001ac0004006b095b001ac23c4006b0505001ac140c006b0501001ac135c006b04d5001ac134c006b04ff001ac1364006b046b001ac0fac006b0613001ac1044006b0467001ac1284006b0485001ac017c006b061f001ac016c006b093b001ac01c4006b007f001ac1e0c006b094d001ac179c006b0609001ac2174006b0605001ac17fc006b05f9001ac17cc006b064d001ac17b4006b00350028c0d4400a306ad0028c0eec00a3086d0028c1a7c0c4900358000800d607d6003584ad800d608d60035830d800d609ee0035830b800d609e200358392800d611e20035822d800d60afa003580a8800d6068e046c800ac186c002b000d000ac13dc002b0617000ac13c4002b0725000ac000c002b0615000ac1274002b0361000ac0004002b095b000ac1864002b0505000ac1364002b0015001ac00d400a3046b0028c100400a303eb0028c11b400a300090028c128400a304850028c0d1c00a3051d0028c01ec00a307bd0028c0eec00a300050028c0c9c00a305410028c0dfc00a3031d0028c00e400a3050d0028c108400a305b90028c008400a303130028c01ac00a3037d0028c01c400ad0035800a800d60c3600358006800d609ee00358392800d6000600358000800d612b600358478800d60c320035830b800d609fe00358281800d60a02))
def a21 : List (Nat × Nat) := [(10,0x71012607e018008003c019), (26,0x7101fc09303f00c0040019), (48,0x9404001f20f406c032417009303c00c004c008)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x1d808e80076093a001d826b8007609aa001d82698007606e2001d848b8007611ee001d82ca80076085a001d8043800760346001d8361800760056001d8017800760c4a001d800e8013e1066004f804a801120047095b0011c000c0047000d0011c0054004700350011c011c004704570011c0124004703b70011c13640047040d0011c13fc004705030011c14040047085b0011c24ec004707830011c1824004706050011c17fc004705f90011c17cc0047064d0011c17b4004700010011c0f9c004704850011c1864004704a10011c18540047011d0011c0e6c0047049d0011c1f240047061b0011c135c004704d50011c134c004703990011c0544004705590011c0d5c0047006d0011c15e40047035b0011c008c009f001d0027c0084009f01090027c113c009f06250027c1074009f05c30027c173c009f00cd0027c0984009f092702164011e12b6004780248011e076e004781fe8011e0c360047827b8011e0c2e004782788011e0e4a004784788011e0f920047830c8011e0c2a0047826e8011e09be004784ab8011e04760047840d8011e0b4e004782a28011e0696004781508011e045a004781ae8011e08a2004782348011e08ba004781c08011e0266004780d08011e008e004f80f9817aa0093095b0024c0ff4009306150024c18640093011d0024c0e6c0093061b0024c13dc009306170024c13c4009307250024c23c4009307c90024c1ae4009302390024c01ec009303530024c0aec0093034b0024c1174009302930024c0a2c009304690024c1074009306d10216400d609b2003584ad800d6081a0035827f800d60a0600358280800d610b60035849d800d60f0600358304800d60c0a003582ff800d60bf2003582f9800d60c9a003582f6800d60002003581f3800d6090a0035830a800d60c320035800a800d6023a0035830d800d6001a0035827b800d60c2e00358278800d60e4a00358001800d6093a003581b0800d611e2003581b2800d6009e0035802f800d600b600358038800d600fe003584a6800d60bca0035842e800d602c600358029800d608ae00358471800d6009206b8800ac186c002b000d000ac13dc002b0617000ac13c4002b0725000ac000c002b0615000ac1274002b0361000ac0004002b095b000ac23c4002b0619000ac140c002b0501000ac13fc002b04d9000ac0054006b0365001ac046c006b004f001ac00d400af0051002bc103400af085b002bc0f9c00af093b002bc121400af0783002bc016c00af0609002bc01c400af007f002bc181400af094d002bc17fc00af085d002bc17e400af05f3002bc193400af05ed002bc014c00af08e3002bc1ae400af0337002bc0d0400af0469002bc00b4007d0053830c8014e00be005382508014e0c2a0053808d8014e00020053826b8014e09aa005382698014e10da0053834f8189200a3061b0028c13dc00a306170028c13c400a307250028c000400a308f10028c0cf400a303090028c1e8c00a302b90028c02140af9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6330015c18c40057058d03224007612b6001d800180076001a001d800a80076006a001d80238007608ae001d802480076076e001d809d8007609b2001d82068007609fe001d8281800760a02001d842d800761276001d83c1800760c12001d8302800760bfe001d82fc800760be6001d8326800760bda001d80008007607ce001d830a800760c32) (ReplayFast.packedGroup 1 0x10c008c004304690010c0d240043045d0010c04ec0043001d0010c1074004300210015c01ac005700450015c05140057014d0015c01740057))))
def a22 : List (Nat × Nat) := [(10,0x38809303f00c0040019), (14,0x1c407e83e015a09303880c0040019), (16,0x70234c871023810107c03681ac0d4060827012609003c018407803801b80c004001d00c8050022008), (26,0x7101f0093018008003e019), (35,0x3880f8070830412607f018008003c008), (36,0xe203e018209304881fc06001e), (40,0x1c407f83e418209e04c024c0fc020), (41,0xafc1c408f047012602000f807402200a)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1204 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 2, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1204 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<66) : outRef i%2≠0 → outRef i/2<1204 ∧ newAt (outRef i/2)=i := by
  by_cases he0_1 : i<64
  · have h := routePg0 ⟨i-0,by omega⟩
    rw [show 0+(i-0)=i by omega] at h
    exact h
  · have h := routePg1 ⟨i-64,by omega⟩
    rw [show 64+(i-64)=i by omega] at h
    exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<66 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<66 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<66 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<66 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<66 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<66 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<66 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<66 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<66 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<66 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<66 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<66 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<66 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<66 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<66 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<66 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<66 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<66 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 52, newAt (1152+i.val)<66 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1204) : newAt i<66 → wantedMask (newAt i)=get4 s23 i := by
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
theorem oldPg0 : ∀ i : Fin 64, outRef (0+i.val)%2=0 → outRef (0+i.val)/2<7197 ∧ wantedMask (0+i.val)=rootMask (outRef (0+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg1 : ∀ i : Fin 2, outRef (64+i.val)%2=0 → outRef (64+i.val)/2<7197 ∧ wantedMask (64+i.val)=rootMask (outRef (64+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldEq (i : Nat) (hi : i<66) : outRef i%2=0 → outRef i/2<7197 ∧ wantedMask i=rootMask (outRef i/2) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H2_R2.H1 := by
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
