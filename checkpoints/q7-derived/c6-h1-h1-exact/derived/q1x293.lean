import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2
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
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x2c6c20107fcc5a07f4c566f1dbb0069019f2d5419e2d74b56049cb53111873f109c4261c889b710f443c1ca8729108c8936ebdbae6e441f61e9c1f31e81b90065419617e45ef04780010b9810f07902d2042c10a07801df028009f074c187066818f06241880264096040810103f80fd else 0x49cc75a1d6528911ac464458115711a84690c091ce4715bb670a9c22705dc0c6fd9bda6f31bb56e609f62804edc2714dca3b6dc0b1ec8c671eb0fa36ecc5c71814b6417f845c1140c16113cd10114cc0c302cdc11158c0f1134c0e3404c067025bd76ec9b950bb82f46fc9bc86ec5b94) else (if page < 3 then 0x7229c8070e5c277075c126fedbe06f49bba4d38ef03bc8ef73bc4ef63be134170e0de137acded37b922b37a8dec4d68d2434b11d4473d32a4d60c2830b916e30a8c2930b0c2b70ddbb86e71248700c9d727789e048749e148789dd4a309df4ac51ca47348ca49d88ce4abc75c1d60757 else (if page < 4 then 0x582d5b256c55065825619582960658155ce56dd5cc56e95b8549551654490a042850a44c390a2429530f42a53124e5d0a3429931042a93134e610ac4c51399723dc8e7209c3b70c5c297051bfd6f89bd46ef1ba04b4d2d54dc5c8d7205c3a7079be16eedb9f3ed8fb83f00fb73efcfc2 else 0x54dd53554c9a5d421d096423199b60ad9555f20fc93f3cfc83f38fc73f357563bf4f043bf0f033becf0263bd6955a518e4638d9535a61686639d92b5a4d92a638566c5e5565e608567259c579f59857f35fc966a5e4974057117d75f497ce5ea5522547573c54817625ce175f59e5514))) else (if page < 7 then (if page < 6 then 0x66819a865f59856b419846b4db336d1996365899696b1993d64f19456ac98fb63e9901618986060e9abd60fd83d6c05805602d80a6025aff6bd17bc5f057bb6a017be5ef5adc69f17c05ee9a7f5efdae75aa96a45a8da7a5a99aa45aa1ab86a7520747f920248051ff698da8a6a05a79 else 0xf043a30e503830d783490ccc31b3b8141350193f44f793d94ef53b84e7d3734da93514c552d84b152b74a9d2944a012564474f3138ecd2d30bcae529249e323507b81d8060b16bc46e0c1c27d06c1b1c68e1b4a68d1b1d68e5a3a6c81b4c6d619e267859ed6be1af66be9af76bedaf9) else (if page < 8 then 0x3318ca62fd4bf32fc0bed2f7cbc42ed4b8c2664995264098c261897c25bc964256c94d247c90e23f488121f887a21d8870219c85d212083d204c8021fb47cc1c187031bf86fa1bd06ec1b786d51b306ba1a3067d19b0643153054714f451d13484c112c040a101c4020ff83f60fb03d0 else (if page < 9 then 0x16a8b1902f4b1716800af16784b2127c49e07981d1041410303f009d026009e0219cda73513e14f253c24eb93ac4ea13884e153804bf92f74bc12eb4b951fa47dd1f3477d1bd46d91a4453914c452507041b1066418105a413903f40d902d36b4daa3694d8e35c8d5b33c0ced33a0cd1 else 0x67417fd64c99cf66617b263c59975cc974d671174666e988061f587961e17415ced6e555d54c451c927c49ed32e4ed93a94e913a331a935b31a5357446d33c4ce8b232c893284c993404c947b64ac92ae44605ad4ad529149e92713e908be3458fa23b607493070ed616b8b241698ff7)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x5e3c55a374c144526984356756bd67a16b35ae478438e9ab552149f316e45b7170173316ed08242156b12cd4a0d4009006381d063625cce65d69751581188f5ea9658609149b6b8db54624d89262458905f89a946c097e36c0177a6ba1a686b99add694dadb5ae9ae96b79ada43510d5 else 0x483062b22248881c3c70e052d3344ce53224c8526d47051c0002002d0c253964d540dc454d3d24e853a26734f9a6654ecb50113f3736dcd17341ccd732dcc8731dcc4730dcc072fdcbc72edcba72e1cb772d1cb172bdcad72b1cab72a1ca77299c9d726dc957251c9305f53db0a9d000) else (if page < 13 then 0x364b321714b2f0b0cd033c259721ce4f0f26c4d1d605d54d120c0152978a55004c4961254025162458a15f45853f54fd43f4ce44390ce42314d2992bc0b502d393454d0cdb636d4cfc33ecbfe2ff4a214d8509a42649a926a055717a45e8166d3b14ecd3b44b7130c4c3525b4a1d20a else (if page < 14 then 0x5d389b21d382a417595f8301cb3a1574ed030d8ed13e74ecf229041604fdab356718b53ba0a001100c1d1180f061cb96763b8d65d271c5b41dc829c568966e0ae05533041a0e393cfba4f30e105eace003f74ee930c45d21c600d611d076a273841b4028d040aa82950b09cd5422c14a else 0x3034afc36d0db83ea8db9306cb2b1d981ea174cd1407e8fab169cd15342cafd10940ab1cd0735058167f10ecfa00b00ed449658891dcd7f8621588242798844bcd2f4420187f02142843c416bb5ae0df50ae82ab0acd417609594008610920a002b727a169d1c8d38b6269cd74408c03))) else (if page < 17 then (if page < 16 then 0x67d578e5e3178a69bd7894a5da9957c15f662d95015055a06681da0957cd5f553cd89863818db5051a9b648d89d508d9226c1c10e283c166425016b0a598960584ee715b4fa642110813ed10983ef47332bd4b0030c811a17407311088c3a3bcc149372cb292ba0c1205d01eb2cc443f else 0x53c17a475817b3c5d00b4024fe43f7c84a0ad8a1a48fca1c286023c05b01683c50f1504f100340102920a5c2a10ac92403820e090a4014804e82130540554053833705019ec66b99e65cc55976134154686d5995655a1d6529b1a58e948752114f568f54fc56ad5af66e5a0567cda0c) else (if page < 18 then 0x1c5c5dd1798598177c5933ebcfff5f2d8b265d19b76130112045d67367618423ee5b1159a107641ed9dc676ca07055d9d6599d07d42401b8090d8e2670d5a055017c46bf153f50f567e679c73a10a415b04f85b6282ca050568a0c27947163c60fd83c4cf12157c11507ec1ed5ff907e else (if page < 19 then 0x3b654f17375cde72f5cd3733dcca7319cc272f854f625176d16c53363b95af5627cffe62289db5e5d753223975400e822a5d0818a3600ddc37396b056415980a690ce16c8c082bd055c1704d171c7cfdb341940905c8b2d2cb81593ec8fbc2fe0df2302416d3ef907833d507502b0ae9 else 0x73a88925d6d78323488d723597c7230c88c376587c248c6e942b52834a092f2305d7805f997815e09888608c66e05d419c62393ed675125e03808b215d48d33b4d8873069677253d7905f1924e42b87711598f0c323587e38b589c5e7516f4d34fe142c99ee677d7a262548d53bd188b)))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 2 then (if page < 1 then 0x96639387260e4a0222026c03c8c7e05c62e1010e8b7e16f82de82638b62000e026458d0aea15d02b985720ae015a82b100258a9e00a6004444e005f024e0d04018801b105400bc0e4806b0ba415f826504540082009c032833801460024175000d008a05a40e001be030802e005b00aa03a2061403a001f else 0x11201fcc15023d03760294026966c02ae5080075800f27bc4ed8083937a01164d5897f0095004a03c40969244248446888c4117822ec45b08b4116422bc45408a71144228444f889e113a227044d8898111c222c0acc143809f01ce03d41008ee21dbc3b207630ec41d84001403e8037007602840148035) else (if page < 3 then 0xda02ed3ed01254d349760033a506497892e925a04374938084d16f017142c8857002a817d41fc00cc252a09a410c8080ffe009704367f08fd71f6a066e01a4fa7001309367868f0c1de8005676c802c9da63b487160e2a1c50388801bce0b0017009e6ed0dc41b4236086af0d421a7a02ea6890c7c0139 else (if page < 4 then 0x733ce671cca39927318e629cc2398272f8e5e9af533dc053acef99de33a8627cc4e0091b12a6250000588e3114621c010c101b0fc61f0002d87b30a2608c011c34aaf8e5f1801457a22f3a5e5c197c0bb80150006bbf175b00495d50ba9829f80bf59f003a567700a700aeb30000c819d003a06e54f22924 else 0x39c67388e6f1cdd39b87364e6c1cd339a4)))
  (v >>> (15*(i%64))) &&& 32767
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x1f804504240390424109042410902380bf006009e02e4011042410900801090424095031c0ad008c0da022c07900940d0037800b03980130424109010c109011004002a801d0068109025c041004806b042410900000c300700c502300d4027002201d000c038800e00bc046034c0ea else 0x4241090424109042404e042406a042410901d40ca013c109042410904241090424109042410904241090424109042410904241090424109033010902f81090424109042410904241090424109032007a003c042014010900e802e029006c0424109042410901bc07f04241090424109) else (if page < 3 then 0x4240ac0424109035408304240b00424109042400a042410904241090424109042410901dc10904241090424109042410904241090424109042410904240800424109042410904240690424109007c0bc03b4109042410904241090424109042403b0424109042410901c41090424109 else (if page < 4 then 0x424109042410904241090424109042410904241090424109042410904241090424109042410904240030424109042401904241090424109042410901ec0c204241090424109042410904241090424109042410904240c40424109042410904241090424109042410904240020424109 else 0x424109042410904241090424109042410904241090424109042410904241090424109042410904241090424109042410904241090424109042407c04241090424109042410904241090424109042410904241090424035028c109042410902c8109042410904241090424109039404d))) else (if page < 7 then (if page < 6 then 0x42410904241090424109042410904241090424109042410900dc109042410904241090424109042410904241090424109042410904241090424109042410904241090148109042410904241090424109042410904240f30424109042410904241090424109042410901441090424109 else 0x42410904241090424109042410904241090424109042410904241090424109042410904241090424109042410904241090424109042401e04241090424109027c1090424109042410904241090424109042410904241090424109042410904241090424109042410904241090424109) else (if page < 8 then 0x4241090424109042410904241090424109042410904241090424109042410904241090424109042410904241090424109042410904241090424109042410904241090424109042410904241090424109042410904241090424109042410904241090424109042410904241090424109 else (if page < 9 then 0x4241090424109042410904241090424109042410904241090424109042410904241090424109042410904241090424109042410904241090424109042410902d01090424109042410904241090424109042410904241090424109042410904241090424109042410904241090424109 else 0x424109042410904241090424109042410904241090424109042410904241090424109042410904241090424109042410900c4109042410904241090424109042410900fc1090424109042410904240a904241090424109026c109042410904241090424109042410904241090424109)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x4241090424109042410904241090424109042410904241090424109042410904241090424109042410904241090424109042410904241090334109042410904241090424109042410904241090424109042410904241090424109042410904241090424109042410904241090424109 else 0x4241090424109042410904241090424109042410904241090424109042410904241090424109042410904241090424109042410904241090424109042410904241090424109042410904241090424109042410904241090424109042410904241090424109042410904241090424109) else (if page < 13 then 0x4241090424109042410904241090424109042410904241090424109035810904241090424109042410904241090424109042410904241090424109042410904241090424109042410904241090424109042410904241090424109042410904241090424109042410904241090424109 else (if page < 14 then 0x424109042410904241090424109042410904241090424109042410904241090424109042410904241090424109042410904241090424109042410904241090424109042410904241090424109042410904241090424109042410904240dd04241090424109042410904241090424109 else 0x4241090424109042410904241090424109042410904241090424109042410904241090424109042410904241090424109042410904241090424109042410904241090424109042410904241090424109042410904241090424109042410904241090424109042410904241090424109))) else (if page < 17 then (if page < 16 then 0x4241090424109042410904241090424109042410904241090424109042410904241090424109042410904241090424109042410904241090424109042410904241090424109042410904241090424109042410904241090424109042410904241090424109042410904241090424109 else 0x4241090424109042410904241090424109042410904241090424109042410904241090424109042410904241090424109042410904241090424109042410904241090424109042410904241090424109042410904241090424109042410904241090424109042410904241090424109) else (if page < 18 then 0x4241090424109042410904241090424109042410904241090424109042410904241090424109042410904241090424109042410904241090424109042410904241090424109042410904241090424109042410904241090424109042410904241090424109042410904241090424109 else (if page < 19 then 0x4241090424109042410904241090424109042410904241090424109042410904241090424109042410904241090424109042410904241090424109042410904241090424109042410904241090424109042410904241090424109042410904241090424109042410904241090424109 else 0x4241090424109042410904241090424109042410904241090424109042410904241090424109042410904241090424109042410904241090424109042410904241090424109042410904241090424109042410904241090424109042410904241090424109042410904241090424109)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then (0xda02d0158097580ec05600bec05e02b005eb01d80b4057d80b405600bec05e02d015ca423b2908ce901880a4013880a404a009d2031014809e901380940139c06e02f013e701b80a404fb80a404e007dc05e029013e102080840238408202100ce1010806402304042019008e101080740338408202100fe1010807c0230404201f008e1010807c0330404201f00cc201f00c80460808403e01d8f84663a1198e8446d80ec03600bb603b00f806fb00f806c017d807c03a01b8c8446c806402a00984032017004d701b807c02f5c06e01900bee01900b801f700f806402f3c05e01f007de01f007801ef00f803c0177807c02200f9e011007801ef008803c00f7804401e00bf804401e00bb402200d002f402200d002da011006802e100c804401324052019004c9014804401324032011004d20190088026900c802400b4804401200592019004801e900c802400f48044012007c8044012007,0xad00aa20a740a470a1909ec09bf09a9099309650938090a08dd08af08810854082707f907cb079d076f0741071306e506b70689065b062e060005ea05d405be059005620535050804f204c404970469043b040e03e103b303860359032c02fe02d102a40278024b021f01f201c501970169013b010e00e100b400860059002c0000) else (0x1e40c205902af902c815c033840b205700cf903081640afc40c2051008e10288124023c40c2051024e10288134093c40a204f008e1028813c023bc0a204f007fd036817409b840ba051026d242334109dd0426f41097d0425b41094d0423f4108ed0423341088d0018004101f00f007003001050018008002080f80780380107f01f80ec06ff80ec06e01ffc076037017c101f80ec06f3b096dd81ec07601bbb03d80ec0577603b015806eec0f603d01dcdc2333603b00f8070037019009802d6e07701b805edc0ee037013db80dc04e017e20410188047880c4052011e204101880a6080c4052011e204101880b6080c405a011e203101680a6080c405a029e204101880be080c405e011e203101780a7101780a40230406202f014c101880bc05b880bc05a0299784b65e11f9784665e111de02f013803f780c405e00f9684a65a11d9684665a111,0xa450a1709e909bb098d095f0931090308d508a70879084b081d07ef07d907c307ad07970781076b0755073f0729071306af064b061d05f005c30595057f0550052104f204c304ad0449041a03eb03bc038e03600332030402d602a8027a024c021e01f001c2019501670139010c00f600e000ca00b4008600580042002c00160000)) else (if page < 3 then (0xbc85c6f2161bc8506f2137bc84bef212dbc84a6f211fbc8476f2119f207703a81a7b819c0ae037fe07702b80dff81dc0ce037f207702b80dfc81dc0ce037fe07903b80dff81e40ee067b88507f81bc09e02ffe06f03380bff81bc0d602ffe07103780bff81c40de04fe206f03380bf881bc0d602ffe07103781afe81b409a02dfa07103680b7e81c40da04de206d0328137e81c40da065fa07103681afc81a4092029f207103480a7c81c40d2049f206903280a7881a40ca029f206903380a7881a40ce029b08506c2119b084470817c0b2051af84aff817c09e01ffe05f02b807ff817c0b601ffe05f02d813ff81840be01ffe06102f813f0817c0ae01ffe06102f815f0817c0b601ffe06102f816fe81740aa04dfa06102e8137081740aa01dfa06102e8157081740b601dfa06102e816fc81840b2019f205902a8067081640aa019,0xa180a0209ec09d609c009aa0994097e09680952093c090e08e008b208840856082807fa07cc07b60788075a072c06fe06d006a206740646061805ea05bc058e05600532050404d604a8047a044c041e03f003da03c403ae0380036a033c030e02e002b202840256022801fa01cc019e01700142011400e600b8008a005c002e0000) else (if page < 4 then (0x6882c412208fd1048823c11b6209104782364411e08d044d882bc12208fcf057827c11f9e0af048823f3c13e091047d7827c12208fdd066827411b4209d04882373415a09d046e6827412208dad04e824411bb20c904c8226c4152091044d48264122089810388184083020790308106040f2071020c081e40e20618103e81840830207d0388106040fa071030c081f40f20418103e81e40c30207d03c81c6040fe061020c081fc0e20418103f81c40c30207f03c8106040fe079030c081fc0f20718103f81f40830207f03e8186040fe07d038dfc2fb7f0bcdfc2c37f0a0dfc2777f09bdfc25b7f094dfc23f7f08edfc2337f088c081fc0de05f8103f81dc0bf0207f03b81befa179be8586fa141be84befa11fbe8466fa111f606b02d80eff81ec0b603bfe07b03580efe81ec0b603bfa07b03580eff81f40f603b,0x9df09b009810952092308f408c5089608670838080907da07ab077c074d071e06ef06c0069106620633060405d505a605770548051904ea04bb048c045d042e03ff03d003a103720343032d0317030102eb02d502bf02a90293027d02670251023b020c01dd01ae01980182016c01560140012a011400e600b8008a005c002e0000) else (0x1d20d90648227641a20c9044ec832418a089d9068832418f820be05e02e01600a00204001820be05e02e016004080030417c0bc05c0280081fe0bf05d82defc1760b704fdf82ec16e0affa05f02f01760b2055026bec17609b01dfd82fc17603bbf05d826c077f60bd05d80eef417609b01ddf82f417603bf605f02e016e0b2053025bdc16e09701bfb82fc16e037bf05b825c06fee0b905b80dee416e09701bdf82e416e037f106082c4153e20b10568247041620ad048f882c415a0a9c105882b4153e20c105882bf041620af048d882bc152091c105882bc153e20b105782b6c415e0ad048e082c415e0adb105782b4153c20a104e82470414209d04cd08274132091e1060828413fc20a104f82470414209f048e0828413e099a104f8264123c20a104f82770414209f04ed0827c13a091a104f8274133ba0a104e82568413a095046ed82ec13e09bdb05d82741377609f04e826f841b20a104cec8284132089d904c8254113b20a104c825764132097044ec8284132097d904c825c12b6e09f04c825f441620a1048d88284122089,0xc850c560c270bf80bc90b730b1c0ac50a960a670a3809e209b309840955092608f708c808720843081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 7 then (if page < 6 then (0x7c83dc1ae0b7ff07c83dc16fe20e906882c6020f107682c7c41da0e9068f883bc1da0b1f107783b41a3e20ef07683a6020ff07883bffc1de0cf057f883bc19e0afff07883bc15ffe0f1077833ff41da0cd056f883b419a0adfd07883b415bfa0f10768337e41d20c9054f883a41920a9f907883a4153010708364143c20dd06c8287fc1be0cf04fff837c1b60cfff070837c13fc20df06d827ffc1c20df06dfe837419a09dfd070837413bfa0dd06d8277841ba0db04efe83841ba0db8083e41c20d9f906c8324133f20e106c8267841b20c904cfc83841b20c9f906c8354133c20d906a8267e41c20d906af083641aa0c9f906c835c133b20d70648267e41b20d7064f083641ae099f907083641afe20e10688247c41a20c9048f08344192091f10708344193c20d10668247c41c20d1066f0834419e091f1070834419fc20d10678337b81bc0d0067832818c04eee068033c1940c6047013bb81bc0d0067832811c04eee06f034019e0c6047013bb81bc0cf065031811c04eef067832c18fb60cf066832fe41d20d9064f083641a20c9,0xc870c580c290bfa0bca0b9b0b6c0b3d0b0e0ade0aaf0a800a510a2209f309c4099509660937090808d908a9087a084b081c07ed07be078f07600731070206d306a406740645061605e705b80589055a052b04fc04cd049e046f0440041103e203b303840355032602f702c80299026a021401be0168011200bc008d005e002f0000) else (0x60028c12004000857028c12002e00856028c12002c00854028c12002800851827812001e00851827012001c008518260120018008518240026010cf05d82dc09e03b01bc04103fe07ffd03efd81efe40f3ee077f503af881c7bc0dfda06de9034f081877c0bfba05ddb02dec81675c0afaa055d1028e3811ee407362031ad016d480a68c047420219f00fce80766c037320199700bca8056440231e00f8d006c48026020fd0788386020fd07c8306020fd07c83c6020ff0708306020ff0788386020ff07c8306020ff07e8306020ff07e8386020ff07e83c6020ff07e83e7fc1f60db05dfe83ec1b60bbff07e83ec1770107c83a41b3f20f50748366020f907a8367e41ee0e906cc041f20f706cfc83dc1ea0d9,0x89b085f082307e707ab076f073306f706c8067f06690654063f062a0615060005eb05d605c105ac05970582056d05580543052e0519050404ef04da04c504b0049b04860471045c04470432041d040803f303de03c903b4039f038a035a032a02fa02ca029a026a023a020a01da01aa017b014c011d00ed00be008e005f002f0000)) else (if page < 8 then (0xce056028c09c02cc0056028c08002cfe054028c0fc028fc054028c0f8028f8054028c0f0028a805181cc051c00a80518180051900a80518120051800a805181000515c0a805180b8051fc0a304f01f803df80a304f01f003df00a304f01e003d4609e039807bc014609e038007b8014609e030007b3814609e027007b3014609e026007b2014609e024007b0014609e020007ab814609e017007ab014609e016007aa014609e014007bf814609c03f0073f014609c03e0073e014609c03c00728c13807300e78028c13807000e70028c13806000e67028c13804e00e64028c13804800e60028c13804000e57028c13802e00e56028c13802c00e54028c13802800e51827813801e00e7f028c13007e00c7e028c13007c00c7c028c13007800c5182600e6018f005182600e0018e005182600c0018ce051826009c018cc0518260098018c80518260090018c00518260080018ae051826005c018ac0518260058018a80518260050018a304f026003c018fe05181f8027f00a303c004f80146060009e0028c080013a304f00780274609c00e004e8c130018009ff028c12007e0087e028c12007c0087c028c1200780085182400e6010f005182400e0010e005182400c0010c80518240090010,0xe640e280dec0db00d740d380d090ccd0c910c550c190bdd0ba10b650b360afa0abe0a820a460a0a09ce09920956091a08de08a20866083707fb07bf07830747070b06cf06930657061b05df05a30567053804fc04c004840448040c03d003940358031c02e002b102820253022401f501c60197015b011f00e300b40078003c0000) else (if page < 9 then (0x3d00ae5014809690128016d0148096a806402b900a8017a01900aec0277009d40275803c017e00d005c7004801e7004801fc0120078a009002d4012005b002f002eec36cec2357ff03f014607e03e7f03e014607e03c7e03e014607c03c7f028c0fc073fc05181f00e7f00a303c01cff81e00a303f01c3f01e00a303e01c3e01e00a303c01c3f81c00a303f0183f01c00a303e0183e01c00a303c0183801460730307803801460700307f033814607e0277e033814607c0277c03381460780277003381460600277f033014607e0267c03301460780267003301460600267f032014607e0247e032014607c0247c03201460780247f030014607e0207e030014607c0207c030014607802060028c0e6040f0060028c0e0040e0060028c0c0040ce060028c09c040cc060028c098040c8060028c090040fe057028c0fc02efc057028c0f802ef8057028c0f002ee0057028c0c002ecc057028c09802ec0057028c08002efe056028c0fc02cfc056028c0f802cf8056028c0f002ce0056028c0c002c,0xc0a0bf70bd60bb60b960b750b560b370b250b130b010ae10ac30aa20a820a640a430a240a130a0309eb09d30997095b091f08f008c108920856081a07de07a20766072a06fb06bf06830647060b05cf05930557051b04df04a30467042b03ef03b303840348030c02d002940258021c01e001a40168012c00f000b40078003c0000) else (0xfd05e82eef417609dbd05d82b70417a0bbf905c82dee416e099b905b82a7041720b7f405e02e01640a404a7a8257d417372095bd05cd9828eac1474e0a3a5051ea827412b3a09904ad1824e8c11746087a3042fd03a8157c81d40abe40ea065fa07903afb039f7039f5039ef03580afd81bc0d7b40d602bde06d035ef033811fb81a40cfbc0d2067da065012e90328097a81a40cbb40d2065e6067ce065be05b00dfb02f816ef81740b77c0ae047ba05500af302df302bf302ad702afd01e80efd01d8077d01d80b6080f4077e4072037e406e019e406e0298203901bf500af5012ca015ea03d,0x734071206f006ce06ac068a06680646062405db05c605b1059c05870572055d05480533051104ef04da04c504b0049b047a045904380417040303ef03db03ba0399037803570336031502f402d302b202910270025c02480227020601e501c401a3018f017b016701530132011200f200d100b000900070004f003b002700140000))))) else (if page < 15 then (if page < 12 then (if page < 11 then (0xdc06082741340998c02600c204901c00dc04001f00c8052fc07f03e81e80e205e01f00be2007103080a40400110070023981ac0c8063821bf81f80f007083781b80d006002837017209d04d0233e41e40e106d03641250007e83e81f20dc05dff83c81be0d404f824bfc1e40df06a033c1253a03d00f807803b015006b0417c0bc05c0204063fc0f007783a81cc0cece04f024011e08a04350018008002080f007002f01047809e03e010007c034016b082000f207602c00800320168f01780b603e01d808003e016f406082ec16e0a404a4780bc03e010007c0340168003841820be05d82e013a0408003841820be05e02e013e040f206f835019e09f0494b80dc03e01800bc0540268003f81e80ec06102f01600a003e0105f80fe07a03b01b80bc03ebf02000fe07a03b017807d7004001c40d806802800c3e018008a04302100f0040e80717051fc02f01600a304e82440f002cd60518278130097de05f028013e09a04b7803bc14609f048823ff01f00f506a028f841b40d90518266a414009904b0250123c20df06a028c13fcc0d6067031c10df20f506afe83e41ebe60a3eb051f3828f94147b60cb04dfd836c197f60df06dee836c137f60dd06dec835c12fee0d906bec835c18fbe0d906bfa83641abb20d5062ee83641abe40da06b0350125b60d7db06aeb8357901a80c80628210089c80d40660314108044,0xff00fb40f360ed20e6e0e320dc20d860d3d0cf30caa0c610c0a0bc10b780b2f0acb0a740a1009ac0963090c08a8084407fb07a4072706d00679062205cc05a70544050804bf0476043a03fe03b50379033d031b02f902e402cf02ba02a502830261023f021d01fb01d901b7019501730151012f010d00d100bc00a7009200490000) else (0x1ab8d320ce0275aa2bf827013001c00c5aa2c082700396a0afe09c00e5aa2c082600316a0afe09800c5a808e0440038011d00e2a0ea07301a80cdcb0e2e0e603371637683900c9c50dd60e40326c234c83500a9ac0d0e0cc0266ae34283300996a81240900450218108012008002800c004b0009204502181080120050018009600aaa0920480048021d58e820f003875639683a80d5550114086005001b43196c190048ed60f803c76a3a083c80e5d5c1e4072e202eb8803ae202db88036ed60fe03f76b07e01f3811b6f581a27571a1f44197f4319772f18df2e18d71b17ef1a17e6fd174efc1746e816a6d41606d315fe61126e6012664c11762e10d62c10c61a0fe6190fde180fd7f81e8fec3cffd079bbd0d4f761a7e50301c985ff920bf6d204400227583e80f56e0ae04f017808203701800bc04001f0075f810007f03d01d809e03e,0xa2d09fb09af097d094b091908e708a9085d082b07f907c707950763073106a4063105e505b305810542051004eb04b90494047e04680452043c041703f203da03c203aa0392037a0362034a0332031a030202ea02d202ba02a2028a0272025a0242022a021201fa01e201cb01b4019d0186016f01580141012a010600e100570000)) else (if page < 13 then (0x3901a80cc02d012808802400a0035e02500f805402000f207603880e00600290137c02000f207603a01a007c03801b80c804c016f805402000f207603280e00600290134b815c07103580f8076030017803af812c04001f40f407101e00ec05e02dfa07a03c81d80e206c02c00f0071f20f107703b01a00b0a083e016e09804001e40d005801c00dc040019bc03e010007d03c81c40b004901c50018008002080f006e02000fdc01e008003e81c40d005002080b7801be0da06b033813dd40da066032c115c80d406603201680ac054011004b901a80cc064011004801400600257c0e406a03301900452103901a80cc0640117202d01580a8022009002800c004af81c80b405602a004aba07202d01580a8012ae808802400a0030012f207401e00e006402400a5f40e803c01c00c80480148c81d007803801900900294103a00f00700320120053d01d282f817803e01e79c3a305f02f007c03cf307420be05e00f8079d20dec164032e886f20b201974037705900cb781a782a80551708660d802c6a4327053029004c024d486520a601369c325053009a4d11741d006892c45907401a31b17e415c02ec685f705700bafd174415802cbf05cf05600b2fd1744150028bf05cf05400a32417d828004130092e0ec03665e31a8300081970c660c00205d22d4827803d740b4e09e00f6002d504b025002c014bf85aa09600b5f82d304b005afa04a00526083d81e807603a4ea26083d00e930c1e8074e2c6eb07203800c8060e286eb0700183811bb41c0060db46af06b03500ac054db06c306b015b581a1c19c04e,0x124611d7113f10a8102b0fba0f3c0ecd0e840dec0d7b0d170ca60c5d0c210bb20b430af90aaf0a4009f609ac0962090b08b4085d080607bb0770072506f406c306920661062f05e405b305820550051e04ec04ba04880456042403f203c1038f035d032b02f902c7027c024b021a01f601b701850160011400e200b0006400320000) else (if page < 14 then (0xe006f030017c0a104e0268130096b002000c2058027812404001fe006002000c205e02e014008203e01e00667810007f03e81d809e03e01d808003e01d0077102fc13607f02000fe07a033810402ddc0be05782a814c08efa07103400ec07003701780b4053c409b017c0ae04101346013005802b80e006e02000c8053b585e01f008003e81600ae03801bdf025808003e81e80e204101e00b40557807c02000fa079030815c070037be03f010007d03a01840b603c01dde01f008003e81e40b005701c00def811c04e02000fa05b01e00ec04001d8c018409203800c8050023c402781040600200088030011fc0e006f83681ac0cedc05e028013a09a0466782f81600af055029afc0fe03f81e40e206e02f00f806f4006001c408203e01e00e0041800b705702780bc04101f00f006e02f015007c0238008003c81c40dc05002080f8078038014d001800bb040010407c03b01c0047f81f007f03e81e40ec05e02c010407c03b01c6002000f207602c010407c03c01b807c033f20f107083781b80a0048ff03e81e80f204f02680f8078037cd05e0274134099048df81fc08003f81e80ae03e01b807ef811804c02000fa07a02a80f007002000c805a000fe07a02b80f806e02000f806a3c09e02f010406e02000f806401d780b005682a814808cb905802b415409d048d702a00d003e01d80e006e03001780b405200ef804c02000f207603a016007002000c8058029760a804001fc0f207101d80dc05e029e2030417fc4019df010007d03d01c40ca03bfe07c83d81e00e807003601800b804001e3c01d00c005c02b81580a90530290061fa0d505e02e01640a404cdc010007103701a009a030be02000fa07403601700797e04001fc0f407103380f806f2c038819407803001680aa6c06f03380f8070037019005b8811e02f010403e01a00cf202d015804401900a8048014006e406002e81680ac0540260070025c409b04780ae038013008003e01abf02000fe07d037017807601f94046015009801c00c0052026010006402c011bf02000fe07303700fa5807103280ec05e02d9702b80dc03701800bc05201f0074641760ae04f01b807c03b01800bc04001f00b003ab810007d03a01c40d603e01d80c005e00edd86aff106082f81780b805001027813005e02c00f804001f00c805801c008,0x1a901a2019bc1932189b181d17d41765171b16aa163715b9154814d7146613e81391132d12e4129b125211e1117d10d9104f0fde0f470ebd0e670df80daf0d3e0ca60c360bc50b7c0b330a9c0a0509880965094f08f8086e07f1079b074406ed0689063205ce057705080499042803c4032c02e202980227018200f800e0008a0000) else (0x38812e03881ac07c03001780a65807103580f00760300168093c41dc0be05d82bc15a0a60177f02dc10007f035810407c03b01b80c005f7e07f02000fe07603701ac07c03ba083f816e08003f81ac07c03b01b80c005f7804001f40f206701c00dc0537c09402a010007d03d019407803801800a404d800bb04e02000fa05502080ec04001d00d4b007803b01800b4048011005d0410007d03c819c07c03801b80c802d7c04001f40e806b01e00ec05b3a09601e807c03c01d80c005a024005df81fc08003f81f40ec06e01f00ee820bb04001f40e204101d80b402b7c04001f40f206b01e00ec05bc40a082000fa06501e00c005b2c03e81ac07803b01800b40491804c01600ae03701480800320119402a00700300148098022005bc04601f00b704001e40b003801b8094040019b704001e40b004101f00f006e0270100066f011807c02dc10007902c00e006e02000c8022000f207883a01c80e105b82a4148091b002000fe06102c012404001f008df01f808003f81f40e806c01e00ee820fe05d82dc15c08003f81b807c03b01b80c005e00ebc02000fe07903a01a0070037dd869902d01580a9fa0fa07c83841ac0bb051c7813c07f02b80f806e02000f806be81b20d405f02f01760b805b828c13bfa0fb07a83641760b7051fd83d01b40d906603201780bb05c02dc147e20c805b828c1020600240107fc1f20e106c82ec16e0a38003fc1fa0f807883841b20c805d82dc14607e03e0182000ff07e83e81f00f1070836c1b20c805f01f80f8060c105f02e016009f04e81033c1820b705802bc14755011408604200130013009002c014009204101f00e006002000c804401d7807c02000f20740388184092038ff07903841be0d40497903841be0d4067824bf818008003f81d80dc05e02080f80780380186002b810006e02080f807803801800bc05400ec002080f807803801800bc054026010003b0015c080037010407c03c01c00c005e0260076402a01300890430213c419e0be05782a814c09f8003f41e80f106e02b70012005002080f807803801480800320110067102000f106082e015a0409e02f016007c037014808003e019008803a5c03e01b80c005e02a014803b8810007883401580a802080bc05a0290104001e20ee074038415e091c003a010407c03c01c00c806002400e80678810007c83c81e20e10548290122070f107402dc15e0a9052702358f1018a0459701b807c03701800bc054029,0x1c061ba21b3e1adb1a5119e0195518f1185917cf176b16ed1689160b159a152914c5146113fd138c132812901206116e10f0107f100e0f5c0ef80eb90e630df20d750d1f0c950c320bdc0b2a0a780a2209d9099a08e90878082f07e6074f06b8062e0597054e04f804ae041703c0033602d2024701f0016600e8009f008700640000)))) else (if page < 17 then (if page < 16 then (0x2000fd07d03d01b80bcf807003641ac0d404c7c03801b20d60640263e01b20d606a0320131f00e006c83581a80c8e006c83581a80c804c5e010007903b01a00b1f80e006e83681a80ccde05f027c1340960475f02c015e0aa053023bb817c0b005782a814dd00d8068032418c088c804c02401120860424001fe0f6077037817d0007f83e81dc0de05f4001fe0fa07b037817dbc0be050027c12c08ede05f028013e09a0475c02c01520a60520223a01700b00548298149f00f007483981c80a8f807483981c80c80545402601200890430213f01e00ed0750390199f80ed07503901980acec05e02c015a0aa0526602b012008d0450213c01da0ea07203301590007e83e81d80dc8c026004a02000c803c00fc404001fc0f406e02f01040411803a81600400190047f83f41820b705801025007902480e006002901200223c09e02f00ec04001f00b003bab1c0c14718030815c06e02000c8022fc08003f81e80c205701f00de3809c030816c07602000e8052fc08003f81d80c205b01f00efe41c20c105f02f017009f0207c83841820be05d82e013a040be03f010007f03e81e80e804d01df101c20c10580102f808003e81e40de06b01dc6013005801c00c40520250100066a010007d03c819c06e0300148092000fa07403580ec06002d0124b015807d03280f006002d0154b807c03701800bc054011003f101fc08003f81d80ce05e01c00bc02d7f04c02000f207603080dc03e019e202b80ec03001780a404001f00c80465c0ae038819c07c03701800bc0557804001e40e206702c00de20090038818406002000880380117e07f02000fe07a03380f806e02fc005402000f2076034010407c03c01c00c0052026c005402000d004101f00f007003001480980497809402dc10007903280e006e030014de025008003c81d80d003801800a40112e05700f8076030017809802200bbc04a015008003c81d80d003801800a404dc409701ac07c03001780a403e011,0x168e164415fb15b21569152014d7148d144413fb13b21369132012d7128d124311f911b01167111e10d5108c10430ffa0fb10f680f1f0ed60e8d0e500df90d950d4b0d020c9e0c3a0c150bbe0b5a0af60a920a2f09cc095b091e08c7085607e60783071f06bb063d05cc054e04dd0486041503a40300026901eb016d00fc00710000) else (0x8c016007001900b00500114803401600a00490220022bc07e030017c0b40560275200d0058028012408c008bc02000f207603a01600717e04001fc0f407603700fafc08003f81e80d206701f5f010007d03d01d00d803cbe02000fa07a03a01700795c03001740b405402600725c06e01f00c005e02600758010006102f01600a0020b002000c205e02e01600a16004001840bc05c02c0082c008003081700b00500104b007803001680a804800c9401a007003001480900112801c00c00520260120022f007903b01d00d005801c5e010007903a01a00b003888014006001100700300117e04001fc0ec06e02f00fafc08003f81e80dc05e01f4780bc03e00f806802c00e8f017807c02000f805801d1e02f00f804001f00d003a5c06e01f00bc0540260075c010007103701b00d0050b802000e206e03401400617004001c40dc06c02800c23c03e010007c0340160074400a0030010004401c0088800c004001100700300111002800c004001100700323005801c00800320140044600b0038010006402c0148c00e004001900b005001120030010004201e00e004220050018008002200c0044001fa0fa07a03b01770007c83d81e80c905c4001fa0fa07a0370177b80bc0500274134094dc05e02741340940464001c20de06e03401411802c00800320160044041f80f80780380181b80bc050027412808cbc05002741340940464041fc0fc0780380181fc0ef075039819c0ae8083f81f80f80780383801800a104f02601219c0ae04f023c114086ae04f024011e08a0437402e01520a60520223b01b80d00668328189d00d00648318188088dc06803341940c40467603701a00cd0650232000f907b03d01d00b8ff07d03d81dc0de05f7e83e81e80ec06e02f2000ff07d03d81dc0be,0x146c141513be1367131012b91262120b11b4115d110610af105810010faa0f530efc0ea50e4e0df70da00d490cf20c9b0c440bed0b960b3f0ae80a910a3a09e3098c093508de0887083007d90782072b06e10697064d060405bb0571052704dd0494044b040103b8036e032502dc0293024a020101b8016f012600dc0093004a0000)) else (if page < 18 then (0x23c04f02080dc03e01a00ccdc0ec05e02c015c08c016bf81d80bc05802b811802d7d03a01700b005502200528207602f01600ae04600b5040e805c02c0154088014bf01fc0fa07602f01040777e03f81d80e206102780fbe81c20db0678334135d00c105c02b41520a6f107703b01d00e10587e83e41ec0f107402e3e41c20de06e03401412803400c005200f003c600b001f00c804400fe20be057828c13e091fd07a03c41c20cd05df102000c105e02e01417c03f81f40f205c01df101fe0fa07c83b81bdfa0d505e0274134091c105f02a413a0910207102000c105c02440810007e83e81f20cd05dc001fe0fd07a03341774005d820008203b0104600b004100e8064011fe0fd07703781820bbe106682f013a09a048c001820bb04f82640810006082ec15e0a90204a80d402e01600ac0152c01d80bc05a0290067602ec15e0ad054c001fa0fa07602e7b01780ad05182337c13c09c04d822bf41aa0a004e826bf81f80fb075036b6813c09c04d822b5013809804a8213c419e0af0518246000ff07e83d01b80bbbc046016e09804001e40d005801c00dc040019c0054010407c03c01800a404c02400c80465011805b82a00d003701800a404001900460014008203e01e00e006002000880300118008003c81d80b004101f00f004001900b7e02000fa07a03a01840b805802800f00410007903b01d00c205e02c01400700209782a00b003801800a404c02000c8022000fe07603881840b004f01f0083000d804101d80e005e02d01200823c05e01f00dc04001f00d0066f008003c81d80e206501c5f010007d03d015408a03cbc02000f207402f815c0717804001e40ec05d02a80e23006102b80dc04001900a46006e02000c80500220079701b807c03001780980171c02e00f004001d00a002e000fd07a03b01c20bb04ec001c20c105f02ec132040,0x153e14e71490143913e2138b133412dd1286123d11f411ab1162111910cf1085103c0ff30fa90f5f0f150ecc0e830e390def0da50d5b0d110cc80c7f0c350beb0ba10b570b1b0ade0aa20a660a2a09ee09b20976093a08f0085807ce074306b9062f05a5052804aa043a03ca0366030f02b80261020a01b3015c010500ae00570000) else (if page < 19 then (0x1f00a805180e406fc408003c01de0de06c83281920c1054828c13c088dd5d5cdd96af4c684cb58cafb5cedd8013afc0a3e203641820a3050825e3005801b808003a01900b703051819b6d1abc2320d606a01fc0fa07a03a018407c03c01bff03e01ee0e606cf101b20d50608293ab1c5c2fc0ea07302000fe07602f013c07d0007f83c41d00d906a034019e0cc05f028f811abc1a807f02f815003fe80c10518274133c407c835c1820b8051825bf816e09e03f81f40c203b01b808003e01de203d81820b8051825ac00248114086042006c02400f00480123803c01000740340190064001f20f4074036816e0a304adf82e783c41700b10530290032011004eb006702b809c02eb802000fe07103601a008202fbf02000fe07602f013c06e02f8003c81c20de06a03401920a004e824b880f2070829013a09904a0248119c20bc04e826812808ce2047808202000f806803200ee203040831804c016008201d00c805a500a803400dc05e02d014ca00e206701b80c00520248c016006e02000f80640291e03f816c07602000f805af808003e81e80ca03c016c6013005801b807c03a019be02000fa06c0308154079c409701c40ce03e01780b7f81f80f8060028c10c0819400dc06002f01680a4011280340194070030014809a5007103280e00600290134600b0037010007c032008be02000fa06c02d81340777c04001f40f206c03580efe41920a90530290110028a0030010004101d80dc0612c03e81c407602f01680a65003701800b40520260045f010007d03a01c40d603bc105f02ec1520a00488103341780ad05502a412202cc105f02f015a09904881025803c01800b4054011002ca009203801800a404c024,0x1391135512b012a5128d12821277126c12611256124b12401228121011c6116f114a10a31067102a0f9d0f120eb90e7d0e260d9c0d520cd20c7b0c170b970b580af40a900a1209a1095808f408d1087a082307cc0775071e06c70670061905c2056c051504be0467041003b90362030c02b5025e020701b0015a010400ae00570000) else (0x38811906002780ec04101f00f007603801b80c805a022010007c03a01a00c804b880fc064028c13007c02f008003e01dd905182781300978003fc1f40f906c82f816e0a304f0263880d905e028c10201de203f41b20a300ef101f00d90518077880ff07e828c135c406c828c08001de2036414601e00ef101800b8054828c12208803f81f408002ff907882e01600a9051f102000f9070836414609803f01c008203100f7101f20d905182600fc06000c76b3811bb43880f906c828c10207d020f0236183540b4056d5e0a303981680adbb43880f906c828c0fa07b0307c03c417c0a304f81e0082031014fe83e41b20bc05b828c1380988003fc1fa0df06c82f81760a304e7b83801b20bc05c028c138098fc07c03641780b80518270131b20d505e02e0147fa0db05f02ec14609fe205001800a304f826010004101c00a4031c408c82000f205802480a4011f00c806002dc14604000c8027841b40d9064828f880ff07e83841b40a303e7e83e81f00f407883801b80c005df02357835c0b40548e03f41800a302000f004001d00d005000dc00a304c010404201d8c03f014609803e01c80b405802a00e006e02000a7101b20a304c8076f008003f81e40e805801c00df8810007f83d81b60d405e02e01477807f032014608003c81d00b003801b80a7f41e20e106f0370140091e203f81fa0f806c83201800bc051828013209403a010403dc406c835014609f04d8267f41b60be05d828c135fc0c805182400fc061028ff038014608103e81063c0fe070028c13c06002d015007c037010007c0351c07e033014609e03e010407801d00d0052f007d03c81d80b004101c5e01f80f8056028c0ec05802080e0059f80f005d82c015a0a3ff07e03e01c20db06402f81760b8051828013c09c04c8104063f80f007503901780b005682a8149c407f83581a80a3050027c1337e01700a304401e40d2049bf00b805182200f2071034df010007d03d01e40b803cf8070028c10207f020ff03f41f40f807a03801b80c005e4001fa0f4070836c177c407b028c13e099e806ed051f101b20c10518076f007903b01d00e205801bc041ea0e106c83501820a3,0x18ba17ba173c17001682163815fb15be158115441507147c1433139b133712b71278123911d311631100108f102c0fc90f8d0f440eb90e550df20db60d5f0cef0cb00c250bdc0b370afa0a960a25099a09440885082e07e5078f074606a1061605bf054104f8042d03bd0359030002a7025002070197014d011000eb00ae00570000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1280 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<7402 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank) i else 0x1000000000000000000000000000000000000000000200000000000000000000010000000040000000004000000000000259842005a6040000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<7403 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<7403 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<7403 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<7403 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<7403 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<7403 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<7403 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<7403 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<7403 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<7403 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<7403 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<7403 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<7403 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<7403 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<7403 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<7403 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<7403 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<7403 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<7403 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<7403 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1280) : refAt i<7403 ∧ rawSeed i=rootMask (refAt i) := by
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
    · by_cases he15_17 : i<1088
      · by_cases he15_16 : i<1024
        · have h := seedPg15 ⟨i-960,by omega⟩
          rw [show 960+(i-960)=i by omega] at h
          exact h
        · have h := seedPg16 ⟨i-1024,by omega⟩
          rw [show 1024+(i-1024)=i by omega] at h
          exact h
      · by_cases he17_18 : i<1152
        · have h := seedPg17 ⟨i-1088,by omega⟩
          rw [show 1088+(i-1088)=i by omega] at h
          exact h
        · by_cases he18_19 : i<1216
          · have h := seedPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
          · have h := seedPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<7403, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1280) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<7403, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1280
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x49982278126607f604998013812660cb60499803081a520697097501a5c173c069704fd01a5c172c069704f701a5c2744069705cd01a5c1724069700cb01a5c0ce40697052b01a5c1364069702bb01a5c0ab40697065f01a5c142c0697030101a5c0c1c069709b501a5c171c0697044f01a5c2694069705d301a5c261c0697074701a5c00cc0697011902ab4012612e6004982e780126008a0049827e801260b9a0049824b801260b920049849a801260cd6004980978012601aa0049819c80126069e004982e5801260a560049826c8012606960049824d801260966004980248126609ee049980938126605760499815e81266055a0499832f812660a160499818081266060e0499810b81266136a049982e381266088604998215812660ba60499808581266130e04998431812660d0a049984d48126601e20499836281792024f05cb0093c13dc024f05cf0093c1394024f04e10093c27ec024f03b70093c09c4024f02fd012e401260b92004981a7801260b9a0049824b80126126a004983358012601aa00498259801260a560049824d801260ba200498268801260932004981a5801260b9e004980228012609fa004980ca8012602f60049806c801260912004981b4801260196004982e58012612ce0049819e801260a720049832f801260bea004981d9801260b5a0049842c801261342004980b0801260b5e0049805b801260b66004982ab801260abe004982db801260b76004982df801260d0a0049819b80126009201278093821ea0cbf04e5032fc137c0cbf04f5032fc136c09dd04b3823b824b2024f04d10093c126c024f01950093c05ec024f05cd0093c1724024f08590093c05840dc5004982688012609360049824c80126069600498022801260b9a0049824b801260b920049849a801260cd6004980bd8012601b20049806a8012609120049806580126069e00498357801260b960049819e8012609420049832680126125a004980248049e06ce012780c18049e00fe0127842c8049e1342012780b08049e09660127805b8049e0cbe012782ab8049e0abe087a803fc173c00ff04fd003fc172c00ff03b3003fc114c00ff04f5003fc09c40e81004982e4801260b9a0049824b80126126a004983358012601aa0049825080126125a00498268801260d5e00498244801260c9a00498088801260b9e0049827e80126032a004980bd8012601c6004981b4801260196004982e5801260ad2004984388012600fe0049825f8012606b60049825a8012600920127805b8049e111a012784cf8049e085e012780f4822e20093049b0024c1264009300d90024c1734009305c90024c032c009306af0024c0cf40093052b0024c137c009304d90024c155c0093055f0024c210c0093087b0024c11ac009301270024c197c009308c10024c1dac009300250024c0ecc0093043f0024c10bc009303890024c136c009301e7049d401160b9a0045824b801160b920045849a801160cd6004580ca8011602f6004580978011601c60045806c80116091200458065801160076004581a7801160d5e004582e58011612ce0045819e801160a56004582fc801160796004581e8801160b5a004582e8801160b5e004583dc801160b66004582db801160b76004582df801160d0a004584c3801160ba60045802280126086e00498268801260092076f81e681dbe10b2076f84d081dbe016e076f80b081dbe0aae076f82af81dbe066e076f843d81dbe0dc6076f825081dbe0c9a076f825981dbe0cbe076f80c181dbe122a076f825f815a20dc704970371c26440dc706a30371c060c0dc704af032f40cde092e0337829480cde0a4e0337829280cde02160337849280cde13220337825780cde0306033782f680cde0bb605ee8024c1344009309670024c00ec009305f90024c16b4009305af0024c16cc009305b70024c16ec009305bf0024c1a140093052b0024c0f2c009305d10024c1ee4009305cf0024c172c009302710024c1734009304970024c1724009300cb0024c0ce40093034f0024c1394009304e10024c13dc009307390024c0bf4009306070024c09740093010b0024c0cc4009305190024c14fc0093086f0024c2194009308630024c157c009302bd0024c0d9c009303550024c0f14009303c30024c2364009300f30024c0b9c0791004582e6801160b920045806580116069e004582e7801160b9600458019801160dda004582ab801160e720045808c8181a0077034f001dc173c007705cd001dc172400770967001dc14ac00770337001dc125400770985001dc26e4007709ed001dc0ce40077003b0022c032c008b09ef0022c0124008b09f30022c27d4008b00450371c19ac0dc700d70371c03540dc700d90371c06540dc709270371c0ec40dc705f50371c0ed40dc705d10371c16b40dc7076f0371c1b8c134707b904d1c16bc134705b304d1c16dc134705bb04d1c16fc1347043704d1c1d0c1347003304d1c27941347011902ab410de13820437822b810de0b86043784f081812008b09b90022c27b4008b03390022c27ec008b09f50022c172c008b09f30022c13dc008b09ef0022c2614008b034f0022c173c008b05cd0022c1394008b04e10022c0db4008b09f70022c098c008b025f0022c13ec008b09f90022c0974008b03630022c27fc008b01bd0022c0114086f01c90220401160b9a0045824a8011613da0045801d801160672004584f78011613ea004584dc80116069e004584c2801160b9e004584fb8011609f6004582e58011613e6004581b68011604c60045812f8011613f20045827b8011609ca004582708011613f60045812e8011606c6004584ff80116037a004581da8011608e6004582e480116124e00458022810de134604378130810de009204378295810de09b20437815b810de0ae2043784fe810de024a04378477810da13ff004904ffc172413ff048904ffc173413ff00cb04ffc00ec13ff033904ffc125413ff06af04ffc0cf413ff03b704ffc0e6c13ff040704ffc27fc124d) (ReplayFast.packedGroup 3 0x8a1022541a5609fa0695827281a5609c60695810b81a560622026a832cc0d540cb30497032cc0da40cb30659034ac196c0d2b087b034ac11ac0d2b0357034ac15a40d2b0367034ac1f840d2b0805034ac0bbc1045049b84ba8126e0a56049b82298126e0b8e049b82278126e111e049b82e98126e130e0746824cc1394093304df024cc274409330539027740d2e0b9e034b827e80d2e0b92034b824480d2e0672034b81a780d2e0b96034b819e80d2e09ca034b827080d2e09be034b827b80d2e0696049984fd81266024e049984968126612320499849b8126608da049981978126608ea049981938126608c604998277812660612049981808126610220499812e8126604da04998138812660826))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x659819e819660a560659826c81966125a065980168196612320659834d81966126e0659847f8196608da0659824381966065e0659823a8196608c60659824c8196604aa065981288196609e60659824d819660d2a06598263819660cb206e381a681b8e0dca06e3808c81b8e0a1606e381fb81b8e087e06e3815781b8e002604268263c131c0dc7) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x65983358196601aa0659806c8196601c206598022819660092065981a5819660b9e0659827e8196602f606598071819660912065981b4819660196065981a7819660b96) (ReplayFast.packedGroup 0 0x65982e681966092e065982e481966126a))))))
def a0 : List (Nat × Nat) := [(29,0xe2036414601d), (34,0xe2036414609c04001f80fa05a020808003e01a), (36,0xe2036414608003f01f40b4055020808003e01a), (63,0x3880fa07c03641a80a304e81f80f0018), (147,0xe203e41b20a304f02600fc018), (411,0x3ab1bb42f80a304001f40f206903301840aa03b), (421,0x71026c11e08c03e41b20a304e81f80b4054020808003e01a), (539,0x70235781680ac054), (588,0x3f01f00d905e02e0146094), (589,0x5e01fc0f805182000fc07402f81680a8038), (601,0x4600b005501b808003e019), (611,0x7c0300146080039816008203e01e0080032016), (812,0xe2036414608003f01f40b4041010007c034019), (815,0x1e80bc05b828c13a099), (842,0x1fe0db05f02ec14609d)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11800880ace067602b3802680ace00a202b3802a80ace056602d1809380b46057602d1815a80b46055a02d181e380b46088602d1828580b4604e206948159c25dc056705c90159c1224056709350159c0da40567003b0159c0d3c056705cf0159c1734056705cb0159c259c0567052b0159c1394056704e10159c1364056706590159c0acc05a309fb0168c17f405a303b70168c0dcc05a303ad0168c13f405a302710168c1a5405a309c70168c0e9c05a302d10238c05ec08e309110238c0c7408e309d10238c097408e30517028540c760686031d827180c7609e6031d835c80c76073e031d805180e8205a304cb0168c139405a304e10168c268405a308590168c0d8c05a3013d0168c097405a304f301cf40ace0b9202b3824480ace126a02b381b480ace007602b381a780ace0b9e02b382e680ace0b9602b3829580ace09b202b3827a80ace008a02b381e880ace078e02b3813880ace056602d1839480b46057202d1829b80b46133602d181e180b46062202d1848880b4602f602d1833680b46134202d181e480b4606c602d1818e81f82008b05cf0022c172c008b04fd0371400460b920011824480046126a001182e680046092e001181b480046069e001182e7800460b96001183358004602f6001180ca80046008a0011801f8004601860011800880b4605a204718199811c60cb204718265811c6134204718372811c602c2047184c8811c610b2047181b1811c612c2047181ac811c608e204a5827e81b8a08e303690238c0ccc08e306590238c132c08e305cb0238c13d408e305cd0238c125c08e3003b0238c1abc08e305cf0238c259c08e304e50238c138408e304df0238c17e408e303d10238c16b408e302710238c16bc08e3025d0238c16cc08e3020b0238c081c08e305b70238c204408e304990238c16ec08e303bb0238c13ec08e305bf0238c0ef408e304370238c11e408e304a1032640b4612ee02d1800880b460b9a02d1802280b46007a02d182e780b46017e02d1806180b46007e02d1823880b46066a02d1824b80b460b9202d1849a80b460cd602d180ca80b4602f602d1806a80b46091202d1819c80b46007602d181a780b460b9602d184b380b46067a02d1827280b4609c202d184fd80b4605a204a5813881296094a065581e581956079a065582fe8195613420655837281956125a0655848c8195606c60655834c8195604ba065580028195609e603ba8252c0ce4094b09fb0252c1734094b04970252c1724094b09350252c19ac094b01950252c05ec094b00dd0252c1224094b03690252c0d3c094b05cb0252c1394094b04e10252c12940cab0659032ac132c0cab09a1032ac26440cab0871032ac0d8c0cab0353032ac03a40cab025d032ac15cc0cab03a9032ac13cc0cab0329032ac07a40cab039f032ac0e840cab0479032ac028c10c104a582e78129609fa04a582e681296092e04a582e481296126a04a5833581296032a04a580bd8129601aa04a582448129606d204a5806581296067204a5801d81296069e04a582e581296067a04a5849681296005a04a5848c812960d8204a5824381296065e04a5823a81296098e04a584378129610e204a5824c8129606a604a580748129609e604a582b981296105604a580f581296102e04a581ab8129610da04a5834b812960caa04a5837281296000a03f68168c25d405a3052b0168c114c05a303b70168c171c05a3044f0168c1b9405a3002d0168c1b0405a305d30168c261c0e8d001182e6800460b9e0011802280046017e0011806180046066a0011824b800460b920011849a800460cd6001180ca8004601ba0011806a8004606720011801d80046069e0011800880b4613f602d1809380b46125a02d1824180b46090e02d1819780b4610de02d1843880b4606a602d1807480b46009202d181e880b46086202d1827e80b46105202d1819480b4603d202d180f380b46080e02d181c680b46014e08608024c172c009304f70024c173c009304e50024c1384009302710024c0bf404b9001182e6800460b9e0011802280046017e0011806180046066a0011824b800460b920011849a800460cd6001180ca80046025e0011806e8004601960011801d80046069e001182e5800460a56001182728004609c60011826c8004605760011815e80046056a00118156800460a16001180088012607a2004981e3801260786004981388012606220049837e8012604d6004981e28012609f60049816880126077a0049846c801260dd60049817380f22002304d90008c14ac002302b50008c0ab40023050b0008c0af4002302bb0008c172c002304f70008c1724002304890008c24d4002305cd0008c125c002305cf0008c1384002304df0008c13f4002304db0008c197c002303610008c0c24002303010008c0c1c0023086f0008c26d4002303530008c110c0023042b0008c20ac002308290008c0844002302310008c0ca4002308110008c0e34002309a90008c0fec002300ab0008c00441145004581b4801160672004581a7801160a560045826c80116008a004981a880126009204a5825281dae0cb2076b809381dae056a076b81568142a0cb3003b032cc173c0cb305cb032cc0f340cb303b3032cc13f40dc504a582e681296030a04a5824b812960b9204a5849a812960cd604a580ca8129601b204a5806a81296125a04a5834d81296090e04a58252821ba009305cd0024c0614009304970024c1724009309350024c19ac009301950024c05ec009300d90024c1224009300cb0024c172c009309a10024c2644009300b70024c12940aad004582e680116092e004582e480116126a004583358011602f6004580708011601b20045806a801160912004581b480116069e004582e7801160b96004584b380116008a0049827e801260092065981a5819660cb2076b837181dae0766076b82fa81dae1342076b80b081dae0b5a076b84b081dae0b5e076b82d981dae0b6e076b82dd81dae0dca076b821b816fa0dc704f50371c136c0931) (ReplayFast.packedGroup 4 0x8e3096b0238c004408e304a50238c173408e304970238c172408e300cb0238c0ce408e3003b0238c0d3c08e306af0238c173c08e305cb0238c14ac08e304e50238c138408e304df0238c13dc08e302330238c27ec08e301270238c012408e3025d0238c123408e3002d0238c0f4408e304250238c171c08e3044f0238c0d8c08e303010238c0c1408e303030238c13f408e3095b0238c09d408e305d30238c156408e308dd0238c1d0408e309870238c0cbc08e3033b0238c0d9c08e306850238c24b408e305bf0238c020c08e300bb0238c063c08e305bb0238c02e408e305b70238c16cc08e30471032ac189c0cab08c3032ac23b40cab024f032ac104c0cab0407032ac19d40891047184bd811c6068604718295811c6089e047182e3811c60ba6047182e6811c6092e047182e4811c60a5204718293811c60a4a04718030811c600ca04718209811c6047204718203811c612520471823c811c60eba047182f8817aa046704a50119c00ec046704710119c0824046700490119c0f44046702330212412960b9e04a582e5812960d6204a581388109208e304d90238c14ac08e302b50238c0ab408e3050b0238c172c08e304f70238c00ec08e305cf0238c0b4408e303c10238c0f4408e304f90238c0c6c04e502d182e780b460b9602d1827e80b4609b602d1810b80b460e8202d1828d820aa056703c70159c1a5408850011819c800460076001182e7800460b96001182958004609b2))
def a1 : List (Nat × Nat) := [(8,0xe2036414608003f01f408201f), (34,0x7101f80f806c828c13a099), (36,0x1c407f83e4146096), (281,0x7101f20d905182640fc040), (345,0x70036c17c0bb05181f80c001c), (360,0x3880db06c835017c0b8051828013a099), (398,0xb905b828c13a0980488104062018), (568,0xe203e41b20a304001f80fa01f), (594,0x1c405f828c0fc040), (812,0x7101f80f806c828c0f0018)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5cd0088c00fc022305c90088c00b4022300cb0088c2464022300470088c156c0223055f0088c0d54022304190088c0b9c0fc9001184b7800460b9a0011824b8004606d20011819c800460076001181a7800460b9e001182e5800460b92001182958004609b20011826b8004609aa00118269800460022011182528044608e20111832a8044602ee011181e080446083e0111830f804460a8a0111827e80446008a0111834a804460ba2011182dd80446091e011182658044613f6011181d2804460f72011182df8044608ae0111834280446041e011182798044607de01118088808060a16020181008080e0dca0203842c8080e13c20203809e8080e082a020381578080e0c0e020380278080e0dce020380838080e022a020380cb82192040304d90100c14ac040305cf0100c00ec040303c10100c1a54040301110100c142c0403050d0100c143c040305cb0100c13f4040303390100c0da4040300450100c27ec0403020f0100c13cc040303ef0100c1724040302550100c13a4040303a50100c00b4040304d30100c135c040304d50100c15140403034f0100c1734040305290100c149c040305250100c138c0403016d0100c05d4040303fd0100c0d040403037f0100c0794040306b90100c2084040305730100c22e40403024d0100c08d4040302030100c0804050f02690143c1f44050f07d70143c1fec050f08230143c2034050f080b0143c2004050f0287029840d060096034180068209205c705c90171c123c05c706af0171c058405c700650171c04cc0cf5023d8265808f60b9a023d82e4808f609c6023d826f808f61216023d848a808f60f4e023d820e808f606b6023d825f808f60e02023d83e6808f6047a040880bac25bc02eb019900bac05d405c703ef0171c187c05c705bb0171c16fc05c706850171c14ac05c7041f0171c174405c705cd0171c125c05c705cf0171c172405c705290171c149c05c705250171c0d0405c704790171c1d8405c705db0171c029405c707a30171c17bc05c705ed0171c24a405c700c103cf4029609c600a5827080296068600a5805280b8e012a02e3820e80b8e081202e3817481faa022305cb0088c173c0223003b0088c0f04022304fd0088c1a54022303390088c0da4022300450088c27ec0223020f0088c13cc022303ef0088c0e94022304d30088c135c022304d50088c1514022304e30088c1384022301110171c0ff405c702e30336c19b40ceb0343033ac02940ceb0095033ac10740ceb0409033ac0ba40fd502e384b780b8e08f202e3830f80b8e0b7602e382df80b8e0d0a02e382e480b8e005a02e3829580b8e083e02e382e880b8e0f7202e3826580b8e091e02e382e680b8e092e02e381a780b8e0a5202e3829380b8e0a4a02e3842c80b8e0ee602e3809e80b8e026e02e3820a80b8e0bda02e384e380b8e0bde02e3830380b8e0bb602e3802780b8e0ec202e383d080b8e031e02e38037820920223034d0088c172c022304f30088c0fbc022303690088c00ec022303c10088c0114022303a50088c134c022304d70088c1354022305450088c132c022305c90088c123c022305cf0088c13f40223041f0088c0e54022305cd0088c125c0223034f0088c0cf4022305290088c1494022304e30088c137c022306750088c1ae4022309990088c1f340223037f0088c0d6c022302e30088c012c0223000d0088c105c022309190088c05b40223018f0088c2164022307730088c2454022306a30088c245c022301370088c04440cc5067584b7819d607de0675830f819d60b76067582df819d60d0a06758295819d6083e067582e8819d60f72067581b4819d60076067581e0819d6008a067581d2819d609a60675826b819d609aa067582a2819d60996067582e4819d6091e067582e6819d60196067581a7819d60b9606758294819d60a4e06758292819d6068606758336819d610ee0675842c819d60ee60675805a819d6027a0675809b819d602760675820a819d60bda0675820e819d6138e067582f7819d6049a0675811e819d60c0e067582ed819d606fe06758204819d6009e06758006819d6113607808336c25bc0cdb05c90336c0da40cdb003b0336c0f040cdb00450336c0e940cdb002d0336c187c0cdb05bb0336c16fc0cdb052b0336c107c0cdb05d10336c1ee40cdb04d30336c135c0cdb04d50336c15140cdb04cb0336c123c0cdb034f0336c172c0cdb016d0336c05cc0cdb066d033ac106c0ceb09c7033ac27240ceb0415033ac21fc0ceb048303de419b60332066d80b6819b60b9a066d824b819b606d2066d82e4819b60dce066d8027819b6096609c08107c14ac041f04e50107c1384041f04d90107c2744041f025d0107c145c0a150177819c805de06d201778008805de08e20177832a805de094a017782e6805de092e0177801d805de069e01778357805de0b9e017782e5805de0b92017784b3805de0a5601778294805de0a4e01778292805de09ca01778270805de09be0177826c805de09f201778278805de12b60177824c805de065e0177829f805de04ba017781b1805de0a2e01778285805de0d2a017782fc805de0796017781e6805de13a6017782d6805de0ba201778247805de09960177843b805de041a01778107805de0b5e017783dc805de02fe017780bb819b60332066d8329819b604e6066d8341819b604ee066d82d9819b60e0a066d818f819b60792066d81a1819b60b6e066d82e0819b60566066d8485819b60b76066d82de819b60bb6066d82df819b60b72066d8342819b60cda067581dd819d608f20675823e819d6077a067582f6819d6047206758482819d60bde06758318819d606ea067580a7819d6004a068a8336c13e40cdb02770336c0d0c0cdb06830336c0f240cdb04e10336c137c0cdb02470336c24240cdb08110336c0ef40cdb03750336c0d640cdb01470336c03dc0a8d053f828c814fe040e053e832ac00ec0cab05cb032ac149c0cab03d1032ac25740cab0425032ac01140cab04f1032ac27ec1299) (ReplayFast.packedGroup 4 0x88c1394022306af0088c173c0223003b0088c0f04022304fd0088c1734022304970088c1724022300cb0088c134c022304d70088c1354022303390088c0ccc022309fb0088c0124022305450088c132c022305cb0088c1a540223020f0088c13ac0223060d0088c169c022306350088c16840223059d0088c165c0223064b0088c1914022305910088c00b4022309c70088c2724022305870088c1854022305890088c0954022304e90088c14ac022304e10088c137c022304d90088c02d4022301630088c18dc022306390088c163c0223058d0088c1904022306470088c164c022305990088c167c022306330088c04440293072900a4c1f94029302e700a4c0ba40293041900a4c20540293040900a4c00ac029305f300a4c185c0293061900a4c162c02930483031d4044612de011182698044609ae0111826a804460672011181998044613f601118024804460a8a01118265804460b92011182e5804460b9e0111801d8044607820111827e804460d2a011181078044604aa011182758044609d20111830f804460b76011182df8044608ae0111829580446083e011182e8804460f72011181b480446069e011182e6804460a5201118292804460a1a011184f080446030a0111808880526067601498025805261056014984108052606fe014981348052603ce014980f2805260b0a0149820b805260f9e014981fe805260c1e014980a48188a0223))
def a2 : List (Nat × Nat) := [(8,0x7101b20a304001f80fa01f), (82,0x7f830017c0a302000c405a029), (136,0x1c408003fc1e20e807083641800be05182200fa077034010003e019), (186,0xe205e41fe0c005f02a014608003e81e408002d), (263,0x6d036417c0bc05c02dc146096), (286,0x7102f812e06002f015a0a304001f40f206b02000f8060029), (369,0x1c407c02000f207403380f8052016), (416,0x4600b002900f806402c011), (671,0xd9051827812e095)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17784ba805de0b9201778016805de069e01778026805de0912017782e6805de09220177849a805de0cd60177806a805de10720177823a805de08da01778259805de104a0177806c805de01960177819c805de0666017784fd805de009201778263805de0b9e017782e5805de04e201778295805de09fa0177834a805de041e0177812a805de09e6017780bb8080e0d96020383378080e02c6020380c28080e0b8a020381fc8080e0ba6020380098080e130e020382148080e0e8e020384e38080e0ab60203808a81102030b052b00c2c1744030b07b900c2c173c030b05cb00c2c09c4030b004d00c2c1724030b033d00c2c0c34030b09f100c2c2714030b033500c2c1a6c030b093700c2c23fc030b035500c2c118c030b07e100c2c2014030b031500c2c0804030b011500c2c06140407013b021d4080612ea020184b680806086e0201832d808060b7e020182ff80806004e020182dd8080605da020182db818ba02ef097500bbc0ce402ef033300bbc27ec02ef004900bbc173402ef049100bbc14ac02ef05d500bbc114402ef01770100c174c040309f10100c261c040303350100c1a6c040301150100c04640e8d01d1819c80746066601d184fd80746009201d182e7807460b9601d1813880746009a01d18008807460b9201d182958074609b201d181b680746022201d1827e807460d2a01d181078074609d601d1812a8074603a20201822880806061a020184e2808061156020183f0808060a1a02018289808060ad6066680e8c172c03a304f300e8c172403a3025500e8c13ac03a3036d00e8c173c03a3027100e8c0ce403a301d900e8c076c03a3018500e8c07440403043b0100c11040403030d0100c22ec040308ab0100c233c040307e10100c2004040302f30100c0bc40403050d0100c255c040305130333407460b9e01d182e58074604e201d18026807460b9201d18244807460b9a01d1824880746126a01d1806580746069e01d182718074609c201d184e280746138e01d18223807460e7601d1800980746039601d1848c80746082201d1806a8074605d201d1806880746068607ea80c2c0fe4030b09c501f94044606da011182e7804460b9601118138804460076011182e48044609c20111826f8044609ae011181e780446079a011181868044613ae011184f88044603b2011180ed804460fc2011183f18044611620111828e804460792011181e38044604aa01118174804460f8e0111839a80446053a011181df8044605ea011181708044605e2011181de804460fb20111838780eea002303390008c00ec002300110088c0444030b01cf00c2c0524030b033300c2c27ec030b018500e8c0f4403a3004901e64061612d601858008806160222018580a4806160666018580e98061603aa018580e780616126a018581b6806160b9a0185824b8061606d2018582e4806160196018581a7806160b9e018582e5806160a56018582928061609c20185826f8061609aa018582698061602ee0185849080616134e018582e380616089e018582248061609ee0185815b806160ba60185821580616130e01858342806160b7e018582dd806160b6e018582d980616030a01d1813680746082601d180e5807460c4e01d1816c807460ea201d183f3820420397004d00e5c12240397001300e5c02640397091900e5c035401a10185826c806160a560185808880616126a018581b48061600220185826a806160b9a0185824b80616039e018580ea806160292018580bb806161242018584d3806160ae201858161806160562018582e58061609ee018580e9806160892018582e78061609fa0185819c806160666018584fd80616009a018582e48061609120185806580616069e018582728061609c20185826f8061604ba018583a08061606020185828f8061609de0185819780616125a0185806a8061601a2018581a18061613d2018581fd806160156018581c680616046a06c880bbc173c02ef04fd00bbc0ce402ef033300bbc27ec02ef004d00bbc172402ef048900bbc24d402ef05cd00bbc032c02ef034f00bbc172c02ef027100bbc012402ef069500bbc10fc02ef020f00bbc271c02ef04f300bbc109c02ef03f700bbc004c02ef091900bbc035402ef00d100bbc0d0c02ef00ab00bbc028c02ef054101c44052603aa014980e78052606d20149801d805260b9e014982e5805260a560149826c805260cb2014984f28052605760149815a80526055a014984d380526078e014982858052604e206948088c00440223036d0088c0da4022305cf0088c172c022304a50088c0444029304f900a4c13c4029308dd00a4c25940293020f00a4c05dc0293018500a4c1a540293014901db4061612ee0185801d8061612ce018581e8806160bfa0185802480616041a049880bbc044402ef05cb00bbc13c402ef001100bbc0db402ef05cf00bbc13e402ef08dd00bbc259402ef094d00bbc0d8c02ef04a500bbc083c02ef036900bbc00ec02ef033300bbc05dc030b03d100c2c012413a5017781b6805de0b9601778278805de0b9e0177827c805de11ba0177819d805de094a0177813a805de11a6017782b3805de0d2a017782aa805de071a01778221805de03a201778224805de048a01778127805de0826017783cb80fea022304a50088c0044022303690088c0ce40223003b0088c173c022305cb0088c0f04022304250088c13f4022306950088c0524022309fb0088c0e940223020f0088c044402ef04f301f740526046600448088c17240223048b0088c0cfc022305cf0088c00ec022303c10088c1a540223036d0088c1734022300cb0088c0ce40223034f0088c1abc022305270088c1494022304d70088c1354022304d30088c0ccc0223002d0088c27ec022300490088c1514022304cb0088c072c022301cd0088c10740223041b0088c271c022304150088c1f540223071d0088c04f40223011100a4c216c0293016d00a4c05e40293034100a4c02e40293037f00a4c01840293040900a4c0ba40e19) (ReplayFast.packedGroup 3 0x1d182e680746092201d180658074609b201d1826b8074609aa01d1826980746007e01d182ad80746126e01d182538074608c601d182b48074608d605e080bbc0ce402ef033300bbc27ec02ef004d00bbc172402ef002d00bbc122402ef05cd00bbc124402ef093500bbc004402ef00cb00bbc00ec02ef034f00bbc173c02ef05cb00bbc0cf402ef052b00bbc135c02ef027100bbc012402ef01d100bbc19ac02ef04c700bbc035402ef00d900bbc174402ef082500bbc20e402ef04b300bbc1ee402ef046d00bbc11d402ef01770100c0f3c040303cd0100c0c34040309f10100c1b2c040303350100c22dc040308b10100c0d8c040301630100c24dc040308ff0100c2014040303510100c118c0401))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5b70100c16cc040305af0100c16b4040305ab0100c1734040304910100c1724040309350100c01340403066b0100c0364040300e30100c0d3c0403002d0100c0354040308250100c1224040308390100c11d4040301d10100c121c040304b30100c05ec040300e10100c00ec040303d10100c0d2c0403049b034d40746009a01d182e480746005a) (ReplayFast.packedGroup 1 0x40301770100c0e6c0403052b0100c113c040305c70100c174c040309870100c1a14040305bf0100c16ec0403))))
def a3 : List (Nat × Nat) := [(8,0x3880d905181f80fa01f), (136,0xe203fc1f00d9051827813808103f01f0082020), (164,0xe2036414608103f01f4082018), (187,0xe203fc1b20a303f010403e019), (194,0xe204781fe0fd07b03681500a303e01e40e406902b015008201f00c8048012004), (229,0x3000b004902080f807803701780a403e019), (232,0x2c0071027411e051816c08201f00c8048012004), (256,0x1c406c828c10007e020807c034019)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x21381d98084e061a021384e28084e041e021382d78084e075a021382758084e04aa021382798084e0b660213802a8084e03b6021381cf8084e0b6e021383358084e0b76021380bd8084e0b7e021383428084e130e0213809c8084e0bba0213818a8084e1386021383f08084e0a1a021382898084e0ad60666809cc172402730489009cc173402730491009cc24d4027305cb009cc04ec027300ad009cc2164027307f3009cc1214027300b503c5404460b9e011182e58044600fe011181388044600220111801d804460a560111826c804460222013981e7804e6008a0139834a804e6056a013981568142a022305cb0088c13d4022305cf0088c01fc022302710088c0044022303390088c00ec0223034f0088c1724022304e50088c137c022304d70088c13fc0223030d0088c27c4022306a70088c1d04022308b70088c22c40223051d0088c0a74022303cd0088c0444027303c7009cc0c5c027302b9009cc084c0273098b009cc26d4027307e3009cc1f1c02730737009cc0f0c02730827009cc0d8402730363009cc0d740273035b009cc0f2402730349009cc076402730983009cc04e4050f017f0424404460076011182e58044609ea011182e78044600fe011181388044609fe0111826f8044609ca0111835380446061a011183a08044609ae0111819c8044613e201118458804460a3a0111814e80446079a011184b3804460bf2011182d6804460b5e011182d9804460b6e011182dd804460b7e01118295804460796011182e8804460f72011182848044606a20111845b80446066a011182e4804460912011182e68044609220111849a804460022011180658044606ae0111802a8044602220287833580a1e01b2028780bd80a1e040202878143810da053b030d014ec0c4c0add028781a780a1e06ca0287826780a1e0fee028780f18027a040300330100c04640aad009f82708027e09be009f843b8027e10b2009f81b18027e06b2009f83f08027e1022009f818a8027e0776009f809d80f2200ff0007003fc004400ff003b003fc173c00ff05cd003fc172c00ff04e5003fc137c00ff03d1003fc115400ff03b7003fc13f400ff065f003fc13d400ff06a7003fc1cfc00ff052d003fc01fc013f0741004fc0994013f0177004fc110c013f01db004fc0154013d0177826d805de042601778163820aa013f05cd004fc1724013f00cb004fc172c013f003b004fc0f44013f0007004fc0edc013f04f5004fc173c013f04fd004fc137c013f0011004fc1154013f04e5004fc1a9c013f065f004fc1cfc013f0741004fc095c013f0287004fc05ec013f00d9004fc09b4013f0413004fc0994013f052d004fc01fc013f0361004fc136c013f0489004fc1244013f0935004fc0d3c013f0877004fc02d4013f00b7004fc05dc013f02c5004fc20ac013f0231004fc0e34013f009f0100c0094040307210100c02fc1085017784b5805de069e0177842c805de06b201778295805de089e017782e3805de0ba6017784c3805de0d0a017782df805de0b76017782db805de0b660177826f805de09ca01778353805de09b601778270805de09b20177826b805de09a601778285805de0a6e01778155805de088601778215805de136601778395805de132a01778313805de089201778108805de03be017783ec805de10560177840f805de04920177816481f2a000f05c90003c1224000f00110003c1734000f00cb0003c0ce4000f003b0003c0d3c000f052b0003c0ccc000f002d0003c0134000f09fb0003c05dc000f03d10003c171c000f04550003c113c000f039b0003c174c000f09870003c1a14000f05bf0003c16ec000f05b70003c16cc000f05af0003c16b4000f05ab0003c0804000f036d0003c0a1c000f00d50003c0364000f00e30003c2094000f08390003c12cc000f0007014ec11d403a1028784b580a1e0a560287822780a1e0b8e028782e980a1e130e0287834280a1e0b7e028782dd80a1e0b6e028782d980a1e0b9e0287801d80a1e07a20287827e80a1e0b920287824480a1e0b9a0287824880a1e126a028782e580a1e0a4e0287827280a1e09c20287806880a1e0daa028781a180a1e08920287810180a1e080e0287804b80a1e01460287820980a1e0c4e0287813680a1e09e6028784f480a1e12ba025c8101c138c040704df0101c0b840f99001d82e7800760b96001d82718007609c2001d813681fb2000f09750003c14ac000f044f0003c171c000f05d30003c261c000f07470003c1a14000f05bf0003c16ec000f05b70003c16cc000f05af0003c16b4000f05ab0003c0e6c000f004d0003c1724000f002d0003c1224000f05cd0003c032c000f03390003c1364000f04d70003c1354000f04d30003c2094000f08390003c11d4000f0007000ec1a6c003b0937000ec23fc003b0355000ec0464003b0463000ec10e4003b09a5000ec1784003b02c7000ec00740407038d0101c08d40407029704134001e0b92000780168001e009a000782448001e10720007823a8001e104a000782958001e089e000782e38001e0ba6000784c38001e0d0a000782df8001e0b76000782db8001e0b66000782d78001e0b5a000782d58001e0b9e0007827e8001e07360007819c8001e0b9a0007826c8001e09ae0007826a8001e09a60007819a8001e007a000784a58001e0bc20007835e8001e11c6000780038080e06aa0203808c8080e071a020382158080e08860203814f8080e046a0203846b824f2040309750100c14ac040301770100c113c040305c70100c174c040309870100c1a14040305bf0100c16ec040305b70100c16cc040305af0100c16b4040305ab0100c0e6c0403004d0100c17240403002d0100c1224040305cd0100c1244040309350100c0ce40403034f0100c1364040304d70100c1354040304d30100c19ac040300d50100c0364040300e10100c038c040308250100c20e4040304b30100c11d4040301d10100c1d1c040302010101c00f40407094b0101c1784040706bd0101c11940de1) (ReplayFast.packedGroup 3 0x7f0093c1074024f013b0093c0444024f016d0093c05c4024f04b30093c0804024f05570093c0454086d01118027804460b920111801680446091e011182e6804460196011182e58044610b2011183f9804461152011182678044602c60111802380446086e0111808a8155a00ff030d003fc14ac00ff04d9003fc0c5400ff09c3003fc1f8400ff050d003fc144c00ff056b03334001e12ee000780088001e0b9a000782e48001e01960007819c8001e0076000781a78001e0b9e000782e58001e12ce000782958001e09b20007849a8001e092200078003801fe00fe01118138804460222012784fd8049e0bfa012781d88049e0bea012780938084e076a0213827e8084e0d2a021382e88084e0b5a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x70093c1294024f00110093c1734024f05c90093c032c024f03390093c00ec024f034f0093c173c024f05cb0093c14ac024f04eb0093c0954024f04f10093c13cc024f03c10093c107c024f061f0093c1094024f04230093c0e94024f03ef0093c1a54024f05d10093c16ec024f09f10093c00b4024f004f0093c1ee4024f05bf0093c0cd4024f) (ReplayFast.packedGroup 0 0x24f096f0093c0d5c024f))))
def a4 : List (Nat × Nat) := [(3,0x3880d905181f808201f), (14,0x1c405802bc14608e), (63,0x1fe0fd07c03d81e80f107003681b20c005f02ec14609e), (79,0xbc03fc1fa0fa06f02f81700a304e022010007903a016007001c), (136,0x70235787102f009804001e40d006102c007c034019), (147,0x7101f00d905c828c13008003f01e40c201f), (156,0x38817805402000f207102c010407c029), (187,0x3f41c20d905e0274134099), (256,0x8f01840ae03e01b808003e01a), (257,0x1fa0f105e02c015a0a3), (334,0xff07e83e41b80bb)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2c5010dc219c04370665010dc142c04370349010dc144c0437051501484049e0676012784268049e112a012780128049e074a0127811880dfa002300070008c0dac002305cd0008c1724002300cb0008c00ec0023034f0008c1abc002305cf0008c172c0023052b0008c149c002304df0008c1364002304f90008c13c4002306b10008c256c002300110093c049c04370273010dc1a0c04370277010dc0db40437017f010dc25740437094d010dc0cc404370519010dc081c0437050b010dc1564043702d1010dc0d84043703c9010dc0f340437015f010dc123c043709b7010dc05c404370179010dc06d404370981010dc2064043709ab010dc0f1c043700b9010dc0cd40437011d010dc21540437021b010ec2144043b008b01df4086e079a021b811f8086e12fe021b810d8087604860374810dc014c043700f7044e405fe0b96017f8278805fe0b9e017f826f805fe0606017f8183805fe129a017f810381562024f06b10093c172c024f04f10093c173c024f05270093c1394024f04e10093c137c024f09650093c0834024f025d0093c1564024f030104ae4004612d60011826f8004612b600118358800460b9600118278800460b9e0011827c80046000e001181b5800460b9a001182e48004601960011819c80046069e00118295800460a4e001182728004609c2001182698004613f60011812e80046041e001181b18004612ba00118181800460602001184698004611ba0011813a800460ab20011819d8004606860011819780046115e0011810e800460e82001183d6800460436001181b380046061e00118290800460a3e001180088049e024e017f81d6805fe087a017f81c1805fe125a017f82e8805fe00e2017f80d1805fe0f72017f8303805fe0d0a017f82df805fe0b76017f82db805fe0b66017f80bf808ce06ba0233843a808ce03720233821d808ce0e2a02338122808ce049e023384a2808ce080202338206808ce123e062680bfc25d402ff096b00bfc172402ff034f00bfc173402ff00cb00bfc001c02ff06b100bfc139402ff04e100bfc172c02ff04f100bfc0ce402ff09fb00bfc097402ff036300bfc149c02ff036b00bfc257402ff030300bfc234c02ff05cf00bfc13e402ff027500bfc237402ff033b00bfc137c02ff030100bfc156402ff032f00bfc256c02ff04d300bfc22bc02ff021d00bfc086c02ff074100bfc0d9c02ff020f00bfc148402ff051f00bfc1eb402ff030f00bfc004402ff012700bfc14ac02ff043d00bfc174402ff07b900bfc181c02ff068500bfc16fc02ff05bb00bfc16dc02ff05b300bfc0eb402ff092d00bfc011c02ff002d00bfc123402ff038300bfc125c02ff051700bfc1fd402ff035100bfc1abc02ff04d700bfc135402ff017f0119c213c046701250119c048c046705ff0119c1d1c046704d10119c193c046702130119c204c046702390119c230c046704010119c11e40c4d021381468084e04f2028880bfc138c02ff04e100bfc0cac02ff002500bfc1bd408190127819c8049e09ae0127826a8049e03760127808e8049e0a92012782a68049e0346012780d98049e0692012784968049e10ca012781b98049e021e0127807b8049e01da012781d48049e075e012781d58049e1012012781228049e05ea0127840980a32002305cd0008c1724002300cb0008c0ce4002304e30008c1384002303b50008c11040023038b0008c00b40023092d0008c0474002300470008c068c002307bb0008c152c0023032b0008c00940023035d0008c1bd408210007819c8001e0076000782e78001e0b96000782958001e09ca000782708001e09be0007826c8001e0022000780038049e094a01278093805fe09ee017f8119805fe13f6017f8024805fe04ba017f81e8805fe084a017f822a805fe0a2e017f827e805fe12b6017f8285805fe061e07408093c001c024f04a50093c0044024f03390093c00ec024f05cf0093c172c024f04e50093c137c024f02130093c049c02ff04f500bfc075c02ff04ff00bfc1a9c02ff017f014fc0f04053f0425014fc0c340e8101d7801d8075e008a03ce80bfc137c02ff095b00bfc173c02ff04f900bfc172c02ff04f500bfc129402ff003b00bfc05fc03af03d100ebc254c03af073f03a0405fe09be017f84ad805fe0b9e017f827c805fe0b96017f827a805fe0076017f81a7805fe0b92017f826b805fe0632017f83df805fe061a017f84f8805fe11a6017f846e805fe1102017f81a1805fe0e82017f845b805fe06ea017f8106805fe1162017f81e3805fe1192017f83f0805fe0ab2017f828e805fe06ba017f81b1805fe06c2017f83e3805fe06b6017f817a805fe0792017f80eb805fe1306017f807b805fe02fe08448109c12940427003b0109c173c042705cb0109c137c042704210109c0f34042704510109c114c042704f90109c13c40427095b0109c0c340e81012784bb8049e0672012784fd8049e000e012782528049e00220127801d8049e069e012782e78049e0b96012782e48049e12ce012782938049e09ca012782718049e09be012780938084e050e0213827c8084e09e2021384ad8084e129a021381078084e0426029f81b180a7e0a2e029f84ae80a7e0d2a029f818880a7e063e029f83d480a7e0596029f83fc80a7e079e029f82fe80a7e04d6029f83f180a7e11a6029f846e80a7e0582029f84c580a7e005a029f829180a7e06ea029f819d80a7e0f8e029f81b080a7e05ea029f81e480a7e1306029f80b680a7e1232029f81a080a7e064e029f84be80eea050f04a50143c173c050f03c10143c1094050f04230143c106c050f069504e24049e0672012784fd8049e000e012782528049e00220127801d8049e0b9e012782e58049e0b92012781ab8049e0426012782758049e04aa012782788049e024e028781e080a1e084a0287821180a1e03ae0287834a80a1e00fe041c8109c173c042705cb0109c1394042704e10109c137c0427025d0109c145c042707fd0109c256c042709d10109c13fc0845) (ReplayFast.packedGroup 3 0x37f00bec009402fb017d010dc2554043704b3010dc11dc043700bb010dc05b4043706b5010dc02e40437085b010dc067c04370061010dc0d6404370689010dc0fbc0437034303ec405f6074a017d8016805f6091e017d819c805f609c2017d826f805f6109e017d8389805f60d02017d80b8805f607de017d8193805f610b6017d81ac82042024f05c90093c001c024f015f0093c123c024f05cf0093c00ec024f00110093c0f04024f04fd0093c1734024f00cb0093c0d3c024f052b0093c14a4024f04d90093c135c024f011d0093c0704024f09b70093c05c4024f01b50093c05f4024f08550093c1524024f093f0093c0d74024f00c30093c1064024f0127010dc20ac04370353010dc0b240437))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5cf0093c00ec024f03c10093c13f4024f05cd0093c032c024f03390093c0d3c024f06af0093c172c024f04e10093c137c024f04eb0093c13b4024f03610093c1444024f05390093c1cfc024f07410093c09b4024f02650093c1024024f012700bec106c02fb017700bec0b1c02fb093900bec0e9402fb082b00bec07ac02fb002d00bec0cec02fb) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5c90093c001c024f04d30093c135c024f04d50093c0044024f05450093c057c024f048f0093c187c024f05bb0093c16fc024f052b0093c107c024f05d10093c1ee4024f) (ReplayFast.packedGroup 0 0x93c25bc024f))))))
def a5 : List (Nat × Nat) := [(3,0x1c406c828c0fc01f), (8,0x3880d9060828c08001f), (147,0x7101f00f506c828c08001f), (191,0x7102020f906c8304146099), (235,0x7101f80f806c828c13207c), (265,0x7703781b20cf065032411c04e), (323,0xe2030014607e03e018008001c)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2338007808ce0026023381bf808ce13d603ee80dfc1024037f018100dfc0ce4037f052b00dfc1364037f04d700dfc1354037f069300dfc15ec037f035d00dfc0564037f041d00dfc1064037f072700dfc0a54037f028b00dfc239c037f02350409405f60b96017d8093805f609ee017d82e7805f60076017d8008805f60782017d827e805f6000e017d819c805f6069e017d8295805f609ca017d826f805f609b2017d8296805f60cbe017d8277805f613f6017d81d2805f6065e017d80be806fe083601bf815f806fe1316057080bec172402fb002d00bec172c02fb04f700bec173402fb00cb00bec173c02fb04e500bec138402fb011d00bec013c02fb092d00bec011c02fb012d00bec068c02fb055700bec219402fb086900bec030c02fb00e700bec152402fb085300bec105c02fb036300bec097402fb026d00bec099c02fb040900bec234402fb015300bec0c840839012784b78049e0a56012780088049e083e0127830f8049e0b76012782df8049e0d0a012784c38049e0ba6012782e78049e0076012781e08049e09fa012780038049e06d6012782e68049e0b92012780658049e0672012781a78049e0b96012782938049e09ae0127826a8049e09a6012784ae8049e0a8a012780af8049e024e017d832f805f613f6017d81d2805f6005a017d80be806fe037e0233820d808ce0382023383cc808ce009e0233810e808ce0a92023382ae808ce0996023381b3808ce10ca023382e2808ce06a6098c80dfc25bc037f05c900dfc172c037f05cf00dfc13f4037f065f00dfc0e94037f002d00dfc134c037f04d700dfc1354037f054500dfc057c037f048f00dfc14ac037f041f00dfc1744037f07b900dfc1c14037f05c100dfc16f4037f062100dfc16cc037f061f00dfc16ec037f05bf00dfc1a14037f098700dfc174c037f036b00dfc1734037f00cb00dfc14a4037f052700dfc1494037f04e500dfc1384037f023300dfc121c037f04cb00dfc1334037f05c500dfc17b4037f02c700dfc06fc048b02450127c0974049f026d0127c099c049f04090127c20b4049f079b0127c0c94049f05ef0127c1074049f05db0127c054c049f01870127c21d4049f01a30127c06d4049f087f0127c1fcc049f032704c940916058e024582e5809160b9e0245827e809160cbe024581d2809160b9a02458294809160a4a024582748091609e6024581f780916048a024f81bf8093e046a024f84158093e1042024f81348093e03ca024f80f38093e105a024f84018093e064a07c88122c1724048b002d0122c1734048b00cb0122c173c048b004b0122c0d04048b00470122c068c048b05570122c030c0a9101bf8163806fe0b9e01bf827e806fe0b9a01bf82e5806fe09ca01bf8270806fe09ae01bf8269806fe06da01bf80df8091611060245841680916083a024581348091604ce0245838c8091605be0245812e8091609d2024582b9809161056024580f581f2a046705c90119c172c046705cf0119c13f40467065f0119c0e940467002d0119c134c046704d70119c1354046705450119c1734046700cb0119c1394046704e10119c086c046702c70119c08740467036d0119c06fc046708830119c20b40467041d0119c09a4046702670119c1c64046702df0119c0974046704e90119c15cc0467082b0119c07ac0f95021d82e48087602be021d8247808760b9a021d8065808760d5e021d82e7808760b96021d82718087609c2021d84db8087602e2021d80da8087602f2021d842a808760a92021d805c8087606ba021d80618087610a2021d8195808760116021d82048087604da06f4810dc1724043704d3010dc135c043704d5010dc15140437015f010dc123c0437036b010dc173404370423010dc248404370181010dc26dc043701b502a4405f612de017d82e4805f60022017d82e5805f60076017d81e0805f60b9e017d827e805f6024e017d832f805f6074a017d8016805f6000e017d8269805f609ae017d826a805f60a8a017d80af805f6091e017d830f805f60b76017d82df805f60a56017d820f805f60ba2017d83dc805f606d6017d81a7805f60b9a017d8092805f60246017d8090805f6023a017d820c805f6086e017d820d805f608ee017d8267805f602fa021b82118086e1242021b824b8086e0302021b84db8086e0d6a021b80b68086e0332021b80258086e10fe021b83d58086e10e2021b846d8086e06fe021b84e48086e082e021b81ad8086e06a6021b814b8086e138e021b80f38086e050a080880bec25bc02fb000700bec004402fb012700bec0ce402fb05cb00bec00ec02fb03c100bec173c02fb04fd00bec197c02fb09fb00bec172402fb03a500bec00b402fb011d00bec106c02fb052b00bec107c02fb05d100bec1ee402fb061f00bec16ec02fb05bf00bec048402fb012300bec10dc02fb047700bec134c02fb04d700bec135402fb054500bec133c02fb017d010dc057c0437048f010dc149c0437036b010dc25740437034f010dc1734043704e5010dc1384043702c7010dc086c043b0269010ec0994043b0217010ec20b4043b025d010ec271c043b036d010ec13cc043b09c9010ec1054043b03ef010ec272c10fd021b81638086e0b92021b82e58086e0b9e021b827e8086e0cbe021b81d28086e005a021b82698086e09ae021b826a8086e0a8a021b82478086e0b9a021b82948086e0a4a021b82728086e09c2021b84158086e0db6021b82748086e04ba021b81338086e105a021b84018086e06da021b81928086e0d6a021b80258086e06fe021b80f28086e03ce07c880bec172c02fb003b00bec0f0402fb05cf00bec13f402fb065f00bec0e9402fb05c900bec134c02fb04d700bec135402fb054500bec057c02fb048f00bec149c02fb036b00bec257402fb034f00bec173402fb04e500bec138402fb033b00bec0b5c02fb023500bec0b5402fb06b500bec248402fb01bf00bec220c02fb082d00bec107402fb026900bec099c02fb071900bec0b7c02fb025d00bec1f2c0ae5) (ReplayFast.packedGroup 3 0x24582e6809160846024580c0809160c3e024582dd809160b7e0245829580916083e024582e8809160f72024581b5809160b920245806580916031e024580d1809160d860245843a809160b020245821b8091606ba0245820c8091609a202458148809160f56024581498105a037f096f00dfc1724037f002d00dfc1234037f02c300dfc173c037f021700dfc0d44037f05cd00dfc108c037f018100dfc172c037f04f700dfc187c037f05bb00dfc16fc037f052b00dfc107c037f05d100dfc1ee4037f036b00dfc032c037f026d00dfc099c037f040900dfc08cc037f087f00dfc063c037f01a300dfc1b0c037f01bf0122c10dc048b01250122c1344048b04190122c1eac048b08ef020b408ce064e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x52700dfc1354037f02a500dfc15dc037f033900dfc27ec037f017d00dfc173c037f003b00dfc0f04037f04fd00dfc172c037f04f700dfc2744037f000700dfc0d3c037f04e500dfc1384037f04df00dfc06fc048b025d0122c1d04048b03630122c0c14048b05210122c147c048b02450127c21fc049f03270127c004c049f081101f74091612de) (ReplayFast.packedGroup 1 0xdfc1724037f001100dfc049c037f02bb00dfc0e94037f002d00dfc1234037f04d900dfc14ac037f057100dfc0d44037f02b700dfc1054037f))))
def a6 : List (Nat × Nat) := [(147,0x3880f806c828c08001f), (190,0x7101fa0d9051820008001f), (223,0xe203841b20a3040010003e014), (269,0x7101f80f8060028c0fe07402f016008003e), (270,0xe2030014608003f81e40e805e02c010003e016), (281,0x7101800b805181fc0fa04902000bc032009)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x52d0012c2744004b065f0012c13bc004b050b0012c27ec004b03ad0012c251c004b02a90012c083c004b02d90012c1cec004b026d0012c0fcc004b01cb02064004612de001180038004606720011801d80046069e001182e7800460b9a001182e5800460b92001182958004609ca0011826f800460022002581e080096083e0025830f8009609fa002582dd800960b7e0025834280096130e002582e980096024e0025827b8009600a6002581b680096004a004b82e28012e0a5a004b832f8012e09de004b84fd8012e074a004b81978012e0056004b820d8012e038a004b80278012e083a004b84968012e00e2004b80238012e128e004b81078012e06b2004b816c8012e04da004b81338012e07de004b82048012e1062004b84988012e05c203fc8023c0c3c008f02c50416400ae0a5a002b8295800ae09b2002b84c5815c2004b00530012c0db4004b01270012c173c004b003b0012c0044004b03c10012c13f4004b00070012c0d3c004b05c90012c14ac004b04df0012c1364004b01bb0012c06e4004b041b0012c1074004b02bb0012c0adc004b05710012c0e94004b04150012c085c004b02c30012c1234004b002d0012c00940057002b0023c20ac008f032f0023c21fc008f092d0023c012c008f00130023c0dfc008f070901f7400ae0676002b811a800ae1232002b800780dfa004b05c90012c0044004b01270012c014c004b00070012c06ec004b041b0012c0aec004b03a50012c00b4004b048d0012c00ec004b03c10012c1364004b052b0012c15c4004b02c30012c0a94004b05270012c1354004b02b70012c15dc004b01b90012c1074004b05cf0012c13f4004b05cb0012c13dc004b09d10012c1734004b00cb0012c0ce4004b06af0012c02ec004b002b0012c0d54004b01250012c0674004b019f0012c1064004b00b90012c0a54004b08e70012c0cec004b00470012c1024004b00250045c0184011706890045c0fbc0117034304f44011e0b9e0047827e8011e13a2004782e58011e04da004781758011e0e820047829080a42005701a30015c02ec005700470015c1724005700110015c049c005700530015c001c005701bb0015c106c005702bb0015c0e940057002d0015c12340057003b0015c0f04005704d90015c14ac005705710015c0b0c005702a50015c149c005704d50015c0adc005705770015c0ce4005709fb0015c06e40057041d0015c1734005701810015c0db4005705cf0015c13f4005705cb0015c13dc005709d10015c032c005706af0015c138c005704e10015c135c0057002b0045c02e40117054b0045c0d740117008b005fc1024017f026d005fc1bd4017f07eb005fc1d04017f01f7005fc158c017f0521005fc147c017f036f005fc0a540521008b82e48022e005a008b820e8022e0b9a008b80658022e0a56008b826f8022e011600bf8030802fe109e00bf81f7802fe009600bf838480dfa0057008f0015c011c005705cb0015c13dc005705cd0015c1724005700cb0015c173c005704e50015c1384005703630015c02d40057019b0015c09740057026d0015c1024005700250015c2144005700bf0425400960a560025826c80096004a002b8015803c606fe00f1820c803c6046a00f1839381b2200a7096f0029c173c00a7003b0029c004400a703c10029c13f400a705cb0029c049c00a704f70029c274400a7052b0029c107c00a705d10029c1ee400a705c30029c187c00a705bb0029c16fc00a700070029c0dac00a705cd0029c172400a700cb0029c05f400a704230029c125c00a701810029c06fc00a7041b0029c047400a700530078c011c01e3012d0078c068c01e306c30078c152401e300b70078c03c401eb095f007ac13440c0900f184b7803c6023a00f1830f803c60b7600f182df803c60a5600f1820f803c60ba200f183dc803c6069e00f18156803c6074a00f18027803c610ca00f18495803c6021609c08029c004400a701bf0029c106c00a7017d0029c108c00a705cf0029c00ec00a703c10029c13f400a705cb0029c049c00a704f70029c274400a700070029c0dac00a7034f0029c172400a7052b0029c14a400a704d90029c014c01e308b30078c142c01e307410078c0aa401e302ad0078c09b401e304150078c0e9401e304090078c00b401e3004f0078c08cc1049005384b78014e000e005380088014e037e0053820d8014e023a005382e68014e02fa005382118014e03020053824b8014e024e005382958014e083e005382e88014e0f72005383828014e0b82005382de8014e0c42005382d98014e0b5e005382d68014e0b560053830f8014e0b76005382df8014e0b9e0053801d8014e07820053827e8014e072a005381b58014e0b92005380658014e069e005382e58014e06a20053810b8014e034e005381d28014e0cbe0053815e8014e06c20053820a8014e01e2005381bf8014e00a600f583a7803d601ea024580d980916113e0245836180916021604368078c136c01e304230078c060401e302310078c1b1401e3082b0078c105c01e303530078c1eac01e300f10122c065c10cd01a7808e8069e0b9a01a782e48069e019601a7819c8069e09b201a7826b8069e09aa01a782698069e005a01a780278069e125a01a782598069e123201a7823a8069e086e01a783da8069e0d7e01a780d380916129607ba80dfc25bc037f05cd00dfc001c037f001100dfc05f4037f042300dfc0604037f012700dfc14ac037f041f00dfc1744037f07b900dfc1c14037f05c100dfc16f4037f062100dfc16cc037f05af00dfc16b4037f05ab00dfc187c037f05bb00dfc16fc037f05cf00dfc00ec037f03c100dfc13f4037f039500dfc0dac037f05c900dfc032c037f034f00dfc1364037f04d700dfc1354037f04d300dfc0aec037f02b700dfc15c4037f03a500dfc1054037f035100dfc085c037f02c300dfc06fc048b032f0122c11dc048b04750122c20ac048b04370122c1cbc048b033b0122c08d4048b06c30122c177c048b01a30122c003c1231) (ReplayFast.packedGroup 3 0x5710029c172c00a704f70029c172400a700110029c122400a705cd0029c124400a709350029c001c00a703390029c0d3c00a705cf0029c139400a704df0029c13fc00a7052d0029c274400a704ef0029c142c00a7032f0029c14fc00a702ad0029c083c00a7026d0029c099c00a7082d0029c0d4c00a7004b0029c0eb400a703a30029c015400a7011d0029c219400a7012f02b04012e009a004b83358012e01aa092c8012c1364004b052b0012c15c4004b05cb0012c13dc004b05cd0012c0044004b04910012c24d4004b00070012c1724004b00cb0012c0ce4004b003b0012c0d3c004b05cf0012c1394004b04df0012c0db4004b01c70012c0724004b043b0012c0f1c004b04410012c13f4004b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8b827b8022e0b9a008b80088022e0922008b849a8022e000e008b801d8022e069e008b82e78022e0b92008b81e78022e0b8a008b82208022e089a008b827e8022e0ba6008b802a8022e13a2008b84c38022e0cd6008b82858022e01aa008b806c8022e069a008b81568022e076a008b80168022e0966008b849581d1a00a704d90029c14ac00a7) (ReplayFast.packedGroup 0 0x8b84ba8022e004a008b826c8022e0a56008b82b88022e0b96))))
def a7 : List (Nat × Nat) := [(8,0x1c406c828c08001f), (18,0xe203e41b40d905182040f801f), (21,0x4001fa0f907083641760a3), (35,0x2000fd07a036c17609d), (37,0xc0040016008203c01b807c032014), (41,0x1c408003f41f20da06c828c10001f), (69,0xe203f01f20da06c828c0f801f)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf18075803c6024a00f181d5803c6050a00f181498203a01d705cd0075c060401d701bd0075c172401d705290075c149c01d707c30075c23cc01d704bd0075c059401d705db02f74014e037a005381b58014e00aa0053808e8014e0cd6005380978014e0362005384328014e0d8600538085810da005309750014c25cc005305090014c0d44005305cd0014c001c005300250014c0604005300110014c06f4005304910014c24d40053036b0014c1724005300cb0014c0ce40053034f0014c172c005305270014c1354005302bd0014c15dc005300290029c015400a7011d0029c19ac00a707c30029c036400a7012f0029c06c400a7035d0029c219400a708690029c1b0c00a708f30029c043c00a7010b0029c0d2400a700b70029c059400a707bb0029c258400a7032b0029c03ac00a704370029c17fc00a705e50029c0a14051d002984b5800a60576002981a8800a60b9a00298003800a6004a002980c0800a60022002980de800a606d2002982e5800a609ee002982e4800a6091200298248800a606d600298065800a6007600298357800a60b9e00298295800a609c20029826f800a6078e0029821e800a6072e0029827e800a6042e0029826d800a60cbe002982e8800a606c200298184800a60f7200298303800a60d0a002982df800a60b76002982db800a60b66002980148014e032a005380d88014e10de005383d58014e0d86005381a98014e085a0053834b8014e1052005384158014e03d2005382508014e0422005383158014e0c9a005384088014e08f203f28014c172c005305cf0014c00ec005302bb0014c0f1c005304fd0014c197c005303090014c141c005300070014c0044005300250014c06f4005304f70014c1734005304910014c24d4005305c90014c1384005304df0014c19ac005309110014c0cec005303430014c0b44005307d90014c09b4005303f30014c026408190025800880096000e0025801d80096004a002980148014e0392005380788014e00a6012781da8049e057604408078c001c01e300110078c00a401e301c70078c0db401e300250078c172c01e304f70078c172401e304890078c173401e304910078c24d401e300cb0078c00ec01e305cf0078c0ccc01e3004d0078c03c4024f00d50093c0344024f00f50093c13fc024f052d0093c011c13b100f581a1803d609c600f5826f803d6079e00f58223803d609fa00f584f4803d607f200f58055803d6014600f581c5803d6080a00f580f281aea01e300110078c013401e300070078c00a401e301c90078c009401e305cb0078c13dc01e3003b0078c0d3c01e305cf0078c172401e309190078c24b401e3032f0078c02fc01e303cf0078c110401e304fd0078c085c01e302b70078c0b0c01e304290078c20ac01e3000f0078c08d4071500bf8272802fe09be00bf827f802fe0a5a04ee805dc14ac017705c5005dc11340ba5002984ba800a6004a00298284800a606a2002982e5800a609ee002982e6800a6002200298248800a6126a00298003800a606d60029801d800a6069e002982e7800a60b92002984b3800a60a5600298272800a609be00298014802ee005a00bb8026802ee009600bb8335802ee065e00bb823b802ee01b200bb8070802ee036200bb8045802ee0e8e00bb84c3802ee017600bf837b802fe12c200bf821b802fe0b7e00bf82dd802fe0b6e00bf82d9802fe0b5e00bf82d6802fe0bf200bf827e802fe09de00bf8296802fe0b8a00bf82268174a01770987005dc173c017705cd005dc14ac017704c9005dc0d9c017700c3005dc1744017705d3005dc1a6c017707b9005dc17140177011d005dc1d140c0d008b81b58022e0b9a008b82e48022e0196008b819c8022e0b9e008b83618022e018607428014c0094005300110014c00ec005300290045c0154011700530045c0ed4011702bb02204014e0a12005382e78014e0b960053827f8014e0a5a005381878014e0e8a005381e38014e0cbe03ac8014c0094005305cd0014c0044005304910014c24d4005300070014c00ec0053034f0014c173c005305c90014c19ac0053012f0014c00a400a700530045c14b40117002b0045c0c3c011700470045c20b4011703c70045c0d4c0117011d04324014e069e005381e78014e076a0053827e8014e042e0053826d8014e05760053815e8014e0882005382148014e023a005384328014e0e9e005381a98014e071600538118820aa005300250014c00ec005305cf0014c172c005303070014c00a400a703cf0029c0ed400a704fd032f400a6060e00298181800a6057e002982e5800a609ee0029819c800a60076002982e7800a609ca00298270800a609be0029827f800a6061e00298190800a609de0029829f800a604ba00298136800a60052005381e38014e0cbe03ac8014c1394005304df0014c172c005304f70014c173c005304ff0014c13bc005305cd0014c0044005304910014c1724005309350014c19ac0053012f0014c001c0053003b0014c0d3c0053011d0014c2194005308690014c0d4c005300e70014c200c005300290029c136c00a702bd0029c0f2400a700f301e1400a606b6002982e6800a60922002982e4800a6126a00298335800a602b600298244800a606d600298065800a60672002982e5800a6067a002981c7800a60762002981d7800a60746002981d4800a60142002980a9800a6128200298172800a60eea002982c1800a60e4a0029825c800a6074200298013800a600520053833f8225a004b05cb0012c13dc004b05c90012c0044004b04890012c1734004b04910012c24d4004b00070012c0ce4004b034f0012c173c004b052b0012c1394004b04e10012c137c004b04d90012c15c4004b00250029c022c00a704ff0029c14b400a70053005dc2744017704ef005dc0c8401770303005dc142c0177032f005dc14fc0177025d005dc0aa4017702ad005dc012c0177026d005dc0e9c017703ad005dc0e8c017703af005dc01540177011d005dc1584017700f3005dc04bc10d1) (ReplayFast.packedGroup 3 0x510054c19ac015309110054c1b3c0153033b0054c0d0c015303730054c1b6c015301e50054c0e84015300a30054c02a401e3039f0078c27a40bb9005181618014612ce005182fa801460b5a005182d7801460b66005182db801460b76005182df801460d0a00518295801460762005182e8801460f72005182e780146042e0051827e8014606a200518283801460b9a005180c080146037a005181b4801460b9200518244801460922005181b580146019600518357801460a4a0051826980146032a005180d8801460d860051821b8014609a200518448801460f56005184388014610de00518281801460752005181ad80146094200518463801460c9a005181b980146096a00518028803c60bda))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4f70014c1724005304890014c1244005309350014c032c0053003b0014c0d3c005305cf0014c259c0053052b0014c0d44005300290028c17f400a303b10028c17d400a304fd0028c085c00a305d10028c16b400a307b90028c16bc00a305b30028c16dc00a305bb0028c16fc00a306850028c261c00a300530028c0eb400a302b70028c0b0c00a3) (ReplayFast.packedGroup 1 0x5309770014c1734005300070014c0094005301810014c0044005301bd0014c172c0053))))
def a8 : List (Nat × Nat) := [(18,0x3880f906c828c0f801f), (20,0x7101f20db06c828c03e018), (69,0xe205f823c08003f815c04001f), (93,0x3a083f014607c), (95,0x1fa0f905d82e0146094), (117,0x1d58e2e1c40bf028c0fe07d0368178082020), (122,0x1f80f905d82e014607c038010406201c)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3430035c138400d704df0035c0dd400d703bf0035c026400d703bb0035c077c0fb5003382e4800ce000e00338012800ce0a5600338342800ce130e00338092800ce0ba6003382ea800ce02be003382e5800ce01e20033827a800ce0b9a003382e7800ce04be003384e8800ce002200338248800ce126a00338065800ce0246003382e1800ce020e00338019801ae086e006b8302801ae0312006b8153801ae0a92006b8303801ae0362006b802a819aa006705c90019c001c006700250019c14ac006706850019c261c006701250019c174c006705d50019c057c006705cd0019c173c0067025f0019c0044006704890019c032c0067034f0019c1abc006700330035c01ac011308550044c0224024f04bb0093c23f40d39006b82e4801ae000e006b80af801ae0b96006b8078801ae09ea006b8008801ae0912006b849a801ae0b9a006b8065801ae0076006b81a7801ae0d5e006b8270801ae09be006b80d8801ae035a006b80da801ae1222006b805c801ae136e006b83f9801ae0686006b81b0801ae06b2006b80358049e0cbe012783ec80eea011300250044c03c4011305c90044c0044011304890044c001c0113034f0044c17340113052b0044c1a14011309870044c0494011305d30044c17540113015f0044c0dac011300cb0044c1b34011301d70044c1744011305cf0044c09940113025f0044c172c0113026d0044c1244011309350044c00ec011301230044c14a4011305270044c1494011305490044c2154011300c30044c061c011305db0044c17bc011305ed0044c1334011309b70044c05ec011301710044c19ac011309110044c2144011300550044c0224024f06070093c05dc077d0125824e80496093e09de8091c14ac024709610091c1ee4024704ad02e84041e0a56010780918041e0242010784aa8041e13be010782e881ee201e309770078c149c01e300070078c0dac01e300250078c257401e305c90078c004401e304890078c173401e300cb0078c0ce401e3003b0078c0d3c01e305cb0078c259c01e3052b0078c14a401e305250078c27ec01e300a90078c0ecc01e305fd0078c0ec401e305f50078c070c01e3015f0078c174401e305ad0078c1ee401e305af0078c16cc01e305b70078c16ec01e305bf0078c1a1401e300d10078c05ec01e301b10078c26dc01e307f30078c133401e304cf0078c17b401e300f10083c13cc020f039f0083c04cc020f05ef0083c176c020f01870083c1b0c020f05490083c0484086d00f184bb803c612ce00f181a7803c6000e00f18008803c6004a00f18293803c606d600f184ae803c6067200f184fd803c6015200f182fa803c60b5a00f182d7803c60b6600f182db803c60b7600f182df803c60d0a00f18292803c6076600f182e4803c6091200f180e1803c60b9a00f18065803c6007600f182fe803c601a200f180bd803c6136e00f18266803c60bda00f18267803c6036200f18295803c6076200f182e8803c60f7200f182e7803c609fa00f180af803c60b9600f18294803c609ca00f18270803c604ba00f184e8803c604da00f184aa803c6074600f182a4803c610aa00f180c3803c602ae00f182ed817ba01a305cf0068c13f401a305c90068c122401a309350068c173401a305cb0068c139401a304e30068c138401a304df0068c244401a306cf0068c0d0c01a303730068c0c7401a3025d0068c09b401a303a30068c025c01a303a10068c07940d7500a984b5802a60b9200a98244802a60b9a00a98248802a6126a00a981b5802a6019600a982e7802a60b9600a98295802a609ca00a98270802a609aa00a98026802a6005200a98490802a6038600a980e3802a609fe00a981cc802a6089600a982ea802a6088a00a982e9802a6130e00a98342802a60b7e00a982dd802a60b6e00a982d9802a600a600a98068802a6068600a98101802a60c5600a98051802a6012e00a98313802a6081e00a98279802a604da025c8029c25d400a706850029c16fc00a705bb0029c16dc00a705b30029c16bc00a705ad0029c16ac00a7004d0029c172400a7002d0029c173400a700cb0029c0ce400a704d90029c135c00a704d50029c134c00a700d50029c036400a704b30029c246400a7092d0029c24ac00a707470029c117c00a701230029c1d0c00a7094b035e400a612ea00298026800a60b9200298016800a60912002982e6800a609220029849a800a6019600298295800a6098e00298025800a60cd600298243800a608ee0029806c800a602f6002980d8800a61256002984db800a60116002982ea800a60e8e002982e98261a004b096b0012c1734004b00110012c1244004b09350012c001c004b036b0012c1724004b00cb0012c0ce4004b003b0012c0d3c004b05cf0012c172c004b09670012c1394004b04e10012c137c004b04d90012c135c004b04d50012c134c004b04f70012c0094005301bd0014c0604005300290029c0ccc00a7002d0029c013400a7004b0029c27ec00a7066b0029c11b400a704870029c0cbc00a704770029c11d400a700d50029c036400a700e10029c065400a701b10029c21bc00a7072f0029c246400a7092b0029c1bdc00a706c30029c0d4c00a703270029c258400a704370029c16fc00a705bb0029c16dc00a705b30029c16bc00a705ad0029c16ac00a705f90029c13f400a704ef0029c0c2400a703010029c204400a7025d0029c189c00a702650029c0d0400a7082b0029c20a400a701eb02ef400a612ee00298003800a6002200298012800a6037a002982e5800a609ee002982e6800a609220029849a800a60076002981a7800a60b9e002982e4800a612ce00298295800a609b2002980148014e0ae2005380288014e0bfa005381d88014e0bea005381d68014e09fa005382e88014e0b5a0053802a8014e023a005384e88014e0f72005382d78014e0cd6005382858014e0b66005380978014e0b6e005384328014e0b76005380858014e020e005384e0816fa00a3052b0028c136400a302b50028c0ab40a15) (ReplayFast.packedGroup 3 0xe781a98039e01ce012784158049e1052012782178049e03d6012780f48049e0712012783158049e00ea06d28044c25ac011305c90044c1224011305cd0044c1244011309350044c032c011305cf0044c19ac011309110044c1b3c0113033b0044c0154011300990044c0e0c011305350313400ce0b9a003382e7800ce04ca0033812f800ce0b9600338136800ce01e20033827a800ce004a003382e4800ce002200338244800ce09220033849a800ce000e00338065800ce0076003381a7800ce024600338295800ce0d0a003384c3800ce024a003382e9800ce0baa0033801980226099e008984db8022602f600898335802261222008983678022600aa008983038022600d6008980bb8011200d7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3381a7800ce0b9e003384b3800ce09ca00338270800ce04ba00338136800ce04be00338132800ce0066008982df802260b76008982db802260b6600898317802260b5e008982d6802260bf20089826d802260cbe008980228022606c2008980bb80226011200e780978039e02f600e784db8039e087e00e7802a8039e023a00e784348039e10ca) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x338078800ce09ea00338293800ce000e003381b5800ce004a003384ae800ce0b9200338008800ce0912003382e6800ce09220033849a800ce01960033819c800ce0076) (ReplayFast.packedGroup 0 0xce12da003384b5800ce0b96))))))
def a9 : List (Nat × Nat) := [(18,0x1c407c836414601f), (20,0x1c407c028c10007f02c010403e019), (25,0x3880d9051825810001f), (40,0xf906d0364146099), (41,0xdd81c40a0828c0fe058020807c032012), (53,0xb8057028c13809902080c4038010), (84,0x3880f807b028c12c07f02c010403e019), (104,0x7102800f60518274130096040010407c018), (120,0x1c406c828c13001f), (131,0x1abc1a80a303f817c0a801f), (145,0xe060a3), (146,0x1abc146073)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x19b804480f32024f05cb0093c173c024f003b0093c001c024f03b90093c09bc024f03c10093c13c4024f08dd0093c2314024f05530093c2594024f09d504a64004606da00118003800460b9e001182e5800460022012780938066e09ee019b80448066e13a2019b80cd80676033a019f83588067e11ba019f82aa8067e0446019f81f48067e07c2019f80dd80faa033b05cb00cec13dc033b036d00cec173c033b05c900cec14a4033b04e500cec138c033b04df00cec135c033b04d300cec0f64033b042300cec1094033b021500cec09bc033b01bb00cec06e4033b026b00cec106c033b041d00cec22cc033b053300cec0894033b051b00cec1b24033b082b00cec1b6c033b053d00cec239c033b04ed00cec096c033b029900cec201c033b07cb00cec0bec033b02f703e64066e0b96019b827b8066e000e019b82e78066e0a56019b82728066e09c2019b826c8066e0a5a019b805f8066e008e019b84a38066e0a16019b81828066e0a32019b84a88066e04ba019b813780f62024f00110093c0db4024f00070093c173c024f05cb0093c137c024f012700cdc066c033b019d00cfc13c4033f06b100cfc256c033f08dd00cfc1d04033f096500cfc0c3c041d019d82e78067609ae019d826a8067609a6019d81ec806760a8a019d820d80676042a019d80e08067613e2042480cdc0da40337000700cdc00ec033705cf00cdc172c0337052700cdc1394033704e100cdc0d5c033702c700cdc05f4033703d900cdc0a1c0337021500cdc09bc033709cf00cdc08940337036b00cdc05dc033709c700cdc22d40337082b00cdc2574033707f900cdc13a403370519012e4049e0022012781b68049e000e0127826a8049e008a012780938066e02fa019b81ec8066e0292092080bec173c02fb05cb00bec13c402fb06b102aa4049e06da012782e58049e09be012780198049e09e2012784ad8049e11ba012783fe8049e12ca0127828b82532006704d70019c1354006704d30019c1514006704230019c07340835001180038004609aa0011849a800460022003380198049e024e017d8490805f6025a017d80a4805c602e2017d80e7805f603aa043e80b8c114402e301db0220405260b9e0149810a805260b9601498138805260d2a014982e480526059e014984e380526044a0149829e805260a32014981298052613a207f88096c0f9c025b01cf01f44049e0066012780038049e0b9e012782e58049e06d201278093804b604e2012d84f8804b60d2a012d810a804b6138a012d81f3804b603b603e08093c00cc024f00070093c173c024f05cb0093c03c4024f026f0093c273c024f05cf0093c172c024f04e50093c138c024f00070093c00cc024f00f10093c0854024f026f0093c09ac024f073f0093c049c025b04530096c0764025b01db0096c1124025b04430096c237c025b09c70096c0b1c025b02250096c1cf4025b04e904154049e0b9e012782e58049e09ca012782718049e042a012781378049e04d60127839f8049e0066012780e18049e038e012784c78049e088a012784e38049e058e012781128049e11be012784158049e09d2073c8078c0f9c01e301c301f5400ce06da00338003800ce0b9e003382e5800ce0a5600338272800ce09c20033826c800ce09ee003384e8800ce011200338019803c60a5a00f18015803c6008e00f18285803c60a2e00f1828c803c604ba00f18137803c607d600f180e480f82011305cb0044c13dc011309d10044c14ac011304d90044c0124011302fd0044c26d4011305190285400ce0b960033827b800ce13a200338008800ce0b9200338244800ce126a003382e6800ce018e00338003800ce0076003381a7800ce0b9e00338294800ce004a0033810a800ce04de003383a0800ce11660033828d800ce0a3e003380198022608aa008981da80226038e008980e480226088e0089807a8022608820089815b80226044a00898473802260852008983ee802260d92008981a4802260656008981c58022600b2072c8019c172c006705cf0019c09bc006702150019c1724006704890019c24d4006705cd0019c031c0067036d0019c001c0067034f0019c06f4006709a70019c074c006701490019c279c006702b70019c0894006708e70019c11240067042b0019c1f74006703490019c0a8c0067032b0019c0e340067005903964009607d2002580de80faa0023036d0008c001c002305cf0008c172c002304f50008c136c0023065f0008c2744002300110012c0aec004b00510012c02fc004b03010012c26d4004b09890012c269c07d1001182e58004609ea001184e8800460cbe00118003800460b9e00118022800460e7e001183a08004604de001181388004607ce001180e180faa000f003b0003c173c000f04d50003c001c0023036b0008c0044004b09350012c0094006700f10019c00cc011309210044c070c0113098f0044c13fc011303cd0044c14dc0113021700bb400ce0b9600338078800ce09ea00338012800ce0b9200338008800ce0912003382e6800ce09220033849a800ce01960033819c800ce0076003382e7800ce0a5600338270800ce09be0033826c800ce09ae00338019802260a320089812b8022604120089810580226040e008980448049e02f6012783358049e1222012783678049e00aa012781a18049e0fb6012780738049e13a20127824c8049e0a16012784d58049e05a20127845b8049e0a3a012781e38049e06ea012781dd8049e13620127805680f2201cf04fd0073c13ec01cf03bb0073c028c07790089807880226066600898012802260b92008980088022609120089800380226069e008982e780226011200e7827f8039e0cb200e780eb8039e099609b68044c03c4011300330044c081c011302090044c1724011305cb0044c095c011305190044c13d4011300250044c0044011304890044c001c0113003b0044c0d3c0113052b0044c1394011304df0044c1364011309d10044c13bc0113050b0044c0d84011302d10044c26dc0799) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2b82d6800ae04de002b82d7800ae0b66002b82db800ae0b76002b82df800ae0d0a002b84c3800ae0ba6002b8093800ae0336002b8303800ae0056019d81e6806760386019d80e7806760b8e019d805d80676139e09c48015c048c005709670015c00ec005700110015c17e4005705ad0015c16bc005705b30015c16dc005705bb0015c16fc005706850015c066c005706070015c0db4005701270015c14ac005703cb0015c261c005705d30015c173c005709e30015c00ac0175019b81b68066e0022019b80938066e0a56019b801d8066e0796019b84b38066e0bf2019b82d68066e0b5e019b82d98066e0b6e019b82dd8066e0b7e019b83428066e130e019b82e98066e0392019b80ed8066e0b8e) (ReplayFast.packedGroup 2 0x8c00ec002305cf0008c172c002300110015c13fc005704f90015c13f4005703cf0015c0f04005701bd0015c073c005701d50015c0f44005703cd0015c1ce4078d001181b680046000e0011801d800460b9e001182e5800460246001184b3800460a5600118008800ae0bf2002b81e5800ae0772))))
def a10 : List (Nat × Nat) := [(3,0xe2036414601f), (8,0xe20364146081), (18,0x3f81f80a304f020408201e), (25,0x3f01f00e0060028c102040), (68,0x7102000ff07c83641780a3), (115,0x2f41760a8051810406201c), (120,0x3f81f00a304f020408201e), (150,0x3f01f00a304f020408201e), (164,0x3880ff07c03841b20bc051827c13a098), (184,0x1f80f8070028c102041), (190,0x388100070830413a040)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2b8183800ae1072002b8373800ae0112002b823b800ae07a2002b821b800ae02ce002b808b823ca000309770000c1724000304890000c1734000304910000c031c000300110000c001c0003003b0000c0d3c000306af0000c173c000305cb0000c048c000309670000c14ac000305290000c149c000305250000c1394000304e10000c139c000304ff0000c13f40003025f0000c13ec000303cf0000c17e4000303cb0000c0ee4000303bd0000c16b4000305d10000c16bc000305b30000c16dc000305bb0000c16fc000306850000c00ac000303c70000c000400bf0375002fc029c00bf00d5002fc038400bf0195002fc058400bf005f0033c262400cf025d0033c17f400cf03310033c017400cf08390033c121c00cf04770033c1d8c00cf06e70033c1da400cf04370033c0f2400cf05db0033c238400cf03bf0033c025c00cf075f0033c17b400cf05ef0033c05a400cf0067005c4029e12ee00a782e78029e09fa00a7801d8029e000200a781ba8029e005600a781e38029e09ce00a782e48029e091200a782e68029e092200a7849a8029e018e00a780088029e12ce00a782708029e09be00a780678029e122200a7802e8029e068600a780738029e0bfa00a780ef81f6a00bf05c9002fc172c00bf025b002fc0d8c00bf05cf002fc13f400bf003b002fc000400bf0375002fc001c00bf03b9002fc13fc00bf03cf002fc173400bf025f002fc098400bf04e7002fc24d400bf00c7002fc004400bf04e1002fc137c00bf02fd002fc0c1400bf03d1002fc017c014f01b10053c2444014f03430053c1f6401cd005f80c08017e11e6005f82c08017e06aa005f81e28017e03e207ee8000c00ec000305cf0000c13f40003002b0000c0f1c000309670000c17e4000305ad0000c16bc000305b30000c16dc000305bb0000c16fc000304ff0000c0f3c000305c90000c1224000305cd0000c1244000309350000c031c000300110000c172c000301230000c1b3c000301950000c06c4000301610000c066c00030001002fc0bf400bf03d1002fc060400bf07b1002fc1ed400bf0437002fc134400bf010b04374000612ee000182e7800060b92000182e680006018e0001849a80006091200018008800060d9e0001806e8000601aa0001801d8000609fa0001827d80006077a00018053800060056000181e38000600be00018003800060772000181c8800060bf60001812f8000609ce0001824880006069e000182e58000612ce000182728000609c20001826c8000609ae0001826a8000609a6000184c48000604ba000182fe8000606620001841c80006104a000182418000608ea000180008067e0eda05e080cdc25dc033705cf00cdc1724033705cd00cdc031c0337093500cdc12240337001100cdc1b3c033700dd00cdc03540337003b00cdc13f4033704fb00cdc0ef4033700a700cdc00ac033703c700cdc017c0337000700cdc0ee40337039100cdc17ec0337049100cdc0d3c033705cb00cdc259c033704d900cdc135c033704d500cdc134c0337036300cdc02dc0337098900cdc17f40337083900cdc20940337048300cdc11d40337000100cdc1db40bc1016180ca8058602f60161801d805860b9e0161827e805860056016181e3805860a56016181e58058612ce016182fc805860b5a016182d7805860b66016182db805860b76016182df805860d0a016184c3805860ba6016182e88058609fe016181e7805860b9201618244805860b9a01618248805860022016181a7805860246016181e6805860dda016182658058613420161842c805860dce016180b08066e066e04368015c259c0057003b0015c173c005704fd0015c17e4005705ad0015c16bc005705b30015c16dc005705bb0015c16fc005706850015c14ac005703cb0015c1744005704fb0015c0ef4005704ff0015c0f3c005705c90015c1224005705cd0015c1244005709350015c031c005700110015c0d3c005705290015c149c005705250015c00ac033703cd00cdc066c033f037500cfc1b3c033f00a700cfc05ec033f019500cfc1d7c033f09a100cfc1d84033f05ed00cfc0584033f05db02f74066e0056019b801d8066e000e019b82e78066e09fa019b81dc8066e0b9a019b812f8066e04c2019b81318066e0b96019b82e48066e045a019b80cd8067e07a2019f81678067e0fba019f80ce8067e04b6053c80cec1f84033b080500cec0bbc0a75019b82e78066e09fa019b801d8066e09fe019b81e78066e079a019b82658066e000e019b81dc8066e0b9a019b812f8066e04c2019b82e48066e0912019b80638066e0022019b81a78066e06d6019b80af8066e0302019b83668066e136e019b81aa8066e036a019b83ee8066e0b02019b80f880f12005709770015c00ec005705cf0015c13f4005704fb0015c0ef4005700070015c0ee4005705cd0015c097c005702610015c1724005704890015c1244005709350015c031c005700110015c0d3c005705cb0015c259c0057052b0015c1364005702bb0015c1ce4005702b70015c15c4005705fd0015c0f44005703c30015c0b340057002b00cdc14f4033707dd00cdc0cc40337032b00cdc049c0337037500cdc07c4033701ef00cdc0f14033703bf00cdc05640337009700cdc01d40e45012782e48049e09120127849a8049e0b9a012780638049e0b9e012783678049e00b2012780078049e01aa08248015c25dc005704d90015c14ac005705710015c0d440057003b0015c173c005704fd0015c0adc005703c30015c172c005707390015c0f44005709670015c0aec005705fd0015c17e4005705ad0015c16bc005705b30015c16dc005705bb0015c16fc005706850015c13fc005703cf0015c0d5c005709dd0015c001c005703b90015c0f2c005703910015c1724005704890015c1734005704910015c00440057034f0015c0cec0057022d0015c2334005703750015c0354005701950015c003c0057083b0015c2094005707c10015c11dc005700310015c21bc005707ab0015c195c10d9) (ReplayFast.packedGroup 3 0x6781168019e0a66006784388019e10de006781a98019e01d2006784738019e053605e6802fc172c00bf04f7002fc274400bf05cf002fc09bc00bf04e5002fc138c00bf0205002fc014400bf09ad002fc089c00bf026b002fc147c0a79002b81ab800ae0002002b82e5800ae09ee002b84e8800ae0362002b80ca800ae01aa002b84b3800ae0076002b82fc800ae0b5a002b82d7800ae0b66002b82db800ae0b76002b82df800ae0b9e002b8003800ae0772002b8137800ae0b92002b8244800ae0b9a002b8248800ae0022002b81a7800ae0246002b8272800ae09c2002b826f800ae09a6002b8199800ae00ba002b84ea800ae115e002b84ec800ae04ba002b8277800ae079e002b8198800ae06c2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5f82fc8017e0b5a005f82d78017e0b66005f82db8017e0b76005f82df8017e0d0a005f80038017e0772005f80008017e0b9a005f82488017e0022005f82e58017e0246005f83828017e09ca005f826f8017e09a6005f827b8017e13a2005f802f8019e0bfa006784578019e13b2006780158019e09de006781e78019e078e006784ee8019e06c2) (ReplayFast.packedGroup 0 0x5f84bb8017e032a005f84b38017e0076))))
def a11 : List (Nat × Nat) := [(0,0x1c406c82f4146041), (21,0x1c40a083e41b20a304e0184082019), (47,0xe205041f20d90518270122041), (147,0xe202000b0049020806402c011), (206,0xff07d03d81bc0be051827c12208f)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16180bd805860922016181a7805860246016181868058602920161805d805860c0e01618376805860996016183b9805860dce0161842c80586066e04368074c25ac01d305cf0074c172401d305cd0074c031c01d309350074c122401d300110074c1b3c01d301950074c05ec01d300db0074c035401d305cb0074c13cc01d304f50074c094401d304f70074c00ac01d300010074c124401d300070074c0d3c01d301230074c14ac01d304e50074c138c01d300590074c017c01d303d30074c189c01d303f50074c0fdc01d302150074c16cc01d3066f0074c1d4c01d3026b0074c16dc01d3000f0074c16ec01d303f10074c16fc01d306850074c261c01d305d30074c03a402c308a100b0c20e402c3016300b0c057c02c3016b00b0c11dc02c305c700b0c10dc02c3030d00b0c052402c300bb00b0c1b9c0c0d00e98342803a6130e00e982e7803a6005600e9810a803a6036200e980bd803a60b9200e98244803a60b9a00e98063803a6002200e981a7803a60b9600e98091803a6006200e9805b803a6134200e9843b803a6017600e98267803a6139e00e984f8803a6086e00e984e3803a60b8e00e983d88181a00bf0059002fc172400bf0489002fc172c00bf000d002fc02ac00bf083b002fc209400bf0483002fc02cc10b9002b84bb800ae0b92002b8244800ae126a002b82e6800ae018e002b8008800ae0076002b81a7800ae0b9e002b82e5800ae0246002b8382800ae0b82002b82de800ae0b72002b82da800ae12ce002b82fc800ae0b5a002b802f800ae06ea002b8367800ae01aa002b80bd800ae005600e9827b803a609ea00e98279803a6079a00e982fe803a60c5200e9802c803a6001a07528015c172c005705cf0015c00ec005700070015c0ee40057026f0015c0004005705270015c1394005704e30015c137c005709d10015c00ac01d302050074c262401d309ad0074c083c01d3026b0074c0c4401d3051f0074c257401d3053d0074c0c0401d3020d0277400ae12ee002b8000800ae13a2002b82e7800ae0b92002b82e6800ae018e002b849a800ae0912002b8008800ae0076002b802f800ae06ea002b8367800ae0b96002b8003800ae0772002b8137800ae069e002b84b3800ae09ca002b8270800ae09be002b8269800ae0bfa002b8457800ae00ce002b8277800ae005600e98180803a6078e00e9812e803a6056e00e98198803a6024e03c2802fc00ec00bf0007002fc0ee400bf0001002fc24d400bf0011002fc173400bf05cb002fc172400bf032d002fc017c01d309110074c0d0c01d300a70074c0efc01d300990074c025c01d300a10074c0eec01d303bd0074c0f2401d304f30074c080c01d309e90074c01ac13a500a780f78007200bf0977002fc00ec00bf0007002fc0ee400bf0001002fc172c00bf0967002fc149c00bf005f0053c029c01d305fd0074c13d401d309890074c089c01d309d10074c145c01d3099704ae4029e007600a7802f8029e079a00a780bd8029e01b600a782e58029e0b9e00a780038029e077200a781378029e12ce00a782fc8029e0b5a00a780008029e0b9200a782448029e0b9a00a780638029e002200a781a78029e024600a783828029e0b8200a782de8029e0b7200a782da8029e01d200a782838029e13a200a782798029e014e01618314805860272016181e48058611c2016181df805860132016180308058602c2016984e3805a6059e016981e1805a61366016982428240202c3097700b0c259c02c3003b00b0c17e402c305ad00b0c16bc02c305b300b0c16dc02c305bb00b0c16fc02c3068500b0c149402c3001100b0c172402c3048900b0c172c02c300db00b0c017c02c303cd00b0c05ec02c3012300b0c1c1402c305c100b0c16f402c305b900b0c16d402c3000100b0c03a402c309d100b0c13cc02c3062900b0c001c02c303b900b0c173c02c3026f00b0c0d3c02c305cd00b0c031c02c3013900b0c0f2402c308e100b0c0efc02c3009900b0c1e2402c305ed00b0c018402c300a700b0c143c02c3050500b0c0ccc02c300df00b0c035402c3052b00b0c0f2c02c305d100b0c0e4402c305fb00b0c14a402c3052700b0c136402c304d700b0c135402c304d300b0c0f1c02c307fb00b0c017402c302a100b0c19bc02c3075300b0c0d6402c3013300b0c0c9c02c3000b00b0c001402c305ef00b0c203402c305e100b0c176c02c3053100b0c221c02c302d300b0c055407a100e98199803a600be00e9801d803a6000e00e981dc803a6000200e98269803a6115e00e98033803a6014e00e98289803a60a6607fc8053c25dc014f09670053c00ec014f05f90053c16b4014f01230053c1c14014f05c10053c16f4014f05b90053c16d4014f05cb0053c13cc014f06290053c001c014f03b90053c173c014f026f0053c0d3c014f05c90053c1734014f00c70053c017c014f03cd0053c0044014f017b0053c04e4014f03c90053c2384014f03bf0053c0264014f02530053c0ccc014f00e30053c037c014f00d50053c16bc014f05b30053c16dc014f05bb0053c16fc014f06850053c14ac014f03cb0053c1744014f03910053c17ec014f04890053c1244014f09350053c14a4014f05270053c1494014f04d90053c135c014f04d50053c134c014f00a70074c0cec01d3022d0074c1bfc01d3066f0074c1d4c01d307550074c0cd401d301370074c04cc01d3000b0074c001401d305ed0074c178401d305ef0074c01ec01d308870074c176c01d304c102b44029e12ce00a7801d8029e0bf200a782d68029e024600a783828029e0b8200a782de8029e0b7200a782da8029e0b9600a782798029e0c5200a782e48029e04a600a7812a8029e0b9e00a780038029e077200a781378029e0b9a00a780638029e002200a7829e8029e0fbe00a781348029e065600a780f88029e03de00a780ce8029e078a00a781df8029e07a200a780ac8029e0132074a8033c172c00cf05cf0033c09bc00cf052b0033c136400cf04990033c273c00cf050b0033c1464041d) (ReplayFast.packedGroup 3 0x78900b0c0d9c02c305b300b0c16dc02c305bb00b0c16fc02c3068500b0c261c02c305ed00b0c174c02c3016100b4c171c02d3015f00b4c152402d3087500b4c160402d307f300b4c0d5402d3060100b4c1fbc02d301f500b4c0e8c02d304b700b4c055402d305db02f7405860a56016182e58058609ea01618074805860762016184b3805860bea016182d6805860b5e016182d9805860b6e016182dd805860b7e0161834280586130e016182e9805860b9e016180008058609ca01618271805860b92016181288058600560161800380586073a0161810a8058604d6016182e88058609e6016181cf8058609ee016181d9805860b9a0161806380586126a016182448058600220161836780586032a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9350074c173401d300c70074c004401d300070074c0d3c01d305cf0074c048c01d307050074c259c01d3052b0074c14a401d305270074c149401d304e50074c138c01d306cf0074c036c01d3017b0074c06c401d300e900b0c0e7402c303b100b0c17d402c303b300b0c0e7c02c3021500b0c174402c305ad00b0c02ac02c3026b00b0c16bc02c3) (ReplayFast.packedGroup 1 0x1d305cb0074c13cc01d304f50074c172401d302510074c13dc01d302530074c00ac01d300010074c122401d3))))
def a12 : List (Nat × Nat) := [(21,0x1c406c828c138041), (47,0xe204a023005802080a4032011), (51,0x1c407c03641a80bc05c028c13e094), (83,0x3880b0057828c13e091), (116,0x3880d905c828c082011)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7f8008801fe000e007f82e7801fe0a56007f8272801fe09c6007f826c801fe019e007f8488801fe0676007f81a1801fe0146007f803f80346042a00d1829e8034604d600d18415803460a2600d1828f803460a1a050a803fc138c00ff0377003fc1ae407a9007982e5801e609ea00798015801e60b9200798244801e6002200798003801e6069e007982e7801e601a2007981ce801e600f2007f810b801fe00fe015d84e38057607b6015d809e805760026015d84e5805760fe6015d842c80576016e015d8243821fa00ff002b003fc173c00ff0079003fc085c00ff0335003fc259c00ff05a9003fc001c00ff00d1003fc186c00ff05af003fc16cc00ff05b7003fc16ec00ff05bf003fc1a1400ff0123003fc1c1400ff05c1003fc16f400ff05b9003fc16d400ff05b1003fc187400ff05ab003fc14ac00ff03e5003fc174400ff034f003fc172400ff05cd003fc031c00ff05cb003fc13cc00ff0011003fc04e400ff03e3003fc0e4c00ff04f5003fc0e7400ff0251003fc13dc00ff0255003fc13ac00ff0489003fc124400ff0935003fc14a400ff0527003fc149400ff04d9003fc135c00ff04d5003fc134c00ff03e1003fc017400ff08cd003fc19bc00ff00d5003fc038c00ff0137003fc04cc00ff0753003fc17b400ff05ef003fc002c00ff0005003fc176c00ff05e1003fc01f400ff0569003fc060c00ff0187003fc0fa400ff007f01f5401e6000e007981a7801e60b92007982e6801e6018e007982e5801e609e600798008801e6027200798068801e607c600798074801e606ee0079827a801e6073a00798128801e609ee00798274801e6005600798000801e6091200798248801e60b9e00798295801e60a4a00798272801e609c60079826c801e609a600798135801e606ce0079803c805760676015d811a8057603d6015d8466805760cde015d81f0805760ae6015d806a80576025e015d80ca8057606b2015d809e8057606a6015d8286805760a36015d83a98057610c6015d84c88057607b6015d828580576064e015d81a48057607d2015d828a80576101a015d8164805760e060500803cc259c00f305a9003cc001c00f3061b003cc16bc00f305b3003cc16dc00f305bb003cc16fc00f30685003cc14ac00f303e5003cc174400f3002b003cc000400f305c9003cc122400f305cd003cc124400f30935003cc031c00f30011003cc172c00f30529003cc149c00f30525003cc20ac00f3081f003cc0d4c00f30329003cc079400f303d5003cc028c00f30479003cc244400f300db003cc037400f30195003cc06c400f30789003cc22fc00f30861003cc264400f305ed003cc0f5c00f3007900aec0fa402bb08ad00aec176c02bb09f100aec0b1c02bb03df00aec17bc02bb03eb00aec0f8402bb011b00aec05740a9100d182e58034609ea00d182e48034604a200d1827b8034609d200d1801580346000200d182e78034609ca00d1827180346042a00d181358034601a201698186805a60d2a016980a4805a602d2016b8415805ae103e016b8286805ae03da07f080b4c25cc02d3000100b4c00ac02d305cb00b4c13dc02d304f500b4c034402d3014900b4c173c02d304e500b4c138c02d305c900b4c094402d3021500b4c09ac02d3030d00b4c0d9c02d300e900b4c13a402d3048900b4c173402d3049100b4c004402d3034f00b4c048c02d3033d00b4c0cec02d3022100b4c233402d3038300b4c0e1c02d3037100b4c0dcc02d3038b00b4c035402d300dd00b4c065402d3066f00b4c1ba402d304cb00b4c1dcc02d3099100b4c1d4c02d3075700b4c04dc02d306e700b4c0d4c02d3010b00b4c043c02d3006f00b4c10dc02d3066300b4c20a402d305e500b4c1d7402d301e901bd403460b9e00d180008034609ca00d18271803460b9600d182e48034604a200d1801580346042a00d181358034601d200d1827a8034609ee00d181298034609d200d1824480346002200d181a7803460b9a00d184b38034609b200d1826b8034609aa00d182698034601a201698342805a612d2016982df805a60b76016982db805a60b66016982d7805a60b5a016982d5805a60bea016980b0805a6067601698110805a6119a016982ef805a601aa01698397805a60016075280b0c14ac02c304d900b0c20ac02c3053d00b0c143402c3051b00b0c144c02c3053300b0c15440db900d1829580346130e00d180688058602c201698227805a60b8e05d280b0c25c402c3097500b0c25b402c305cb00b0c13d402c3096700b0c16fc02c305bb00b0c16dc02c305b300b0c16bc02c305ad00b0c17d402c3098700b0c173c02c3000100b0c139402c304e300b0c172402c3025100b0c00ac02c3021500b0c09ac02c3036700b0c094c02c3048900b0c173402c300c700b0c004402c3034f00b0c048c02c3052b00b0c14a402c3052700b0c149402c3015f00b0c26dc02c309a100b0c1fcc02c304c500b0c133402c300bb00b0c04cc02c3013d00b0c174402c305ed00b0c273c02c305ef00b0c175c02c305db00b0c271c02c3060700b0c017402c308cd00b0c06c402c3054900b0c21d402c3058100b0c0d5402c3015500b0c17fc02c307ef00b0c07d40c5d00d184c3803460b9e00d180008034609ca00d18271803460b9600d182e48034604a200d1801580346042a00d181358034606ce00d1827a8034604a600d1812a8034609d200d18244803460b9a00d1824880346126a00d1806380346002200d181a780346024600d18295803460a5200d18293803460a4a00d18092803460ba200d182e9803460b8e00d180af80346136e00d184d0803460fe600d1826680346099e00d1805d80346026600d182f6803460bde00d182ed8034602c200d180678034601a20169819d805a600ba01698415805a6058e060680b0c173c02c3021500b0c172c02c305c900b0c094402c3025300b0c173402c300e300b0c06c402c3054900b0c21d402c3035500b0c130c02c3053d00b0c15a402c3022500b0c12a402c3060700b0c1ed4086d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7003cc173c00f305cb003cc172400f304e9003cc094c00f30251003cc13cc00f300e9003cc01e401a303790068c0f4c00ff052b003fc139400ff04e3003fc136400ff0215003fc09ac00ff0221003fc14f400ff082b003fc058400ff050d02b6401e60b9e00798003801e6000200798015801e609d2007982e5801e60b9200798129801e609ee00798128801e601d200798068801e600fe007980bd801e201a3052b0068c139401a304e30068c136401a303e70068c0e2401a302150068c088401a3026b0068c20ac01a3053d0068c058401a3050d02b6401fe01d2007f82e5801fe0b92007f8128801fe04a6007f8274801fe0056007f8000801fe0912007f82e6801fe0922007f849a801fe018e) (ReplayFast.packedGroup 2 0x74c138401d304df0074c1f6401d301e104084034600f200d180008034613a200d182e780346005600d182e5803460e8200d182728034609c200d1826f8034609de00d1839f80346093200d1818080346061200d1812e80346102200d18105827ea00f3002b003cc000400f3))))
def a13 : List (Nat × Nat) := [(60,0x1c406c82e4146041), (63,0x1b20be05e02ec14609f04e8258128091), (104,0xe2036417c0a90518278128041), (116,0xe805c02a4146091), (176,0x7f03ec1b20be05e028c14009f04e826812c094)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1a781248069e101e07ca80c1c172c0307000100c1c01e4030705cf00c1c09bc0307016b00c1c27440307002b00c1c087c05a1008982e7802260002008982728022609c6008982e580226008a008981378022600560089810a8022604d60089803c8022602d60089828f802260a420089828d802260d2a008984e780226126a008982e48022609c20089826f8022609ae0089826a8022609a6008980c180226011201a781938069e033e01a784158069e0db601a7829e8069e0fba01a782768069e04b601a780fc8069e0fce01a7815b8069e050601a7813d8069e04fa01a784178069e0fb201a7840e8069e05f201a781248069e101e07ca80cfc173c033f002b00cfc172c033f026f00cfc0004033f007900cfc05ac033f069500cfc273c033f035100cfc1394033f04e300cfc0854033f026b00cfc0d9c033f05c900cfc1224033f05cd00cfc1244033f00c700cfc0044033f012300cfc259c033f033b00cfc0894033f08cd00cfc0354033f019500cfc06c4033f019b00cfc17d4033f03b700cfc0ed4033f03ad00cfc16b4033f07b500cfc16bc033f05b300cfc16dc033f05bb00cfc16fc033f043700cfc1344033f010b04374066e069e019b82728066e09c2019b826f8066e1076019b84128066e065e019b81988066e09de019b8180809720307096b00c1c173c0307002b00c1c172c0307004500c1c09bc0307000100c1c01e40307016b00c1c1a54030709cf00c1c0d44030704e500c1c138c0307021500c1c09ac0307036700c1c17340307049100c1c1724030700c700c1c00440307034f00c1c048c0307062700c1c0e7c030705b300c1c16dc030705bb00c1c16fc030703f900c1c0fec0307018300cdc23340337018100cdc0654033701b100cdc0894033703f300cdc1ed40337043700cdc13440337010b00cdc224403370477047a4060e00b20183802e8060e06f20183804b80fca030305cb00c0c173c0303026f00c0c0854030305c900c0c1224030305cd00c0c2334030300d50068405ae13a2016b8295805ae09b2016b8107805ae0a32050a8068c146c01a3051f0068c20ac01a3053d0068c0cbc01a30331041c4025e0442009782958025e09b2009782b88025e057e009781668025e0586009783ee8025e104e009780fe81b6a011305cf0044c0004011304e50044c138c011305cb0044c01140113026f0044c00ac011302150044c09ac011300790044c2744011305c90044c1224011309350044c00440113034f0044c17340113052b0044c1384011304df0044c1364011308110044c1f6c011309130044c0d64011303050044c0c240113030b0044c0b64011303430044c0974011304ef0044c0224012f0911004bc0cc4012f0519004bc0cbc012f00d5004bc056c012f050b004bc1fd4012f09cf004bc146c012f051f004bc0894012f08e7004bc1f74012f0349004bc07fc012f00970068c20e401a300590068c0e1401a3038d0068c0e2c01a308470068c151c01a306690068c054c01a3035b0068c0dec01a308bd01be4025e0246009783828025e0b82009782de8025e0b72009782da8025e12ce009782fa8025e075e009781db8025e076a009782d68025e108e009782a38025e0cd2009782d78025e02a6009781ad8025e0c5a0097845e818c2008b00010022c01e4008b09d10022c1724008b04890022c24d4008b05cd0022c031c008b00110022c001c008b034f0022c173c008b09670022c16a4008b04e50022c1384008b04df0022c186c008b03d30022c16bc008b05b30022c16dc008b05bb0022c16fc008b00970022c0ddc008b06cf0022c0354008b00450068c034402d7039d00b5c016402d7015d00b5c204402d7091300b5c0c2402d703db00b5c13bc02d7000f00b5c0cbc1075015d81a7805760246015d82e18057609aa015d826980576064e015d83f3805761076015d8412805760552015d823b80576006206048068c011401a305cf0068c172401a305cd0068c031c01a309350068c122401a300110068c001c01a300970068c0ddc01a306cf0068c065401a300790068c00ac01a300010068c124401a305cb0068c138401a304df0068c136c01a3065f0068c014401a300d100aec02fc02bb036100aec0c2402bb021700aec09c402bb03e900aec204402bb03eb00aec060402bb086f00aec084402bb0353041540116000e0045804b8011606ee0045803c8011600560045800080116126a0045800880116069e004582e7801160b96004582708011609be004581f38011602ba004581ac801161022004581938011602d2004581ce8011609b60045832f80116008a016b80f1805ae0422016b8068805ae06c2016b8138826ba02d305cf00b4c172402d305cd00b4c031c02d3093500b4c122402d306cf00b4c05ec02d300d500b4c172c02d3005903a9405760b9e015d82e4805760b9a015d806380576126a015d8244805760022015d83678057602f6015d806a805760056015d800080576000e015d81a7805760b96015d842c8057606c2015d832f80576073a015d802c822a2012f0079004bc00ac012f0001004bc001c012f05cf004bc172c012f0527004bc1394012f04e1004bc03a4012f0359004bc0574012f03e7004bc025c02d300d100b4c14fc02d3025d00b4c083c02d3069504ae4025e0056009780008025e126a009780088025e000e009781a78025e0b9e009782e68025e0b96009782e48025e09c60097826f8025e04da009781388025e07ae009781f58025e02be009783f98025e02f6009784888025e06860097804b805a607aa016980f281aea02bb007900aec03a402bb035900aec00ac02bb000100aec24d402bb001100aec001c02bb05cf00aec173402bb05cb00aec172402bb04e500aec138402bb030500aec0c2402bb030b00aec0a0c02bb02d900aec197c02bb008900aec0f6c02bb03e300aec27ec02bb03eb00aec097402bb026d00aec099402bb03d700aec028402bb015300aec244402bb015b00aec211c02bb06a500aec03cc02bb03dd00aec231c07c1) (ReplayFast.packedGroup 3 0x4582e7801160b9a004582e580116024600458382801160a56004582728011609c60045826c80116008a0089810a8022604de008981358022606ce008980b5802260a12008984e7802260d2a0089828d802260a420089828f80226030600898044806ee0ff201bb83fe806ee044a01bb8140806ee0db601bb83ee806ee127a01bb82ba806ee034e01bb80dc806ee0c4e01bb81fb806ee073e01bb81fc806ee07f601bb82d9806ee030201bb8265806ee0b6e01bb802c806ee136e01bb82dd806ee06f201bb80cc806ee03ce01bb83d58179a037304e100dcc137c037302db04084069e09c201a7826f8069e09ae01a7826a8069e09a601a7813f8069e04f601a780fc8069e0fa601a783ec8069e05f2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8982e480226018e00898091802260e0a0089804480566081e0159820580566128601598363810420113033f0044c1724011304890044c1734011304910044c24d4011300c70044c0264011300610044c1adc0113071f0044c056407fd004584b58011600020045803c8011613a200458015801160b920045824480116126a0045800880116069e) (ReplayFast.packedGroup 0 0x8982e6802260922))))
def a14 : List (Nat × Nat) := [(34,0x1c406c828c082028), (68,0x7101f80f8067033015c0ac05182000fe07a034010405200e), (75,0x1f20e106c82f81780a304f8274134091), (104,0x11807d836c17c0bc050027c13a09a02c00e0040019), (174,0x6af08c03e41b20d4051826012008901c00dc040019), (180,0x1c407c02000f20580208064022008), (181,0x3681b20be05e02e016e0a3), (192,0xe203ec1b60bc050027c13a08002c0104040019), (193,0x3880d9051827c132041), (205,0x8c03e41b20be05e02e016e0a301c0080032008), (207,0x1c407c83641460a104f8260082008), (211,0x10107883701b20d006503241700a304c023c11a089), (220,0x1e20c905c02a4146088)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1381978004e0652001380df8004e0fba0013829e8004e0662001380e28004e12220013806a8004e01b60013806e8004e038e001380c08004e10fe0013802f8004e002601c380e48070e012e01c380f28070e038601cb845f810020393038300e4c0adc070101c780d88071e032a01c782e48071e091201c782e68071e092201c780638071e0d5e01c780918071e12ce01c782958071e076201c782fa8071e076e01c781da8071e0ba201c782d68071e0b5e01c782d98071e0b6e01c782dd8071e0b7e01c783428071e037601c781d18071e03ea01c781d58071e0b0201c780b38071e086e01c782688071e0c9a01c783d58071e08f201c781d48071e03d203a080e2c06fc038b002b00e2c0004038b05cd00e2c173c038b007900e2c2744038b05cb00e2c0164038b015900e2c1d04038b026900e2c05ac038b051b00e2c1b6c038b051f00e2c0b44038b004500e2c0044038b034f00e2c0d0c038b00ab00e2c02b4038b00a300e2c0264038b01c500e3c0604038f037300e3c079407410181802e80602038b07dd00e2c138c038b04e100e2c137c038b01c300e2c0e14038b037b00e2c0df4038b038300e2c1f34038b077b00e2c0bcc11cd01c3804b8070e03de040c80dfc00ac037f000100dfc1734037f05cf00dfc01e4037f09d100dfc172c037f005900dfc0564037f074100dfc09a4037f016b00dfc146c037f06db00dfc0b44037f004500dfc1724037f048900dfc24d4037f00c700dfc0044037f000700dfc1394037f04e100dfc27ec037f039d00dfc0974037f036300dfc06f4037f091100dfc1b3c037f00a300dfc0ddc037f01e501ea406f6000e01bd8008806f6008a01bd8044806f600f201bd8000806f613a201bd82e7806f6005601bd82e5806f60e8201bd81b3806f607d601bd8036806f607d201bd8295806f607ca01bd82e8806f612ce01bd82d4806f60c3601bd82d7806f60b6601bd82db806f60b7601bd82df806f60d0a01bd80dd806f607ae01bd82e4806f60b9a01bd8063806f6069e01bd8271806f609c201bd806a806f601b601bd80d8806f600be01bd843a806f60b0201bd81bb806f606ba01bd81ef806f603e606f480ddc0cfc037705c900ddc1224037705cd00ddc12440377093500ddc031c037705cb00ddc14a40377052700ddc14940377009900ddc01840377077900ddc2444037705db00ddc036c037700df00ddc0654037701b100ddc1dc40377015700ddc17bc0bd90159804480566008a0159803c805660b9201598244805660b9a0159824880566126a0159806380566002201598003805660b9e015982e58056612ce015982d4805660a5601598294805660a4e015982928056604da015981378056604b2015981eb805660c36015981f28056607d60159804c8056600c2015983bc805660b5e015982e8805661222015982ed805660b660159806d8056601be015980ca805660362015982db805660b76015982df805660d0a015980ab805660bde015982f680566123a0159848d8056606b20159825880566095e015981f18056611d2015983a680fa202af05cf00abc173402af05c900abc1e3c02af015700acc03040a9d0059804480166008a0059819f801660b9200598244801660b9a0059824880166126a0059806380166002200598003801660b9e005982e58016612ce005982d4801660a5600598294801660a4e005982928016600b2015981368056604de015981eb805660c36015981f28056607ce015981f580566013201598030805660ef2015982d7805660ba2015980af805660cf2015982ed805660b66015983c6805660b6e01598099805660b76015982f7805660b7e015982f681a1200b30089002cc000400b30079002cc274400b3002b002cc172c00b3016b002cc142400b302d1002cc01640ff90089803c80226005600898000802260b9e008982e58022604e20089834a805aa00b30045002cc0cfc00b30001002cc01e400b309d1002cc00ac00b30011002cc001c00b305cf002cc173400b305cb002cc172400b300590044c0b1c0113006d0044c1d040113026d0044c09bc011302650044c0f5c011303e70044c0fac0113082b0044c1acc011304ed0044c0f8c0113032503ff401b600f2006d8000801b60b9e006d82e6801b60b96006d8133801b6061e016a802cc000400b30079002cc274400b3002b002cc173c00b305cb002cc01b400b30741002cc05ac00b3051f002cc146c00b3002b002cc000400b305cd002cc173c00b30079002cc274400b305cb002cc01b400b30741002cc09a400b306db002cc05ac00b30509002cc1fe400b30281002cc149c00b3095d002cc139400b304e1002cc097400b309fb002cc24d400b307dd002cc01640ae9006d8022801b60b92006d8244801b6126a006d8008801b6000e006d81a7801b60b9e006d82e6801b60b96006d8136801b604de006d81eb801b607ce006d81f5801b607d2006d804c801b602be006d8488801b602f609a0802cc000400b30079002cc126400b3032f002cc149c00b3095d002cc011400b3002b002cc004400b3034f002cc173c00b305cd002cc172c00b304e5002cc138400b30367002cc099c00b3025d002cc0cc400b309fb002cc022400b30159002cc01b400b303b3002cc0e2400b3005900c0401b6008a006d82e4801b60912006d849a801b60022006d81a7801b602be006d8036806ee139a01bb81da806ee02f609a08036c011400db002b0036c000400db05c90036c122400db05cd0036c124400db09350036c004400db034f0036c1abc00db01810036c016400db038b0036c132c00db09a10036c05ec00db016d0036c194c00db09110036c01b410fd01598022805660022015981a780566071a0159822980566076e01598006805a20113032b0044c0cfc011305c90044c1224011305cd0044c031c011305290044c149c011305250044c079c011301e50044c07ec011301f10044c07bc011307cf0044c206c011308eb0044c0d640113008900acc104c02b3040700acc02640d6d) (ReplayFast.packedGroup 4 0x1660b9e005982e68016600220059800980166067600598466801660362005980ca801660112005980008016600f2005984e880166005600598248801660b9200598063801660b96005980918016612ce0059813780166030600598112801660e82005980b58016606ce005980368016606a20059802c806060bea018181db80606076a018181d6806060b5a018183da806060b5e018182d9806060b6e018182dd806060b7e0181821b8060609a201818085821ba00b30183002cc004c00b30001002cc01e400b309d1002cc00ac00b30225002cc172c00b305cf002cc09bc00b3016b002cc142400b307fd002cc067c00b30351002cc1d0400b3006d002cc0d9c00b30221002cc173400b30011002cc0cec00b308cd002cc06c400b30195002cc036c00b300d5002cc022400b30045002cc124400b305c9002cc031c00b3034f002cc048c00b304d9002cc135c00b304d5002cc134c00b3005f002cc002c00b3038d002cc0dc400b3038b002cc0e0c00b3072f002cc177c00b307b5002cc16ac00b305ad002cc16bc00b305b3002cc16dc00b305bb002cc16fc00b30437002cc134400b3010b04374004e0112001380228004e00020013803c8004e13a2001380158004e0b92001382448004e126a001380088004e069e001382e78004e0b9a001382e58004e00b2001380ac8004e0e82001380b58004e06ce001381348004e00da001381a88004e05a20013828d8004e0a3e001384158004e0db6))
def a15 : List (Nat × Nat) := [(9,0x1c406c828c140041), (44,0x1c406c828c13e041), (68,0x1c407f8364146041), (171,0x7102fc12e07f02000fe06701f00c005e026), (172,0x3880f906c82fc146041), (221,0x3ab1bb43880fe05182000fe07d03d010405e029), (222,0x1c40a0836417c0a304f01d8082019), (228,0x3e41b20a30480180090010)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5d88001c173c000704f90001c004c000705cb0001c09bc0007016b0001c0864000704e50001c138c0007026b0001c146c000706db0001c0004000702770001c147c000707dd0001c07ec0007034f0001c1724000709670001c1384000704df0001c1364000704d70001c1354000704d30001c000c00db05bf0036c16ec00db05b70036c16cc00db05af0036c16b400db05ab0036c17d400db048d0036c21fc00db00590036c005400db03270036c0dc400db05df0036c204400db072f0036c002c06f1000384bb8000e0b9e0003827c8000e0026000382e58000e04de000380b58000e0432000382728000e09c6000381358000e0a360003836d8000e00020003813b8000e0a3e000383ee8000e03f6000381958000e06ce000382848000e06a2000381a18000e0d060003826f8000e12b6000380088000e069e000383578000e0b9a000382e48000e0246000383828000e0b82000382de8000e0b72000382da8000e0b86000382958000e0a52000382938000e0a4a000382708000e09b20003826b8000e09aa000382698000e0d0a000380928000e130e000383038000e0ba2000382e98000e0bba0003805d8000e0b8e0003824b8000e019a000380368000e000600798246801e610fe0079800a801e6064e007981b8801e61022007981bc801e6000a00798005801e60e5e007982f1801e60bbe007982d5801e60b5a00798004801e60c0a00798268801e6021600798437801e6036e00798328801e60d420079823e801e608f2007982f6801e60c5a007982f7801e60472007982ed801e60d0e037c8004c1734001305c90004c0334001303430004c1abc001301230004c1c14001305c10004c16f4001305b90004c16d4001307b50004c059c001301ab0004c06b4001301af0004c02e4001300610004c01a40013037d0004c1d9c0013023903164000e12ee000382e68000e0b92000380668000e092e000381958000e0652000380088000e069e000380918000e0e0a000382e08000e0b7a000382dc8000e0b6a000384b38000e09c20003826f8000e09b20003826b8000e09aa000382698000e071e000382fa8000e0bee000381b98000e0b5a0003807b8000e00060009821b800260f6a000980b380026022e000980d0800260356000980d98002611f60009842b8002610ce0009823380026064e00098087800261022000981d4800260c52000980f4800260012007981d0801e60bc20079823c81db2000709770001c259c000705f50001c16b4000705f70001c0e3c000705cd0001c1724000700cd0001c125c0007032b0001c004c000700110001c0d3c000701230001c1c14000705c10001c16f4000705b90001c16d4000704e10001c137c000704d90001c135c000704d50001c134c000704d10001c042c0007086f0001c0634000701970001c064c000708f90001c215c000708670001c1184000703270001c046c000708110001c0eac000706290001c07d400070003003cc0e8c00f305e1003cc01840f09006d828f801b60fba006d8195801b60a36006d836d801b60652006d81b3801b60a12006d8091801b60b86006d802c801b606e6006d807b801b6107a006d80d0801b60256006d83da801b610c6006d80858181200b3048d006840116002600458000801160076004582e780116008a005981e08016609f20059811480166045e005984b28016613aa094c8022c25bc008b033b0022c172c008b05cf0022c004c008b026f0022c0004008b00110022c1734008b05c90022c048c008b05c30022c1394008b04e30022c1384008b04df0022c13f4008b02150022c088c008b02250022c087c008b02210022c2744008b016b0022c09ac008b061f0022c106c008b03a50022c0dfc008b05090022c273c008b06950022c0d9c008b05bb0022c1234008b07f50022c108c008b04250022c16fc008b02830022c125c008b00cd0022c00ac008b015d0022c066c008b08110022c003407dd002b80d1800ae12be002b83da800ae09a206048009c0004002700110009c001c0027003b0009c173c002705cd0009c172c002705c90009c048c002705c30009c259c002705a90009c149c002704df0009c0ee4002703d90009c186c002704fd0009c13c4002706b10009c256c002705af0009c1d040027016b0009c16cc002703670009c09a4002705090009c0c3c002706950009c146c002705b70009c0fa4002703eb0009c15fc002705bb0009c125c002700cd0009c27ec002705bf0009c25340027095d0009c1eb4002703010009c0c14002703030009c0f84002705590009c234c002708dd0009c0cbc0027033b0009c004c005701a30015c257c005707b50015c13440c09001381bb8004e073a001382468004e12ce001382d48004e0c36001382d78004e0b66001382db8004e0b76001382df8004e069e001382708004e09be001380ae8004e1076001384088004e001a03d28000c0044000300070000c0d3c000305cf0000c1734000305cb0000c17240003033d0000c031c000304890000c00040027002b0009c01e4002709d10009c0114002700890009c004c00b3033b002cc233400b300d5002cc036c00b300df002cc05ec00b301b1002cc016400db03930036c0f9400db03eb0036c01b402b3039d00acc017c02b3037700acc08d402b303e100acc060402b3026d00acc0564030703d700c1c1ff4030703e700c1c02640307006100c1c1de40307034d00c1c057c0307078900c1c26dc0307015700c1c1ec4030704cf03314060600b2018180038060600da018181ce8060613f6018182e7806060b9a018180088060600260181819d80606119a0181803c806060b96018182728060609c20181812e8060606c601bc8036c022400db00070036c016400db03eb0036c173c00db05cd0036c004400db00130036c0cec00db08cd0036c05ec00db00790036c00ac00db00010036c172400db04890036c0d3c00db05cb0036c139400db04e10036c197c00db02090036c0d8400db09b70036c0f9c00db01590036c0c0404b9) (ReplayFast.packedGroup 4 0x1c0114000705cb0001c173c000700130001c09bc000700010001c0044000709670001c1394000704e30001c137c000704d30001c13e40007095b0001c09cc000706830001c09dc0007016b0001c1ebc0007031b0001c05fc000703030001c0c1c0007030b0001c0c8c000703430001c1424000702190001c2534000705590001c09ac000703310001c0cbc000708af0001c0d9c0007051b0001c147c000706db0001c1f74000703290001c07ec00070003003cc00e400f3008f003cc063c00f301a3003cc022400f305bf003cc16ec00f305b7003cc16cc00f300790068c16bc01a305ad02fa402260b9a008982e4802260246008982e1802260a560089834280226024a008984c3802260c0e008982e9802260176008982e380226092e00898066800aa00f304d5003cc135c00f304d3003cc01b400f304d9003cc16cc00f305af003cc16b400f305ab003cc01e40113037102ef401e612d6007982d9801e609c20079826f801e600f20089819380226001a008984088189a00f3097b003cc25b400f3032b003cc172c00f305cf003cc004c00f3026f003cc004400f3003b003cc173400f305c9003cc048c00f30529003cc149c00f30525003cc215c00f3083f003cc016c00f30441003cc181c00f302b3003cc10ec00f30979003cc033400f306ad003cc03bc00f306a1003cc182c00f30433003cc17bc00f301f5003cc176c00f306770317401b60e5e006d822d801b608ba))
def a16 : List (Nat × Nat) := [(0,0xe20364146041), (1,0x3880f906c83041700a3), (4,0xba21c406082c414609004001fc0f406102b80f007002900b0040016009), (9,0xe2036414609e), (21,0x6da35784641ac0d404001fc0fa07a03080f8078037), (34,0x3880f906c82e01460a1), (44,0x11807d836c17c0bc050027c13a09a02c00dc040019), (54,0x2aa022810c084), (68,0x1abc38811907f03f01c00d606a028c10007a)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x780038005602da001580cc800560f6e0015841d800560dce0015823b810da000f096f0003c0004000f04d30003c135c000f04d50003c172c000f00030003c13dc000f04f10003c1514000f05cf0003c139c000f04e50003c138c000f00130003c09bc000f003b0003c0f04000f02150003c09ac000f030d0003c108c000f04cb0003c1734000f04970003c13a4000f05c90003c094c000f007f0003c0dfc000f04f50003c0e94000f01490003c106c000f005b0003c14ac000f041f0003c187c000f05bb0003c16fc000f06850003c261c000f05d30003c13cc000f03ef0003c0034000f05d10003c0d14000f00110003c0d3c000f01230003c1d4c000f06ed0003c1dcc000f08590003c063c000f03370003c1b9c086d000384bd8000e0b96000382e78000e0026000381378000e0002000380088000e069e000382e68000e0b92000382958000e0a52000382938000e0a4a000382728000e09c60003826f8000e09a6000380018001e008a0007827c8001e12b6000780b58001e00ce000784e78001e0432000781358001e06ce0007828d8001e0622000784ae8001e129a000784c48001e12ca000784578001e0db6000783418001e002a00078003801e602da007980c7801e600f200898227802260b8e008982298022608aa00898224802260ba600898265802260f2600898356802261216008982f8817aa00f3097b003cc0d3c00f30003003cc173c00f305cb003cc004c00f3026f003cc011400f304f9003cc05ac00f309cf003cc139400f304e3003cc086400f3026b003cc0d9c00f30311003cc149c00f3095d003cc262400f304df003cc256c00f304d3003cc019c00f308af003cc146c00f3094d003cc259400f306db003cc000400f30683003cc005400f30007003cc068c00f3016d003cc172400f3048d003cc004400f305cd003cc14a400f30525003cc033400f300790044c02ec011304510044c111c0113015f0044c224c011307930044c21d4011305eb0044c052c0be1007984bd801e612ea007982e6801e60b9200798066801e6069e00798001801e60b9e007982e5801e6002600798137801e6008a0079827c801e602d6007984e7801e609ca00798271801e6043200798135801e606ce00798188801e60a4e007984ae801e613120079826f801e612b600798269801e600ce00798457801e60a36007984a6801e612ca0079836d801e6000200798341801e6002a00798003801e60346007980c7801e602da00798246801e60a3e007983ee801e606a200798008801e60a5600798294801e60a4a0079802c801e60896007982ea801e6088a007982e9801e60d5a007984c3801e60bd600798034801e60d42007982f8801e602ce00798485801e609a207468034c1d9400d305810034c10d400d301530034c07d4081d00598265826da002b05cd000ac1724002b03b7000ac0ebc002b03b5000ac0ecc002b015f000ac125c002b048f000ac19cc002b0145000ac051c002b03a9000ac07a407410007826f8001e008a000784ad8001e09a6000780018001e0026000782e78001e09f2000780338001e0a4e000782e58001e04de000780b58001e09ca000782718001e0432000781358001e0622000784ae8001e1312000784578001e0a36000784a68001e12ca0007836d8001e0a3e000783ee8001e00020007813b8001e03f6000782848001e0ffa000781ab8001e0d06000781988001e06ce000781978001e139e000780088001e000e0015801d80056069e001582e6800560b920015819e80056091a0015843f8005600b20015800a801a60712006981c6801a6070e006981c5801a6070a0069841a801a6019a006980af801a6092e00698265801a60ce6006984c1801a602820069809f801a6036a0069835081972008b00030022c172c008b05cf0022c004c008b026f0022c0004008b00110022c00ec008b034f0022c1abc008b05cd0022c1724008b052b0022c149c008b04e50022c138c008b04e10022c1364008b04d70022c1354008b04d30022c0f04008b05450022c13f4008b02150022c123c008b09d10022c05ac008b00670022c09ac008b05090022c273c008b06950022c0cbc008b04db0022c146c008b051f0022c1484008b07fd0022c1fe4008b04230022c1094008b095d0022c0e94008b02250022c0a04008b05750022c125c008b04cb0022c0334008b015f0022c0974008b06db0022c1f74008b093d0022c069c008b01b90022c26dc008b03310022c0fbc008b016d0022c05e4008b06530022c02e4008b0069043f4000e12de000382e58000e0b9e000380098000e04de000380008000e00220003801d8000e069e000382e68000e0b92000380918000e09ca000382718000e008a00038001801e607820079830f801e609fa0079810a801e60b76007984e8801e602d600798135801e60b7e007981a8801e6139e0079834a801e605a2007981b3801e60a360079828f801e6084600798212801e6074a00798415801e60a7a0079824b801e6019a00798246801e6065e00798276801e606620079812d801e600f20089815b80226057e0089804b8022611ce0089820a80226100e008981bf802260692008980078022606b20089843f8022601ca008980c78022603460089843e8022610f20089844880226086e008980b38022609460548803cc25bc00f305c9003cc172c00f30013003cc173c00f3026f003cc000400f3003b003cc000c00f303c1003cc085400f30045003cc13f400f3016b003cc139400f304e3003cc09ac00f3051f003cc14f400f3025b003cc0cc400f3051b003cc20ac00f304ed003cc0cbc00f309d1003cc0b4400f303a5003cc123400f307dd003cc1b6c00f30367003cc1a5400f309cf003cc142400f3061f003cc16ec00f305bf003cc004400f3034f003cc14a400f30527003cc149400f30089003cc1fd400f3087f003cc016400f3082f003cc005400f3081d003cc0dfc00f308e1003cc0a8400f301f1003cc07ec00f301e7003cc079400f3081b003cc1f3c0ce1) (ReplayFast.packedGroup 3 0x5c90022c057c008b05cd0022c0334008b05cb0022c011400cf07530033c21dc00cf01a30033c133c00cf07b1021b4011602da004580da801161076004583d88011608ee0436800ac141c002b050903fe4001e12de000780008001e0b96000780018001e09e20007827a8001e074a000782798001e07de000782e78001e09ce000782748001e0026000781378001e0b92000781298001e0076000781e08001e00fe000781bf8001e001a0007830f8001e0b76000782df8001e09ca000782718001e042a000781358001e09a60007826b8001e09aa0007827b8001e0a8a000781a28001e0022000781a78001e0b9a000780918001e0292000781868001e0836000782118001e00b60007824b8001e0996))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x782738001e09d2000781a28001e04a60007827b8001e09e20007827a8001e09e6000781e08001e0c3e000782a28001e074a000781f78001e042a0007803f8001e0b76000781358001e06fe000782df8001e06ce000780068001e000e006782128019e02c2006780668019e0676006781128019e0836006780228019e0f6e006780d181ed2008b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x182e6800060b96000182e4800060246000182728000609c60001826b8000609aa0001826980006069e0001801d800060022000180008000e0026000381378000e0006) (ReplayFast.packedGroup 0 0x184b7800060b9e))))))
def a17 : List (Nat × Nat) := [(0,0x7101b20a3), (10,0xf8070036c1b2098), (34,0xe046af0e203e010007f03c81840b005601c0080032008), (44,0xbc02000fe07d03c8160070037), (52,0x5f81fc0f8051827c11e08003f81f40f407803b01c407c03b)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x96d003fc138c00ff04e1003fc0d0c00ff0099003fc1b640c5d007d84ba801f612f6007d82e6801f60922007d82e4801f6018e007d82e5801f609ee007d8003801f600ce007d819d801f609e6007d8128801f6068a007d82e7801f60246007d8294801f60a4e007d8292801f600f2007d8082801f60206007d8303801f60886007d81f9801f60d0a007d84bc801f60e8e007d84c7801f602be007d82df801f60312007d8466801f60b76007d8071801f602f6007d80d8801f60b6e007d82c0801f610ea007d82a4801f60866007d8090801f60952007d81f0801f60ad2007d8261801f60bb6007d803e801fe00fe008982f7802260c160089826680226026e0748803fc25b400ff04e3003fc138400ff078f003fc1a8400ff062f003fc1c6c0bb9007d84bd801f60c12007d8294801f60a4e007d8292801f60a86007d82f8801f60956060a803cc172400f305cd003cc031c00f30067003cc173c00f30123003cc259c00f305f5003cc0edc00f303ad003cc16b400f3098f003cc057c00f300ff003cc16bc00f308cd003cc16cc00f301b1003cc16dc00f307b1003cc16ec00f3043702df4019e00ce007981d6801e601f203b28033c03ec00cf00fd021f4001e12f6000784ba8001e0676000782e58001e09e6000782788001e09ee000781a28001e0002000783578001e0b9a000782e48001e0a56000782948001e0a4e000782928001e09b20007826b8001e09aa000782698001e000e006782278019e0736006782128019e0b8e006782298019e076e006782218019e07f6006780638019e0922006782e98019e03b6006780678019e130e006783aa8019e01aa0067806d8019e01c2006780718019e02f6006783378019e0d0a0067802f8019e0ea6006783ab8019e0272006781ac8019e026e006780998019e027a006782df8019e071a006781938019e000a006780058019e0892006782f58019e0856006782dd8019e0542006782f88019e0b6e006783f48019e0b66006781a38019e0b5e006782d68019e0b56006782f08019e0076006780208019e0e8e006780b18019e006200678378823da0083007d0020c062c0083004102b4400ee099e003b823b81932000f09750003c0cec000f05cb0003c13cc000f04f10003c13dc000f03450003c1734000f05c90003c14ac000f04d90003c135c000f04d50003c134c000f00cd0003c001c00770421001dc0e640077044b001dc1754007703b3001dc10fc007703f7001dc12440077098f001dc174c00770029001dc033c00770987001dc0f9c007700d7001dc0354007700db001dc1a140077005f001dc16fc00770389001dc16ec00770221001dc16dc007703cd001dc16cc00770933001dc232c00770473001dc16bc00770031001dc00bc0077000b001dc1ecc007705ad001dc1d1c007705ab001dc04340077088502f04001e0b96000782788001e09ee00078003800ee131e003b80e08106a000f05c90003c057c000f05cd0003c0334000f033b0003c172c000f04f30003c13c4000f04f70003c0d14000f04eb0003c173c000f052b0003c000c000f0007001dc1244007708cd001dc038c0077012f001dc05ec007701b1001dc21dc00770059001dc1fcc00770487001dc1314007704cd001dc133c007705d1001dc004c007709bb001dc0044007706ef001dc0eb40077039f001dc045c007707b5001dc04e400770865001dc0d9c007703af001dc0d4c1385001384bd8004e0a52001382938004e0a4a001380c48004e0f620013843a8004e0a92001384398004e0c16001382548004e0bde001382b48004e098605da8008c25d40023096b0008c25b40023052b0008c0d14002305c90008c057c002305cf0008c1734002308cd0008c05ec002308770008c1314002305d10008c133c002304cd0008c1fcc002301b10008c036c002304910008c0334002305cb0008c13cc002304f10008c0944002304f70008c1354002304d70008c134c0023006d0008c048c002309670008c16a4002305290008c149c002305250008c1364002304370008c1d1c002305bf0008c261c002305ed0008c16ec002305b70008c16cc002305af0008c189c002305ad0008c04e4002301330008c16ac002305f50008c1774002305ef0008c00a4002308a10008c017c002305db0008c186c0023046f0008c177c002307770008c0554002308e103174001e12de0007819d8001e0006000782e48001e02be000782e68001e019a000782e58001e09e6000782788001e09ee000781a28001e0246000783828001e0b82000782de8001e12ce0007826c8001e09ae0007826a8001e09a6000781ca8001e0c3e000783108001e074a0007820d8001e07de000782dd8001e0b66000782df8001e0b5e000782d68001e0b560007800380046008a0011800680046000a001180058004606fe001182f08004600220013843b8004e00b2001382408004e090e001382678004e0846001384968004e086e001381ec8004e0f62001380208004e0442001380d28004e137e05f88008c25bc002301230008c1c14002305c10008c16f4002306210008c16cc002305af0008c16b40023061f0008c16ec002305bf0008c1734002305c90008c03340023033b0008c259c0023016f0008c06d4002307b10008c10dc002304b30008c11dc002303d90008c0884002305f90008c12540023010d04424001e0b96000782788001e09e6000781f78001e074a0007819d8001e068a000782e48001e0062000783778001e0eb60007808b8001e12c6000782438001e06fe000781e08001e043a0007811080f620007096f0001c17240007015f0001c1734000700cd0001c172c000704f30001c13c4000703450001c173c000701230001c14ac000705290001c149c000705250001c03540007016d0001c068c000708cd0001c21dc000707f30001c107c0007061f0001c106c000703ef0001c1334000704cf0001c04cc000705d10001c16ec000707b10001c16fc000704370001c1a14000707b50001c17b4000701870001c176c0bdd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7d82e5801f609ee007d8003801f600ce007d819d801f609e6007d82e4801f604a2007d81a2801f60b9e007d82e6801f60a56007d8063801f600fa009782258025e0baa009781d98025e08a60097821f8025e07ee009782e98025e131e009780808025e130e009784668025e0d0a009783a38025e01ae0097806a8025e01b20097806d8025e0362009782df8025e0312009780898025e0f62009782dd8025e0f860097805a8025e016e009782db8025e06ba009784958025e07ce009780448025e0d22009781c48025e0442009781e68025e08e607b28044c25b4011304e30044c1384011303430044c0264011307eb0317400de08fa0037806d800de10ba0037848e800de006e008982588193200ff) (ReplayFast.packedGroup 2 0x7d8082801f60382007d82e4801f602be007d82e6801f6019a007d8357801f601c2007d80bd801f60362007d805c801f610ee007d83d8801f60062007d8267810da000f05cb0003c13c4000f04f70003c135c000f04d50003c134c000f0007003ec01f4012f0545004bc0e94012f0105020d401f612ea))))
def a18 : List (Nat × Nat) := [(1,0x38811907002e414608003f81e40b0020), (3,0x7101fc0e005c828c142098), (8,0x38811807f02e414609804001fc0f205a02c0158082020), (9,0xeac17e09d038014608003f81d80d206402d80f807803b), (27,0x28206502c80f007003201800a404c019), (29,0xa081e40aa03c01c00c8048019), (32,0x4e80d605b01f00f007600b), (51,0x1f00e005182600b2057), (60,0x7101fc0f8070028c13007902c8104040018), (62,0xe046af0e205040fe07903080e004c019), (63,0x18d019e0be0518104062029), (68,0x18d01dc0be0518104062029)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x529001ac149c006b0525001ac2444006b00d5001ac036c006b00df001ac06c4006b00350027c013c015f009b0057c015c015f044b0057c1754015f03f70057c103c015f05d30057c0184015f07790057c055c015f091b0057c17c40bd5009b82e58026e09e6009b827b8026e0b9e009b82e68026e0b92009b81d98026e073e009b835980e8a009f05c90027c172c009f04f10027c1734009f01dd0027c2444009f00350027c06c4009f017b0027c1244009f00c70027c13cc009f04f70027c0d14009f004f004dc026c015f00af005ac0ecc016b039f005ac1b5c016b06d1005ac04a4027100af84bd802be0b9200af82e5802be09e200af82e6802be03ba00af8488802be006a00af8063802be036200af8027802be013600af8347802be01b600af806a802be092200af8279802be04a200af827b802be04a600af81a2802be0a5600af8294802be0a4e00af8292802be00ba00af802b802be0baa00af81fb802be0ba600af804e802be0e4a00af83e1802be016a00af80b2802be030e00af848d802be0be205ea804ec0f9c013b0355004ec046c013b009503ef4026e006a009b80d88026e01aa009b80ee8026e0b96009b82e48026e04a2009b827b8026e09c6009b82708026e06ba009b80a88026e0dea009b804a8026e00ae009b81d58026e03ea039c804ac10d4012b01f501f34015e00ba005782e68015e0922005782e48015e018e005782e58015e09e2005780af8015e020a005783d88015e11420057801880042006b01dd001ac0edc006b005d001a4013e0b92004f82e58013e09e2004f82e68013e03ba004f84888013e02f6004f806d8013e01b2004f82488013e018e004f82798013e04a2004f827b8013e068a004f82e78013e09c6004f82708013e00aa004f801a8013e023a004f80278015e06560057837a8015e06ba005783928015e0f860057805b8015e018605568027c0ce4009f05c90027c1734009f00c70027c172c009f084f0027c1af4009f00b70027c02cc009f03b30027c19f4073d003582e5800d609e60035827b800d6068a003582e4800d608a6003581db800d607f600358082800d60276066e8001c001c000705cb0001c13cc000704f10001c1724000702510001c13dc000702530001c0954000703450001c13ac000704e90001c139c000705cd0001c138c000704e10001c135c000704d50001c134c000705450001c1094000703a50001c106c000703ef0001c03340007015f0001c0704000701050001c013c000703d90001c000c006b0035002bc018400af0409002bc02bc00af041d002bc04ec00af07f3002bc06d400af08f1002bc106400af01f5002bc1f7c00af06f5002bc0d5400af035d042a4000e0b96000382788000e074a000380278000e07b2000382698000e09ae0003826a8000e09ee000382a28000e0836000380828000e0382000382798000e07de000381a28000e09ce000383578000e0b9a000382e48000e09c6000381a18000e013a0003820e8000e015e000382048000e01360003804a8000e06fe000381fe8000e0d72000381018000e0782000382118000e092a000382398000e00ae0003802c8000e0996000383298000e000607a48057c172c015f04f10057c013c015f03d90057c134c015f04d70057c1354015f04f70057c1514015f041b0057c0414015f01c10057c1724015f015f0057c13cc015f03ef0057c0944015f03450057c138c015f04e10057c1c6c015f08e10057c1064015f037f0057c046c015f000d0057c03b4015f005b0057c2274015f000303e0402760686009d805780276013a00b981bf802e6014e04088027c172c009f04f10027c134c009f04d70027c1354009f04f70027c1514009f041b0027c0414009f01c10027c0d14009f05c90027c0474009f002d0027c013c0173021d005cc000c01730487041c400d612de00358091800d60e0a003582e0800d60b7a00358310800d60b66003582d7800d60b5a003582d5800d60c3e003582dd800d60b7e00358342800d609a60035826b800d609aa003582a2800d6020a003580e0800d60b92003580af800d60b9a00358066800d60a560035820f800d60ba2003581f7800d6072a00358357800d60a5200358293800d60a4a0035826c800d60cf2003582f6800d6006a00b983d8802e6035200b980d6802e6035e00b980da802e60f0600b9805c802f610ee00bd8099802f6005e00bd8240802f6090a00bd82f7802f610ba00bd82ed802f6001600bd802081782006b096f001ac187c006b05bb001ac16fc006b04d3001ac135c006b04d5001ac1514006b0105001ac0704006b05c9001ac057c006b05cd001ac0334006b06af001ac048c006b0035005ec06b4017b01b5005ec02e4017b0877005ec00c4017b04cf021b400d609a60035826b800d609aa003582a2800d6020a003580e0800d60b92003580af800d60b9a00358066800d60a560035820f800d60ba200358357800d60a5200358293800d6006a00bd8018802f6022e00bd83da802f6017200bd842a802f6030e00bd847e802f60bb600bd825d817ba006b096f001ac187c006b05bb001ac16fc006b04d3001ac135c006b04d5001ac1514006b0105001ac0704006b05c9001ac057c006b05cd001ac0334006b0001001ac1abc006b05cf001ac048c006b0437001ac133c006b0477001ac26dc006b0611001ac184c006b0173001ac05e4006b05a5001ac02e4006b05a3001ac00b4006b063d001ac0f64006b059b001ac1654006b00bd001ac015c006b005b001ac00d4018303c10060c0dfc0183090d0060c08540183081f0060c079407f900bd84b7802f60c3e00bd82dd802f60b7e00bd8269802f609ae00bd826a802f60a8a00bd8082802f6038200bd82e4802f602be00bd82e6802f6019a00bd8357802f60b9e00bd8091802f609ca00bd8271802f609c200bd8312802f6008a00bd831b802f6001a00bd81bf802f6012e00bd8060802f6017a00cf831f8033e0c920642804bc1604012f0549004bc1064012f0355004bc07c40fbd) (ReplayFast.packedGroup 3 0x5eb0027c1a14009f038d0027c0c9c009f00050027c002c009f003b0027c10ac009f05f10027c16fc009f02a10027c16ec009f07e90027c16dc009f03470027c16cc009f05af0027c16b4009f05ab0027c1784009f00410027c1d1c009f01630027c00c4009f06f1047b400d60b92003582e6800d6018e003582e5800d609e600358128800d609ee00358271800d609c2003580ee800d6006a004f81a18013e015a004f80588013e0142004f81fd8013e073e004f81fb8013e06f2004f81f68013e00ba004f80828013e02be004f836c8013e014e004f80148013e113203de801ac25ec006b01dd001ac1724006b05cd001ac031c006b05cb001ac13cc006b04f1001ac13dc006b0345001ac14ac006b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc70027c0004009f06af0027c172c009f052b0027c14a4009f05270027c1494009f04d90027c135c009f04d50027c134c009f044f0027c0e6c009f05c70027c114c009f03b70027c0fec009f04490027c174c009f005d0027c0414009f066f0027c1e24009f09870027c1d54009f005f0027c1d4c009f07570027c0d64009f01330027c04f4009f) (ReplayFast.packedGroup 1 0x9f097b0027c25d4009f017b0027c038c009f00e10027c036c009f00d50027c1734009f04910027c1724009f))))
def a19 : List (Nat × Nat) := [(1,0x7101fc0e005c828c130040), (26,0x1c407f02e41460a004c01c40c2041), (39,0x38814107f03e01500a304c02000fc0700308104070030), (43,0x1c40bf04601fc0b9051826010007f03c8184082019), (74,0x3e015e0a304781e009c01e), (75,0x2fc0c005f028c14009f04b024410007f03d01d808003e), (77,0x1c405c82b814609804001fc0e2018), (78,0x3e017c0af051828012c07f03c01840be01e)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x358008800d6090600358243800d6065e0035823b800d6000e00358497800d6017e003582f8800d608aa003582f5800d60dce00358356800d60e8e0035806180802002309750008c17240023002d0008c0174002305cd0008c1244002309350008c1a14002305bf0008c16ec002305b70008c16cc002305af0008c16b4002305ab0008c12340023004b0008c20dc0023088b0008c04040023000b0008c07440e8d000782e78001e0b9a000782438001e065e000784858001e017e04548001c1734000705cb0001c1724000701230001c138c000704e70001c13dc000702510001c13cc000700030003c031c000f00070008c10fc002303ad0008c181c002304430008c0fcc0023015f0008c1a140023098f0008c16fc002305bb0008c16dc00230011001ac0d0c006b00ad001ac02ac006b0099001ac028c006b007f001ac10ec006b0383001ac1034006b0401001ac10cc006b08e1001ac0074006b06b9001ac080c006b03e1001ac0cac006b03c7001ac1104006b004d037c4004612f600118001800460b960011827b80046000e0011822180046131e00118091800460c0e001184bc800460b920011821f8004602be001182798004607e6001181cb80046075a001182e680046018e001182788004604a2001181298004604aa001181a2800460a5200118293800460a4a001184888004601aa0011806c8004601b60011806f8004601c6001180bd800460362001183c4800460c1600118008800d608760035801a8015e07c20057802b80196081a00658030801960ef2006580ab801960bb605ee802bc25d400af098f002bc048c00af0607002bc25e400af05c9002bc10fc00af015f002bc0eb400af05cd002bc031c00af0529002bc149c00af04e3002bc138400af08e1002bc1c6c00af0383002bc10cc00af005f002bc256400af0067002bc040c00af011f03a3400d612ea003582e6800d60b9200358054800d6005a00358026800d6125600358033800d6020607468008c25d4002306850008c16fc002305bb0008c16dc002305b30008c16bc002305ad0008c16ac002309790008c1734002304910008c1724002300c70008c14a4002305270008c1364002304d70008c1354002304d30008c04ec002301390008c19f4002307870008c019c002301030008c018c002300650008c002c002307470008c17bc002305e10008c01040bb5000784bb8001e000600078003800460b96001182798004609ee001181a28004609ce001182e6800460b9200118091800460e0a001182e0800460b7a001182dc800460b6a001184b38004609c60011801a8004600aa001180088015e0686005780378015e00ae009d82fa80276073e009d81d7802760b5a009d8055802760132009d8051802760c5a009d81b9802760746009d835c802760406009d8053802760bfa009d81da80276073a009d84de8253a00af0345002bc172c00af04f7002bc13cc00af006f002bc172400af0251002bc094c00af0255002bc173c00af05cd002bc14ac00af005d002bc233400af00d5002bc036400af01b1002bc015c013b044b004ec1754013b03f7004ec1114013b05d3004ec276c013b0987004ec028407cd006f82e7801be0b9a006f82e5801be0b92006f8229801be076e006f81fd801be020a006f802e801be119a006f806a801be02f6006f8337801be00de0752802ac263c00ab01db022940046000e0011800180046006a001182e4800460b9a00118063800460b96001182798004609e20011827b80046068a001184b3800460a5600118294800460a4e001182928004612220011806d8004601be001180bd800460362001180278004600220055802a802760762009d82fa802760766009d81cf802760746009d82e8802760b5a009d83c48027600c2009d83bc8027602ae009d82d7802760bb6009d82d9802760bde009d82db802760bda009d82dd802760d0a05be802ac25ec00ab0345002ac172c00ab04f7002ac13cc00ab05c9002ac13c400ab05cd002ac244400ab004f002ac06c400ab00df002ac036c00ab00d5002ac124400ab00c7002ac139c00ab06af002ac14ac00ab0529002ac149c00ab0525002ac017400ab0057002ac112c00ab05d5002ac0fdc00ab040f002ac111400ab05d3002ac018400ab0779002ac055c00ab05f1002ac17ac00ab047d002ac247400ab04b1002ac12bc00ab08a7002ac1c2c00ab0897002ac0e2400ab03cd002ac100c00ab024d02a040046068a001182e58004609ee001182798004600060011800380046006a001182e48004609e2001182e680046122200118027800460362001180bd8004601b60011806c8004601aa001180638004604a2001184b3800460a5600118294800460a4e001182928004609c60011827080046013a001181d8800460bea001181d980046073e001181d7800460ba2001182d68004602be001183c4800460b5e001182d9800460b6e001182dd800460b7e00118342800460bda0011800880156073a0055838d8015607560055808d82562002305cd0008c1724002300030008c031c002305cb0008c13dc002303b30008c057c002307b10008c01540023008b0008c01e40021009d84ba80276068a009d82e58027609ee009d8279802760006009d800380276006a009d82e48027609e2009d82e6802761222009d8027802760362009d806d8027601b2009d806a802760922009d80638027604a2009d81298027604aa009d82748027609ce009d84b3802760b52009d82958027609c6009d82708027600ba009d802b802760896009d82ea8027607ee009d8222802760ba6009d84c3802760d0a009d82df802760b76009d82db802760b66009d82d7802760142009d830d80276013a00af8470802be0e3600af81c4802be086a00af8006802be00be00af8076802be0dbe00af83db802be020200af837d802be065200af83a3802be06a600af8084802be104203cc8050c25d40143005d0050c1734014305c90050c02a40143002d0050c022c014301010050c24ac0e8d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x998246802660736009982e5802660a520099829380266009a009982038026600ae009981c680266001a0099807b80266114a009982bc802660e2e009982348026600ca0099809880266000e05f08032c003400cb05c90032c123400cb05cb0032c136400cb04d70032c135400cb04d30032c222400cb08370032c02cc00cb075902f04015e047600a68026c1734009b05c90026c14a4009b05270026c11e4009b092f0026c1df40be1003584bd800d612ea003582e4800d6126a003582e6800d61222003580ca800d601c60035806d800d601b20035806a800d600ba00358248800d6018e00358295800d6089e003582e3800d60ba6003584c3800d60736003582e7800d60a5200358293800d60a4a) (ReplayFast.packedGroup 2 0x9981fd80266006a009981f5802660b920099849a802660b9a0099848880266032a0099806e8026601b60099806a8026601a60099802e80266092200998063802660a5600998227802660b8e009982e980266130e00998342802660b7e009982dd802660b6e009982d9802660b5e009982d6802660b56))))
def a20 : List (Nat × Nat) := [(1,0x3880fe07002e4146098), (3,0x7102f80fe07c82e014608003f01c40d6015), (8,0xdd81c409d04782300a3040018408202900f8064028012), (26,0x3880fe07c82e014608003f01c40c204101800a403e019), (38,0x1d00e2a1c409604a014607101e00c005a029), (42,0x3f81f00e005182040c2041), (43,0x3880af056828c13e091), (50,0xb001c409404601500a301800a404001900a004802200a), (55,0xe203f81f00a8051826010007e0308104070031), (76,0x1c543880fe07c82e015e0a805182000fc0710308104060019), (80,0xdd81c40bf04781f00f6051825810007f030810403e019)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1783838005e1022001780748005e0492001782098005e064e001781c68005e080e0017803a8005e1206001783ce8005e0bc20017800f8005e002e083e8011c1724004709350011c1734004709110011c0654004700e30011c037c004700db0011c0364004700d50011c034c004700d70011c0edc0047005d0011c1244004700c70011c14ac0047044f0011c171c004705d30011c261c004706850011c16fc004705bb0011c16dc004705b30011c16bc004705ad0011c16ac0047048d0011c0e6c004703fb0011c00d4004703eb0011c008c013b0413004ec0184013b002f004ec0e34013b00a3004ec2174013b0483004e4028e0b9600a382e78028e04de00a382958028e089e00a382e38028e0ba600a384c38028e0d0a00a382df8028e0b7600a382db8028e0b6600a382d78028e0b5a00a382d58028e073600a382e68028e0b9200a382728028e09c600a3826c8028e09ae00a3826a8028e09a600a380028028e001600a382f08028e00f600a383888028e129600a382348028e0ad200a384a48028e06ce00a381e88028e09fa00a3810a809aa013b0975004ec1724013b088b004ec0184013b052b004ec113c013b05c7004ec174c013b0987004ec1234013b05cf004ec1734013b083b004ec247c013b085d004ec0404013b0407004ec1214013b0747004ec13ec013b024d004ec080c013b06e7022a400be0b92002f8030800be091a002f82e6800be09b2002f826b800be09aa002f8269800be0d22002f83ac800be0f0a002f801781782004703fb0011c01740047052b0011c113c004705c70011c174c004709870011c1a14004705bf0011c16ec004705b70011c16cc004705af0011c16b4004705ab0011c0e6c004705cf0011c172c004704e30011c1384004704d90011c135c004704d50011c134c0047026d0011c23840047071b0011c0e34004704390011c0034004700ed0011c1b7c004708410011c11a400470023004ec0194013b047502f0400d612ea0035802e800d60b9a00358248800d60b9200358063800d60a5600358227800d60b8e003582e9800d6130e00358342800d60b7e003582dd800d60b6e003582d9800d60b5e003582d6800d60b56003581cd800d60b9e0035826c800d609ae0035826a800d609a60035819c800d6002200358243800d6065e0035823b800d608ea0035805f800d608aa00358373800d60e8e0035808c800d60402003583db800d6129606bc8018c25ec006305c90018c24d4006305cd0018c24440063015b0018c03740063052b0018c113c006305c70018c174c006303b70018c000c006305cf0018c14a4006305270018c1494006304e30018c00d40063009d0018c104c006300310051c03a4014703590051c0b740147042b0051c03cc014708470051c151c0147014d0051c053c014705f10051c17ac0147068d0051c050c014704070051c10c4014704fb0483400c612ea0031819f800c60b920031849a800c60b9a00318488800c6032a0031806a800c600ba00318248800c60a5600318227800c60b8e003182e9800c6130e003182e7800c609c20031826f800c6071a00318051800c6090e00318197800c608ee0031805f800c608aa00318373800c60e8e00318018802a601f600a983db802a6024e00a98193802a61226042a8051c25d40147038d0051c03dc014704130051c0cfc0147035f0051c1724014709350051c1734014709110051c0354014700d30051c0174014703650051c14ac0147044f0051c171c014705d30051c261c014706850051c16fc014705bb0051c16dc014705b30051c16bc014705ad0051c16ac014704590051c12340147039b0051c0004014705cf0051c172c014704e50051c1384014704df0051c1364014704d70051c1354014704d30051c222c014706e10051c22240147042b0051c0b74014709130051c1aac014706a90051c0c9c014702ff0051c13ec0147083b0051c1e44014708330051c180c014701010051c007c014705e90051c17840147052f0051c0064014704ef0051c137407a1009d801a802760b92009d849a802760b9a009d84888027601aa009d806980276076e009d802e802760132009d803b8027607d6009d804e8028e048200a6804ec0cfc013b052b004ec113c013b05c7004ec174c013b0987004ec1a14013b05bf004ec16ec013b05b7004ec16cc013b05af004ec16b4013b05ab004ec1234013b039b004ec1384013b04df004ec1364013b04d7004ec1354013b04d3004ec0e34013b00f7004ec1b84013b0889004ec10ac013b02dd004ec244c013b07d9004ec0c9c013b0237004ec1e44013b0833004ec101c013b001b004ec11a40bc1009981af802660b9e009982e680266065e0099805f8026608aa009983b180266080e0099811b8267200ef03b7003bc00b400ef033f003bc123400ef04e1003bc137c00ef057d003bc20dc00ef042b003bc0c9c1225003584bd800d60b920035849a800d60b9a00358488800d601be0035806d800d601aa003581db800d600ba00358248800d6018e00358295800d6089e003582e3800d60ba6003584c3800d60d0a003582df800d60b76003582db800d60b66003582d7800d60b5a003582d5800d6091a003581cd800d60a5200358293800d60a4a0035826c800d609ae0035826a800d609a6003581fd800d6006a00778209801de00c2007783bf801de1236007782f5801de0be2007780a7801de125e0077838f801de110e007783e2801de08f605e0801ac25ec006b03fb001ac00d400ef03eb003bc172400ef0935003bc173400ef0911003bc037400ef00db003bc035400ef005d003bc124400ef052b003bc113c00ef05c7003bc174c00ef0987003bc1a1400ef05bf003bc16ec00ef05b7003bc16cc00ef05af003bc16b400ef05ab003bc123400ef039b003bc172c00ef0525003bc136400ef04d7003bc135400ef04d3003bc026400ef05eb003bc246c00ef0135003bc018c00ef08a5003bc003400ef000b003bc0e3400ef05e1003bc015c00ef0407003bc01dc0d3d) (ReplayFast.packedGroup 3 0x9750011c1724004707b70011c14ac0047044f0011c171c004705d30011c261c0047048d0011c173c004705cd0011c032c0047002d0011c2464004708370011c04040047047f0011c121c0047032f0011c1d1c004700bf0011c00fc004701150011c1154004708950011c06440dcd001782958005e089e001782e38005e0ba6001784c38005e0d0a001782df8005e0b76001782db8005e0b66001782d78005e0b5a001782d58005e076e001781cd8005e0006001782e68005e0b96001782e48005e09c20017826f8005e09b20017826b8005e09aa001782698005e018e0017849a8005e0922001784888005e00ba001780698005e01ba0017806f8005e0062001782248005e00460017816c8005e13d2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3182dd800c60b6e003182d9800c60b5e003182d6800c60b5600318246800c60736003182e7800c60b9a003182e5800c609be0031826c800c610760031841b800c6020200318198800c60e8e003184a8800c606a200318285800c60a5e003182ac800c609ba003181e8800c60f6600318021800c600e6003182bc800c6106600318234801920047) (ReplayFast.packedGroup 1 0xc612ea003182e4800c607f600318006800c60f6e0031807b800c60a5600318227800c60b8e003182e9800c6130e00318342800c60b7e))))
def a21 : List (Nat × Nat) := [(11,0x7101fc0f9070028c13008003f0184082030), (17,0x1c408c03f81f20b805182000fc061010007c032008), (23,0x5800e204b825011805702a014609801f00c005e0290100064024011), (24,0xe204601fc0f906082e01500a303f01c40c20300100064028011), (26,0xe205f027411e08c03f81f20b805182000fc06102080a403e019), (59,0x8c03f81f20a905182600fc06101b808003e014), (76,0x1c40a083f81f20b805782a414608003f01c4082015), (81,0xe204e825c11c07f028c13e07e01f00f006002f0148080032009)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xd826b8003609aa000d8269800360f22000d841980036003e000d8010800360bc2000d800c800360036000d81e880036080e000d812381cca0017023f00214001612de000584bd800160b9e0005829580016089e000582e3800160ba6000584c3800160d0a000582df800160b760005830f8001609f200058252800160b9200058246800160b9a00058294800160a4e000582928001607f6000580028002e0676000b802d8002e04e6000b813b8002e071a000b81918002e0496000b81218002e08aa000b82038002e0826000b84878002e00ea000b83798002e0192000b80498002e0f2a000b809a8002e0efe000b82f8817aa000b096f0002c25ec000b03fb0002c1294000b052b0002c113c000b05c70002c174c000b09870002c1a14000b05bf0002c16ec000b061f0002c16dc000b05b30002c16bc000b05ad0002c16ac000b05c90002c1234000b039b0002c1734000b05290002c149c000b05250002c1364000b04d70002c1354000b04d30002c0034000b04130002c0324000b00610002c0014001700710005c023c0017091b0005c1dfc001705eb0005c17c40017014f0005c04c40017092f0005c221c0017086b0005c11ec001708e502f04001612de000582e6800160b920005829580016089e000582e3800160ba6000584c3800160d0a000582df800160b760005830f80016094a00058006800160826000580648001607f6000582e78001609f2000582db800160b66000582d7800160b5a000582d58001607360005826c8001609ae0005826a8001609a60005801f80016071a000584698001606460005822a80016092e0005801c80016000a000b8005800b60bc2002d8013800b607d6002d8115800b604ee002d8125800b6080e002d8487800b6010a002d8049800b6018a00a28013c1734004f007b0013c1724004f00c90013c00b4004f003d0013c009c00bb0711002ec02441085003984b7800e60a5600398227800e60b8e003982e9800e6130e00398342800e60b7e003982dd800e60c3e00398469800e606460039822a800e60b9e0039827c800e6094a003982e6800e60b9200398011800e607d600398115800e604ee00398125800e6080e00398487800e6010e091e8006c0fec001b035f0006c1724001b048d0006c0e6c001b044f0006c1734001b05cb0006c0cf4001b00430006c090c001b02390006c0e34001b04070006c0034007300f7001cc00fc00730493001cc11e400730039002ec01c400bb0083002ec20cc00bb085d002ec217c00bb092f002ec1db400bb077d002ec006c00bb0063002ec04d40cc1004382948010e0a4e004382718010e09c2004383988010e0aca07ea801fc25d4007f03fb001fc173c007f04f9001fc14ac007f044f001fc171c007f05d3001fc261c007f05c9001fc14a4007f04e5001fc138c007f000d001fc1edc007f0023001fc0fac007f0031001fc0cbc007f0473001fc11dc007f00bf001fc0f44007f0747001fc0854007f0351001fc22cc04d5) (ReplayFast.packedGroup 4 0x50007c1294001f052b0007c113c001f05c70007c174c001f09870007c1a14001f05bf0007c16ec001f061f0007c173c001f05c90007c003c004308d50010c2424004303d10010c08ac004304730010c01dc07d5000f84b78003e0b96000f82958003e089e000f82e38003e0ba6000f84c38003e0d0a000f82df8003e0b76000f830f8003e094a000f81af8003e076e000f80028003e0016000f82098003e067e000f81cd8003e09c2000f826f8003e071a000f800c8003e048e000f82038003e0036000f80108003e064e000f80078008e1226042a8010c25bc004305cb0010c14ac0043044f0010c171c004305d30010c261c004306850010c16fc004305bb0010c187c004304a50010c0d7c004300050010c002c004304130010c008c0043000d01f54006e12f6001b82e68006e00ea001b82498006e0b92001b80648006e130e001b83428006e0b7e001b82dd8006e0b6e001b82d98006e0b5e001b82d68006e0b56001b82948006e0a4e001b82928006e09b2001b826b8006e09aa001b82698006e0102001b80468006e0d1a001b84918006e1206001b83ce8006e0bd6001b82f08006e0be2001b800f819da003304e1000cc137c003304d5000cc134c003307d9000cc1f6c003302dd03f34003612de000d81c68003601ee000d829580036089e000d82e3800360ba6000d84c3800360d0a000d82df800360b76000d830f800360b6e000d82d9800360b5e000d82d6800360b56000d81cd8003609b2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1f82df8007e0b76001f82db8007e0b66001f82d78007e0b5a001f82d58007e0736001f82948007e0a4e001f82928007e09b2001f826b8007e09aa001f82698007e071a001f800c8007e048e001f82038007e0926001f803a8007e0d1a001f84918007e1206001f83ce8007e0bd6001f82f08007e0be2001f800f819da001f096f0007c0edc001f) (ReplayFast.packedGroup 0 0x1f82e38007e0ba6001f84c38007e0d0a))))
def a22 : List (Nat × Nat) := [(2,0x1c407f03e41700a805182000fc0710308100060019), (5,0x7f03c01820be05b82bc1520a3), (6,0x8803f817c0b8054828c13e09003f01c40c204001800bc040008), (7,0x38811807f03e41700a304c02000fc0710308100060020), (12,0x3e41700b0054828c130090), (13,0x1d00388111057028c0e203001780b4024011), (15,0xdd61c409704b01fc0f907903041700ae054828c13009003f01c80e203e01d80dc06002f), (19,0xe200c005e029010007c03200b), (33,0x7f03c01820be05b82c015e0a3)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1280 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1280 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1280 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1280 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 9, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1280 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<265) : outRef i%2≠0 → outRef i/2<1280 ∧ newAt (outRef i/2)=i := by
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
    · by_cases he3_4 : i<256
      · have h := routePg3 ⟨i-192,by omega⟩
        rw [show 192+(i-192)=i by omega] at h
        exact h
      · have h := routePg4 ⟨i-256,by omega⟩
        rw [show 256+(i-256)=i by omega] at h
        exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<265 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<265 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<265 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<265 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<265 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<265 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<265 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<265 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<265 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<265 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<265 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<265 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<265 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<265 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<265 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<265 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<265 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<265 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<265 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<265 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1280) : newAt i<265 → wantedMask (newAt i)=get4 s23 i := by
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
    · by_cases he15_17 : i<1088
      · by_cases he15_16 : i<1024
        · have h := newPg15 ⟨i-960,by omega⟩
          rw [show 960+(i-960)=i by omega] at h
          exact h
        · have h := newPg16 ⟨i-1024,by omega⟩
          rw [show 1024+(i-1024)=i by omega] at h
          exact h
      · by_cases he17_18 : i<1152
        · have h := newPg17 ⟨i-1088,by omega⟩
          rw [show 1088+(i-1088)=i by omega] at h
          exact h
        · by_cases he18_19 : i<1216
          · have h := newPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
          · have h := newPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg0 : ∀ i : Fin 64, outRef (0+i.val)%2=0 → outRef (0+i.val)/2<7403 ∧ wantedMask (0+i.val)=rootMask (outRef (0+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg1 : ∀ i : Fin 64, outRef (64+i.val)%2=0 → outRef (64+i.val)/2<7403 ∧ wantedMask (64+i.val)=rootMask (outRef (64+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg2 : ∀ i : Fin 64, outRef (128+i.val)%2=0 → outRef (128+i.val)/2<7403 ∧ wantedMask (128+i.val)=rootMask (outRef (128+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg3 : ∀ i : Fin 64, outRef (192+i.val)%2=0 → outRef (192+i.val)/2<7403 ∧ wantedMask (192+i.val)=rootMask (outRef (192+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg4 : ∀ i : Fin 9, outRef (256+i.val)%2=0 → outRef (256+i.val)/2<7403 ∧ wantedMask (256+i.val)=rootMask (outRef (256+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldEq (i : Nat) (hi : i<265) : outRef i%2=0 → outRef i/2<7403 ∧ wantedMask i=rootMask (outRef i/2) := by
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
    · by_cases he3_4 : i<256
      · have h := oldPg3 ⟨i-192,by omega⟩
        rw [show 192+(i-192)=i by omega] at h
        exact h
      · have h := oldPg4 ⟨i-256,by omega⟩
        rw [show 256+(i-256)=i by omega] at h
        exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.H2 := by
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
