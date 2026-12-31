import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2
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
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x740dcf53054131303812f302c4b8124495b128c7ac1224a6512ac4aa1ee000125087a473d1cc073702b2188884c08d884808d084507341c719ec12819c466d06c81b50c88338045c116087832a0c90323044421a08642b3029c2a40a740a30288211082c20a06e41b702601060414104 else 0x25dc97c25d936925ec97a4e887f349587f8494d3661fe937b13744dc13804df13884e1492c4de49641e47561d507515d3a7491d0873e9ce37318aa72accfaf29c8e913eb9d44215cd2d21446491a24c1c1a00faa13504c31320ccb33284cb33344c63715d37741433f7481cf63494d1c) else (if page < 3 then 0x76c1d69755dd2b7441d0273393c476edd687579d4c7505d2a743dd0173a5ccd4271093426d09e76e1d677555d297439d0073a1ccc3f14fca3f31d667435cff732ceb13ad0de937c52c55070def33b4cf34978cef33b941933c4cf075953394cf0a862a38a902a453102a3537f2a3c975 else (if page < 4 then 0x5e9da5b68417975eada145e61a5668357225e258c15db176b5dd58a8629d7655df98b762d9768644970d5c4187963cd8ee63a9615585d84b61fd87761cd78a5805600581560457f97245c597035c096d15ad96c55acd6b1582561c583160b463d18c46554045225197501548a76f5dbc else 0x6ab9bff718dc016a3da9571c1a71689da2668b5bb56619c406591bec6581c186fa19276499bd864a5bd464b1c2d5ef17b56ea17b86f49ba25ee9be66e99ba56f312f94bb92f44bc97275ca5bd05b596d26de5b8a45f9ac76541a8163910a442a90a9428986a3f48fd93f44fd83f41a1b))) else (if page < 8 then (if page < 6 then 0xf6c3b30e703840db0fb354214f9539d4d052bd4aa52414645165440501d3cb4ee13aa4e1d3734d252c64984f0d3ae4df233d0ba02c10a9325f885d200068f18b44e60d602c8079db647125b657129b6771e1c4b7135c4e71d9c777215c3b6c41b0f6c71c657205acd6b31ad46ac5ab2 else (if page < 7 then 0x31c0c312918a4228f4a3928cca28286ca0f28189f627209b7269092e24ac927248c91d244c90823fc8f323a08ba22a489321c47871e0877e1de07631d687511cfc70f1c006f01b1c5c817185c316f85b9166457915b054e14f452c11944621174459114444710f843510ac41b0ff43ee else 0x52ed4b4527d49951e547651c546c4fbd3e84f913df4f652eb4ba12e44b692d04aad2a74a5523e48f123948c122948811504531146450113944b111d445110b39c8e6f39a8e5e394ce4338dce2e3880db536c8dad36a4da3365cd8c35d8d6b3500cb132bccac32a4ca4326cc903220c80)) else (if page < 9 then 0x6339a1d61198626cb985c6bc99ae669d9a0667d855614584f5fdd66d56e95684db942052a149a34bd44650ad4184e8468c18a9365170137e41f896b376907c3eacce03ea462c2f746244018bd62f480c22f400b7188c0b5186c52e146c51a08802090460113041c10302a009577d94d3 else (if page < 10 then 0x77a5de8779dde6777dddb7769dd677554fd0bdc4ca3ed10de42088095641bc65f217ce20a557b6a40aa418e08193f0863f611c63a45910e53b3d86e61959ba66c59b06d5d5917045c8266fd9be66f59bc6f0990070c188b6e61c196185c0e5f31c177031c084715afe6479a5e6bf5ac4 else 0x704c07513fcb192c5cb162c2c0131454510007460717ec60317f10b042bcf113c40d19346138c2ea4bac4eed3c039e8dbf2b7484251711812958a554ff534e24d4792509542a504c02d521d4445311492524dafb41c9ac13e714f777eddf577d1df377c5df077bddee77b5dec77addea)))) else (if page < 16 then (if page < 13 then (if page < 12 then 0x65d8a7418c8fb7205c2f50c205d03340cd56cf4f204258679631c78d0b8872313490b81e7168313c09630be10bd20312c829f081e11fcdc93adcdc82f8169677dce8013ad17045685ee3b0c28b0bfc0de18ec6472fa032f3f0c27218e40ba0a0427c2041a9e1f2c9452048ab03789645 else 0x2148dd9373cbf202c07e61f0c11402cc950253507a0c40bb33e9d18653cd3f86100fe6096d7cd2b5d7ca3fcc2fb65287a1097d1780c1ca972a587ae6718cc077e42185f1da1619616f45460cc43e8893b02f404a182cfa341dcfa1254410f62f014825212f16784fbb12b8ce11360fb0) else (if page < 14 then 0x57797345cf9b356cd9b385bb16ef542d9c46e7da0c6819a075425bc9693d69d6725519579dc35064c2e51f1d784254cfba17b508024f0d01423918009d4fc92f7c9660ca0122129da8b334822a12b57a43344ccc39f4a5a3a40cdf201d0b908a41201954c1733f0dd82eb90851894049 else (if page < 15 then 0xb982f14cc8ed63b40ed10b74152050c2830968165058c745099c5e509b55d35de5b1b45d15dd57a18435a3d57c69d586d6fd5b4d69d9a7b712157d55e974557b5b6c5d1174657cdae36b853ab6cd1b276c90198642d6e96789a9b64e828e65dd97057d55f957715e465bd9726a75ae0 else 0x6c19a9642558b562fcff102ed7a0457016f5bb91755d841f00a3569958e1c2a58dd533701d791178d0b505d4147125ced9059847a3ee049d037d6eb65984a5173cff01a28eca3fa411d048c96c2594bb609bce3a483841d3fbd0e942fd0ba09a80054cc42860640fec3fc814443850e2))) else (if page < 19 then (if page < 17 then 0x251893862ed9c125289cb25a0fac670062f2a2c93a619c273388c4863914f9e3a54fe46f346db5a216905b782e946f98644e04cc508f064025e0dca53f893d128480a0668be7426115509aceba3318195426915602c40c002b879b3f9cfa0096461012985e817bd08969ad85f5391781 else (if page < 18 then 0x61154e029846424354ce566a96f00104cd43780cc961a19183fa18a91ed934c638c94b335d9a64dd430f65207b31ec94df6c093513e948113bd494e200c94f43b98e218f09544d051982054fe266a4dd63508ef33be18b457a578c497db0c50f00e428ad0bc0ac05e9178919d6c34eed else 0x578ea93b4d4063c257392b14f0c2ab8cdb66d0cda3c2cf0a669534d50552b33704cbb4bf918339f00084dd86af30d53d066b4eb82b54a9f05ec15712f8cc265181a00675179615ccd3312046e41d56ed5e40471332118d28590d641d19bb2fbd5ea058178b5e009f922f438f52819c2)) else (if page < 20 then 0x1f4871211d47116504ef73be4969644d77a1ea48871ea15d222587a35dd89a603b07aa5a6014a0f7c7dd5bc577b5d01738125573f126c19e5d8c4ea3ad45f15d883a305702270575adc05c90d705fc02f06b022505b4181056d96506ac22b05583cf0f343de5cf08bc057c9cc12381b8 else (if page < 21 then 0x64643a062e04b73ef080662a8a6025004720b804b645859054a2990412c997111e18ad631916062e91a7462c4d013444cf2bc50e42b04ac36290621098429f11f194724fd8ac2bd82d400b833561111a90394215466c03024f98c30c5d19e0f398965e08c4933647d01e787e425907d3 else 0x781913b3b154fa53ed13017a897025051a03f38af92b4d9035da590266d57413bad16d2a80470)))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 1 then 0xc601445d30b9813b8276806c807700d625b84b6096a014601f4025800901d203d4023809b002e035c4900025121c24104780007004e01e4387066a00660154010804f01de064c09a80690b8016f82d5053e00da037427804d201ca114001d83d200ae0234115802303960ad013f023402bc014c030005f else (if page < 2 then 0x3bdc00d4eeb001f005e002c04f807f001e045c070809d023e743002e806535e066c801f811b312457c80bc95ec070a57880388087011600a4ab615020112082402d804528b0010c026807525904ae8057803d019a03ec94003e7245c02e481410262020403000d8fc81f403da87ab0f3c015601ec0798067 else 0x10a000d9b533500026062d9710037651cca08006801d6414c8198c3004162c8c5618aa002b6290034584400490032bbd001c8059036603dc07880d30142b05001880014f3c025528a2352000a02451a7233c00228b6916922c2458087201418015017a036cfdd1fb83f38023c016815b))
  (v >>> (15*(i%64))) &&& 32767
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x1e0032010802200e005802f006502f001300dc018010007000fc0bc000007101740a0002c01e000803e007005900c40a400b405c01680ac01b405400340a102d007e007c09901ec08102a0062008c028002001d01f00b001240a300ac08802dc08f01dc0b101e8030009009302e8098 else 0x2f00bc01480bc027802e010409d006c0bc02f002f02f000f02f007502f0012021803900a80bc02700a602f005302f00bc02f00bc02f00bc02f008702f004e02f00bc02f00bc01540bc010c0bc02f00bc00cc09b01e407400b00bc02f009602f0092020800a018c05f01900bb02f00bc) else (if page < 3 then 0x2f00bc02f006902f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02000bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f001902f00bc02f00bc02f00bc02f00bc02f00bc01cc0bc01b00bc01d80bc02f00bc02f00bc02f00bc02f00bc02f00bc else (if page < 4 then 0x2f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc001c0bc02f00bc02f00bc02f00bc02f00bc02f00bc027c0bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc00680bc02f00bc02d80bc02f00bc02f00bc else 0x2f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc00240bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f005e02f00bc02f00bc))) else (if page < 8 then (if page < 6 then 0x2f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02240bc else (if page < 7 then 0x2f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc else 0x2f00bc02f00bc02f00bc02f00bc02f00bc02f00bc01400bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f006702f00bc)) else (if page < 9 then 0x2f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc else (if page < 10 then 0x2f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc else 0x2f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc)))) else (if page < 16 then (if page < 13 then (if page < 12 then 0x2f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc else 0x2f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc) else (if page < 14 then 0x2f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc else (if page < 15 then 0x2f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc else 0x2f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc))) else (if page < 19 then (if page < 17 then 0x2f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc else (if page < 18 then 0x2f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc else 0x2f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc)) else (if page < 20 then 0x2f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc else (if page < 21 then 0x2f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc else 0x2f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then (0x12908fca423b9c06e02f013ee02f013801f380dc052027dc052027003ee02f014809f081040420118202100c80470810404201d8202100e80460808403a0198403a019008e1020808403f8404201f008c1010807c0230404201f00ce1010807c03b0404201f00ec201f00e80663e11d8f84463a119ba02100e8036e808403a015b603b00f806fb00f806c0176c07601d00df601d00d802fb00f807403764042019004d900c80540135c06e01f00bee01f00b801eb80dc032017dc03e01900bd100880340134402200f004c201f008803e780bc03e00f9e01f007801ef00f803c00f7807c01e00b9e02f008803e7807c02200fbc03e011007de011007801ef008803c017f008803c0173405a01d006cd00e803400b3405a011006da01d0088036d008803400bd008803400b3403a00d005da011006802fa011006802e48064022009a4032011004e4022009002c9008802400f48044012007c8044012007,0xae90ad30abd0a8f0a620a340a0709da09ac097e0950092208f408c70899086b083d080f07e107b307860770075a0744071606e806ba068d065f0632060505d705a9057b054e052004f304c50497046a043c040e03e103b403860358032b02fe02d102a502770249021b01ee01c101950167013a010e00e000b300870059002c0000) else (0x1f40ba05500efd030817403b840ba05500efd03081740abf40ba05b00ee102e816c03bf40c205d02df902c8124033e40c2059024f902c8154033e40b2055024f903081640abe40b205700cf903081640afc40a2049008e10288124023c40a204d008e10288134023c40a204f008e1028813c023840a204f024d10278134023e40d2059024d902881240134109dd0426f41097d0425b41094d0423f4108ed0423341088d0018004101f00f007003001050018008002080f80780380107f01f80ec06ff80ec06e01ffc076037017c101f80ec06f3b097dd81ec07601bbb03d80ec0577603b015806e6c07601f00e006e032013005adc0ee03700bdb81dc06e027b701b809c02f6e07701c80df88104062011820310148046080c405a011e203101680a6080c405a029820310178046080c405e029c405e02d008c101880bc05b2f096cbc23fbc05e027007cb42532d08eeb01d80bc057d80bc05a02b,0xad50aa70a790a4b0a1d09ef09c1099309650937090908db08ad087f0851082307f507c70799076b073d070f06e106b30685066f06590643062d0617060105eb05d505bf055b04f704c9049c046f0441042b03fc03cd039e033a030b02dc02ad027e0250022201f401c60198016a013c010f00e100cb00b500870071005b002d0000)) else (if page < 3 then (0xbf8586fe141bf84defe129bf847efe11dbf8447f81dc0de05fbe85e6fa141be84eefa12fbe84b6fa129be847efa11dbe8466fa111fe07b03580efe81ec0b603bfa07b03580eff81f40f603bbc85c6f2141bc84def2129bc847ef211dbc8466f2111f207702b80dfc81dc0ce037fe07903b80dee2141b8847ee211db88447f81bc0ce02ffe07103780bfe81b409a02dfa07103680b7e81c40da04dfa0710368197881b40d602df206902480a7c81c40d2029f20710348127c81a40ca029e206903280a7c81c40d2065f206903380a7881a40ce029b08507081740b2051c205f02e8147f817c09e01ffe05f02b807ff817c0b601ffe06102f807ff81840be04fc205f02b807ff81840be057c205f02d807fe817409a01d,0x8b0089a0884086e08580842082c081607e807d207bc07a60790077a0764074e07380722070c06de06b006820654063e0628061205fc05e605d005ba05a405760548051a050404ee04d804c2049404660438040a03dc03ae03800352032402f602c8029a026c023e021001fa01cc019e01700142011400e600b8008a005c002e0000) else (if page < 4 then (0x3c41620ad048f883041620adf105882b4153620ad0548247c41620af048f882c415e0a9b105782a4123820b105782b6c415e0ad054f782c415e08fe10608284123c20c1050826784142099048e08284132091e10508274123c20a104e82670414209d04cd08274132091e1050827c123c20a104f82670414209f04cd0827c132091e1050827c13b4209f04b823e8413e09b047d0827c136097db05d827c137b60bb04e826eec13e09d04dd0826412a089a104c825c1134209904b82575c16e09f04beb82dc132097b704f826412fc20d105082474412208d044d8824411a089d1048823c1136209104782264411e08d044f7833c15e08fcf057827c11f9e09f048823ebc13e091047f6833415a08db1056824411b9a0ad04e82373413a091046d6827412208da104c8244113920a904c822724132091044d482641220898103c81c40830207f0308106040fe079020c081fc0f20618103f81e40e30207f03e8106040fe07d030c081fc0fa071bf85f6fe179,0xb8e0b5f0b300b010ad20aa30a740a450a1609e709b80989095a092b08fc08cd089e086f0840081107e207b307840755072606f706c80699066a063b060c05dd05ae057f0550052104f204c3049404650436040703d803a9037a034b031c02ed02be028f02600231020201d301a401750146011700e800b9008a005b002c00160000) else (0x3c41de0e9058f883bc1d20d18083c41de0e9f107783b41a3fe0ef06782bffc1e20ef057c041fa0f1076fe83c41da0adf90748324153e20e906482a7e41e20e9054fc83c41d20c98083841a20a18083fc1c20dfff070837c13ffe0e106f833f841be0d704fff83841be0d7e106f835c19ffa0dd0668277841ba0cd04efe83841ba0cde106e835413bc20dd06a8337f41ba0db04efe83841ba0dbf10708344123c20d10648247c41c20d1064f0834419a091f1070834419bc20d10668327841a20cf048f883841a20cff1068833c193c20d10678327c41a20cf066f703781a00cf065031809dbc0d0067832818c08e0277703781a00cf065023809ddc0de068033c18c08e02777833c18e08fdf067832c11fc20dd06883377419a0cb046e6832c18a08ddd066832c18bae0cf064831e000c105f02f01700b00207f82fc1760b7bf05d82dc13f7e0bb05b82bfe817c0bc05d82c815409afb05d826c077f60bf05d80efec17a0bb01dde82ec13603bf605f02e016e0b2053025bdc16e09701bfb82fc16e037bf05b825c06fee0b905b80dee416e09701bf883041620a9,0xcd60ca70c780c480c190bea0bbb0b8b0b5c0b2d0afe0acf0aa00a700a400a1109e209b309840955092608f708c80899086a083b080c07dd07ae077f0750072106f206c3069406650636060705b1055b050504af04800451042203f303c403950366030f02e002b10282022c01fd01ce019f0170011a00eb00bc008d005e002f0000)))) else (if page < 8 then (if page < 6 then (0xa80518240050010a304f024003c010a304e0240038010a304c0240030010a3048004c0219e0bb05b813c076037808207fc0fffa07dfb03dfb81dfd40ebe2071ef037f681b7a40d3c2061df02fee81776c0b7ae057d502ae881473409b92049b1018d780beb405b52029a3011d080867c03f3a01d9b00dcc80665c02f2a01591008c7803e3401b120098083e41e20c18083e41e20e18083f41e20c18083f41e20e18083f41f20c18083f41f20f18083fc1e20e18083fc1f20e18083fc1fa0e18083fc1ee0ef8083fc1f60ef8083fc1f60f7fd07d83d41bbfe0fb06d82eff41f60db05dff83f41f60bbf907b83d41d30107c83dc1ebfe0f706b82dfe41ee0d705bff83e41ee0b78083c41da0b18083c41de0b1,0x8900854081807dc07a007710728071206fd06e806d306be06a90694067f066a06550640062b0616060105ec05d705c205ad05980583056e05590544052f051a050504f004db04c604b1049c04870472045d0448041803e803b803880358032802f802c8029802680238020801d901aa017b014c011d00ed00be008f006000300000) else (if page < 7 then (0x1800a80518100051580a805180b0051fc0a304f01f803df80a304f01f003df00a304f01e003d4609e039807bc014609e038007b8014609e030007b3814609e027007b3014609e026007b2014609e024007b0014609e020007ab814609e017007ab014609e016007aa014609e014007bf814609c03f0073f014609c03e0073e014609c03c00728c13807300e78028c13807000e70028c13806000e67028c13804e00e66028c13804c00e64028c13804800e60028c13804000e57028c13802e00e56028c13802c00e54028c13802800e51827813801e00e7e028c13007c00c7c028c13007800c5182600e6018f005182600e0018ce051826009c018cc0518260098018c80518260090018c00518260080018ae051826005c018ac0518260058018a80518260050018a304f026003c018fe05181f8027f80a303e004fe0146078009f8028c0e0013e00518180027800a3020004eb814602e009d6028c058013a304f00780274609c00e004e8c130018009ff028c12007e0087e028c12007c0087c028c1200780085182400e6010f005182400e0010e005182400c0010ce051824009c010cc0518240098010c80518240090010c00518240080010ae051824005c010ac0518240058010,0xe3d0e010dc50d890d4d0d110ce20ca60c6a0c2e0bf20bb60b7a0b3e0b020ac60a8a0a4e0a1209e309a7096b092f08f308b7087b083f080307c7078b074f071306e406a8066c063005f405b8057c0540050404c80499046a043b040c03dd03ae037f0350032102f202c30287024b020f01e001a40168012c00f000b40078003c0000) else (0x1fc0f805181f80f1f80f805181f00f1fc0a303f01cfe0146078039ff03c014607e0387e03c014607c0387c03c014607803878028c0e6070fe070028c0fc060fc070028c0f8060f8070028c0f0060e005181cc0c1e00e005181c00c1fc0ce05181f809df80ce05181f009df00ce05181e009de00ce05181c009dc00ce051818009df80cc05181f0099f00cc05181e0099c00cc0518180099fc0c805181f8091f80c805181f0091f00c805181e0091e00c805181c0091c00c805181800919c0c80518138091fc0c005181f8081f80c005181f0081f00c005181e0081800a30398103c01800a30380103801800a30300103381800a30270103301800a30260103201800a30240103f815c0a303f00bbf015c0a303e00bbe015c0a303c00bbc015c0a303800bb8015c0a303000bb3815c0a302700bb3015c0a302600bb2015c0a302400bb0015c0a302000bbf81580a303f00b3f01580a303e00b3e01580a303c00b2b01460730167802b01460700167002b01460600166702b014604e0166402b01460480166002b01460400165702b014602e0167f02a014607e0147e02a014607c0147c02a014607801454028c0e6028f0054028c0e0028e0054028c0c0028ce054028c09c028cc054028c098028c8054028c090028,0xea50e690e2d0dfe0dcf0d930d570d1b0cec0cb00c740c380c090bcd0b910b550b190add0aa10a650a2909ed09b10975093908fd08c108850849080d07d107a20766072a06ee06b20676063a05fe05c20586054a050e04d20496045a041e03e203a60377033b02ff02c30287024b020f01d30197015b012c00f000b40078003c0000))) else (if page < 9 then (0x1720b704cdc82dc153e80bc05c02c8148094f504afa82f6f412bea0b9b3051d5828e9c1474a0a3d504e8257541320959d04c82568c1274608ba3043d18217c81d40abe40ea065fa07903afb039ed03580af781b40d7bc0d2067da069032df02e816ec815c02f640aa015ba05902af3009db02bfd01e80efd01d8077d01d80b6080f4077e4072037e406e0298203901bf500af5012ca015ea039ca02d012e5014809690128016d0148096a805400b5403a015e805400bd00c80576013b804ea013ac01e00bf006802e7007801ee00f003dc012007f004801e500680174012005d846affe07e028c0fc07c,0x74d072b070906c006ab06960681066c06570642062d061805f605d405b2059d05880573055e053d051c04fb04e704c604a50484046304420421040003df03cb03b70396037603560335031402f402d302bf02ab02980284026302420222020201e101c001a101820170015e014c012c010e00ee00cf00b0009200720054003c0000) else (if page < 10 then (0x5a82c0da62bfcea261cc224dc5c21ac341fcc321fbff03d1fd879f3ac200080b705702780bc04101b80c005e02000f803bf010007d03d01d00e206e02800f005a011bf02000fe07d0370178076037bf02000fe07a03b013c07d7e04001fc0fa06e02f00f80777c08e01fc0fa06101d808003a01ae606b032018e0868003f01c20de06d03601a80d00667f83e41ec0f2070837c170092fd07903841ba0d60494e80f403e01e00ec05401ace04f024011e08a0434001e20ec074034015f40060020008203c01c00bc0411e02780f804001f00d005a3c05902b80f804001f00d67830416e04f01bc780bc05b01f00ec04001f00b7a03041760b705202523c05e01f008003e01a00b4001c20c105f02ec17009d0205f810007f03d01d80bc03eb802000e206c0340140061ac0a304f026012fbc0be050027c134096fc07c03d41a80a3d506282f01700a3df06b82f81700b7051f083781b80d80680307981ac0ce063821be41ea0d5fd07c83d7cc147d60a3e7051f2828fec1b60cbdf06d826fec1be0dbd7063825fdc1ae0c7f706f835f741aa095f506e8357c81b40d606a024b6c1afb60d5d706af203501980c50420113f417a0bbbd05d8276f41760adc105e82efe41720b7,0xe270e0f0df70ddf0dc70daf0d970d7f0d680d510d2c0ca20c180bb40b5d0af90a880a4c09db0978092f08d8088f084507e1078a073306f70693064a05f3058f053804e104a5045c042003e4039b0352031602f402d202bd02a80293027e025c023a021801f601d401b20190016e0132011d010800f300aa00880066004400220000) else (0xfe07c03dc1cc0d6a403901a80cc06401600a004a0220027203501980c805a02b0150044012af81c80d4066032008ab207203501980c8022a881c80d4066032008a1207203501980c8022e405a02b015004401200500180096f03901680ac0540095640e405a02b01500252b01100480140060025e40e803c01c00c80480148c81d007803801900900294103a00f007003201200523a07401e00e006402400a7a03a505f02f007c03cf387460be05e00f8079d20de41700b201c00cba21bb82e01640380196f034f05500ab761a682a80551708660d802c69c323053029004c024d3014c0a401300922e83a01bc06802f49a22e83780bd8d8bf20ae0175fa2e882b005991028004191026803526c1dc06ecbc6350600102e916a413c01eba05a704f007b811bb41c0060db46af06b03500ac054b5057f04e0072d415fc130018e8071507503980d4066e58717073019b8b1bb41c8064b0009204502181080120050018009d58e820f003875639683a80d5dac1f0078ed474107901cbab83c80e5c405d710075c405b71006ddac1fc07ee046dbd60689d5c687d1065fd0c65dcbc637cb8635c6c5fbc685f9bf45d3bf05d1ba05a9,0xd9c0d600ce30c740c2a0be00b960b4c0add0a930a4909ff09a8095108fa08a30858080d07c207770746071506e30698065a061b05e905b705850561053d051804e604b404820450040403d203a00354032202f0027d024b021901f401c2019d01870171015b01450120010800f000d800c000a80090007800600048003000180000))))) else (if page < 16 then (if page < 13 then (if page < 12 then (0x1e20e106f03701b00a0bf03f810007f03d015c07c03700fdf023009804001f40f405501e00e004001900b4001fc0fa07a03c817009e03e01e00de000fe07a02b80f806e02000f806a3c09e02f00f807602000f807401d5c0a803400f807603801b80c005e02d014803be013008003c81d80e805801c008003201600a5d82a010007f03c81c407603701780a6e00f003c81c40d804f02080c0053c406082ff88033be02000fa07a0388194077c80d406603201680a8037011007c02ffa0d505e02e01640a404cf403601700a9053026412c08800c71015c07601c00c005e026010007c02c00ebc05601f008003c81d80e806002b0150070018b802000e20680328134060011be02000fa0740360170079c408f017808201f00d00677017809d04c8244119c80c005d02d01580a804c00e004a8207902a80f007003201200778814105701ec06002f010007c01d7c04001f40f407103280f38813608f015c070026010007c0355e03f01800be05d02b013afc08003f81f40dc05e01d807fd01b007c03b01800b405402400d4a02300a804c00e00600290130080032016008dc410007d03d01c407602f016f5638b83a81cc07103780be5807103280ec05e02dfa07103700f807603001780b4052026d506682f014009d0466ec357c001f40e807103581a007803b01800bef008003c81d00e406803001680a804801c0060025e20c105f02f01700a00204001820be05e02e01220409c04001f40e805b01d808003a0148003e81e80e807103701b00d003c0185401a007803801800b40540290130032b815006801f00ec07003001780b405202600772035019805a0250110048014006fe06e01d80e006e03001780a804c02000f807402df008003c81d80e806801f00e006e032013005be015008003c81d80ca03801800a404d7e05b82000fe07a01f00dc03e017007de010007d03c817c0ae037ac036017807c03b01800b404001f00e80580190007f03d01d80bc03e010007c034016ac01e00c005a02a0100074034005bc82b007803001680a804001d00d0032b013807501e00c005a02a010007403400c8f02780fe04f01f00bc04001f00d7c83c41dc0ec06802c2820f805b8260100079034016007003701000667407f03e80f807803b01780b403e01da082dc10007f03d013c07c037010007c0354006002000fe04101e00dc0417007802000fa071034014008202dea06d033019608a,0x1b911b481ad71a3f19c2195218e1184a17b3173616c516a2168c163515b9156314f3146813d0136c131512be1275120611a2113110da106910120fae0f3f0ea70e430dea0da00d240cdb0cc30c460ba10b4b0af40a840a07098a08f3088407e1074a06cd064f05f8056104e4047403f6036c02fb02b2021a019c011100ad003c0000) else (0xbe04b017608003e81c407803b01800b40377c04001f40f206b01e00ec05bc40a082000fa06501e00c005bc409b01640ae0410134a015003801800a404c011002de010007d03c815c07003700cde02300f805b82000f205801c00dc04a02000ce0026008203e01c00c004001d00c803c00f4103e8194078038019005000b7c08e03f017609c04001f40d804d01e00ec04001dbe04701f80bb04e02000fa05c01e00ec04a02000edf01f808003f81f40e806c01e00ee820fe05d82dc15c08003f81b807c03b01b80c005e00e96013407803001680a80497804001fc0f207403400e006fe20c805b828c1020600240106000ff07d03841b40d405f02dc14607e8003fc1f20f107082ec16e0a30500183601700a004c82581297807c02000f207403881840920389e04e01780b803e01e008003e01d00d0038019fe0f2070837c1a80928003841bc0d8068030013c0980480083c81c20df06a033c1257804001f40f207603400e30008203e01e00e006002f015009804000ef106782f815e0aa053027e3809c02e010407602000f807403380090028010407c03c01c00a404001900880338810007883041700ad0204b807c03701800bc0540290077102000f106802b015004101780b4052020e204001e20ee06803001580a802080f005e02d0148083000e804101f00f0070032018009003a019f107402dc15e0a90525401fc0d004f01f00ec07003701800bc05a029e046b1e2047807c02000f806401c00bff07d03e41e40e105f02dc125e20ed05b82bc153c40bf04d81fc08003f81e80ce04100b7702f815e0aa053023b301380900468228109f40e206801d80e006e02f01680a7b585e01f008003e81600ae03801bfe02000fa06c02a80f007602000f80768209c03e80f007003201800b404001d002f202d015006e02200c805c014004a081f40ca03c01c00c805a014bc03e010007d03c81840ae03801bdf01f808003e81d00c205b01e00eef00f804001f40f205802b80e006f7c08e027010007d02d80f007602000ecb807c03701800bc05400e003f0836017a0b704f82678804f02080c004001100600223806102a80ec03e01dee06f033c19a0c6047013b3c17c0b005782a814d7e07f01fc0f2071037017807c037c005b82b813c05e02080f807803701780a803e011c004001e40e206e028010407c03c01c00a6800c005d820008203e01d80e0023fc0f803f81f40f205e0248104076037,0x1bb41b291ac51a611a1719b3194f18b7182d17c91724167f160e155c150514a1143e13c0134212f9128811f111a8112a10e1108a10000faa0f390ea20e4b0de70d5c0caa0c200bd70b400b280ac40a610a2509a7095e091508a6083307b6072b06bc065805e7057605050487042303da0376032c02d6028d021c017800ee007d0000)) else (if page < 14 then (0xd805c028013209404460028413c09c04c0243801800a104f02701210007f83d81dc0de05f4001fe0fa077037817d0007f83e81ec0de05f6f02f814009f04b023b7817c0a004f826811d900a8048022410c084e805c02c01520a60527c03c01d20e60720323e01e00e90730390151e00e907303901900a8f807483981c80c80545402601200890430213f01e00ed0750390199f80ed07503901980acec05e02b41540a40467602f01600ad0550293301580900468228109b00c104e82641110007e83e81d80dc9401e409203801800a40480088f02780bc03b010007c02c00ea804001e40e204901c00c005202000cc001e20e106e03601400918f827010007d02d80ec04001dbf02000fe07a030815c07c0378e02700c205b01d808003a014bf02000fe076030816c07c03b8003e81e80aa03b010007c03bfc08003f81e80ce03e01b80c005e02abe03f010007f03e81e80e804d01df101c20c105801023803b00f807403200cbc02000f2074038819c06f5807d03c819407803801800b40540290134001f40e805b01f00f007602a00ef1025812801800bc05a029008803e5c03e01b80c005e02a008801f880ae04001fc0f407601800bc05a029010007c023c407e83c41820afbc04a016e08003c819407003701800a65c0ae01f00ec06002f0130044017c409701ac07c03001780a403e011e203c419e0af0550246f012805b82000f207403280e006e030014f1025c07103580f806002f014ff02dc10007f035810407c03b01b80c005fc405702000fe07d02780c005e02000fdf810007f03e819c07c03b01b80bef008003e81e40ce03801b80a70017609c04001f40aa04101d808003a01abe02000fa07302e00f25803c01d80c005a024008802e3c03e01b808003e01a008801e8208003e81e40ce03e01c00dc064016bc03c016e0ae05602a414808003e81e4082037018009ef012e04001f40f206701f00e006e03001780aaf808003e81d00d603c01d80b6f012805b82a010007d03c81a007003701800a40497e07f02000fe07d03b01b807c03ba082ec10007d038810407602d00af2035019006e0290138048014004,0x1870182717de1795174b170116b7166e162515dc1593154a150114b8146f142613dd1394134b130212b9127d124011dc117810fb10a410400fdc0f780f140eb10e340dc30d860d3c0ce50c5b0beb0b7a0b160a710a3409b6094508d4088a07ff079b07110693062205be053404ea0486042203a402f2025a01f6015100e0006f0000) else (if page < 15 then (0x4780bc03e010007c02c00e8f017807c02000f806801d7004001c40dc06c0340142e008003881b80d80680185c010007103701a00a0030b802000e206e03601400611e01f008003e01a00b003a20050018008002200e00444006002000880380180088e017007802000e80680191002800c004001100700323005801c008003201400446007002000c8058028008ac01800b205602a01200311c01e008003a01a00a00323805c01e008003a01a00a4700b803c010007402800cb705782a41480910444001c20de06682741230007e83e81e80ec05df0830417c0ad05481038417009904b0250111b00c105b827c132088dc05e028013a09a04a6e02f013a09a04a02333815c090047822810de00ef075039819c0aef606f03601ae0c604b4001c20de06e03601a10107f03f01f00e00607f03bc1d40e606702bbf81e00ef075039815d0107f03f01f00f00706702b813c08f045021ab813c090047822810de00c005882b8150090e805c02a414c0a40447603701a00cd0650313c01800b105602a0121e00c005882b8158090d8068032418c0c40444001f20f607a03601710007c83d81d00d805c5f010007d03d01b00b9fe0fa07b03b81bc0be8003f41f40f407602f2000fd07d03d01b80bc9401a00600290130023f01ba0da06a0330139bc0be04f826812c08eee05f02c015e0aa0537883b81d80e806802c3f81be0da06b033813d2c03600c005a02a0064001c20de06e03601410007083701b00d00507403601920c60620223a01b00d00648318111b00b804c8258128088d805c02801320960447083781b80d80680282000e106f03601a00a08003c41dc0e806802c2000f907a03a01b00b8,0x133f12e81291123a11e3118c113510de108710300fd90f820f2b0ed40e7d0e260dcf0d780d2f0ce50c9b0c520c090bc00b770b2e0ae50a9c0a530a0909bf0976092d08e3089a0851080807bf0776072d06e4069b0651060705bd0574052a04e00496044d040403bb0372032902df0295024b020201b90170012700de0094004a0000) else (0x7e83d01e20e106682ef880fd07883041700b0be01fc0fa07902e00ef6017a0b7050027c133c20c905e82a4140099bc02000f207303400e23802d0100074034005f106682f015a0aa048f102000c105c02440811802c010403a0190046f030416e09f04c823b841820bb05782a4081c20c905c026412c0919501a805c02c015802a5803b01780b405200cec05e02b414608cdf04f027013608afe07e03ec1d40dada04f027013608ad404e026012a084fc07c03d41c80d4f106782bc1460918003f817008203801b80c004001d00d0053f010007d03d01d00e206e03601a00a003c94046016e0a803400dc06002901000640118005002080f8078038018008002200c0044001f40e806c02e010406e03001780640230007883b81d00d006002b815009001860026008203e018008003a01900b00220008203e01e00e005a01d00d00500234103f81f40f407903080f80780378f01fc09e03e010007c034011e405a02b008803a015005001b781b40a3050027c1380960474001fe0e106c03501a00a30504b008202d015009003a0118c012407002000c80580297804001e40ec07103280e2f008003c81d00ae03800bdc010007103601a009e030bc02000f207602e81540711801b8080032014008801e5c04101b80bc054011003df010007d03a016c07601d96013407602f01680a403b2c03881b007602f01680923807d030808003a0140065b80e006f035019809c02ea801c00c0051027013009150030014409c04c0240042f008003c81d80e805801c5f810007f03d01d80dc03ebe02000fa07a03a01b00797c04001f40f407402e00f23805c01e007403401400642009002800c002400c004b002000c205e02e01600a12c01e00c005a02a01200325003801800a404c0240045e010007903a01a00b0038bc02000f207603a01a007110028008002200e0060022fc08003f81d80dc05e01f5f810007f03d01b80bc03e,0x15f715ae1564151a14d11488143e13f413ab1361131712ce1285123c11f211a8116c113010f410b8107c104010040f7a0ef00e650ddb0d510cd30c560bd90b680b040aa20a3f09db0984092d08d6087f082807d1077a072306cc0675061e05c70570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000)))) else (if page < 19 then (if page < 17 then (0x4e81fc0fc07c02b81580a303c00f807601f00ef101800bd051827810007f03c812408201e00ef101ec0a304f8267a01bb4147c407e03501800a304001fc0f2049020007c03bc407c02a014609e04001fc0e202f00f7101fc0ae056028c13c09003f00c005e01df8054028c072037afc0a38c016006e02000e806402dc08d5e0d403f817c0a801ffe05b82780fe07d03080ec06e02000f8077880f606082e01460968e00f004001d00d0064019c40a084001f80d6057028c0f207602080bb880c002080f806001f00e8064023ac019c0ae02700ba000fe07a03c81d00d005e01f00e006f7e04001fc0ec05e02780dc05f7804001e40ec05502280e2000fd07083781b00cf066f8030412207c03d81e40d203e01e00e006e03001780b40540290130063880f2070829013a09904a0248119c20bc04e826812808cf707903801a80be050027c12c09204771023c041010007c034019007710182041f906482e01520a604c825af00f803f81e40d006102bca015006801b80bc05a029a080ec06002d01000740171e03f816c07602000f805af80fc04001f40f405500ef1025c07103380f805e02dfe07e03e01800a304302063807d02a80ec04001f00ef1015c02f016807c03a0118e01f40aa03c01000740352801b80c005e02d01480225007103280e00600290135f010007d03c81b00d603bc105f02ec15209904881023805c01e007c03a01400650018008002080ec06e0309601f40e203b01780b40532801b80c005a0290130022f808003e81d00e206b01de082f81780ad04c82440812c01e00c005a02a00880165803c01800b405401d002c7007802000e80680220058f013c08203700f80680337804001e40ec07402480e2f007f03e81e409203801bc40092030010004401c00ca081d00b805802a81100296003f81f40c204f00e80463805c01d808003e01d00a4700fa05b01d808003a014bf01fc0fa07602f01040770007883b81d00d0056fe83e41e20d80648257f41f40f107083340f9e20be057828c13e091,0x1727168f15f715ba159514fd147f13f413b813a0134912f01266121c11c5113a10c9108a100d0fa90f520efb0e160da50d5c0cdf0c7b0c580c020bab0b540afd0aa60a4f09f809a2094b08f4089d084607ef0798074206eb0694063d05e6058f053904e2048b043403dd0386032f02d80281022a01d3017c012500db009200490000) else (if page < 18 then (0x7e83e41760b80518253a083f014607ce205f823c08003f815c04001fe2030014608003f81e40e805e02c010003e016e203f01f00c005181fc0e805e02c010007dc40bc02a0100079038816008203e014fe83c41780b0056828f880b0057828c11d60038813a08f028c0b604100f80640240090027102f812e06002f015a0a304001f40f206b02000f8060029e205e41fe0c005f02a014608003e81e408002dff06002f814604001880b4053c407f83e4146096ff06d82f81760a304ede01fc0f805182000fc07402f81680a8038f405e02dc14609d04cc600b005501b808003e019e046af02d01580a9c407f83f414609ae203f01f00c005182600b004100f8077c41800bb051827012004001880a7e41e20b805802a4147c08d860d502d015b8810007f03c41d00d0067030015c0a805181a0080038016803bf41b60be05d828c13fc4054828c13008003c816008201d00cf1010007903a016008201d00cf101fe0fd070836814607cfd07d03e01e80f107003701800bbe046af06b81680a97804001fc0f207402c00e006fc409704781e00ae05182400e006e018008003e01afd07d03c41da0e106802b81460a004e0238082031bc03f81fa0fa07c03841900c0051824010207803a014008203e01e00dc05202000eeda35787102f20d606a018404001f00e806b800fe07d03d01840b005701f00dc04001de203e41800a304c810007ffa0db05f02ec14609a8f01fc0c203e01d808003e01d00b71023c11c07f028c13c07e030816807c02000eff032014609003f01840a3fc0e005182040fa0418f03f81c00a304f01800b405401f00dc04001f00d5e00fa07903b0160082038fc07802ec1600ad051f802a014604101880b7c01580a8051810406202cfc05702b014607c02080c6b81580a30480104063c407f83581a80a3050027c133f00c805c02a4146088ff07e02f81780af056828c1237e01700a304401e40d2049ff07e83d01c20db05ddf805c028c11007903881a6c0047014602d0100074034012006801bc01500a304f01e40d201ebe02000fa07a03c8170079f80be05b82b014609a04c81f009c01e00e8037880fe07c03801800a302e016007c01f00e8053f81f00e0060028c0b804101f00f006e01f00e8068029f00e005182040fe0418003f41e80e106d82efc01580a304801c0082031,0x1a971a4e1a1c19b819201895181717ce179116f7163815a0153d150014b7142c13e3138c134d13101292122211d9119a10ce108510070fa30f4c0edc0e9d0e390d940cf00be30b560acc0a750a2c09bb092308cd088407df0788073f06f606a0064a0601059d055404f10498044f03f60376032002c90232019a00e900a000560000) else (0xe202b014609e04e00f805802000c8044011c407002a014608003f81e40e2060017f101f20e006082e01620ae051824410007f0388180061fc0f0060028c102061e20304170081018f882e01600a90518260121c40bf03e019c0a304001fc0f406e0308104041c407f03e01e00c005c028c063c40be04701e20ae054028c12208002080c40415c0ac0518104062029e203f41f20f107782e0147580a30480104062029f006002b81500a3018fc83c01800b8057028c130090018fc03c01700b0054828f7601680ac054e280e40326ae0660132fc02b00597e0150028d5c0ce02765c06001031a02b805d240900450218108012008002800c004dd80da06b01680ad5fc13809800e0062fd02b015002c01471607203800c8060e204001fa0f907883041700b1051f5638b828c0fe06f017f101fc0fc07c028c13c09c03f81e00c2020e203f81f80ae051827813807f03080b8041c408c03e010007902c00c005202000c8022c0044014605001800bc05a0200090044011c40bf80f806002f01680a4023d58d5e1c40bf04001fc0f905c02b01500a304001fc0fa06102d00c005e02d014fc835c17c0b805b828c13fc40bf05f02500fc05702b014608003f81840b40300148022500fc05702b014607c01b80c0052008f9078830417c0bc05c02bc0810007e83d01d80d605e02ec146095e203f015c0ac05181fc0f807101c00c0053c407f03e41700a8051824410007f0388100060028b000a30480042f808003f81f40c205501e00ef880f906f035017c0b8051827c12c08efe078030417c0b7057828c12360038812e094046015c0a8051826007c03001780a40400190090047a01c5438812c094028c0e203c01800b4053fc0f8070028c102061020fc02bc14608f03c013803d7e06002f81460a004f825812208003f81e80ec04001f7560bf04e81c00a304001fc0ec069032016c07c03c01df101b20a3e205f825c0fe04001fc0ce03e01800bc04de20c905c02a4146088e203e010007902c01040320110047402e01520a3048f101600af051827c123fc0f8051827810204100f5e82ec1500a302080c4039700ae05182701320410188070021abc146073e060a3,0x18e4185917db172916e016a3164d15b5155114b91470141913d01387131712ce129c12771252122d120811e311be1199111c10dd109e105f10200faf0f630ed80e4d0dc20d350cd10bcf0b790aba0a3c09d9096808dd0838080607a2072406c105e60559050304ad03fb034703240299025001df01a30159010300ad003d00180000))) else (if page < 20 then (0xe203c01580a805182781380900380080033e20b705182601200410188063961bb4b001c40bf04b82500fe057028c10007f01c00c005e02900900478814107882bc14609f04e02601200410180063f81f80fb07883a81c20d8050027fc41760ae0518270120041018f101e20af051827c13809802080c7880fc05702b014609e04801f005e01de203f81e20e1051827c13bfa0f1070836013a091e204702300a8051826012004101800a004001d00cf102f00fc078828c13809103f80e005001ce205041f80f1051827813009002080c005002000e8067c416e0a90518244111c407f03f015c0a304e02000fe04101480738811e08e04001c20d8068027008202000f8074033e20bb056828c13a091e203f81f80ae051827810007f02080a403dc40a083f01580a304f0270078038018008003c01d0037102380fc07882b414609e04880f004001d00cf882ec15a0a30464701c20c005f027c13008e02080f8078030010007403200c0047101fc0fc057028c12008003f8104052010e204782000f107082bc14609e04c024008202800cf101e20af051823b880fe07e03c41c20af056828c13c091e203c415e0ad0518278121e20b705782a414609804871025812808e04601580a304e026008203e01800a4032011f105d82bc15a0a304e02425811c056010407803001680a803a01a008ca00e206501c00c0052008e203c01c20ad054828c130091b0014105180ec07003001680a404001d00d006402c012e8071505181c40de02f8e03841bc0d805f02c413e09604880f004001d00a70833c17c09f04b0246c415a0a304f00a003c010e2047023011007803841800a304c01c008203000e80640220088e00f007602000e806402200be204782301100708274082030017807c0320110047e83e41ec0e106c02e3811abc23007902d00dc04001f00c8022fc0c005f02bc14609f04001fc0f407602000fb8814105401a006002901000640114609c00e002800c004ac05180b003201100500263803c01d808003a014008802f8812808c03e01500a304e01c406002000e0064011c409404601f80f8054028c0f80710180080032008dd81c4060026010004101f00c005a01d00c8044011c408003841b60be05e028c1416001460190090044014009e801c40bc04b014608003c81c4078030016804401760038811e08c028c0b603e010007c0320120088023880fe07c03841820a805182000e20380140043041620ae05180b8050010e203f01f00d406082c415c0a304001fc0e20380148043e01900b8054828c130090e203f01580a304e02000fe07101800bc039c408003841820ae05180b80500190088023880fc056028c13c07f03880bc03dc408f016c05e01f00c8047880c8057028c13c09c0168064022009,0x1f801ef51e921daa1d121ca21c3f1bce1b501af91ab01a0b198018ce188517fa1755170c168115cf153714fb142f13a412ff12c2124411ed119710d810820ff70fa00f3c0e880e3c0d970d4e0cf80c2c0bc80b230ada0a5a09c20951090808b2084e07a90704065d05f905a004f9045203ba036402b2025c01d1014600d5007e0000) else (if page < 21 then (0x1c407f03c01c00c10518277880fe07c830414609003f818404001d0087101f20c1051827c133c00c00518270080021008f56376847c1fc0a304001fc0f207102f00f806fe40ec07103081540780370100074035c406a030414609d04cf101fc0e006b035014609e04e02000fe07d03b01680ac02000ff020e203f81c009e04001fc0fa05a02b008003e01db000a304001fc0f407602f00f8078037010007c03a01a0090046000fe07a03b017807c01f00d005801d800a304f0270080021008f101fa0e10608264081be0db05f02f01760a304f02735703841a204e0267f03f01b40be05e02ec14609e04e7101f80c0051827813808003f8100040011fd07083781b00d00504701fa0c0051810007802000e8068028011e203e41c20a304e8267880fd07c8384146099e203e41c20c104c8103880f9070828c13e099fe0780380146081020f102f811e08e03f814609e04e024010007e0308107880fe07c028c13e08003f01840a00410180047880fe07c828c13e08003f01840a00410180047880fe07e028c13e08003f01840b405002080c00234609e0480184082021bf02000fe07302f00fb8817e08f03e014609e04001fc0c205b01f00838817e0be04781f80a304f02000fe074030816c082020d805b827c13a099e204781fc0e0051828013c07f01f008003e01d00ad041bc0d806002f817009f04c82580a004101f00f0070030010007402200cd5c0fd051807402200de205f823c11c07e838014609c04001fc08202000f8074028011e203f41f20d405c028c13fc40bf04782380fc070028c13c08003f81f007c02000f8077880e106a028c13a099a304f0270120041010f101f00e1051827813809904001fc082030010007c03a0110075e02380f8057028c13808003f81680ac03c01c00dc05c02000e80680140060027102fc11e04001fc0b603e010007c01fc20db05d828013a094fe07e03c0146081020d041f80e105c028c13209602d015807803b018008003e01d009004401c006a0838417009904b00f0076030010007402200e005f102f811e08e03f81f80a304f027012008003f0107f014607c0050018009abc2380fc06b035014605601d808003e01df906a82f01700a304cf101f00f0070834414609c04c8240112080036010406000ef8078028c10207f020dc01f00f0051826412008904001b00a00300140043880fe0518263f41e20e106c028c13e091ae05602a014604101880a3c41760ae05181f0082031014f1023c11c08003e01c20d005182781380780208080033c407082b81500a304f02400820300140080038019e205042000f107082bc14609e04c024008203000cf101f80e106082b814609e04801f008002800ef101f80ac054028c13c09c04801f0040019,0x1f511efa1e6f1e251dcf1d351cb91c6f1ba31afc1a2e19b1195b191118ae186f17ff1774172b16a01656160c15c21578152f148a13f2135a12b5126c1222118a10d8109c0ff70f040eb80dec0d950cd60c8c0c430b770a7709f909b00967087407cf072a06e10654060b054c0503045e042e03d80382031f026d01c80123008b0000) else (0x70235787102fe11e07f03801b00b8051827813809904881fc0c203e01d807c03bc407003501800a304f826412208003f81e40e2040e203f81fa0e1060028c12208003c81c40dc0400187101fc0f90780300146080e203f81f80f0060028c101c407f03c01800a30378103811abc38817f04f02700fe06100f8074029c407f03f01c00c0051827808001dd5e1c406a028c14009e04e026410007f03e808003e01de203f81e00c005182000830007c836017e0b704c824406fc00a304f0270082021e205041fc0fc070028c13c09c04001fc0c005a0107101be0d405f02f01700a304f0273880fd070828c13e099048f102000fe07e038417c0bc051828013c09cdd06d82f81780bb051f101fc0f00518243c01800ae0518240080031e203041700b00500103880fe07e038015c0a304f02700fe02e0105800bc828c07c03c01b808003e01d00d0050024011,0xa57095508b0080b07b4075d070606790608055404fd0499045003ab033a02e30258020f01d2017c013200a70000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1366 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<7686 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank) i else 0x400000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000008000000000000000000000004000000040000001010000000100000852020000800000020000000048000000a0000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<7687 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<7687 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<7687 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<7687 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<7687 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<7687 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<7687 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<7687 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<7687 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<7687 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<7687 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<7687 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<7687 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<7687 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<7687 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<7687 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<7687 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<7687 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<7687 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<7687 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<7687 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 22, refAt (1344+i.val)<7687 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1366) : refAt i<7687 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_11 : i<704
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
    · by_cases he5_8 : i<512
      · by_cases he5_6 : i<384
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
      · by_cases he8_9 : i<576
        · have h := seedPg8 ⟨i-512,by omega⟩
          rw [show 512+(i-512)=i by omega] at h
          exact h
        · by_cases he9_10 : i<640
          · have h := seedPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
          · have h := seedPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
  · by_cases he11_16 : i<1024
    · by_cases he11_13 : i<832
      · by_cases he11_12 : i<768
        · have h := seedPg11 ⟨i-704,by omega⟩
          rw [show 704+(i-704)=i by omega] at h
          exact h
        · have h := seedPg12 ⟨i-768,by omega⟩
          rw [show 768+(i-768)=i by omega] at h
          exact h
      · by_cases he13_14 : i<896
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
    · by_cases he16_19 : i<1216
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
      · by_cases he19_20 : i<1280
        · have h := seedPg19 ⟨i-1216,by omega⟩
          rw [show 1216+(i-1216)=i by omega] at h
          exact h
        · by_cases he20_21 : i<1344
          · have h := seedPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<7687, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1366) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<7687, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1366
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4910002c2a2c000b07470002c0b4c000b02470002c08f4000b02430002c1354000b062b0002c273c000b09d70002c27d4000b00050051c028c023f035f008fc0d34023f069d01aa4028e02fa00a380628028e11f600a380618028e0a3e00a3828e8028e0a3600a380228028e143600a384ab8028e0b0e00a383e08028e02aa03148002c02fc000b0a2f0002c146c000b04330002c147c000b04390002c2404000b06370002c1454000b05110002c1434000b05090002c1414000b03470002c0bf4000b053f0002c0c74000b03670002c0d94000b036b0002c276c000b04ff0002c00141279007d828e801f61422007d823f801f61512007d803e8028e05e600a380518047e109607ee8051c01f401470a110051c25e4014700a3008fc0fdc023f03c9008fc0fbc023f0193008fc2894023f0a5701ff4028e00fa00a384bc8028e142200a380518047e023e013381e0804ce077e013380c5804ce14ae03c4808fc01f4023f0a11008fc2944023f0a57050a4028e144a00a381e38028e030a03c0803ec2a2400fb051d003ec284400fb047f003ec148400fb051f003ec146c00fb04ab003ec11c400fb046b003ec182400fb0483003ec17ac00fb084b003ec20b400fb01e5003ec248c00fb05af003ec208400fb0a85003ec0b3400fb00a3003ec0fec00fb032d003ec146400fb03f7003ec0e4400fb03b7003ec0e9400fb0525003ec10d400fb0073003ec02d400fb043b003ec020400fb0879003ec16dc00fb0513003ec143c00fb050b003ec141c00fb0503003ec140400fb04ff003ec046c00fb0401003ec178c00fb0a67003ec0a9400fb0a73003ec0fbc00fb03ff003ec196400fb0361003ec049400fb037b003ec011400fb05f3003ec211400fb05a9003ec017400fb002d003ec01f41121011b828f8046e0a36011b805a8046e00e6011b821a8046e094a011b82dd8046e0c52011b84dd8046e023e095e8051c147401470a110051c11fc014706090051c212c01470a890051c079401470a850051c0b34014704a70051c12a4014705eb0051c248c014707410051c1484014704830051c2084014705af0051c20b4014702b50051c0aec014705e90051c147c0147051b0051c12ac014704a50051c11c40147046f0051c11b40147046b0051c02e4014706390051c0bbc014705e30051c299c014702a50051c29cc014706e90051c21c4014706590051c2a44014700a3008dc0f9c023703f1008dc0e24023703b1008dc0e74023703f3008dc0d6402370373008dc042c0237005d008dc148c02370073008dc10ec02370081008dc108c0237013f008dc011402370547008dc14ac02370553008dc167c02370559008dc257c0237055d008dc1584023704f1008dc13d4023704f7008dc153c0237054d008dc046c026708550099c150c026705330099c11440b8900a385088028e14e600a382908028e0a3e00a3828d8028e0146013381ae804ce069a013382f780d220147073f0051c1b5c0147051b0051c21c401470a110051c29cc0147051f0051c02e40147051d0051c11fc0147084b0051c2a14014702cd0051c2454014709010051c0174014701330051c05dc014701790051c22cc01470a3d0051c0ae4014700a302d1c2a7c0b47070902d1c144c0b4702af02d1c143c0b47050b02d1c141c0b47095902d1c209412b50133802e804ce02160133828f804ce0a360133805c804ce059a01338290804ce0a3a013383a9804ce026605a383c08168e0f0605a380568168e014a05a380538168a0ea7005d03a9c147c0ea7004503a9c10f40ea7051b03a9c02e40ea7090103a9c145c0ea7095303a9c0ecc0ea7098f03a9c142c0ea7013f03a9c04940ea7050f03a9c29d40ea706c503a9c144c0ea708dd03a9c23140ea708bb042341cfe07d6073f84be80eba0daf087501b3418e60a3a06398508818e608fe06398304818e60bd606398544818e6109606398290818e60906063982d7818e612460639828f818e60a360639831c81b5e14fe06d7839f81b5e14f606d7836b81d4e07ce075381fa81d4e06b2075381b981d4e00ba0868836bc28440daf0a7b036bc14740daf047f036bc212c0daf01e5036bc2a140daf02cd036bc14840daf0483036bc17ac0daf0821036bc20b40daf051f036bc146c0daf097b036bc24ac0daf0435036bc24b40daf06d703a9c1d4c0fd7098903f5c017410d1075384a081d4e00ba034c836bc261406cd0639828e818e614220639823f818e60c1206398425818e61512063980f2818e6150a0639848a818e6095606398235818e608c60639831c81b5e08ca06d7836b81d4e036a0852831cc2a240c730609031cc28440c73084b031cc29540c730659031cc146c0c730521031cc17ac0c73082d031cc21c40c73051f031cc02e40c73051d031cc11fc0c7301e5031cc2a140c7302cd031cc120c0c730821031cc248c0c7302b5031cc24540c730a61031cc123c0c730a65031cc2a2c0c7304b3031cc08fc0c730249031cc1d4c0c730389031cc0ec40c73039d031cc0fcc0c7303df031cc0f3c0c730127031c41d4e0a360753850881d4e10960753852a81d4e10e2075384c6826420cb3051d032cc28440cb3047f032cc212c0cb301e5032cc2a140cb30915032cc129c0cb3087b032cc1d4c0cb3057f032cc12640cb301b103f54182615120609828e8182614220609823f81826122a06098290818260a3e0609828d818260956060982388182608d60609854c818260782060984aa818260786060981e4818260a1e0609829181826017206098289818260b6e0609855081826154606098244818260bc6060985528182612e2060981e281826086e0609855381826077e060985548182606d2060980858182614ee06098304819660302065985558196608ca065984708196603ba0659837f8196605d2065980cb819660cb203b88555c0da4155703bf0555c25541557050f0555c144c1557051f0555c146c155703c90555c02e41557051d0555c28441557047f0555c2454155709010555c2aac069d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xa110002c2964000b0a530002c01f4000b02ab0002c146c000b04330002c147c000b04390002c02cc000b051d0002c11fc000b09150002c117c000b045d0002c28bc000b00bb0002c028c000b0005008fc11d4023f0477008fc1cb4023f0701008fc082c023f026b008fc09a4023f06ef03aa4028e00fa00a381558028e0a3a00a385088028e08fe00a3848a8028e0a3600a3822f8028e08ba00a381038028e041200a383968028e0e5600a3823c8028e04d600a381348028e0dde07548002c2844000b051d0002c11fc000b0a190002c294c000b0a590002c28bc000b007d0002c0aac000b051b0002c147c000b00b30002c2454000b05210002c1184000b045f0002c1174000b0a610002c2a44000b) (ReplayFast.packedGroup 2 0x8fc10e4023f00bb008fc030c023f016d008fc1d84023f035d008fc1fec06bd0005803e800160a3a000585088001608fe0005848a800160a36000581558001614a60005852c80016000a011f80f38047e152e011f85468047e08ea011f823b8047e0cb6011f810581cb2000b))))
def a0 : List (Nat × Nat) := [(2,0x3880fe07e03e41c20c005182000fe041), (62,0xe203f81e00a3), (81,0x7101fc0f907082fc146090), (141,0x7400e2028c0fa07101800bc05a029), (143,0x3f01f00c0051827010007f02e010407c03b01c0080034014)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8983b98022601520089834280226011203a8824cc11bc093309cf024cc1a94093302b3024c4150e0a3e0543821c8150e0a420543828d8150e1052054382c28150e00b60906824cc146c09330433024cc147c093300b3024cc031409330151024cc11340933005b024cc0d740933035f024cc205406a1044d83b9811360da2044d80228113602220354821dc0ddc08770347021dc21f406d502a5850880a9602f202a580f380a9600fa02a5812580a96000a02a5828e80a9608fe02a5848a80a960a4202a5828f80a960a3602a5825480a96094e02a5825280a9608de02a5830980a96043602a584f780a96100202a580dd80a9610f602a584db80a960fce02a5832d80a960e1202a582bf80a96093202a583a180a9608ce02a5815780a96032a02a5824880a960de602a5838380a960dca02a5838f80a96036202a5816d80a960e3202a583f880a9605c602a58152810ee1052043b84b682832054b051f0152c146c054b00c70152c05b4054b02830152c22840455028380aa81ca20457093301c7405e60a3a01798508805e608fe0179848a805e60a3601798115805e6040e017980bc80a0e08ca028380f08196a02f3051d00bcc148402f3022b00bcc086402f301790141c0014050702df0141c146c050704330141c147c050704390141c02cc0507007d0141c284405070a2f0141c27d4050700bb0141c030c050700c50141c05440507016d0141c05f4050702830152c23ec054b02a5021dc0d6c0877031b021dc0d740877035f021dc04fc08770155021dc115c087707fb021dc1afc08770809021dc1ebc0877044b02e940a96145e02a5847d80a9605be02a5828d80a96086602a5828f80a96087202a5815d80a9607ee02a5818880a9605ee02a5818a80a96062602a580aa80a960d8602a5830b80a9608ae02a5809f80a960ada05dc8141c146c0507051f0141c02cc050704390141c10cc05070a2f0141c02ec0507017d0141c05b4050701510141c030c050705210141c01f4050709f50141c1474050702c50141c0ddc050703470141c0dd40507031d0141c0de4050703670141c0a0c054b013f0152c0554054b06170152c115c054b064f0152c19a4054b069b0152c1a7c054b059b0152c20fc054b044d02bd408ae02f2022b8002808ae00fa022b828e808ae1422022b823f808ae122a022b8290808ae0a3e022b828d808ae0956022b8235808ae08c6022b8152808ae090e022b8232808ae03c2022b8518808ae10a6022b832d808ae144e022b837f808ae091a022b8129808ae096e022b815c808ae0bfe022b83a8808ae05ba022b838b808ae057a022b811e808ae0e22022b821d808ae0456054381418150e00c20543818a8150e0626054384e98150e0c020543817f8150e033203068141c146c050704330141c147c050700b30141c1484050703770141c0bf4050703790141c04fc050706030141c05f41011022b8237808ae08da022b8230808ae08ba022b84e7808ae1396022b8305808ae04560283836c80a0e05060734821dc146c08770433021dc147c08770439021dc02cc087700bb021dc03140877017d021dc131408770377021dc0de40877013f040440a9602f202a5800280a960a3602a5821980a960a3e02a5821c80a96016602a5803e80a96142202a5829080a960a3a02a5816280a96145e02a5805d80a96018a02a580a880a9602da02a580be80a96030a02a58152810ee090a043b84fa810ee0876054381a38150e06b60543818d8150e06ba054381af8150e069a054381a58150e11f60543809f8150e0ff60543834d8150e10120543834f8150e0cf6054383d78150e0896057a821dc05f408770151021dc033c087700c5021dc030c08770a2f021dc147c08770439021dc146c087700b3021dc0f9c087703f7021dc0c5408770301021dc1624060503f7828f80fde008a03f7847d80fde0a3603f7821980fde087203f7805980fde145a03f7840d80fde0d2203f7800f80fde004a03f78514828aa075b051f01d6c0114075b051b01d6c02cc075b0a2d01d6c1f04075b002501d640f9e019603e7851780f9e0a3603e7821980f9e0a3e03e7821c80f9e05fa03e781b380f9e06ca03e784ed80f9e010207aa8152c05f4054b016d0152c0544054b00c50152c28bc054b051b0152c10cc054b051f0152c10e4054b007d0152c2844054b02c50152c11bc054b046d0152c1184054b045f0152c273c054b09cb0152c0acc054b04d50152c182c054b02cd0152c07d4054b02a501f3c0d1c07cf035b01f3c0c6c07cf035d01f3c0d7c07cf034b01f3c0d2407cf08fb01f3c04fc07cf07fb01f3c202407cf067d01f3c19ec07cf069901f3c1ebc07cf044b02bd40a96018a02a5851780a960a3602a5821980a960a3e02a5821c80a96016602a582f480a9608c602a5823080a9608be02a5822e80a96032602a5802280a96145a02a583b980a9605ee02a5818a80a96060202a5801e80a960c4602a5842182542032700bf00c9c28bc0327051b00c9c10cc0327051f00c9c10e4032702fd00c9c0d8c032709db00c9c000c031702fd00c5c0d940317001703b74061600fa0185828e8061614220185823f80616122a0185829080616094e018582528061608e2018582368061608d60185853080616091e018582488061614ca01858545806160fae018582bf806160bfe0185823d806160382020c80bcc001402f3051b00bcc10cc02f3051f00bcc02cc02f3007d00bcc147402f30a1100bcc11fc02f3091500bcc148402f304a700bcc11bc02f3046d00bcc086c02f309ef00bcc06ec02f3087b00bcc076402f3065b00bcc15fc02f3049900bcc0adc02f305ff00bcc12ec02f302db00bcc0af402f3011f00bcc05e4030b031500c2c0c4c030b013300c2c1fec030b064b00c2c05b4030b09f50414405e60a3601798219805e60a3e01798059805e60a4201798301805e600d6017980b6805e606ba017983fd80d7a0267051f0099c10e40267051b0099c02cc026703150099c0c4c0267030b0099c05540bf1) (ReplayFast.packedGroup 3 0x49981d48126600b6049980228126612de049983e9812660ec60499816d812660562049982ff8126613ae0499816e8126610fe0499811581266027e0808821dc277406c500898152802261422008980bc8022603ce008980028022600fa0089828e8022608fe0089848a802260a420089828d8022608ea00898242802260cb60089837f8022605720089815780226032a008980cb802260876008982a18022601860089806280226018e0089806680226019e008980a88022602da008980be802260932008981d48022600b6008980448151e12de022a81d4c146c0753043301d4c01f4075309e304f4402260a3600898219802260a3e00898059802260bd20089843f80226008a0089809f80226102a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5210044c146c01130089024cc061409330219024cc081c0933065b024cc1c24093302b7024cc0abc09330195024cc10ec0933049902a1c20a40a87058502a1c016c1209049985088126603ce0499828d8126608660499828f812660872049980598126600fa0499848a812660a420499806181266018e049980678126602a2049980b68126602fa) (ReplayFast.packedGroup 1 0x44c0a9401130a110044c05e4011301e70044c0ad4011300050044c147c011304390044c14740113047f0044c24540113))))
def a1 : List (Nat × Nat) := [(68,0x3880fe07e03841800a304e02000fe041), (153,0x7101f80f8067028c12008003f8170082010), (188,0x3880fe07e03841800a304802000fe041), (194,0x3880fe07e03e01c20be05e028c13c09c), (197,0x4401580a304f024006002000f007401c008), (201,0x38814107e02b01500a304f0270120041018007803a00e), (277,0x2500fc05702b01500a303e00dc060008), (321,0x5f010007f03e81b00b803b), (338,0x3880fe07e03841800a304f82000fe041), (468,0xe205e01fc0fc057028c13809104001fc08201c), (470,0x38811e07c038419c0ae051827813809904001fc082030010007c03a011), (499,0x1c40a083f015c0ac051827813809002080c003c01d), (507,0xe205f82f011e08e03e01c20ae051827813809904001fc082030010007c03a011), (541,0x7101fc0fc05702a014609e04001fc08201e), (550,0x8f033814609e04e01fc07c03b010007c02c00e)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x47f00dac147c036b071d00dac2494036b020f050c403860a3a00e185088038608fe00e1823680386036a00e18424803820397051f00e5c05540397017d00e5c10e40397051b00e5c02cc039704ab00e5c12940397031100e5c0c340397030100e5c0c0c0397052300e5c1b240397067b00e5c25140397052f04b0403860ede00e183b880386002e00e181cd8038601c2039680dac1014036b054f00dac005c0edd002380648008e017e0023818a8008e06be002381da8008e0746002380da8008e0102002384218008e004601cb840f8287202f30a1100bcc022402f3013300bcc071402f3051d00bcc148402f3021b00bcc11fc02f3093700bcc146c02f3051f00bcc01f402f3091500bcc28fc02f3011700bcc27d402f3082900bcc05f402f3087b00bcc0bac02f3000500bcc02cc02f304ab00bcc11c402f3046f00bcc11ac02f3046300bcc118402f3045d00bcc121402f309d700bcc286402f3047b00bcc18ac02f3049300bcc0a2c02f3028d00bcc069402f301cb00bcc1b6c02f3021700bcc05e4054b01fb0152c0bb4054b02370152c1f24054b02e503cc404ce142201338044804ce05860133828e804ce0a420133810d804ce08fe0133849b804ce0a360133828f804ce00fa0133848a804ce147e0133808b804ce13ea01338414804ce02fa0133843d804ce05d6013380dd804ce000a01338059804ce095601338238804ce08de01338236804ce08c601338385804ce08ea0133815b804ce08ce01338249804ce05b2013380e5804ce042e013380bc804ce05da0133824f804ce05ea01338260804ce124a01338159804ce09320133809980a960b1202a5815280c7e13c603488152c1014054b017d0152c05b4054b00cb0152c031c054b00c30152c20fc054b02a5018fc0c7c0b0d040584e980bfa063f0405018fc05f4063f00c3018fc147c063f0439018fc146c063f00b3018fc2404063f0637018fc1454063f0511018fc1434063f0509018fc0b14063f09a1018fc005c063f039b018fc0e7c063f031f02c6c252c0b1b06c902c6c000c0ae10589815d8162604d605e082c3c0a940b0f054f02c3c005c0b0f09d3017f4153e1202054f831b8153e0a2a054f82888153e0a1a054f82848153e0736054f849a8252a0267051d0099c245402670a3f0099c06ec026705210099c086c026702c10099c146c026704330099c147c026704390099c02cc0267047f0099c0d7c0267088b0099412660a3a049985088126608fe0499829081266043604998233812660376049982318126609560499849b8126609260499823a8126608e2049982378126603960499810b81266093e049984928126605660499843d8126605d60499828d812660a3e0499803e81266122a0499851f81266022e049984fa812661052049980be81266016604998176812660f3204998172812660982049980028126602f20499815b81266011204998161812660196049980618126608660499821c8126608c20499822e8126613ae04998158812660c560499811b81266034a049982c68126603f60499809981266054a049984f180d22054b051f0152c10e4054b051b0152c02cc054b05210152c1d8c054b07a30152c02ac054b03870152c190c075d01338061804ce07da0133818a804ce06be0133851d804ce0226075e808bc2844022f087b008bc0bac022f051d008bc2454022f0a3f008bc1484022f021b008bc0014022f051b008bc10cc022f051f008bc10e4022f00b3008bc01f4022f04a9008bc129c022f046f008bc11b4022f09cf008bc2714022f064b008bc0acc022f01170099c15fc026704910099c1f74026705470099c0abc026702a50099c1614026706030099c0e140267030d0099c0bec026700fd009940a9608de02a5823680a96017e02a580be80a96093202a582a180a96054a054f81728153e059a071a82a3c14740a8f01bb02a3c14840a8f021b02a3c11fc0a8f091502a3c11c40a8f046f02a3c1c240a8f070b02a3c073c0a8f0475010b4150e0f06054383428150e07da0543808480f8a09330385024cc0554093304e5024cc0c2c0933006b01aa40e1607da0385803880c52022f0005008bc146c022f0433008bc147c022f0439008bc02cc022f0a11008bc0224022f02c3008bc02ec022f007d008bc273c022f0a11008bc0224022f01cf008bc0b0c022f02b3008bc11bc022f046d008bc1474022f0521008bc086c022f064b008bc2454022f0a3f008bc2714022f087b008bc0bac022f01bb008bc146c022f051f008bc02cc022f047f008bc02fc022f011701c2c05f4070b017901c2c11d4070b070b01c2c0abc070b02a501c2c0b34070b096901c2c2354070b038701c2c0bfc070b034901c2c0e140933080f01c740a96036a02a580aa80a9609ca02a5818580a96073202a581aa80a96002e076e80dac0c54036b035f00dac0e8c036b001703b7405e602fa017980b6805e60a3a01798290805e604360179823f805e6126e0179843d805e605d60179828f805e608720179828d805e6016601798480805e6095601798238805e608de01798231805e614320179810b805e6092601798176805e605b201798272805e607c6017981ee805e612ae01798493805e60d9208dc8044c1474011305210044c086c0113047f0044c24dc011301bb0044c2454011304ab0044c11c40113046f0044c118c011307f90044c2864011304930044c072c011304bb0044c127c042d0005803e800160a3a000585088001608fe0005848a800160a420005828f800160a36000582558001609520005825380016094a000582358001608c6000580028022602f2008981258022603ce0089815280226011201b58232806d613be01b58518806d610a601b5837f806d604a601b580cf806d6035e01b580da81266055e049980ca81266032e049982ff812660dbe049984e7812660dca0499821d8126605ba0499838c8126605ca0499824c8150e1052054384b6828320933051f024cc146c093300c7024cc05f4093305c7024cc22840455) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x51f0070c148401c3007d0070c147401c309150070c284401c30a3f0070c045c01c309f50070c20a401c3017d0070c05b401c3087b0070c0bac01c301bb0070c001401c304390070c02cc01c304ab0070c129401c300890070c0b0c01c301330070c0abc01c301790070c008c01c301550070c202401c306850070c0b7401c301b50070c0acc01c300e10107c0d5c041f035b0107c0d2c041f034d0107c1b14041f09270107c1b24041f05230107c19ec041f09450107c14bc12c100e1828f80386087200e182908038600fa00e184fa80386004600e180aa8038602fa00e180b680386018e00e1805f80386018600e1830b80386107e00e180708072a036b051d00dac06ec036b052100dac086c036b) (ReplayFast.packedGroup 2 0xbcc147c02f3043900bcc01f402f3051d00bcc284402f3047f00bcc148402f3047100bcc11bc02f3046b00bcc118402f3045d00bcc121402f309d700bcc11ec02f3021700bcc0ac402f3062b00bcc0adc02f302bd00bcc069402f306db00bcc07ec02f3040500bcc04cc02f3006b03b1404ce13c603488070c146c01c3))))
def a2 : List (Nat × Nat) := [(2,0x1c407f03f01c20c005182000fe041), (17,0x14107e02b81580a304e02400f803c01d80c0040008), (68,0x3880f9051828013e099), (112,0x7101fc0fc07c830014609f04802000fe041), (139,0x7101fc0fc06002bc14609f04802000fe041), (153,0x7101fc0fc05702a014609c04001fc08201c), (188,0x7102380fe07e03e81e80be05702b414609c04802000fe041), (229,0xe205041c00ae056028c12008003f81f40de05a02a0104060010), (450,0x3f01c00a304801f0082021), (673,0xbf03f81f80e0067028c10007f03b01b807c03b), (675,0x7101f40a304f826411e088), (679,0xe205f82f812807e038015c0ac054028c10007f02d00c0058008), (708,0xf907883601700a9053026412c088)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10d84fa80436113e010d82438043611c2010d836d8043605d2010d8171804360cd2010d818a80436012a03b48079c146c01e7051f0079c02cc01e704390079c10cc01e700050079c038401e701790079c02ec01e7017d0079c05b401e700c50079c02fc01e700f70079c01f401e70a110079c148401e7051d0079c240401e7086f0079c13f401e7010d0079c121c01e708e10079c0ba401e700f30099c04cc036b015500dac06d40397092700e5c2904039706c900e5c23740397051300e5c143c0397050b00e5c141c0397095300e5c140c0397095b00e5c14040397053d00e5c0204039704ff00e5c042c039706070494406d60a3e01b5821c806d60a3601b58059806d60a4201b5828e806d6095601b58252806d6061a01b581f4806d606e201b581d7806d6073601b58012806d60a4601b5833d806d60cce01b584a2825220267051f0099c10e40267051b0099c02cc0267051d0099c0fb4026703150099c0de4026703b50099c0e8c0267010b0099c02040c0d00f380bc803ce0a3e00f3821c803ce0a3600f38059803ce0a4200f38480803ce13ae00f380d0803ce056200f3806e803ce02aa00f3835f803ce0f2a00f381eb803ce12ba00f38079804ce124e013383648237201bb03ed006ec0c5401bb0379006ec0ed401bb03db006ec009401bb00dd03b5404360a36010d828f804360166010d821c804360866010d80028043601c2010d80bc804360176010d8062804360186010d807b804360a3a010d837d804361506010d8086804ce026601b581ab806d605f601b581a3806d6069601b58085806d6010206068099c05e402670a830099c047c0267016d0099c0314026700c30099c147c026704390099c146c026700b30099c1474026703e70099c20e4026708690099c185c0267004504554047e13e2035e8086c05e4021b051f0086c10e4021b051b0086c02cc021b007d0086c1484021b046f0086c11ac021b04610086c1174021b04850086c275c021b02b10086c18ac021b01a50086c1b6c021b01fb0086c10ec021b01330086c28f4021b004503b1403de000a00f78070803de02f200f7828f803de087200f7828d803de016600f7803e803de0a3a00f78508803de08fe00f78290803de095200f78253803de08e200f78237803de08da00f78230803de08be00f7810c803de139e00f784e5803de056600f7826a803de0c1600f78166803de03ea00f78414803de018a00f7807b80436090e010d84708043605d2010d80868047e023e01b580aa806d6097201b58246806d6091e01b582bf806d60fba01b58106806d6042e01b5815c806d6057a01b583b9806d606ee01b583e180dc202f30a4700bcc0c3402f3006101b84047e1422011f828e8047e08fe011f82908047e00fa011f84e58047e139e011f81598047e08da011f82378047e0432011f822f8047e08c2011f826a8047e0c16011f81668047e03ea011f807b8047e090e011f850c8047e11c2011f81748047e08ca011f80b68047e035a011f81658047e0a3e011f821c8047e122a011f82388047e08ba011f80868047e02aa011f835f8047e0cd2011f81718047e023e01798106805e60e1601798145805e6051a01798377805e6047604d2808fc05b4023f051d008fc2844023f0521008fc121c023f08e1008fc0ba4023f051f008fc10e4023f0155008fc1e54023f02db008fc1194023f017d008fc0334023f00c5008fc02fc023f051b008fc0bd4023f00b3008fc01f4023f02e7008fc12ac023f04a7008fc11c4023f046f008fc118c023f0461008fc117c023f045d008fc0ae4023f01bd008fc18bc023f0493008fc0b64023f01c9008fc085c023f074f008fc128c023f049f008fc0ac4023f06d9008fc08dc023f0235008fc137c023f02cf008fc047c02f3076b00bcc0c3402f302fd00bcc042c0efd011f80b68047e0a3e011f821c8047e02aa011f83ca8047e02fa011f80628047e0a36011f80598047e022e011f84938047e0d92011f80898047e0da2011f85228047e09ce011f818e8047e0ade011f822881e82022f016d008bc147c022f02c5008bc0fa4022f039b008bc1e7c022f067b008bc1a240ae9010d80be8043602da010d806480436018a010d828d804360866010d828f804360872010d82f48043607da010d818a8043611fa010d81bc804360746010d81c7804360216010d85208043610f2010d847d804360846010d83688043612c2010d8349804360aca010d801e8043608420a1c807bc05f401ef00c5007bc147c01ef051d007bc146c01ef0a2f007bc03dc021b03570086c0d1c021b035f0086c042c021b08090086c029c0da100f78517803de02fa00f78062803de018600f7828d803de0a3e00f78059803de120200f780c9803de0bea00f78519803de11f600f78086829ba01c300050070c01f401c30a110070c245401c305210070c147c01c3051d0070c146c01c30a3f0070c045c01c309f50070c20a401c300e1007bc047c01ef00f700bcc01ac02f3006d01864047e0a3e011f821c8047e0a36011f80598047e06ae011f81ae8047e06be011f80aa81f0a01ef051d007bc148401ef021b007bc245401ef0a11007bc28fc01ef0117007bc146c01ef051f007bc01f401ef09f5007bc20a401ef00c3007bc038401ef04a5007bc21ec01ef04a7007bc15fc01ef048d007bc1f5c01ef04a9007bc124401ef07dd007bc05e401ef047f007bc12d401ef02d7007bc05f401ef016d007bc032401ef02eb007bc001401ef0439007bc02cc01ef0901007bc03dc023f02af008fc008c023f0155008fc1a14023f0617008fc20fc023f01cb008fc2584023f053b008fc1384023f00fd008fc1f0c023f00ab008fc19ac023f07b901d0403de0a3a00f7848a803de147e00f780dd803de0a4200f7810d803de0a3600f78219803de0a3e00f7821c803de016600f7823f803de120200f78385803de0a8e00f7815b803de0e3a00f7815e803de023e00f780da803de01fe00f7807b8083e09c2020f829d82582036b031500dac1f140745) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1338243804ce08ca01338470804ce03ba0133837f804ce035e013382ea804ce15160133824a8124a021b0a950226403de06e200f781bc803de06de00f780848138a01e7007d0079c147401e70a110079c11fc01e709150079c148401e704ab0079c12a401e704a70079c129401e704630079c086c01e708010079c06ec01e7087b0079c075401e707090079c022401e7065b0079c065401e701970079c1d1401e704670079c1b9401e7084f0079c06a401e701b10079c06cc01e70743038140386000a00e1828d80386086600e1828f80386087200e180598038600fa00e18508803860a4200e1828e8038608de00e182358038601c200f380bc803ce01ee00f3805d803ce02da00f3807980436059a) (ReplayFast.packedGroup 2 0xf78237803de08da00f7828e803de0a4200f7810c803de00fa00f780fb803de0e3600f78172803de139e00f78159803de0d4a00f7828d803de0a3e00f78059803de142200f7823f803de122a00f78255803de08e200f78231803de018a00f780be803de0a8600f78175803de014e00f78106803de037a00f7807b80436021a))))
def a3 : List (Nat × Nat) := [(110,0x8803f01c00cc057028c13c09003e00c004000c), (112,0x1c407f03f01800a304802000fe041), (121,0xe203f81f80e0060028c13e091), (123,0xe205041fc0fc07002bc14609e04882000fe041), (139,0x1c40a083801580a304001f40e807003301800a204e0260120078030), (143,0x3880fc05702b014609e04e02400f802f), (188,0x1c00a304f0240082021)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1358479804d604e2013584eb804d603f601358158804d60c5601358099804d6026a01af838e806be057a01af810a806be022a01af817a806be0c1a01af811b806be046601af8140806be044e06d4808ac146c022b051f008ac20a4022b017d008ac21ec022b02eb008ac1474022b0915008ac28fc022b019f008ac0454035f030b00d7c0c0c035f0109042d4067e069a019f81aa8067e0212085a808ac146c022b051f008ac20a4022b0151008ac030c022b051d008ac06ec022b0521008ac086c022b0433008ac10e4022b00b3008ac11fc022b0915008ac28ec022b0763008ac1db4022b00d9008ac10c4022b011500cfc230c07c10135828f804d614220135843d804d605d6013580be804d60a3601358059804d60d8a01358230804d608ba0135828e804d6122a0135851f804d60c5601358158804d602a201358065804d6018e0135805f804d6018601358290804d600fa013584fa804d608660135821c804d6058a0135822f804d60566013583a6804d6046e013580cf804d606220135817b804d605f601358189804d605fe01358181804d60d5601358321804d60d3e01358333804d6026a01af8055806be0af601af807d81db2033f051b00cfc1474033f052100cfc147c033f02f500cfc0acc033f02b100cfc21ec033f02eb00cfc2454033f0a3f00cfc06ec033f043900cfc02cc033f047f00cfc1dbc033f076b00cfc204c033f02af00cfc1c2c033f054700cfc0adc033f02ed00cfc1e64033f04c100cfc0b94033f011300cfc08d4033f075f00cfc0894033f072f01a8404ce0a3601338219804ce0a3e01338059804ce0a3a01338255804ce095201338253804ce094a013381f4804ce075e013381f5804ce070e01338291804ce0d3e01338039804ce0d5601338294804ce12260133829882522021b04610086c117c021b01d90086c2974021b07bd0086c08f40e9900f7828e803de122a00f78508803de147e00f78290803de043600f78002803de0a3600f78219803de0a3e00f7821c803de016600f7803e803de100200f78070803de01ee010d82c2804360c06010d81868043600da02fa807bc038401ef046f007bc11b401ef007d007bc147401ef0521007bc086c01ef064b007bc245401ef0a11007bc28fc01ef0801007bc271401ef09cf007bc118c01ef04ab007bc122401ef046b007bc11fc01ef0471007bc178c01ef08cf007bc124c01ef02d7007bc21ec01ef02eb007bc28d401ef051b007bc147c01ef00b3007bc05f401ef0133007bc03dc021b015b0086c0434033f006d00cfc01c405f5015b84b48056e06fa015b804d80bfa0267007d0099c273c02670a110099c21ec026702eb0099c1474026701bb0099c14840267021b0099c12240267047f0099c2454026704710099c11bc0267046d0099c11ac026706310099c18ec026701f50099c1c6c026702e50099c09ec026707990099c0bb4026702170099c1d64026701cf0099c11e40cb5010d805f804360566010d843d8043605d6010d828e80436122a010d851f8043601ee010d8086804ce055e013380998056e05f6015b81aa8056e01b207708099c05f4026701510099c031c026700bf0099c146c026704330099c147c026704390099c02cc026705210099c14740267013300adc0c4402b702f700adc0c4c02b7030100adc0c2c02b702ff00adc210c02b704e500adc1aac02b7082500adc02b402b700af00adc056c033f05950340404ce0ee2013383b7804ce01b20133800b80e62021b051f0086c21ec021b02eb0086c05f4021b051b0086c02cc021b06c50086c030c021b051d0086c2454021b0a3f0086c06ec021b04390086c11fc021b09010086c1c2c021b05470086c0adc021b02ed0086c1394021b03550086c0e64021b09570086c0c2c021b00170086c2374021b00fb03af403de02fa00f78064803de0a3600f7828f803de016600f78290803de061a00f781ab803de073600f781ee803de070e00f78272803de084600f7805681ee201c3007d0070c147401c305210070c086c01c308010070c284401c3047f0070c118c01c304ab0070c122401c3046b0070c11c401c305e30070c233c01c304930070c12d401c301bb0070c245401c3051f0070c117c01c3045d0070c0a9c01c301d90070c297401c307090070c196c01c304bb0070c091c01c304790070c085401c306ef0070c18c40e490005828f8001608720005803e800160a3a000585088001608fe0005848a800160a420005828d80016000a00e18070803de01e600f7807b80436021a01338414804ce0b0a01338161804ce152a01338232804ce13be0133837f804ce12da013380ca82832021b007d0086c1474021b0a110086c11fc021b09150086c1484021b051b0086c030c021b00c50086c031c021b016d0086c05f4021b010d0099c1194026709df0099c0774026706ff0099c0abc026701950099c10ec0267013300cfc0194033f03af00cfc0e6c033f038700cfc023c106501338508804ce03ba0133848a804ce0a3a0133823f804ce08ca0133837f804ce032a01338157804ce0cb60133815c804ce0a4201338243804ce11c201338174804ce00fa013384ef804ce0a3e0133821c804ce0a36013384b7804ce108201338115804ce0a9e013380aa804ce0d7e013383ca804ce05b6013382ea804ce033e013381d5804ce106603828086c05b4021b01510086c030c021b051f0086c10e4021b051b0086c02cc021b007d0086c1474021b0a110086c11fc021b0a950086c0ea4021b010d0099c185c02670a930099c03f4026707fb0099c21a4026709430099c10ec0267026b04864043602fa010d8062804360186010d851980de201ef0005007bc038401ef00f3007bc147c01ef0439007bc01f401ef051d007bc284401ef047f007bc245401ef0521007bc146c01ef04ab007bc118c01ef0219007bc273c01ef00f70086c1614021b02c30086c2a54021b04870086c1194021b08e10086c196c021b06ff0086c06f4021b01af0086c1754021b0a8b0086c12540925) (ReplayFast.packedGroup 3 0x115816b80456146a0115848a80456147e011580dd804560866011582308045608be011583a680456033e0115838e80456057a0115808a806d6035e01b58185806d6060601b580848216a035f015100d7c2404035f0a3900d7c005c035f08dd00d7c0e84035f00fb00d7c107c035f045b00d7c03a4035f08590408404d6122a01358508804d600fa01358002804d60a3a013580dd804d6147e01358290804d6043601358467804d608fe01358231804d6095601358244804d608d601358238804d60bc601358249804d6096a0135807b804d6021a0135828d804d60a3e013584fa804d61052013580be804d602a201358065804d6018e0135843d804d609360135816b804d6146a01358230804d608ba))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x47f00cfc2454033f02b300cfc1dbc033f02af00cfc1c2c033f054700cfc0adc033f02ed00cfc1d7c033f01130260404560a3e0115843d8045605d60115828d804561052011580be80456016601158362804560a3a0115823f804560a420115810d8045608c601158255804560912011582358045608e2011582f180456119e0115824980456096a) (ReplayFast.packedGroup 1 0x33f087b00cfc0bac033f051d00cfc06ec033f051f00cfc10e4033f051b00cfc02cc033f))))
def a4 : List (Nat × Nat) := [(2,0xe203f81f80c005182000fe041), (112,0x7101fc0fd07082bc14609f), (123,0x1c407f030015e0a304f82000fe041), (134,0xfd07883841bc0da06c02b814609f04e026412c090), (138,0xe203f419c0c005702b014609f04c824010007f0308104060020), (153,0xe205f82f012e09403f81f00e005702a014608003f8180082030), (154,0x7101fc0c0056828c13e09004001fc082020), (173,0x1580a80518240082031), (207,0x38817e08e044014609f04c823c10007f0308144082030010007402200c), (215,0x2820fd07c02b014608003b01840b405601c007402200d)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4ff00c5c20940317000f00c5c0054031700750296404d60216077c808ac05f4022b0151008ac033c022b00c7008ac0314022b051b008ac10cc022b051f008ac10e4022b00b3008ac17a4022b051d008ac2404022b04ab008ac0fa4022b053b008ac0dc4022b039b008ac0e1c022b03eb008ac148c022b08fb008ac108c022b013f008ac1aac022b0663008ac230c022b0565008ac245c022b044704b04044e0042011380028044e0a3a011382908044e04320113803e8044e139e0113822f8044e08c20113826a8044e035a0113803c8044e02f20113828d8044e0a3e011382368044e08de011383058044e059a011384148044e02fa011380628044e0186011381598044e01660113837d8044e01ee011380898045605f60115817e80456021605f48089c1474022705210089c08640227007d0089c273c0227045f0089c1184022704d50089c06b4022700790089c05e4022700c50089c02fc022700c30089c11b40227046f0089c182c022701f50089c0b34022709cb0089c0acc022704890089c11ac02270a110089c11fc022704710089c178c0227051f0089c10e40227051b0089c02cc022709010089c18dc022705150089c14440227050d0089c1424022705050089c12ac022704630089c117402270113008ac0ae4022b01bd008ac124c022b08b5008ac0af4022b0773008ac0d1c022b053f008ac0c74022b0365008ac0d8c022b018b008ac206c022b04ff008ac210c022b000302964044e0186011380628044e02fa0113828e8044e0a420113810c8044e00fa011384e78044e08be011382308044e09aa011380d68044e00f20113807b8044e02f20113805f8044e08da011382378044e0c16011380fa8044e059a011384e58044e0566011382448044e0a36011382198044e0a3e011380598044e14220113823f8044e122a011382538044e08e20113822e8044e041a011383848044e0cb6011381758044e055e011383778044e0d8a011383b78044e100a011382bf8044e09220113816b8044e0fb6011380d78044e042e011381a38044e05da011380858130201ef0179007bc146c01ef051f007bc02cc01ef030d007bc0d5c01ef0371007bc28f4146d0079828d801e60a3a00798290801e60a3e0079817a801e6091200798235801e614220079823f801e608e2007982f1801e600fa0079848a801e6095600798254801e608da00798231801e608c200798153801e60ca20079811e801e610ae007983a3801e609b200798126801e6037a007982c0801e6041a0079824d808d2004305210010c0014004304890010c11ac0043051d0010c28440043047f0010c11c4004305e30010c01f4004309150010c12ac004304a90010c129c004304a50010c118c0043021b0010c06ec0043087b0010c28d4004300f70010c008400f30a0f003cc075400f30709003cc213c00f30195003cc065c00f301b1003cc06cc00f301a9003cc1b9400f30743003cc1c0c00f30273038c4008601ee0021828e8008614220021823f800860a420021810d8008608c60021825580086000a002182448008608d600218238800860bc6002184678008609260021825a80086122a0021851f8008603760021803e80086021a00218010801e600e200798186801e600d603568038c01b400e30071017d40086122a002185088008600fa00218002800860a3a002180dd80086147e00218290800860436002184678008608fe00218231800860956002182448008608d600218238800860bc60021824980086096a0021807b80086021a0021828d800860a3e002184fa80086105200218066800860196002180648008610f6002181758008608660021821c800860166002182f48008608c20021822f8008608ba0021809a80086033e0021816380086036a0021808a8008600420079817b801e605f600798180801e6060600798421801e601020079840e801e612a20079830a801e600f201138206802a20043051b0010c147c004308290010c032c004300c90010c02fc004300f70010c1474004309150010c284400430a3f0010c0014004304390010c02cc004302bb0010c0b14004301130010c0d6c0043034b0010c0d34004300810010c1a7c004307ab0010c207c004309a50010c0084039706a900e5c1a4c0397000f00e5c1dbc0397081300e5c01ec0397042900e5c15cc0f2101b58065806d6019201b58061806d60a4201b5803e806d613ea01b5828f806d6087201b5828d806d6016601b5828e806d6058a01b58186806d607d201b58192806d606ae01b581d7806d6073601b58040806d60d3e01b5800b806d6108601b583c6806d60f5601b584e1806d60b4a01b5805781b02033f013500cfc2454033f0a1100cfc01f4033f000500cfc1474033f01bb00cfc28fc033f052100cfc086c033f08cf00cfc11fc033f046300cfc12ac033f048900cfc11ac033f047100cfc178c033f049300cfc12d4033f00f700cfc0434033f051b00cfc147c033f09f500cfc20a4033f017d00cfc0544033f00cb00cfc031c033f02d700cfc21ec033f02eb00cfc28d4033f043300cfc10e4033f00b300cfc17a4033f02c500cfc04cc033f06c500cfc0454033f019f00dac0c44036b02f700dac0bec036b031300dac0c04036b02ff00dac0c0c036b007300dac1aac036b042300dac1a7c036b091300dac17440af5019f828d8067e0a3e019f84148067e0196019f80648067e018e019f828e8067e122a019f851f8067e0166019f80898067e0696019f81a68067e0692019f80408067e0d6606428089c146c0227051d0089c14840227051f0089c0bd40227087b0089c0bac022708290089c05f4022700b30089c1b14022700bf0089c030c022704630089c12ac022704890089c11ac0227047f0089c11c4022705e30089c086c022708cf0089c124c0227049b0089c12d4022702d70089c28d4022701bb0089c10cc022704390089c2454022701af0089c28ec022702d30089c067c0227071d0089c08bc022702bd0089c0b940227076d0089c044c0f05) (ReplayFast.packedGroup 3 0x2fd00d7c042c035f013500d7c02bc0981019f80e4822d20317052100c5c147403170a1100c5c11fc0317046500c5c23fc0317007d00c5c11b40317046f00c5c0864031709cf00c5c117c0317046100c5c13540317060b00c5c07d4031702cd00c5c06b40317051b00c5c147c031702f500c5c272c031702b300c5c12240317091500c5c24040317063700c5c14540317051100c5c14340317050900c5c1414031704a900c5c129c0317047100c5c118c0317045d00c5c08340317070b00c5c15fc031702af00c5c1bbc0317049100c5c12d40317049b00c5c1dbc0317023b00c5c0ac40317023500c5c16040317025900c5c1d3c031702bd00c5c04d40317053f00c5c0c740317036500c5c0d8c0317))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb30089c12ac0227046f0089c11b4022704630089c11840227045f0089c272c022704d50089c182c022701ad0089c0b34022701f50089c20a4022700bf0089c0314022700c70089c05f4022700790089c05e402270113008ac1194022b08e1008ac23fc022b02e9008ac04540317019f00c5c124c031701bd00c5c08340317018b00d7c0bac035f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x7d0089c273c022702b30089c1474022705210089c0864022700210089c0014022704890089c11ac02270a110089c11fc022704710089c178c0227051b0089c147c0227) (ReplayFast.packedGroup 0 0x227))))))
def a5 : List (Nat × Nat) := [(16,0xe203f81800a304f82000fe041), (56,0x14609c0480184082021), (60,0xe203f81fa0ee070833c17c0a3), (123,0xe205f823c11c07f03f41c00a3050027813809004001fc0c0041), (137,0x1c407f030015e0a304802000fe041), (154,0x8f01fc0c203e010007c03400e), (207,0x1fa0db05f02ec14609d)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x179007bc02ec01ef00c5007bc054401ef017d007bc03dc02e3046500b8c238402e308ff00b8c0ba402e301b300b8c082402e3020f00b8c05c4044b02cd0112c23cc113d020f847d8083e0a36020f82198083e0a3e020f80598083e1202020f85148083e004a020f84948083e061a020f81898083e09fe020f84618083e0a02020f80748083e0a06020f846e8083e0a0e020f82898083e0a1e050a80b8c031402e3015100b8c05f402e3020900b8c06cc02e300cb00b8c031c02e3051b00b8c10cc02e3051f00b8c02cc02e3007d00b8c147402e30a1100b8c11fc02e3052100b8c199c02e304eb00b8c05c4041f010b0107c04cc041f03eb0107c205c041f03cd0107c06641221020980d98082611f60209828d8082608660209828f8082601660209848080826075e020984a980826076602098521808260a1602098461808260a1e020980748082611ba051280e5c24040397063700e5c0ebc0397085f00e5c03640397002703b8406ce0a3601b38219806ce0a3e01b38059806ce120201b38437806ce09fa01b381b8806ce0a7a01b381bb806ce148601b38281806ce118601b38283806ce01d201b38072806ce0a1601b3846e806ce0a26050e807bc146c01ef051f007bc02cc01ef0439007bc10cc01ef0021007bc007401ef0179007bc02ec01ef017d007bc031401ef00c3007bc044c01ef0005007bc01f401ef051d007bc284401ef047f007bc245401ef0521007bc1bec01ef09f5007bc03dc0367002900d9c06cc039702fd00e5c0c4c039702fb00e5c22cc0397004500e5c042c03970a3d00e5c04fc039702b900e5c13040397088700e5c196c039702ed00e5c0b6c039704790463406ce0a3a01b3828d806ce036601cb81a38072e069a01cb80858072e004a04ea80d9c05f4036700c500d9c030c0367051b00d9c147c036700b300d9c06cc03970a3d051b406ce02fa01b38065806ce019201b38063806ce0a4201b38244806ce0a3601b38219806ce0a3e01b3821c806ce016601b3803e806ce0a3a01b38480806ce0c6e01b3828a806ce0a2201b38286806ce0a1201b38282806ce10de01b3827e806ce095601b38254806ce08c601b38230806ce08be01b3822e806ce0a7a01b3829f806ce06ea01b3818e806ce06ce01b38281806ce09fe01b38291806ce0d3e01b38283806ce0a5201b38285806ce0a1e01b38289806ce0b6e01b384fd806ce06c601b380c5806ce06ca01b38421806ce010201b383d5806ce103e052c80c5c07ec11e50029803e800a60a3a00298508800a608fe0029848a800a60a420029828d800a608be0029822e800a6095a0029847f800a6054600298402800a60e0200298396800a604d600298105800a60dde0708800ec0084003b0461000ec117c003b0113000ec1cec003b0521000ec0014003b0489000ec11ac003b051d000ec2844003b047f000ec11c4003b05e3000ec0bbc003b051b000ec10cc003b051f000ec10e4003b00b3000ec01f4003b0915000ec12ac003b04a9000ec118c003b045d000ec295c003b02a7000ec28c4003b0a2f000ec27d4003b00bb000ec030c003b00bf000ec0314003b00c9000ec0544003b017d000ec06cc003b0207000ec0824003b0213000ec200c003b062b000ec275c003b0029000ec062c003b0651000ec08f4003b0747000ec0b6c003b04d9000ec0934003b0749000ec1604003b0221000ec08c4003b02e5000ec0354003b001d00e5c0bec0397034d00e5c00940ccd001d8517800760a3e001d821c80076008a001d81fb800760eda001d818480076003a0300806ac146c01ab0433006ac147c01ab0439006ac0d9401ab0377006ac0d9c01ab036d006ac0dac01ab013f006ac020401ab0665006ac10bc102d00298517800a60a360029828f800a60166002980e5800a6005200d581818035605fa00d580228163a005303f70014c0d94005303670014c0db4005300170014c00a401ab00d503b54072e145e01cb828e8072e0a3601cb817d8072e068e01cb81a68072e004a01cb8088813aa036b036500dac0d9c036b036d00dac1e9c06c501b38290806ce00fa01b38508806ce091201b38235806ce0a3a01b3823f806ce08e201b382f1806ce146201b384fa806ce145e01b38153806ce14ae01b38230806ce08be01b3839d806ce0a3601b3828f806ce016601b3848a806ce095601b38254806ce08da01b38231806ce152201b380d9806d6031601b5811e806d610ae01b583a3806d609b201b58126806d6037a01b582c0806d6041a01b5824d808ca0367051d00d9c28440367047f00d9c14840367048900d9c11ac0367047100d9c178c03670a3100d9c2a440367007d00d9c0a9c03670a5700d9c24540367051f00d9c12ac0367046d00d9c118c036701af00d9c0834036702b900d9c06f4036704d900d9c124c036705ff00d9c1d1c0367029100d9c22d4036701c300d9c091c0367024300d9c1b54036702bd00d9c226c0367027100d9c133c0367036300d9c0d1c0367036500d9c0d9c036707a701b6406be094e01af8238806be08de01af8230806be05d601af82bf806be09ca01af8248806be05da01af83ed8085a03170a2f00c5c0dbc0317035500c5c0eb40615011380108044e0a42011380028044e0912011382358044e0a3a011385088044e08fe011382388044e0bc60113803e8044e122a011382558044e08de011382368044e08c60113810c8044e139e011381598044e0226018b83528062e03ee018b838d8062e05ca018b84b58062e022a018b80c5806be08ca01af80ee806be033e01af832d806be037a049280c5c146c0317043300c5c147c0317043900c5c02cc0317052100c5c2a54031700bb00c5c03140317017d00c5c062c035f097300d7c02bc035f013500d7c0ddc035f036f00d7c04fc035f010903c14062e06ae018b81b88062e07ba018b8088817d2022b0521008ac1224022b046b008ac1474022b0a11008ac11fc022b0471008ac178c022b007d008ac2454022b09ed008ac092c022b01e7008ac2a4414b9) (ReplayFast.packedGroup 3 0x4a9006ac129c01ab0463006ac118401ab045f006ac295c01ab02a7006ac27b401ab024b006ac079c01ab0115006ac1b3401ab0705006ac081c01ab0213006ac0b6c01ab0255006ac0b7401ab0651006ac1f9c01ab065b006ac1c2401ab073d006ac1d0c01ab02b7006ac11e401ab0195006ac1c9401ab0271006ac22fc01ab0829006ac030c01ab00c9006ac054401ab017d006ac035401ef00f700b8c016c02e3034d00b8c0d7402e3035500b8c04fc10b500f7828f803de087200f78406803de069a00f781a4803de0c7e034a800ec044c003b0021000ec1484003b0005000ec1224003b051b000ec10cc003b051f000ec10e4003b00b3000ec01f4003b051d000ec2844003b047f000ec007401ef))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf78286803de0a1200f78256803de11fe00f78151803de0e0200f78396803de05c200f78135803de050e00f781b1803de125e00f78422803de04e20548806ac007401ab0113006ac008401ab0521006ac001401ab0489006ac11ac01ab051d006ac284401ab047f006ac11c401ab05e3006ac01f401ab0915006ac147c01ab051b006ac12ac01ab) (ReplayFast.packedGroup 1 0x3de10de00f7827e803de0a7a00f78290803de091200f7803e803de0a3a00f78508803de08fe00f7848a803de0a3600f78480803de0c6e00f7828a803de0a22))))
def a6 : List (Nat × Nat) := [(14,0xe203f81800a304802000fe041), (20,0x7101fc0fd07c828c140090), (106,0xe203f81c20c005182000fe041), (123,0x1c409403f81fa0f9051827805e01e), (137,0xe203f81800af05182000fe041), (138,0xe203f81fa0e105f028c13c091), (197,0x1fa0f105e02b41520a3), (215,0x2fc0fe07c03dc17c0bc05d828c13c09c04001fc09e03e), (217,0x38817e0bc04781f00e0051827810007f03a010404001e), (218,0x2580cc05702b01500a304f00ec03c01d), (229,0x4401c00ce057028c06002e010007c022008)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2b8290800ae0a3a002b8254800ae094e002b8252800ae08de002b8236800ae08c6002b8230800ae08be002b822e800ae0432002b84e7800ae1396002b826a800ae074a002b8305800ae0136002b833d800ae0d12002b80fa800ae12be002b81c8800ae0a66002b8211800ae00ee002b8349800ae0cee002b83c5800ae0006052c8010c00140043001d0010c0fbc0043016d0010c0544004300cd0010c032c004300c70010c030c004304010010c12ac004303fb0010c1464004305250010c21e40043051b0010c10cc0043051f0010c10e400430a110010c2454004305e90010c14840043051d0010c28fc004300f30010c0d84004300fd0010c185c0043066b0010c0084005703ff0015c1874005705d104b040086062e002185088008610f600218175800860a3a0021848a80086147e002180dd800860956002181fd800860a32002182928008610f2002182db800860a2600218287800860a1600218283800860a06002182808008609fe00218196800860a3600218219800860a3e002180598008600fa0021823f800860bd2002182908008608da002182318008608c20021822f8008608ba00218010800ae076e002b84fa800ae1492002b8457800ae1092002b81c8800ae00e6002b8354800ae0cee002b8054800ae0f16002b8205814b2004303170010c1474004309150010c284400430a3f0010c14840043021b0010c01f40043046f0010c11b40043064b0010c2714004303e50010c0e94004300d90010c026c1495001d80a880076018e001d8002800760802001d828d800760866001d803e800760a3a001d85088007608fe001d848a800760a42001d800e80086058600218010800ae06f6002b8030800ae00b6002b818b800ae06c2002b80d9800ae08ca002b84ef800ae14b2002b81c8800ae0dfe002b81d2800ae07fe002b8157800ae032e002b8211800ae012e002b836980f520043051b0010c10cc0043051d0010c28440043047f0010c2454004301bb0010c21ec00430a3f0010c294c004302eb0010c0d84004303ff0010c193c0043006b0010c22a4004300d30010c0c5c004307e701ea4007602da001d806680076018a001d806180076000a001d8200800760956001d81fd800760a32001d82928007610f2001d828d800760866001d828f800760872001d80598007600fa001d8508800760a3a001d800e8008606f600218010800ae06c2002b850f800ae008a002b830b800ae1072002b80d9800ae12c2002b81c8800ae007e002b82e5800ae099e002b8039800ae07ca002b83ea80eda0043007d0010c147400430a110010c11fc004309150010c1484004304870010c1194004301e10010c28c40043065b0010c094c004302b90010c17fc004307510010c0b74004302bd02624007602da001d806180076000a001d8200800760956001d81fd800760a32001d82928007610f2001d828f800760872001d803e800761422001d848a800760a42001d828e800760952001d82538007608e2001d8237800760c26001d810d8007610f6001d851f8007603b2001d8529800760afe001d81b08007613ee001d816b800760c2e001d810b8007612c2001d815e81a5a000b051b0002c10cc000b051f0002c10e4000b00b30002c2844000b0005000ec0084003b001d0015c0354005700f70015c2a540057002b005d403de0a4200f78244803de08d600f7828e803de08fe00f78238803de0bc600f7848a803de0a3600f78255803de08c600f78232803de03ba00f7832d803de040e00f780de803de033e04928015c146c0057051f0015c02cc0057017d0015c0014005700210015c044c005700d50015c03dc0057001d0015c04140057051d0015c28440057007d0015c06cc005700c70015c032c005701510015c030c0057016d0015c25bc005701330015c042c00570a450015c031400570a430015c23ec005705210015c1224005704330015c11fc005702c50015c11c40057046b0015c05c40057069f0015c13ac0057002d0015c00ac041f020f0112c11ec044b02e90112c0894044f031b0113c0d74044f03490113c04fc044f06630113c230c044f06ab0113c1e0c044f044f0113c03a40af5022580628089601860225828d8089608660225828f80896087202258059808960bd20225845980896008a02258307808960f7e0225820b808960ec6022582b880896080e05648107c0014041f00210107c044c041f00d50107c03dc041f051b0107c147c041f00b30107c0074041f01050107c05c4041f007d0107c030c041f016d0107c1474041f0a110107c06cc041f096f0107c031c041f00cb0107c0544041f017d0107c04cc041f010b0107c13ac041f002b0107c00b4041f069f0107c2914041f00c50107c290c041f08fb0107c10cc041f04390107c17a4041f02c50107c0adc041f020f0112c0c6c044b035d0112c0d24044b09a50112c01cc044b06ab0112c1094044b09130112c1594044b045b02bd4083e08f2020f815b8083e02fa020f80628083e0186020f82908083e0a3e020f828e8083e0a36020f84598083e101a020f82ce8083e05b6020f81768231a041309010104c0d54041309570104c183c11b901b380ca8279202e3017d00b8c031402e308fb00b8c030c02e3051f00b8c240402e303af00b8c254c02e3034d00b8c290c02e3050b00b8c183c02e3050f00b8c23740a250105829080416091201058235804160a3a010585088041608fe01058238804160bc60105803e80416122a0105828d8041609560105823180416095a01058151804160e5a0105854b80416050e010582498041605220105854581c8a01ef017d007bc054401ef00c7007bc031401ef051b007bc147c01ef00b3007bc240401ef086f007bc13f401ef04ab007bc129401ef0371007bc14f401ef0375007bc0d9c01ef0503007bc148c01ef0507007bc142c01ef050f007bc144c01ef05b7007bc03dc020b03770082c06cc020b0a430082c04fc020b045b0082c1164020b08dd0082c14bc020b010500b8c25140f05) (ReplayFast.packedGroup 3 0x67b003bc1a2400ef02af003bc257c00ef0825003bc01dc0a6500d5828f8035606c200d5830b822c20057037b0015c05b4005700c50015c030c005704010015c12ac005703fb0015c1464005705250015c21e40057051f0015c10e400570a110015c14840057051d0015c146c005703170015c287c005704870015c2384005702e90015c186c0057002b006ac0edc01ab0095006ac009401ab05cf006ac13ac01ab0795006ac041c01ab00f904b0400ae062e002b80b6800ae0192002b8063800ae0956002b81fd800ae0a32002b8292800ae10f2002b82db800ae0a26002b8287800ae0a16002b8283800ae0a06002b8280800ae09fe002b8196800ae0a36002b8219800ae0a3e002b821c800ae00fa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4010010c12ac004303fb0010c1464004305250010c147c004304390010c146c004300b30010c01f40043051d0010c28440043047f0010c2454004305210010c12a4004304a70010c1294004300210015c00ac00ef01b3003bc0e4400ef00d5003bc121c00ef0465003bc238400ef09df003bc077400ef02e9003bc0e9400ef06ff003bc025c00ef) (ReplayFast.packedGroup 0 0x10c00140043001d0010c0fbc0043016d0010c031c004300c50010c030c0043))))
def a7 : List (Nat × Nat) := [(2,0x7101fc0c005182000fe041), (14,0x1c40a083f81f80e1060028c100041), (16,0x1c40a083f81f80c00518200082020), (123,0x3880fd0518274132091), (130,0x3880fe07e83e4146091), (217,0x1e20b7054828c132091), (260,0x2380ce05182700c205a02b013807601f)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x65821f8019612aa00658287801960a260065828d8019601720065803e8019608fe0065848a801960bd200658480801960a2e006582388019608da0065823580196107e006583fd801960f2a006581e28019608560065817480196126e006580448019614320065823d801960a72006580e2801960d920065845c801960b12006580bd801960892006581bf8019600e600a88015c11bc0057046d0015c192c005709a90015c0ef40057017f0407400761422001d843d800760a3a001d80dd800760a42001d810d800760006001d81a7800760a3e001d81e480076078e001d80aa80076087e001d84aa800760a1e001d82898007600fa001d823f80076122a001d8480800760952001d82538007608e2001d82378007603b2001d85298007613ee001d8309800760cb6001d81e2800760afe001d810b80076056e001d822b8007605ae001d815e800760b5a001d846e80076106a001d80b0820fa002b043f000ac249c002b061b046e4001614d20a5e8001c01f400070a110001c14840007051f0001c14740007051b0001c02cc000704330001c00140007001d0001c122400070003000ac20a4002b0603000ac0b34002b0317000ac23cc002b01b3000ac0e94002b009701c84000e0a420003800e8000e0912000382358000e0a3a000385088000e08fe000382388000e0bc6000382558000e000a000381fd8000e0a32000382928000e10f20003828d8000e08660003828f8000e0872000380598000e017e000380628000e018e000380648000e02a2000380018005606f6001580158005608ca001584708005614620015807b8005611fe001581748005607de0015818b8005602f2001581ff80056002a006581db80196012a006580128019609d60065808180196020e006584b08019601d2006583cd80196014a00658053801960c9a0065805581dca002b0a11000ac1484002b0489000ac11ac002b051d000ac11fc002b0471000ac178c002b0a31000ac03dc002b0179000ac0c5c002b0465000ac12ac002b03fb000ac1464002b0525000ac21e4002b05b7000ac144c002b050f000ac142c002b0507000ac140c002b0501000ac13fc002b032d000ac147c002b0439000ac01f4002b0915000ac146c002b046f000ac11b4002b0463000ac1184002b045f000ac1174002b0219000ac273c002b09cb000ac067c002b02b3000ac1354002b03a5000ac124c002b060b000ac026c002b01bd000ac07d4002b070b000ac0e44002b02af000ac108c002b0825000ac1dbc002b0693000ac01d4002b00150296400ae0006002b81bd800ae018a002b8061800ae0956002b81fd800ae0a32002b8292800ae10f2002b82db800ae0a26002b8287800ae0a16002b8283800ae0a06002b8280800ae09fe002b8196800ae0a3e002b821c800ae0a36002b8059800ae08c6002b8230800ae08be002b822e800ae06c2002b802d800ae008a002b80158019600ca006d81f7801b61162006d807a801b60206006d8363801b60eda006d82fa801b6098a006d820e801b60822006d801e814b200cb007d0032c147400cb0a110032c11fc00cb09150032c147c00cb051b0032c0a9c00cb01150032c079c00cb06cd0032c081c00cb02db0032c196c00cb02b70406400ae0a3e002b8001800ae06f6002b81b0800ae008a002b802d800ae02da002b80a8800ae018a002b8061800ae0956002b81fd800ae0a32002b8292800ae10f2002b82db800ae0a26002b8287800ae0a16002b8283800ae0a06002b8280800ae09fe002b8196800ae0a36002b8219800ae0872002b8059800ae1422002b8231800ae08c2002b822f800ae08ba002b818b800ae149e002b851c800ae1036002b8348800ae07de002b83b1800ae0eda002b8296800ae14ae002b8218800ae083e002b800f800ae0bea002b82258238a00070a110001c24540007051d0001c28fc000703610001c0084000703ef0001c01b40007051d0001c28440007047f0001c14840007021b0001c118c000704ab0001c12240007046b0001c11c4000705e30001c233c000704930001c12d4000701bb0001c05b4000700c70001c030c0007007d0001c24540007051b0001c000c005701d50015c06cc005708010015c1bcc005707090015c0e44005703b70015c25bc005701b10015c0abc005708f30015c20cc0749000380108000e07de0003828e8000e122a000385088000e147e000381b08000e10f6000381758000e08fe000382908000e0912000382358000e08e2000382f18000e146a000382558000e07f60003828c8000e0a4a0003843c8000e0b6e0003828d8000e08660003828f8000e01660003803e8000e062e0003851c8000e0056000384fa8000e149a000384578000e0006006580cc82442000703b70001c0334000700cb0001c031c000700bf0001c12ac000703fb0001c1464000705250001c21e4000705b70001c144c0007050f0001c142c000705070001c140c000705010001c13fc0007032d0001c17a40007051f0001c146c000704630001c11840007045f0001c1174000703910001c01cc000706a90001c19dc000700a90001c14b40007040d0001c000c0edd002b818b800ae0a3a002b848a800ae1422002b851f800ae0a42002b810d800ae00fa002b8237800ae08da002b8325800ae138a002b81f2800ae074a002b806c800ae01360a4c8010c147400430a110010c11fc004305210010c086c004304630010c12ac004304890010c11ac004304710010c178c004308cf0010c124c004304b50010c245400430a3f0010c06ec0043007d0010c2a3c004300e1008640076000a001d828d800760866001d828f800760872001d80598007600fa001d8508800760a42001d828e80076003a00218414800860c060021805d80086062e002180d98008607220021804b800860126002181d280086076e002184ef8008604320021840080086139a0a94800ec0014003b0a11000ec2454003b051d000ec0074004303ef0010c0084005700650015c01b40057037b0015c28fc06c1) (ReplayFast.packedGroup 3 0x155000ec2554003b050f000ec144c003b051b000ec02e4003b0901000ec0074005703bf0015c00ac00cb01610032c060c00cb07a30032c1b2400cb06c50032c107c11b9002b8001800ae00fa002b81e4800ae0a3e002b828d800ae0172002b81e3800ae02aa002b828e800ae0a42002b810d800ae1422002b843d800ae05d6002b81df800ae0056006581d38019601fa0065803680196087e006583ca8019600ca00778218801de085e00778242801de0ebe007781ca801de010a00778040801de0122078c8036c0ac400db00170036c275c07290065800180196078e006581df8019601fa006585088019610f600658175801960a3a006580dd801960a420065810d801960a3e006581e48019602aa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1d82388007608de001d803680076003a002b8161800ae14f2002b8044800ae0ff2002b832d800ae13ee002b81e2800ae0afe002b815b800ae042e002b812f800ae057a002b82ff800ae05b6002b83fd800ae02c20792800ec1484003b007d000ec000c003b034f000ec01b4003b0a11000ec21ec003b02eb000ec147c003b03c9000ec0f1c003b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1d843d800760a3a001d80dd800760a42001d810d800760006001d81a7800760a3e001d81e380076087e001d81e48007600fa001d823f80076122a001d825480076094e) (ReplayFast.packedGroup 0 0x761422))))))
def a8 : List (Nat × Nat) := [(1,0x3880fe060028c100041), (2,0x3880fc060028c13c09c04001fc080011), (10,0x1c08d5e17c07e02000fe07d03a01840ac03b), (14,0x1c407f03f01800a304f8270100011), (16,0x3880fe07e838414609f), (54,0x7883001760a3020007402200d)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2a70055c000c015703050055c01dc015703690055c0d3c015705210055c12240157046b0055c147401570a110055c11fc015704710055c178c015709150055c12ac015704630055c11840157045f0055c1364015704930055c0a44015706d50055c09c4015703950055c025c015702190055c273c01570a910055c13540157023d03a34025e106e03a6804ac1484012b0489004ac11ac012b051d004ac11fc012b0471004ac178c012b0915004ac146c012b04ab004ac118c012b065b004ac081c012b01bd004ac266409250089828d802260006008981e4802261422008980028022614ae008981e280226027e0089821b8022600fa008981538022600ee008981b480226006600898534802260a3e008981a780226008a0089821e802260a42008982448022608d60089828e8022608fe00898238802260bc600898480802260c6e0089828a802260a22008982a0802260a0e00898281802260a020089827f8022612aa00898287802260a260089805c8022606460089848a802260956008982528022608c60089822e80226056e0089823c8022615020089852d802260ffe008984418022600ae00898249802260bea008983e08022605ba0089843580226077a0089822d8022610b20089811e80226102e008982458022614ba008981dc80226038a0089811081cba00ef0521003bc001400ef0489003bc11ac00ef051d003bc284400ef047f003bc11c400ef05e3003bc240400ef0637003bc145400ef0511003bc000c00ef0541003bc141c00ef0503003bc140400ef04ff003bc0f2400ef007d003bc245400ef051f003bc146c00ef04ab003bc129c00ef0463003bc086c00ef01bb003bc21ec00ef0021003bc28d400ef02eb003bc15fc00ef03bf003bc0f1400ef04b5003bc007400ef0929003bc075400ef0801003bc196c00ef084f003bc1c2400ef04bb003bc0e9c00ef0479003bc06a400ef0197003bc085400ef03bd003bc0ee400ef08c7003bc042400ef085b003bc035c00ef00ef003bc0b6c00ef017f03c740076077e001d828f80076069e001d821e8007612aa001d8287800760a26001d828d800760172001d8290800761202001d80368007614f2001d800e801de083e00778462801de00920077807a801de0d8a007780ba81db2003b051f000ec10f4003b051b000ec02e4003b0063000ec2314003b045b000e4018e0d8e006380ba81b12003b0437000ec03ec003b00e9000ec1d7c003b014904614001612020005831b800160a2a00058288800160006000582a0800160a0e00058281800160a020005827f800160a3e0005828d8001607920005805c800160a3a000585088001608fe0005848a800160a420005800280076090e001d82328007611c2001d851f8007605d2001d81b480076003a006381df8018e021600638031801de1252007780ee801de0dfe00778015801de032e0077850c801de0772007781e2801de01de08f68031c000c00c7051d0031c245400c70a110031c001400c70a3f0031c0da400c703c90031c007400c703bf0031c042c00c705210031c121c00c708e10031c0ba400c7051f0031c0f1c00c701550031c255400c7050f0031c144c00c7051b0031c02e400c7007d0031c240400c70063003bc00cc00ef004f003bc005400ef0163003bc060c00ef077f003bc029c0981004f828f8013e0a36004f805c8013e007e004f82fe8013e02ee06d08019c0acc006700250019c273c074d002b8232800ae0a42002b8243800ae0a3a002b823f800ae122a002b828d800ae0956002b8231800ae0cb6002b8103800ae037a002b8249800ae0392002b854581d42003b0003000ec1474003b0915000ec2844003b0005000ec28fc003b0369000ec1484003b0487000ec2384003b02e9000ec1194003b051f000ec0f24003b03c7000ec0554003b0901000ec18dc003b0515000ec1444003b0541000ec141c003b0503000ec1404003b04ff000ec146c003b00b9000ec01f4003b047f000ec28c4003b01e1000ec2964003b0253000ec196c003b06ff000ec0f14003b05ff000ec1d44003b02b9000ec10dc003b013f000ec0b74003b02bd000ec165c003b08f7000ec2174003b0a6b000ec034c003b0033000ec0ee4003b01970494400160a3e0005800180016078e0005821f8001612020005831b800160a2a00058288800160a8200058283800160a06000582808001609fe000584aa800160a1e000582898001607920005803e800160a3a000585088001608fe0005848a800160bd200058290800160a36000581a780016003a000581b480016000a002b854e800ae1252002b80f3800ae0366002b81bf800ae086a002b80158013e00ee004f823a8013e08ee004f82428013e0cb6004f837f8013e072a004f81058013e032e004f82118013e0772004f80428013e078a004f822b8013e102a004f82b48013e02de004f802781fea010b02ab0396401de12020077831b801de0a2a00778288801de0006007782a0801de0a0e00778281801de0a020077827f801de07920077800e801de000a00778494801de1422007781a7801de153a007780f3801de06d20077828e801de08fe0077848a801de0a3600778032801de078a007780c2801de040e007783f3801de0cb6007781dc801de08ce08768032c284400cb01e70032c01f400cb09150032c147400cb051b0032c0aac00cb0a970546400ae0a3e002b8022800ae02aa002b828d800ae0172002b828e800ae08fe002b848a800ae1202002b82fb800ae0d86002b854d800ae11ba002b8233800ae0d96002b8420800ae0572065a800ec147c003b0003000ec0f24003b03c7000ec0554003b0901000ec18dc003b0515000ec1444003b0541000ec141c003b0503000ec1404003b04ff000ec146c003b00b9000ec01f4003b051d000ec2844003b047f000ec1484003b021b000ec06ec003b087b000ec0bac003b001d0015c24a4005701d50015c06cc005700f30015c0224005709190015c21c4005707e70015c0f14005701810015c20540771) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x34f000ec01dc003b0369000ec0114003b043d000ec1484003b0005000ec1224003b046b000ec1474003b0a11000ec11fc003b0471000ec178c003b0955000ec143c003b0513000ec146c003b03c9000ec02e4003b007d000ec2404003b0517000ec0c14003b0a69000ec01b4003b0033000ec0224003b03bf000ec1bec003b010b000ec04d4003b0029000ec195c003b0057000ec0f14003b00fb000ec296c003b013f000ec0074015705390055c10c40157003f0055c039411f10089803e8022600060089803b8022606d2008981828022600660089829080226069e008980368022614d20089800280226091200898235802260a3a008985088022608fe00898238802260bc60089848a8022608de0089823080226054e00898044802ae08f600ab80558034e092200d380de8034e0fb600d383aa8034e055e00d3806a8034e152200d3810b8034e01a600d7814a8035e02e600d783a38035e05a60784806ac0c1401ab034f006ac0bbc01ab0521006ac147c01ab051d006ac118401ab045d006ac086401ab0213006ac025c01ab0803006ac0e5401ab062b04eb4034e00fa00d380028034e054e00d385088034e14ae00d3803b8034e0a4200d382448034e08d600d3828e8034e08fe00d382388034e0bc600d3828f8034e0a3600d380018034e079200d3805c8034e122a00d382378034e08da00d381068034e152200d3810b8034e035e00d3814a8034e077a00d3811e81d1a0157007d0055c00140157) (ReplayFast.packedGroup 0 0x3b051f000ec000c003b))))
def a9 : List (Nat × Nat) := [(2,0x3880fe07e0300146080), (14,0x7101fc0c00518270120080), (21,0x3880d4051828013a099), (25,0xe203c41800a3020007c02200f), (39,0x7101fc09e04001fc0f405e02b808003e00e), (49,0x27010007f03b01840b603e01d808003a014), (50,0x3880fe07e03e41c20bc0518278138091), (59,0x7101fc0c0051827c138080), (66,0x3e41ec0f407883841b00b8), (74,0xe204001fa0e10518280132094), (75,0x1c406002b8146040016807c03a011), (106,0x7101fa0f1070830017e0a304e024008001f)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x51f0044c02cc011304390044c10cc011300210044c28bc01130a570044c000c0113018f0044c0c4c0113035d0044c2424011300450044c12ac011303f90044c149c011305250044c21e4011305b70044c28e4011305130044c143c0113050b0044c141c011300650044c11ec011302e90044c0bcc011300950044c178c011309150044c118c01130a910044c0224012301bd0048c070c012304d90048c124c012307470048c0a44012302d30048c091c0123023d0048c226c012303e10048c2564012307c10048c052c11790089828e8022614220089823f802260a420089800e802260912008982358022608e2008982f1802260042008985488022600fa0089828d802260a3e008980598022608720089821980226145e0089852b802260626008981ae8022600060089848480226008a008982558022607f200898293802260a4a0089843c802260b6e0089851c802260a2600898287802260a16008982838022600ca0089823d8022605e60089848a80226094e008982378022608da008982308022608be008983aa80226041a00898157802260afe00898248802260fb60089810b80226052a008983a38022605a60089811e802260f9a0089826a80226139e09f48032c118400cb045d0032c0adc00cb04790032c1d8c00cb07ff0032c030c00cb062b0032c02f400cb09d70032c026c12b5001d8001800761422001d822f800761076001d800e8019614b200658002801960792006581e380196030e03be800ec000c003b045f000ec20ec003b02f3000ec1474003b0a11000ec11fc003b0915000ec146c003b001d0032c0f2400cb03c70032c061c00cb03bf0032c294c00cb00890032c0194012301e70048c11d4012304770048c196c0123020b0396402260a3e008980018022608be0089841d80226003a008981a7802261422008981e480226078e008980c380226077e008985298022606d20089802280226087e0089845b8022605e60089803e802260a4200898182802260146008980488022614d2008980198022600da00898044802ae047a00ab8121802ae077a00ab81dd802ae022200ab80808195a003b02f3000ec1474003b0a11000ec11fc003b0915000ec146c003b0005000ec294c003b001d0055c0194015701e70055c11d4015704770055c196c0157020b0396400761422001d80028007614a6001d81798007600fa001d82908007608c2001d822f8007608ba001d8051800760122001d804480076047a001d812180076003a00ab826a802ae0c5600ab80c4802ae139e00ab84eb802ae06c200ab81db802ae13ea08728048c01f40123051d0048c28440123047f0048c24540123051b0048c117c0123045d0048c11d4012304770048c1cb4012307010048c082c0123026b0048c09a4012306ef03aa40226142200898529802260a3a0089823f80226122a00898290802261432008985308022615220089854581d1a003b035f000ec1484003b0461000ec117c003b045d000ec08f4003b0243000ec1354003b062b000ec273c003b09d7000ec27c40769000584568001607da000580c8810020007007d0001c147400070a110001c11fc000709150001c14840007051f0001c146c000709010001c12ac000704710001c11ac000704630001c000c000b09550002c0f24000b050f0002c02e4000b05130002c0014003b0489000ec178c003b001d0044c1194011308e10044c28fc011300f70044c28c40113002b0044c23fc011302e90044c0da4011303050044c0efc011302c30044c0f14011300330044c042c011304370044c0224012304930048c0244015701770055c06040157077d0055c230c0157004d0055c03a411890091828d80246027e0091821b8024602160091828f80246017200918290802460d8a0091826080246118a009180578024601d20091809a80246029608c28044c000c011303c90044c1474011309150044c28440113001d0044c28fc011303690044c1484011300050044c12240113046b0044c11fc011304710044c178c0113002b0044c0b0c0113007d0044c03dc011303050044c00cc01130a310044c0efc0113010b0044c146c011304650044c23fc011303c50044c04fc011300550044c093c011301c90044c067c0113074f0044c0864011302070044c0ac4011303a70044c1c2c011300770044c0abc0edd0055828f801560a360055805c801560a420055802a8022602e6008983be80226015e04c0803bc0b3400ef0091003bc23cc0729001d829080076000a001d82448007608d6001d828e800761422001d823f8007608e2001d82f1800760006001d84aa800760a1e001d8289800760792001d803e80076122a001d828d80076069e001d803b8007606d2001d800e80226020a008980d980226078a0089843880226011200ab81df802ae015600d3823d8034e05d200d3802e8034e037a00d3832d8034e0336070a802ec017401a7051f0069c011401a7051b0069c240401a705170069c12ac01a704630069c22ec01a704930069c230c01a702d90069c03a401a700e5046e402ae000600ab803b802ae06d200ab81e4802ae011200ab81df802ae021600ab81a7802ae00ba00ab828d802ae000a00ab800e802ae020a00ab81e2802ae027e00ab84aa802ae0a1e00ab8289802ae0a3e00ab805c802ae00fa00ab8290802ae120200ab815b802ae08f200ab854f802ae00c600ab8260802ae05da00ab8463802ae05b600ab8444802ae01d200ab8072823720113051b0044c00140113001d0044c04140113051d0044c28440113007d0044c06cc011308710044c000c0113037f0044c0f14011300770044c0da4011305210044c12240113047f0044c24540113051f0044c12ac011304a70044c1294011304630044c0a9c011301150044c079c0113024b0044c1b34011300950044c0864011302070044c084c01130a5d0044c1364011304790044c0e9c011307e70044c1c940113025b0044c0ee4011306e50044c09c4011303bd0044c049c011303950044c00c411a1) (ReplayFast.packedGroup 3 0x57f0048c1244012307db0048c085c012302950048c1d1c012302d30048c08f4012307cd0048c1354012309cf04fa40226003a0089801080226145e008980018022614220089852b8022612120089828d8022608660089828f802260872008980598022600fa0089828e8022608fe00898290802260956008980c7802260626008981fc8022606ba0089829380226008a008982928022610f2008982db802260a260089851c802260a1e00898285802260a0e008980328022601120091810c80246040e009184a98024613ea009183aa80246004a0091805e80246055e0091805f81dba011304710044c11ac0113051d0044c28440113047f0044c14840113001d0044c12240113007d0044c146c0113))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4330048c28bc012300890048c0c5c012303610048c000c01230a570048c2424012300450048c12ac012303fb0048c1464012305250048c21e4012305b70048c28e4012305130048c143c0123050b0048c141c012300650048c11ec012302f30048c2454012304a70048c11bc0123046d0048c11840123045f0048c1d540123020d0048c0abc0123) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x51d0048c28440123047f0048c14840123001d0048c12240123046b0048c11c4012305e30048c008401230a910048c01f40123051b0048c147c012300b30048c10e40123) (ReplayFast.packedGroup 0 0x123))))))
def a10 : List (Nat × Nat) := [(1,0x1c407f0300146080), (2,0x1fc0fc070028c102041), (14,0x1c407f03f01800a3), (42,0x1c408882000fe07602f008003e00e), (46,0x6af0e203581a80a304001fc0f207403080e003e01d), (50,0x17e01fa0f107083001760a304e025412004101f00f007002000e806802200c), (59,0xfd07883001780a302000c405e011), (68,0x1c407f03841800a304e02400fe041), (72,0x3880fe070830017c0a304e0258120041)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4610014c117c0053045d0014c0d1c0053053f0014c0c74005302fd0014c0d9c005303650014c0d8c005304ff0014c005c005300810014c01cc005307e30014c021c0053008d0014c19dc005306b10014c1aa40a59001d8001800761422001d828e8007608fe001d82f5800761096001d803e800760a42001d8241800760b62001d80ef8007603ca001d80eb800760052001d8156800761262001d800e800c60c8a003184bb800c60062006581b08019610e603b68018c01f40063051d0018c28440063047f0018c000c0063084b0018c00a4006302ad0018c19140063001d0018c1484006304830018c17ac006309310018c16c4006301e90018c077c006301e50018c075c006302c30018c2a0c0063011f0018c061c006303570018c0c34006303710018c20dc073500298290800a6000600298508800a60a3a0029823f800a60bd600298425800a600fa00298241800a60b62002980ef800a603ae00298530800a6092200298247800a6094e00298252800a608d6002983eb800a60afe00298263800a603820866800ec000c003b0a11000ec1474003b047f000ec17ac003b084b000ec01f4003b0521000ec120c003b05b1000ec077c003b01e5000ec075c003b02ad000ec24c4003b0645000ec087c003b02cd000ec0074005303610014c21cc076d001d803e800760a3a001d85088007608fe001d8001800761096001d8156800760c8a001d8290800760906001d82f5800761262001d82d88007603be001d80eb8007614c2001d816c8007603d2001d80f2800760586001d854180076023e001d800e800a6005200318012800c605f60031853e80c32005302d90014c00740053051f0014c05540053051b0014c02e4005300030014c01f4005305eb0014c1484005304830014c212c0053051d0014c28440053047f0014c0ab40053021f0014c0804005302cd0014c1914005309310014c12440053048f0014c16c4005301e90014c077c005301d70014c0b0c005309150014c2404005300210014c29c400530a6f0014c0bac005300a50014c0284005303490014c0d2c0053072b0014c0b840b4d002180878013a003b051f000ec146c003b00b9000ec000c003b007d000ec17ac003b0521000ec120c003b084b000ec1474003b0a11000ec11fc003b02ad000ec087c003b0201000ec0b34003b0645000ec16c4003b01e9000ec0794003b01d7000ec21bc003b04fd000ec12ac003b053d000ec0dd4003b0371000ec0bf4003b0365000ec0d8c003b0503000ec148c003b093b000ec141c003b0939000ec142c003b051302874000e0a3a000385088000e08fe000382908000e08e2000382358000e0006001d800e800860912002182f18008600ca002181e480086004200298232800a614620029847f800a6077e002980c680f12004300650010c0f24004305210010c0074004304890010c11ac0043051d0010c28440043047f0010c11c4004305e30010c000c004300210014c0efc0053018d0014c0f1400530a350014c0414005306fb00144008600ca0021829080086003a002182448008608d60021828e8008614220021823f8008608e2002182f1800860006002181798008600fa0021848a800860a3e0021828d8008609560021825380086094a002182318008614ae00218010800c6078a003181b4800c6086e0031803c800c603660031808a800c603ce00318125800c606fe0031810c800c6040e00318109800c6012a0031852e800c6074e003183f3800c608f200318328800c6077200318372800c60e4a003181de800c6024e00318138800c60062009b846880e5200f30065003cc007400f30021003cc0da400f3034f003cc148400f30489003cc11ac00f3051d003cc284400f3047f003cc11c400f305e3003cc000c00f302f3003cc01f400f30915003cc118400f3045d003cc0c1400f300d5003cc2a4400f30079004dc025c01370395004dc275c0137062b004dc09540137024303a3401e600420079803e801e608c20079822f801e6139e0079826a801e6035a00788032c148400cb001d0032c122400cb046b0032c147400cb0a110032c11fc00cb04710032c178c00cb00030032c019401370465004dc28c4013708ff0048401960a420065800e80196091200658235801960a3a006585088019608fe00658238801960bc6006580018019600ca009b80488026e146a009b80828026e0df600288048c24740123088501f7401960a420065800e80196091200658235801960a3a006585088019608fe00658238801960bc6006580018019605e60065803e80196122a0065828d8019609560065825480196094e006582528019608c60065852b801960042006584848019600ca009180d980246022a009180f38024604960091810c80246040e0091852e802460fce00918328802460dca009183a180246100e0091804480246031e009181b0802460722009181db80246074a0091802d819020113035d0044c0e34011303b30044c0e840113005b032040196003a006580108019605de0065803e801960a420065828f801960a3a006582308019608ba006580448019606c2006580328024604320091810980246076e009184fa80246100600918439802460c5609d68032c284400cb001d0032c000c00cb02f30032c148400cb007d0032c146c00cb051f0032c02cc00cb04390032c10cc00cb00210032c28bc00cb00890032c0c5c00cb03610032c295c00cb09090032c011400cb04ab0032c0fec00cb05190032c149400cb08790032c16dc00cb0a390032c144c00cb050f0032c142c00cb05070032c0194012300950048c0ffc012302df0048c12240123046b0048c14740123047f0048c11c4012305e30048c2454012304630048c11840123045f0048c2a4401230091004dc06f4013701c3004dc136401370493004dc1d1c01370291004dc091c0137023d004dc1b5401370661004dc226c013704d5004dc255c01370271004dc225c01370959004dc273c01370027004dc056c0137095b004dc17cc076d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3180eb800c6058600318480800c60c6e0031828a800c60a2200318286800c608de00318230800c6075e003184a9800c6076600318190800c60a96003181c9800c6021600318285800c6027e00318281800c6002e00318287800c60a0200318289800c609fe00318536800c605da00318056800c6042e003182c8800c60fb600318248801720053051b0014c00740053007d0014c000c0053051d0014c28440053047f0014c1ff4005302a90014c251c005302010014c21c4005301fd0014c0b34005306ad0014c17ac0053084b0014c1484005304830014c16c4005301df0014c0794005301d70014c147c005309010014c18dc005305150014c14440053050d0014c1424005305050014c118c0053) (ReplayFast.packedGroup 2 0x31828f800c60a360031805c800c6005200318022800c6087a0031800e800c600fa00318001800c60a3a00318508800c608fe003183fe800c60552003184a3800c6040200318438800c603fa00318166800c60d5a00318290800c6090600318235800c608e2003182f1800c60bd600318425800c60b62003180f4800c603be))))
def a11 : List (Nat × Nat) := [(1,0xe203f81800a3), (14,0xe203f81f80a3), (16,0x3880fe04f02000fe07a02b808003e00e), (20,0x1c407f028c07c01e), (24,0xe203f814608003f80b803a011), (68,0x1c408003e01e20d005702b01500a304e01e008201f), (72,0x1fc0f8070028c102041)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1bf0018c06f4006304db0018c1be4006302e50018c1cac006302e10018c0bb4006309ad0018c147c0063051b0018c12a4006304a70018c11840063045f0018c0074006300310046c07ac011b084b0046c1af4011b008d0050c09fc0143073b0050c1d2c014304cb0050c0254014307570050c09bc014300a10051c0d64014702fb0051c0d7c0147034d0051c0d2c014703510051c17040147012f0051c038c0ef500a1801880286109600a18290802860a3a00a1800180286043a00a1848a80286053e00a1824080286050a00a184d6802860e5600a1823180286095600a1826d802860c6600a18149802860e5a00a182578028611ce00a1824980286037a00a1824e80286003a00a180f5802860df200a1835e8028604fe00a180df8028608c200a1822f80286011a00a1839d80286094e00a18254802860e9600a1828d80286099600a1804a802860eae00a1816380286059a00a181728028605c200a181748028605da00a1828f80286087a00a185018028600ae00a1804d80286061e00a1818080286025e05aa804dc147c0137051b004dc02dc01370915004dc147401370481004dc000c0137029f004dc0a140137072b004dc26b401370463004dc12ac013704db004dc14840137021d004dc18cc01370293004dc1cb4013704af004dc239c01370493004dc06f40137049d004dc0074013701eb004dc1be40137084b004dc1af40137027f004dc06fc01370461004dc117c0137073b004dc129c013704a9004dc1d2c013704cb004dc02540137026f004dc1d5c013702c7004dc0b0c0137009b0050c20dc014303350050c2604130d009b81998026e072e009b8005825fa012b04a7004ac1294012b045f004ac1174012b06e3004ac1b9c012b0239004ac12cc012b04dd004ac08cc012b02230397402360062008d8425802360d7a008d816680236003a008d80f5802360586008d80018023611ce008d828e8023608c6008d8255802360902008d848a80236053e008d8142802360e5a008d8257802360a42008d810e802360c66008d8149802360926008d80df80236037a008d826d802360df2008d8172802360e56008d81708023605d2008d817680236135a008d828f8023604ea008d83f48023603e2008d804380236087e008d804580236010e008d828f802360a36008d802b80236016e008d82d580236025e008d803e80c02011709ff019f4021e14020344803ec0ccc00fb037d003ec002412fd005781b98015e06f2005781b28015e025e05aa8018c0074006302c30018c000c006308e70018c1474006304630018c12ac006304810018c24540063029f0018c0a140063072d0018c12bc006305210018c0874006306330018c0a4c006304930018c06fc006301bd0018c0ba4006302ed0018c136c006309ad0018c147c006306fd0018c06e4006307470018c0b6c006300290018c0cdc006303c70018c0da40063034f0018c10fc006307950018c106c006301610406400a60a3e0029828d800a601660029821c800a608660029805d800a60186002980b6800a60f2a002981a2800a606f20029832480d7a003b051d000ec1204003b0915000ec000c003b029f000ec0a14003b072d000ec12bc003b0521000ec118c003b04ab000ec0874003b0633000ec0a4c003b04db000ec26b4003b07bb000ec1c4c003b0229038f4000e0a420003828f8000e0a3a0003828d8000e14220003823f8000e00fa00038001800760906001d82f5800761096001d82d88007603ca001d80ef8007603d2001d800e800a60ffa00298154800a60d5a002980fe800a6128e0029802b800a6017200298018800a600520087802e8021e00ca0087803c8021e106e008781ae8021e031a0356803cc0c3400f3018d0189401960736006580c680e8200bb03af002ec06340765005780018015e00fa0057828e8015e14220057823f8015e003a005783fe8015e03fa005781668015e0d5a005782f58015e1096005782908015e0906005782d88015e03be005780f28015e03ae005781b08015e10e603b68018c00740063007d0018c000c0063051d0018c28440063047f0018c1ff4006302a90018c251c006301fd0018c0804006302cd0018c1ab4006305eb0018c212c006305210018c120c006305b10018c07a4006301df0018c0794006302c30018c147c0063051b0018c02e4006300290018c00c400af02fb002bc0d3400af035d002bc0d2400af0357002bc0d2c00af0025002bc04fc00af06af002bc020400af0643002bc02bc00af008b009a400c60a3e0031828d800c6017200318014800c600fa00318001800c6003a00318154800c609da0031827d800c609f20031828e800c614220031823f800c60ffa003184a3800c6040200318438800c603fa00318290800c60906003182f5800c61096003182d8800c603ae003180ef800c608d600318238800c60bc600318548800c60d5a003180f4800c603ca0031848a800c60bd200318480800c60a2e00318237800c608da00318230800c6087a00318022800c60062005784948015e0606005781868015e0626005781808015e05fe0057827f8015e0216005782118015e0102005780398015e0a02005782a68015e0aa2005782818015e09ee005782ab8015e0a0e0057827a8015e0ab6005782858015e09e2005782af8015e0a1e005782b08015e09de005782898015e0aba005782798015e0ab2005782aa8015e0aa6005780748015e01ca005782a28015e0a720057824881f6a0063051f0018c146c006300b90018c00a4006300450018c00740063007d0018c000c0063051d0018c28440063047f0018c1ff4006302a90018c251c006302010018c21c4006301fd0018c0b34006306ad0018c17ac0063084b0018c1484006304830018c16c4006301e90018c0b0c006302c50018c00c400af0025002bc20dc00af039b002bc0e7c00af037d002bc0e8400af0135002bc01cc00af013f002bc015c00bb008b002ec05dc00bb059f002ec177c00bb0913002ec183c00bb06a7002ec1b140bc9) (ReplayFast.packedGroup 4 0xaf008d002bc000c00af0521002bc147400af021d002bc0a7c00af0285002bc120400af0463002bc12ac00af04db002bc1be400af0277002bc09d400af051f002bc10e400af0915002bc1cb400af0479002bc18cc00af0215002bc084400af0031002bc214400af02b1002bc239c00af04af002bc0a4c00af0493002bc06fc00af02e5002bc1cac00af02e1002bc0ba400af02ed002bc26b400af051b002bc118400af045f002bc117400af04d5002bc1b6400af08f1002bc095c00af02cd002bc1d4400af0747002bc20a400af00570050c0b0c014302d30050c02fc0143013d0050c1ddc014303df0050c0c3c0143002703b5402360006008d8290802360a3a008d810e80236053e008d8142802360902008d8231802360956008d826d802360df2008d813b8023604ea008d848a802360e5a008d823c802360a3e008d831980236042a008d8108802360062008d8428802360562008d847380236095e008d8149802360926008d80de8023605ca008d83958023605c2008d84d6802360a36008d844c80236114e008d80d08023603de008d81668023609ba008d84148023605a6008d809e802360eee008d819f8023607be008d8187802360712008d80048023600de06108018c000c006308e70018c118c006304ab0018c1474006304810018c24540063029f0018c0a140063072d0018c12bc006305210018c0874006306330018c0a4c006304930018c12740063))
def a12 : List (Nat × Nat) := [(1,0x7101fc0a3), (14,0x3880f9070828c14009c), (20,0x1c407e030014609e04e026010007a03a0170082020), (24,0x3880f9070828c138080), (43,0x1c407c83841800af0518240100041), (46,0x3e01c00ae05182040fe02e), (50,0x3e01c00ac05182040fe02c), (60,0x3e01c00a304802040fe010), (62,0x7101580a8051827813809801f00b0040011), (67,0x7101f80ac054028c13c09c04c02400f8020), (69,0x7101e00ac054028c13c09c04c02400e0020), (74,0x2000fc07803a41c20de06d03601a80cf06303041500a304c024011c04e), (77,0x3880f9070830415c0a304e007c03a011)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x358051800d604ce0035806b800d6040a00358077800d605ca0035814c800d604ee0035810b800d609620035815e800d60e1a00358070800d601720035801a802f6067e00bd806d80cf2006b00bd001ac1484006b0485001ac147c006b0439001ac11bc006b046b001ac00d401a702b10069c00dc01a706dd0069c0b8c01a7090f0069c03c401a703cf0069c0f2c01a705ed01c0402f607e600bd806d80f82006b00e5001ac2194006b0035005ec267c06b100b98437802e600d600b9828d802e60a3e00b98414802e602da00b9809e802e6019e00b9805f802e6018600b98290802e6090a00b98219802e6087200b98059802e6095600b9805e802e608aa00b980ac802e60a4600b9805c8034e067e00d381988034e0c0a0342805cc21bc0173006b005cc123c0173048d005cc10cc0173046f005cc11ac017300d3005cc02e401e7003b0079c0ac401e7094f0079c1b7401e708790079c0b8c01e707750295403be094e00ef8252803be0a4200ef8453803be03de00ef8374803be059a00ef8242803be058200ef828d803be086600ef828f803be087200ef828e803be000600ef810e803be122a00ef8237803be08da00ef822f803be0c5a00ef8393803be056600ef80d5803be05da00ef8258803be0e1a00ef806c803be01c200ef8074803be08ae00ef83cb803be05c600ef83f0803be056200ef8409803be01ca03388074c0fcc01d300db048d403960ede00e5840980396001203808070c0d1401c303f50070c0e3c01c303d30070c1b3c07f900d982378036608d600d983b5803660ee200d981588036600ae00d98046803660dba00d9822b8036605c60796806bc148401af051d006bc000c01af021d006bc11c401af046f006bc11b401af00d5006bc18b401af029b006bc0a6401af020d006bc0734042d00d58290803560a3a00d5800180356043a00d582388035608de00d582368035603a200d580e780356041a00d5814b8085a014705210051c000c014702a10051c229c014702630051c14740147021d0051c147c0147051b0051c028c01ab0205006ac080c01ab04bb006ac1bcc01ab0215006ac07b40e4d00a384378028e00d600a382468028e0a4200a382428028e000600a381508028e04c600a380188028e122a00a382388028e08d600a3825b8028e014600d58169803560e0e00d5824a80356092e047a8035c01bc00d7006b04a64028e0a3600a3828f8028e0a4200a384538028e059a00a384148028e02da00a380a88028e027a00a3805f8028e018600a382538028e094a00a380f78028e0dd200a3822e8028e08be00a383718028e090a00a382198028e087200a380598028e0a3a00a380018028e043a00a382388028e08de00a382368028e014600d5817280356053600d5814c80356041a00d5810b80356057200d5815e8035601a600d5819f80356066200d5830280d0a01a7046f0069c11ac01a700b90069c0ac401a706dd0069c0b8c01a707750069c0d6401a703890069c00240f8d00bd821c802f609ae00bd805e8034e0eea00d383cb8034e08ae03f2805ec0b24017b086f005ec0b14017b02e3005ec114c017b07e1005ec0ac4017b07cd005ec1dac017b0409005ec104c017b07e5005ec02e4017b0319005ec2534017b081b02b5402e610ca00b9832380d22015703450055c0d7c015703d30055c106c0f6d00a382908028e090a00a3828d8028e086600a3828f8028e087200a3828e8028e000600a3810e8028e122a00a382538028e08de00a382368028e08d600a3822f8028e0c5a00a381598028e035600a383b58028e0ee200a382588028e056200a383878028e0dba00a381718028e00ae00a380468028e08ae00a383cb8028e05da00a383938028e05d600a3840b8028e067200a3800480e02011b03430046c00240719005781a28015e0012038e8018c14840063051d0018c000c0063021d0018c12040063029f0018c00c400af00570046c212c09850057828e8015e09020057848a8015e00060057814f8015e050a005783968015e08f20057828f8015e0a42005782318015e09560057810e8015e0c660057810a8015e0422005780188015e10a2005784738015e095e005781498015e0926005780df8015e037a0057826d8015e0df2005781728015e0e56005781708015e05d2005781768015e135a0057816f8015e00ae008d81e380236087e008d80468028e0eb600a380f18028e033a00a381dd8028e09ba00a3832e8028e072a00a380988028e05a600a383e880f02011b03c70046c0b94011b02e10046c0284011b03050046c0b4c011b027d0046c0f04011b04e90046c1f44011b03950046c04b4011b01a101dd4015e0062005782908015e0a3a005780018015e043a0057814f8015e050a005782408015e08c6005782558015e09b60057837c8015e122a005783968015e095e005783198015e0526005784d68015e05be005782548015e094e0057802b80236011a00a383ad8028e03c600a3826e8028e0cba00a3811f81d2a011b00570046c1474011b04810046c2454011b00030046c0a7c011b02850046c1cb4011b04790046c147c011b05210046c118c011b04ab0046c0874011b06330046c0854011b02110046c00c4011b08510046c0ac4011b08e70046c12bc011b02930046c124c011b01bf0046c06f4011b04db0046c1be4011b072b0046c0234014306530050c0b0c0e09008d81728023605c2008d828e802360902008d828f802360a36008d81698023604fa008d84b2802361052008d805f80236027a008d83bb80236067e008d81b980236061e008d81d88023600de008d801281daa00af051d002bc120400af0915002bc000c00af029f002bc0a1400af072d002bc11e400af051f002bc148400af0463002bc12ac00af021d002bc18cc00af0215002bc084400af0031002bc214400af04db002bc1be400af04af002bc0a4c00af072b002bc26b400af04a7002bc129400af046b002bc09d400af00570046c1d6c011b04dd0046c0924011b01b70046c1d740dcd) (ReplayFast.packedGroup 3 0x8a7001ac0b34006b0829001ac05b4006b0151001ac031c006b00c3001ac07bc006b0433001ac10e4006b0031001ac1474006b02c5001ac0b54006b00350051c0be40147030f0051c0c44014702f70051c0c54014702fb0051c0c4c014702ff0051c01a4014706170051c115c014706750051c1a8c014706990051c208c0af500358246800d60a360035828f800d60a4200358001800d6054200358453800d6059a00358414800d602da0035809e800d6018e00358060800d6017e00358061800d6094e00358252800d60062003580f7800d60dd20035822e800d608be00358371800d6090a00358165800d604c600358219800d60a3a0035810e800d6122a00358437800d608e200358237800d600d6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xbd8237802f608da00bd8316802f60e4e00bd8159802f6035600bd8176802f601b200bd8074802f608ae00bd83cb802f605c600bd83f0802f6056200bd83b7802f6017200bd819f802f601b6033c805cc21bc0173006b005cc0024017309eb01a44028e068a00a381fa8028e00ae099c801ac146c006b051f001ac1484006b0003001ac0a84006b) (ReplayFast.packedGroup 1 0x2f610de00bd8035802f60a4200bd8453802f6059a00bd80f7802f6090a00bd8160802f60a3e00bd821c802f60a3a00bd8001802f6043a))))
def a13 : List (Nat × Nat) := [(24,0x1c407c8384146080), (26,0x7102020fc07083541800af056828c13e09c04c0240100041), (43,0x3f01500a304c01f0022009), (53,0xafe09c04c0104042011), (70,0x3e01500a304c01e0022009), (80,0x10007083781b00d00600278130090), (81,0x1c409404601f80f807802a014609803e00c0040011), (85,0x2300fc064028c13809803e00e0040016), (92,0x1c408e04601500a304e02601200410180064022009), (94,0x38817c08e04602200fc07c03d81e00ee06f02bc15a0a304f827013009004001f4082011), (106,0xe204041780b8051828413e08f), (114,0x2200c8054028c06002000c804401c00c)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3782db800de0a5e003782e6800de02560037808e800de0bb6003780ac800de0f96003783c4800de088a05d28009c00c4002700410009c146c0027051f0009c20a4002700c30009c0304002700d90009c21bc0027006b0009c05b4002701510009c04f40027051d0009c11f4002702c70009c000c002702630009c10cc002704390009c02cc002705210009c0874002709150009c17a4002709010009c0b140027046b0009c106c002709b10009c185c002707ad0009c00ec002704570009c19d4002708cd0009c18f4002706b90009c208c002700ed0009c19ac002708dd0009c0b6c002701010009c144c0027095d0009c143c002702410009c142c002707070009c141c002700d50009c140c002705010009c13fc00270013001bc0abc006f0007001bc265c006f0893001bc1064006f0443001bc2194006f057d001bc04ac006f0037025f4004e08c6001382308004e08be0013822e8004e0f8e001384ea8004e082e00138009814b20077041b001dc1eb4007704ab001dc118c00770461001dc117c0077045d001dc0fe400770527001dc0ca400770525001dc21e4007705b7001dc144c0077050f001dc142c00770507001dc140c00770501001dc13fc00770997001dc14b4007707ed001dc1f1c00770013001dc00ec01b7075f006dc111412c100d984378036600d600d9828f80366087200d9828d8036611fa00d981af8036607fa00d9843c80366083600d9846680366136200d983d68036601ce00d9807680366143a00d984b0803660092081a8020c000c008309150020c14740083047f0020c21ec008301bb0020c0764008302890020c196c00830467044e400d6000600358150800d60a3600358219800d60a3e0035821c800d6016600358018800d60bd200358162800d6006a004180208036605f200d9818780366062200d9817b80366062a00d9817d80366062600d981808036600d200d9820d8036608ae00d9805d803660b5a00d9830f80366119600d980a88036602da00d980738036601da00d9835c803660cfa057a8020c00d4008300030020c0a8400830041006cc027c110100418290801060a360041828f80106016600418219801060c06004180b6801060192004180618010610de0041803580106006a004180018010605420041821c8010601b2004180208036e068a00db84a68036e067e00db81998036e002e00db833f8036e0d0607628020c14840083051b0020c147c008300b30020c10cc008306030020c05b4008301510020c0304008300bf0020c030c0083086f0020c01ac008300030020c0a84008304390020c00c4008305e90020c0b14008300e10020c010401b703f1006dc0c9c01b70359006dc0e7401b703f3006dc034c01b70617006dc26c401b708cd006dc188c01b70675006dc000401b700ed02b8401060a3a0041823e801060a420041828d801060a3e00418059801060866004183018010602da004180a880106027a0041806480106017e004180618010610de004180358010608720041800180106043a004182388010608de004182368010601d2004180208036e0c5a00db81728036e053600db813b8036e041a00db815c8036e01de00db806d803c606aa00f181cc803c6083600f1833f81f1201df046d0077c11ac01df07750077c1ddc01df012f0077c0b8401df034b0077c1cdc01df02af03e3401060a3a0041823e801060a3600418219801060a3e0041821c80106016600418290801060566004180d580106008200ef806d803be06aa00ef81cc803be083600ef833f81f12008304570020c10e40083046d0020c11ac008307710020c0abc008307370020c0b84008307890020c160c008300410077c0d2c01df09a104d1403a60a3600e98219803a60a3e00e9821c803a6016600e98290803a606ba00e981d0803a6083600e9833f81f1201c305210070c146c01c3051f0070c02cc01c304330070c180c01c301510070c032401c300c10070c21bc01c3006b0070c10e401c303f50070c23f401c3035f0070c0e8c01c303fd0070c21e401c309950070c106c01c3099b0070c1eb401c30007050e403660a4200d9828d803660a3e00d9805980366086600d9830180366027a00d9806380366018200d984378036600d600d98018803660a3a00d9800180366043a00d982378036608da00d9839980366014600d9830580366017a00d9819f80366067a00d9819980366066200d981a180366025e05ec805ec1484017b051b005ec147c017b00b3005ec10cc017b0603005ec05b4017b00c9005ec031c017b00c1005ec02fc017b00c3005ec10e4017b00b9005ec035c017b09c7005ec034c017b067f01be400d6000600358150800d60a3600358219800d60a3e0035821c800d6016600358018800d60a420035828e800d6058a00358453800d603de00358166800d6105200358061800d6018e003580a8800d602da0035801a802f605f200bd8187802f6062200bd817b802f6062a00bd817d802f6062600bd817f802f600d200bd830b802f60cea00bd822b802f60d5600bd834c802f611ea00bd8411802f601da057a801ac146c006b051d001ac11c4006b046b001ac1174006b0035005ec1f64017b0521005ec1214017b0031005ec1294017b07d7005ec11ec017b0205005ec147c017b0003005ec0a84017b08a7005ec0b34017b0829005ec05b4017b00c7005ec0304017b00bf005ec030c017b01ef005ec098c017b0433005ec10e4017b00b3005ec0874017b086f005ec11bc017b006b005ec028c017b00bd006cc0b9401b30299006cc09dc01b30217006cc0af401b300d7006cc0cfc01b3033d006cc0cc401b30343006cc036c0c0900d784378035e00d600d7828d8035e0a3e00d784148035e02da00d780638035e018200d7805f8035e018600d7821c8035e016600d780188035e0a4200d7828e8035e058a00d7805c8035e01a600d784cf8035e0c2e00d784d88035e13d600d7834b8035e103600d783e38035e0f9e00d783108035e024a03f88069c26cc06b1) (ReplayFast.packedGroup 3 0x13001bc0c64006f0341001bc14d4006f0345001bc2534006f0343001bc148c006f0501001bc185c006f0457001bc140c006f06b9001bc208c006f0507001bc14a4006f050b001bc14c4006f050f001bc144c006f05b7001bc14bc006f05cd001bc0474006f00af001bc1a5c0b650013828d8004e0a3e001384148004e02da001380a88004e027a001380608004e0186001380208004e08660013821c8004e00620013816f8004e10de001382558004e0952001382538004e094a0013806c8004e00260037829b800de06b60037818d800de06ba003781a6800de0a0200378291800de08ae0037833a800de0a060037835c800de104600378283800de0a5200378285800de0a6200378287800de0a26))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x181938000607ea000181ac8000607e6000180698000613620001830b800060cea0001846680006000e00018000800de01da05708009c21bc002700410009c01ac002702cf0009c146c0027051f0009c20a40027016d0009c0544002700c30009c10cc002704390009c00c4002702df0009c1484002704ab0009c12a4002704a70009c12940027) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x180a88000601820001805f80006018600018001800060542000180208000608660001821c8000600620001843780006058a000180358000600260001819f8000607e2) (ReplayFast.packedGroup 0 0x1828d800060a3e000184148000602da))))))
def a14 : List (Nat × Nat) := [(0,0x1c408083f01c20c906002f015c0a9051827c13808002080c0058011), (26,0x1c408083f01c20c0057828c13e09c04c0240100041), (29,0x23811807c030014609803c016808203e01e00dc06002000e806402200a), (32,0x1c4070828c13e099), (94,0xe203c01c20c005602a014609c04c024010007d02080c0032011), (105,0xe2047023011007803841800a304e02600e00410180064022008), (107,0xe203c01c20c0054028c13809804802000fa0410180068032011), (108,0x38811c08c03f01f00a9051827013008003e0104032011)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4780618011e0bd2004784808011e0c6e0047828a8011e0a22004782868011e0a12004782828011e058a004782318011e08c20047822f8011e08ba0047820d8011e0c2e004784308011e1362004783d68011e0a7e004781ba8011e063a004781bb8011e06e60047827f8011e08ae0047833a8011e119a0047835c8011e1046004782968011e01da00478337815ea000300310000c147c000309010000c0104000300010023c0be4008f09290023c0c54008f02fb0023c0c4c008f04ff0023c01a4008f041b0023c115c008f05010023c16b4008f08cb0023c140c008f00e70023c03b4008f05070023c2374008f050b0023c144c0a1d00018020800060a420001805e800060002004784f9827d2000300bd0000c14840003051b0000c147c000300b30000c10cc000306030000c05b4000300c90000c031c000300c10000c030c0003086f0000c01040003006b0000c0124000300010023c000c008f02630023c10e4008f00310023c2454008f051d0023c0354008f00d90023c11f4008f09c90023c262c008f02470023c2444008f07470023c0abc008f02db0023c011c01b7094d006dc0ccc01b70335006dc19ac01b7008103dc4011e0a420047828d8011e0a3e004780598011e0866004783018011e02da0047821c8011e0d2a004780a88011e0196004780188011e058a004780238036e063600db81ae8036e069600db81a68036e0cea00db84878036e111a00db833d8036e0cfa00db80408036e01da00db80ac8036e0d16057a806cc032401b300c7006cc030401b300c3006cc147c01b3086f006cc035c01b3094d006cc27e401b30333006cc0cc401b30335006cc005c0fc500d784378035e00d600d7828d8035e0a3e00d780598035e138e00d784f580d2201ab086f006ac01ac01ab051b006ac147c01ab00b3006ac0d1401ab035f006ac00dc01ab09c704f5402f6009200bd805e80356013e0880805ec1484017b051b005ec147c017b00b3005ec10cc017b0603005ec05b4017b00c9005ec0304017b00c3005ec21bc017b0041005ec01ac017b0049005ec0004017b0003005ec098c017b0439005ec00c4017b051d005ec00d4017b047d005ec262c017b0037005ec02e4017b0047005ec0cfc017b0333005ec005c017b0683005ec19fc0ec500498000801260082004980018012604c60049828d80126086600498018801260a420049828f8012609560049806980126114e0049805e80126059a0049817c80126061e0049818880126062a0049817d80126062600498414801260836004982918012600d20049822b801260186004980a88012610160049802480356119600d5833a8035601da09608069c148401a704850069c000c01a702630069c147401a7021d0069c0bc401a709150069c147c01a704ab0069c118c01a704610069c117c01a7045d0069c271401a709d70069c18ac01a702430069c1d1c01a70a8b0069c094401a704930069c197c01a702890069c06fc01a707490069c085401a706f90069c1c7401a7022d03a6402f60a4200bd828d802f60a3e00bd8059802f6086600bd8301802f6018200bd8061802f6000200bd8020802f6000600bd8131802f6006200bd828e802f610de00bd8255802f6114e00bd8166802f6006a00bd823e802f6131600bd801b802f6017200bd8023802f6068200bd829a802f6067e00bd81a1802f60a4600bd8280802f6009200bd8281802f60b6e00bd8283802f60a2600bd82878142a0173086f005cc12ac01730537005cc0d6c0173035d005cc140401730523005cc140c01730507005cc142c0173050f005cc144c017305b7005cc0d64009304570024c05b4009301510024c146c009304330024c147c009304390024c14840093051d0024c000c0093021d0024c12a4009304a70024c1294009306b90024c208c009305290024c14c40093052f0024c1734009307b50024c0bb4009302eb037a4011e0062004782908011e0a360047828f8011e0166004782198011e0c06004780618011e01820047801b8011e02da004780a88011e10de004780358011e08720047848a8011e0bd2004784808011e13620047830b8011e00760047822b8011e0cea004784668011e0c7a004780768011e0cd60047846e8011e05b6004780808011e0e8e0047812082572006f00d901a2400d60a420035828d800d60a3e00358059800d6086600358301800d602da003580a8800d6018e00358060800d6018600358437800d600d60035821c800d600620035828e800d6058a00358051800d6006a0037818c800de0682003784a6800de067e003781a1800de06620037830b800de08ae0037847a800de024a00378355800de0d0e0037834c800de104600378327800de0cd6003780a1800de088a057a801ac1484006b051b001ac147c006b00b3001ac10cc006b0603001ac031c006b00c1001ac02fc006b00c3001ac21bc006b006b001ac10e4006b0031001ac1474006b00b9001ac035c006b00d3001ac267c006b0047001ac0124006b09eb001ac00ec006b012503e7400060082000180188000600060001828f800060a3a0001828d8000605420001801a80006000200378398800de113e00378414800de019200378009800de006e00bd817f802f6061e00bd818a802f6060600bd841380c02006f051d001bc00c4006f0731001bc004c006f051b001bc147c006f089f001bc20a4006f00c9001bc031c006f00c1001bc21bc006f006b001bc028c006f00bd001bc0cc4006f033f001bc0cd4006f082701994004e08fa09628000c0104000300350000c000c000302a10000c146c000304330000c147c000304390000c00c4000305210000c1474000309010000c0b24000304850000c229c000302cd0000c1ce4000308290000c11f40003098b0000c030c000301510000c05b4000300010009c0be4002709290009c0c54002702fb0009c0c4c002704ff0009c01a4002706170009c19d4002708cd0009c1404002700ed0009c140c002708dd0009c141c002705130009c143c0a15) (ReplayFast.packedGroup 3 0x819006dc17240bad00bd828d802f60a3e00bd8059802f6087200bd8219802f6000200bd8517802f6017600bd80b6802f6018a00bd8061802f6006200bd816f802f610de00bd818c802f6068200bd8197802f6129a00bd8022802f6107200bd846c802f60c2e00bd8266802f60ada07648024c146c0093051f0024c02cc009304390024c10cc009300bb0024c05b4009301510024c0314009300c10024c0b14009300470024c0d1c0093035b0024c0c6c0093035d0024c0d640093034d0024c00e4009304570024c19d4009306b90024c208c009300250024c260c009305cf0024c179c009305fb02bd4011e0a360047828f8011e01660047821c8011e08660047805d8011e02da004780a88011e0182))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2df001ac000c006b02f1001ac17a4006b0521001ac1474006b02c5001ac00d4006f047d001bc262c006f00370023c004c008f02cf0023c02f4008f00470024c012401b70347006dc0d6c01b7035d006dc0d6401b701ef006dc00e401b70457006dc19d401b7034b006dc1a3c01b70689006dc19ec01b7012f006dc19fc01b70579006dc176401b7) (ReplayFast.packedGroup 1 0x1ac146c006b051f001ac02cc006b0439001ac10cc006b0001001ac28bc006b00bb001ac05b4006b0151001ac0324006b00c5001ac0304006b00c3001ac00c4006b))))
def a15 : List (Nat × Nat) := [(0,0x3880fc070830014609f04e0240100041), (9,0x1f00f005b82c01520a3), (26,0x1c407e03c01c20c005182701300900400104060011), (92,0xe205042000f8078037814609c04001f408201c), (105,0x1c408003c41c20ad051827c138090), (106,0x1c409604a023811807e03e01580a304e026012008003e0104060011), (107,0x71025812808e04601580a8051827013009002080c0032011), (108,0x1c40a083c41580a8051827c1380980480104060011)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xef8059803be0bea01928070c030c01c3051f0070c10e401c30a2f0070c05b401c300470070c185c01c300030070c0a8401c301510070c033401c300c50070c146c01c304330070c02cc01c300310070c148401c3046f0070c11ac01c304610070c117401c304850070c272c01c309d70070c03a401c300ef0070c18ac01c301a50070c115c01c302d70070c166c01c301430070c1ecc01c306190070c19e401c306db0070c218c01c300730070c07ec01c303630070c01140989000f828d8003e0a3e000f80598003e0872000f82198003e0002000f85178003e0176000f80b68003e02a2000f80648003e018a000f80188003e0bd2000f82908003e058a000f80708003e01e6000f81a38003e06b6000f818d8003e06be000f81ae8003e06b2000f81a58003e08ae000f835c8003e1046000f83418003e025e000f833f8003e0aca000f83cb8003e0d22000f82d28003e015a000f800781c5201e700e10079c006401e7051b0079c147c01e700b30079c10e401e704330079c000401e70a2f0079c02ec01e7016d0079c054401e700c50079c030c01e700310079c17a401e7051d0079c240401e704ab0079c12a401e704a70079c129401e700470079c185c01e700af0079c03cc01f30013007cc1cc401f30049007cc115c01f300f5007cc141c01f3050b007cc143c01f30513007cc16dc01f30903007cc237401f30879007cc148c01f30143007cc1ecc01f3052b007cc1ed401f3068f007cc208c01f3052f007cc14a40a6100f58062803d6018600f5828d803d6086600f5828f803d6087200f58059803d60bd200f58437803d609fa00f58231803d608c200f5822f803d608ba00f58281803d612b600f58280803d60a7a00f5800b803d60c4600f58421803d609fe00f58022803d60ec600f58348803d6082a052c8079c146c01e7051f0079c02cc01e704390079c10cc01e700bb0079c011c01e701510079c031401e700310079c1ccc01e700f10079c03a401e700d50077403c60a4200f1828e803c6000600f1810e803c608de00f18236803c608c200f1822f803c60c1600f1826a823c201c3051b0070c147c01c300b30070c10e401c304330070c000401c30a2f0070c02ec01c3016d0070c054401c300310070c148401c3051d0070c000c01c3021d0070c21bc01c304ab0070c12a401c304a70070c129401c304710070c11bc01c304610070c121401c300e10078c14dc01e3035b0078c0d7c01e3035d0078c0d6401e305010078c148c01e304570078c1ae401e308230078c140c01e305290078c141c01e305310078c142c01e3050f0078c144c01e305b70078c14bc01e305cd0078c027401e302ed0078c1f7c042d00e1829080386114e00e1828e80386003200e1823f803860a3600e1828f80386016600e1821c80386086600e1800080386145e00e1805d8038602da00e180a880386018a00e1806180386006200e182368038608d600e18023803860c2e00e180578038601c200f180f7803c601d200f1822b803c601de00f180a1803c60c3200f183c3803c6102e00f18170803c60e6e00f180cc803c606d600f180228133201df051d0077c11fc01df00c50077c147c01df04390077c146c01df00b30077c240401df086f0077c13f401df08dd0077c144c01df050f0077c142c01df05070077c254c01df05030077c14f401df00450077c009401df06910077c1dcc01df04170077c0ae4144500e9828f803a60a3600e98255803a607f200e981bb803a60a4e00e981d9803a6008a00e98292803a6004a00e9843c803a60ee600e9801f8258201c3051b0070c147c01c300b30070c10e401c304330070c02ec01c301510070c031c01c300c50070c030c01c3051d0070c240401c304ab0070c129c01c304a50070c1ce401c300490070c035401c309610070c237401c308790070c144c01c3050f0070c142c01c305070070c256401c306ab0070c1a6401c3052f0070c14c401c300db0070c0fc401c3052302954036e08ae00db80b68036e02a200db82558036e095200db84118036e017a00db8291814a201ab0457006ac146c01ab0433006ac147c01ab00b3006ac050c01ab0619006ac1e1c01ab088f006ac0114099900bd83fa802f6024a038a8057c146c015f051f0057c02cc015f04390057c10cc015f00bb0057c05b4015f05210057c1a5c015f00af041f4027602da009d80a880276027a009d82e6802760256009d83da80276023a009d81768027605d6009d83bc8027605ca07268024c14840093051d0024c000c0093021d0024c147c0093051b0024c12ac0093046f0024c11b4009303f90024c0ddc009305270024c0114009308390024c1494009308790024c25840093003f0024c133c009307730024c0f84009302b30024c09dc0c590047828e8011e08fe004780628011e01860047828f8011e08720047828d8011e0166004781bc8011e008a004783488011e10360047850e8011e003e004785108011e05720772800cc146c0033051f000cc02cc00330439000cc10cc00330001000cc28bc003300bb000cc031400330003000cc14840033051d000cc0064008f009d0023c027c008f00350023c0a84008f09fd0023c274413e900358166800d6114e0880800cc0004003306fd000cc146c0033051f000cc02cc00330439000cc10cc00330a2f000cc02ec0033016d000cc0324003300c7000cc0304003300c3000cc00c400330521000cc21bc00330461000cc117400330035000cc00dc0033062b000cc275c003300d5000cc0064008f033b0023c2534008f03330023c04c40cd9001982908006608c20019822e800660c56001984eb80066000600198150800660192001980638006601820019805f80066018600198517800660a360019828f8006601660019828e80066140a001984e38006601ae001984f38006608fa001984c580066068e001981a68006606a6001981a5800661222001980128006600320047815781dba006f0003001bc0a84006f0915001bc090c006f07bb001bc09440e21) (ReplayFast.packedGroup 4 0xf828e8003e0032000f823f8003e0a36000f828f8003e0166000f821c8003e0866000f80008003e145e000f805d8003e02da000f80a88003e0062000f84378003e0956000f82548003e094e000f82528003e001e00e18070803e60a6e00f981ad803e606be00f981ae803e60a0200f98291803e608ae00f98281803e60a0e00f98285803e60a1e00f98289803e60b6e00f9807c803ee069600fb833e803ee0cf600fb8294803ee0a5e00fb8298803ee028200fb834c803ee102e00fb81a4803ee06a200fb80cc8244201f30031007cc0d7401f30347007cc000c01f302a1007cc05b401f30a2f007cc147c01f30439007cc245401f30521007cc147401f3051b007cc118401f3045d007cc272c01f309d7007cc0d3401f3062b007cc009401f30243007cc13ac01f305cf007cc0b7401f3088d007cc0b6c0e8d00e1800780386003200e1828d803860a3e00e1805980386087200e1821980386000200e1851780386017600e180b68038602a200e1806680386018a00e1806180386006200e1828e80386120200e182558038608d600e18023803860c2e00e180578038601c200f9807a803e60a0e00f98285803e60a1e00f98289803e60b6e00f98481803e611ba00f9843c803e60a4a00f98293803e60c4e00f9822b803e60b3600f980a1803e60f6600f9833c803e60f0e00f98170803e601e600f981f3803e613b600f9831d803e6081e00ee8079c0114098900ef8062803be145e00ef828d803be0a3e))
def a16 : List (Nat × Nat) := [(7,0x7101f80e1060028c1380900400104060011), (26,0x7e03c01760a304801c0082031), (27,0x3880f107083341460a0), (35,0x1c40a083f01c20a304f02640f8041018008003a011), (36,0x1c408f04701f00af05182780fa07802d00f804001d), (78,0xa083fc1bc0be04001f40f207103280f0070030), (87,0x3880fc060027010007d02a810404001d), (94,0xbc02a014608003c81cc0e2038), (106,0x7102f011e07c03c01500a304f02000fa07902b810404001d), (109,0xe5a141054028c10007d03c81c4076038), (116,0x1c408f03e015c0a304f01e00b405401f008003a011), (119,0x38814107e02b01500a304f027012005e02080c003a00e), (120,0x3880b0057828c13c090), (121,0x8f017807c03b010007c03a016), (122,0x5f80e205041580a304f02700fa041018008003a011)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd1810e80346058a00d1825480346094a00d182378034608d600d1824280346113200d184538034603f200d180d1803460dba00d18171803460dc200d181688034601f600d1802d8034606ea00d181bb8034606e600d181b380346136a00d184478034608ae00d18417803460d7200d18039803460d5600d1847a803460bda00d1839080346097e00d182ba8034601a2079c807dc146c01f7051f007dc20a401f7016d007dc054401f700c5007dc030c01f70433007dc10e401f70521007dc147401f70003007dc087401f704ab007dc12a401f704a7007dc129401f70471007dc11bc01f70461007dc185c01f700af007dc00f401f70457007dc20bc01f700d5007dc1e5c01f70961007dc115401f702ed007dc21e401f70523007dc085c01f7052b007dc14a401f707df007dc1ae401f70531007dc02740a5d003d8066800f6018a003d828f800f60a36003d8255800f607f2003d81bb800f60a4e003d81d9800f6071a003d8022800f60a4a003d8039800f610f2003d82e582582005b01510016c04f4005b00c70016c0314005b00c30016c146c005b04330016c147c005b00b30016c1484005b051d0016c000c005b021d0016c11bc005b046d0016c23f4005b03790016c0ff4005b08790016c0114005b005b0016c16dc005b05130016c143c005b050b0016c0384005b03a30016c210c005b07f30016c2874005b003d0016c1dcc005b04cf0016c0acc005b002d007dc0f8c01f70953007dc09dc0c5900e1847e8038607ea00e18290803860a3a00e1800180386043a00e1828d80386094a00e182378038608d600e1824280386113200e1845380386076a00e180fc80386034600e181c7803860dba00e1835580386024a00e181718038612be00e184dd81de2001f00010007c00c4001f00030007c2454001f051d0007c0064001f000f0070c0b3401c3090b0070c004c12cd001980ed8006604c60019815080066049607048007c146c001f051f0007c20a4001f016d0007c0544001f00030007c098c001f04330007c10e4001f00310007c1484001f051d0007c0874001f086f0007c12ac001f04a90007c129c001f04a50007c003c00330537000cc0d6c0033035f000cc0d7400330359000cc140400330523000cc115c0033009d000cc208c003306b9000cc140c00330529000cc141c00330531000cc142c0033052f000cc143c003305b702894003e0a36000f828f8003e1052000f80b68003e02a2000f80208003e0006000f81318003e0002000f82198003e0872000f80188003e0a42000f828e8003e043a000f84378003e0956000f82548003e094e000f82528003e001e0019800c8038600d200e181a0803860a6a00e181a180386067e00e18291803860a0200e1822b80386013a00e18411803860d7200e18281803860a5200e18283803860a6200e18285803860a5e00e18287803860b6e0512800cc00040033000f000cc146c0033051f000cc20a40033016d000cc0544003300c9000cc030c003301db000cc010400330003000cc098c00330433000cc10e4003300b3000cc00c4003302df000cc2454003305e9000cc14840033051d000cc129c003304a5000cc185c003300af000cc006401c300e1007dc11f401f7090d007dc004c01f702e1007dc1bac01f701f3007dc0b3c01f70249007dc1c1c01f702db007dc1a5401f7066b007dc03e401f70457007dc159401f7063d007dc10540b6500f981f9803e6076600f981d0803e6025e07a48070c146c01c3051f0070c20a401c301510070c10cc01c304390070c02cc01c305e90070c240401c3086f0070c12ac01c3009f0070c115c01c300a90070c141c01c3050b0070c143c01c305130070c16dc01c309030070c237401c308790070c148c01c306750070c050c01c3052b0070c0cc401c3012503c3402a60a0600a984ac802a612b600a98280802a6084600a9831e814d2013f00c9004fc031c013f04ab004fc1294013f03f3004fc0fe4013f0527004fc0e34013f03a1004fc1494013f091f004fc19ec12bd001980b6800660186001980ed80066000600198131800660a420019828e80066043a0019848a8006609560019825480066094a001982378006608d60019823180066090a001984538006603460019836e8006605c60019837080066048a001983838006605b6001985458006604a2001982ec8006609260019821880066037e09b88007c146c001f051f0007c20a4001f01510007c0334001f00cb0007c0324001f00c70007c030c001f00410007c10cc001f04390007c02cc001f03450007c01a4001f000f000cc0e8c00330843000cc0064013f03b5004fc0204013f081d004fc2874013f0671030a4006611fa0019843c800660b6e00198289800660a1e00198285800660a0e00198281800660a020019827f800660082001981a28006600d20019820d800660656001980618006603b6001980018006604c60019828d8006608660019828f80066087200198290800660a3a0019810e80066122a0019848580066034e001980f98006613720019837880066071e0019815c80066057a09bc8007c0104001f03450007c01a4001f041b0007c00c4001f03fd0007c23f4001f03f50007c000c001f02630007c146c001f04330007c147c001f04390007c02cc001f05210007c1474001f021d0007c2454001f05e90007c12a4001f04a70007c1294001f04850007c2264001f09bf0007c229c001f03b50007c0e3c001f09b90007c1a84001f00730007c1aac001f02b90007c02a4001f095f0007c05040a650001828d8000608660001828f8000608720001805980006006200018480800060002000f85178003e0176000f80618003e018a000f80a88003e02da000f80078006612520019818a8006605fa0019817d8006606260019827f800660c2e0019805780066008a00198280800660a0600198283800660a1600198287800660a260019846e80066099a06188007c0004001f05210007c003c003302cd000cc027c003300f1000cc27d40069) (ReplayFast.packedGroup 4 0x66c146c019b051f0066c20a4019b002d0066c05b4019b01510066c033401ab00c9006ac030c01ab0433006ac10e401ab051d006ac240401ab04ab006ac12a401ab04a7006ac129401ab046b006ac185c01ab00af006ac03e401ab0457006ac035401fb047d007ec243401fb0013007ec07cc01fb02e1007ec1a3401fb064f007ec1e2401fb07f5007ec19e401fb0141007ec148c01fb0961007ec237401fb0879007ec144c01fb052b007ec143c01fb0823007ec142c01fb0529007ec141c01fb0953007ec14c401fb095b007ec16f40a5d00d5807c8035608ae00d580b68035602a200d5806380356018a00d5828d80356086600d5828f80356087200d582f4803560a4200d5828e80356120200d581628035601aa00fd846e803f60a2600fd8287803f60a1600fd8283803f612b200fd84ad803f6084600fd8355803f60d3200fd833e803f60aca00fd820a803f60d0600fd81f8815ea01f3016d007cc032c01f300c9007cc031401f300c3007cc147c01f30439007cc146c01f300b3007cc12ac01f304a9007cc129c01f304a5007cc0fcc01f303f9007cc149c01f303a1007cc012401f300f9007ec149401fb067b007ec0ecc01fb042f007ec257c01fb083d007ec208c0a6500d1801880346000200d18007803460a3600d1828f80346105200d180168034602da00d180a880346027a00d1806380346056a00d1821980346016600d1816f803460a4200d1828e803460006))
def a17 : List (Nat × Nat) := [(0,0x1c407e03841800a304e0240100041), (7,0x1c407e03841800a304f8270100041), (12,0x1fe0f1070836013e091), (22,0x1c40a083f01f00f0051827812208003e010406001d), (30,0x1c40a083e015c0a805182780f005a02a00e004001d), (79,0xe205041f00f005602a014608003e81e0078030), (84,0xbf057f06002b015009803a010407c03c01c00c806001d), (102,0x7101f80f807803001580a304f027012208002080c004001d), (104,0xe203f01e00e106002b414609c040010406001d), (112,0x3881780b804a01f80f0056828c12208003e01e4070030), (125,0x3880fc07c03c01800bc05702a014609e04e02000fa06c02080c004001d)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf80658003e027a000f83aa8003e001e001b81668006e01e2001b80098259a001f02d30007c0b94001f00310007c000c001f07750007c285c001f03730007c0c3c001f08c10007c009c001f027701ef400060a3600018219800060a3e0001821c80006016600018018800060a3a00018480800060c6e0001828a800060a2200018286800060a1200018437800060002000f80078006e003600518016801460092005180288016e068e005b829b8016e06be005b81ae8016e069a005b82808016e08ae005b80478016e0126005b82a48016e0692005b80178016e0366005b80b68016e129a005b802f802ea00a300010028c00c400a3001b0028c00b400a300490028c092c00a300030028c0a8400a3000f0028c146c00a304330028c147c00a304390028c02cc00a305210028c147400a3021d0028c11c400a3046d0028c014400b700a9002dc25b400b70a0d002dc11f400b7090d002dc06cc00b702e1002dc034400b704bd002dc083400b702eb002dc030c00b700bb002dc016c00d3006901974030e0a3600c382198030e006200c3848a8030e018600d580628035602a200d583278035606ee00d581a18035600b609e08068c148401a3051d0068c000c01a3021d0068c0bc401a3051f0068c129401a304710068c11ac01a3045d0068c123401a304910068c1f6401a307d70068c197c01a30211023d402a6000200a98007802a6003600a98018802a6005a00a98028802a6049600a98001802a6054200a9828d802a6086600a9828f802a6087200a98059802a6122a00a98290802a60a3a00a98238802a608d600a98242802a6015200d1805d80346058600d1802d8034600d200d18366803460f7600d181978034608ce00d1824a8034608fe047a8054c11bc015305210054c1214015307f10054c147c015304390054c00c4015300c30054c05b40153002f0054c10c4015304570054c0ddc015303d90054c016c0153010104064014600920051828d8014608660051828f80146087200518290801460a3a005181bc8014611420051850580146076a0051802d8014613ae005181c78014609a20051815880146036600518061801460d7603448016c0b34005b05210016c1474005b08a70016c004c005b08a504514006e001e001b80008006e0a36001b82198006e0a3e001b821c8006e0166001b80188006e10de001b82558006e0952001b82538006e094a001b84148006e0186001b80628006e0196001b80a88006e02da001b80168006e0022001b80248006e0036005181a6801460a6e005181ad8014606ba00518280801460a460051822b801460a0600518283801460a1600518287801460a26005182db80146005e005181a5801460cfa0051833d80146010200518294801460a5e00518345814c2005f024b0017c000c005f02a10017c1484005f051d0017c0874005f09150017c11c4005f046f0017c11ac005f04610017c1214005f01ff0017c1b6c005f02e30017c1e5c005f05d90017c0bb4005f02db0017c085c005f07df03a34006e0002001b80168006e0092001b81258006e0006001b81508006e0a36001b828f8006e1052001b80648006e001e001b848a8006e0a42001b828e8006e08e2001b82358006e0036002f8161800be00b6002f8034800be0d9a002f801b800be0f76002f8197800be08ce002f824a800be08fe002f80d9800be08f6002f8242806d200370001000dc003c0037051b000dc147c00370829000dc030c003700c5000dc00b400370011000dc05b400370151000dc10cc00370439000dc02cc00370031000dc1474003702c5000dc185c003700af000dc006c005f04570017c00bc00a300510054c11f40153090d0054c2794015301b30054c0b84015302af0054c193c015307f50054c029c015301410054c050c015307c70054c0ccc015303190054c19f40153067b02bd4014600920051812580146000600518150801460a360051828f8014610520051806480146018a0051805980146122a0051828e8014600a200a9823f802a603ce00a9801b802a60e0a00a983dd802a6036a00a9816e802a608ce00a98079802a60572065a8028c115c00a3051b0028c147c00a308290028c054400a300c50028c10cc00a304390028c02cc00a305e90028c240400a3086f0028c02a400a305070028c142c00a3050f0028c144c00a308dd0028c19d400a3059b0028c1ecc00a300f30197401260a420049828e8012600060049810e8012608de004982368012604ea004980fb81c6a005f00030017c0a84005f09150017c1484005f051f0017c11bc005f046b0017c1214005f07f10017c07fc005f06db0017c2764005f02e30017c1764005f066d0017c0b6c005f033b0017c079c0d99001b81258006e0006001b81508006e018a001b80618006e0a36001b82198006e0a3e001b80598006e0a3a001b80248006e007a001b85048006e036603428008c092c002300030008c0a840023051f0008c10e40023051b0008c02cc002309150008c0de40023035f0008c01140023005b0008c2784002303450008c079c002306cd0008c00dc002307050008c0b6c002303db0008c0b74002302610008c1db40023001b0008c0044005f05f50017c0f8c005f002f050e400b60a36002d828f800b61052002d80b6800b602a2002d8219800b60872002d8018800b61202002d8437800b60956002d8254800b6094e002d8252800b6005a0051829b8014606b6005181af8014606ba005181ac801460a02005182918014608ae00518411801460d7200518281801460a5200518283801460a6200518285801460a1e00518289801460b6e00518297801460b9a00518095801460f6a0051808e8014602b2005182ec801460286005183c480146088a08dc8016c146c005b051f0016c20a4005b016d0016c0324005b000f0016c0004005b04390016c00c4005b05210016c00b400a300d10028c033400a3005b0028c0ddc00a303730028c0d9400a304570028c04bc00a307970028c176400a300ad0028c01440e29) (ReplayFast.packedGroup 3 0x1470013c159c004f06750013c19ac004f00ff046e4006e01ce001b807682372001f04570007c146c001f04370007c1484001f051d0007c000c001f021d0007c147c001f04a90007c129c001f04a50007c0544001f016d0007c0274001f06b90007c208c001f052f0007c14a40a6100018018800060a420001828e8000600060001810e80006122a0001828f800060a360001805980006087200018219800060002000f81778003e0912000f846d8003e051e000f814e8003e1192000f815e8003e0942000f844a8003e119e000f81268003e1332000f837b8003e0dea000f82398003e08f2000f83a38003e0daa000f81618003e0416000f80dc8003e05c6000f813c8003e0176000f837e8003e018a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x41b0013c019c004f05ad0013c006c004f00510013c2684004f00270029c265c00a7015f03b4401460a360051821b801460bd20051828e8014600a6005180a4801460ce605628013c2404004f051f0013c115c004f00670013c106c004f05ad0013c006c004f051b0013c10dc004f043d0013c17a4004f05210013c2684004f09970013c1da4004f) (ReplayFast.packedGroup 0 0x4f04570013c146c004f04370013c147c004f043d0013c2404004f))))
def a18 : List (Nat × Nat) := [(0,0x7101c20c00518270100041), (7,0x3ab1bb438814106f028c10007d03c81c4078030), (8,0xe204782380fc078838414609e04e02440f8041), (13,0xe046af03c81680b2019), (19,0xd5e5800e203f01f00a304e02000fa07900e8064024011), (22,0x7101f80f8078028c082031), (23,0x1c40be03c41c20ad051827813809104001f40e803c), (36,0x1c407882bc146091), (40,0x71023a0f804001e40e805801e0080032014), (104,0x38810007e03e01c20d705c028c138098)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x69821e801a60956006981e1801a60a4600698290801a600060069810e801a6122a00698254801a6094e00698252801a60f5200698411801a60a520069803a801a6121a006980ca801a605c200698375801a60dfe00698034801ee0492007b83fb801ee056e007b8233801ee0292007b83b0801ee1522007b816d81c1a00eb04ab003ac0f0c00eb0523003ac12a400eb03c7003ac115c00eb051f003ac208c00eb0529003ac1ea400eb0045003ac255400eb050f003ac144c00eb051b003ac10dc00eb0521003ac147400eb0003003ac087400eb0901003ac0dfc00eb0125003ac01a400eb0149003ac052c00eb014f003ac23ac00eb0839003ac0e5400eb08dd003ac121400eb0899003ac172c00eb007301d3401a608ae006982db801a60a360069821b801a60a3e0069821e801a6120200698253801a6094a0069835c801a60f0e00698298801a6028600698297801a611ba006980958189200b703c5002dc115c00b70955002dc143c00b70513002dc146c00b70437002dc147c00b7034f002dc10f400b70901002dc0cdc00b70039002dc106c00b705ad002dc006c00b70051002dc17c400b70839002dc050c11b9004384808010e0c6e0043828a8010e0a22004380008010e0a82004382838010e0a06004382808010e09fe004380068010e1252004380188010e078a004381e38010e08ae004384aa8010e0a1e004382898010e0a360043821b8010e0a3e004381a78010e087a0043828e8010e00820043819b8010e08360043802d8010e00d2004380b28010e02de00438021801d608fa00758486801d60026007580f9801d6137e00758170801d6074e007581ca801d60f120075805a801d601020075835a8006a008703c10021c0f1c008704570021c146c008704370021c14740087037f0021c019c008701250021c010c00eb0787003ac02940e4100698000801a6069e00698020801a6066e0069820d801a612020069831b801a60a2a00698288801a60a8200698283801a60a0600698280801a609fe00698006801a61252006980ed801a6000600698131801a6078200698018801a6078a006981e3801a608ae006984aa801a60a1e00698289801a60a3e0069821e801a6122a0069828e801a6094e00698252801a60f520069800d801a600ce0069823e801a6121a006984df801a60dd6006981ca801a6049200698097801a60e0e0069816d8176200cf03c10033c0f1c00cf04570033c255400cf050f0033c144c00cf05b70033c146c00cf04370033c12ac00cf03c30033c148c00cf05210033c147400cf00030033c087400cf05e90033c12a400cf04a70033c129400cf046f0033c11ac00cf037f0033c049400cf07890033c054c00cf08eb0033c15a400cf03950033c109c00cf04850033c226400cf08a70033c14bc00cf03a70033c068c00cf05bf0033c1b7400cf02e303bc4016e0002005b81a78016e0082005b819b8016e0836005b84808016e0c6e005b828a8016e0a22005b82a08016e0a0e005b82818016e0a02005b827f8016e001a005b84948016e0782005b80188016e078a005b81e38016e08ae005b84aa8016e0a1e005b82898016e0a36005b821b8016e0a3e005b82d68016e0036005b80338016e06fe005b802d801a6024a006980b781e2200cf00310033c147c00cf043d0033c106c00cf00510033c000c00cf02630033c146c00cf04370033c148400cf051d0033c087400cf09150033c11f400cf090d0033c004c00cf02e10033c26e400cf07890033c0ae400cf014704364016e0062005b80008016e078a005b828f8016e069e005b821e8016e078e005b822b8016e0082005b819b8016e0836005b84808016e12aa005b82878016e0a26005b82d68016e0036005b80288016e03b6005b80018016e04c6005b828d8016e086e005b848a8016e0bd2005b82908016e06fe005b80928016e0d9e005b83c48016e0772005b82b48016e0492005b83358016e05b607068006c0004001b03c10006c00c4001b03c50006c0f1c001b04570006c2404001b06370006c1454001b05110006c1504001b05070006c140c001b05010006c13fc001b09550006c143c001b05130006c16dc001b051b0006c10dc001b051f0006c0d3c001b043d0006c12ac001b03c30006c148c001b03230006c12a4001b04a70006c1294001b00270006c0cdc001b00410006c0da4001b0a690006c003400b70149002dc058400b706b9002dc1ea400b70823002dc14a400b70531002dc14bc00b7012b002dc1ed400b70625002dc050c11b9000d828f800360002000d81a7800360082000d81b480036008a000d828d80036016e000d8534800360a3a000d823f800361202000d831b800360a2a000d8288800360a82000d8283800360a06000d82808003609fe000d821e800360646000d80188003608c6000d82308003608be000d822e800361036000d800b8003602c6000d80ae800360d22000d829680036003e000d84d080036001a005b83b98016e056e005b83b78016e0572005b815781d52002f051f000bc0114002f043d000bc206c002f0839000bc146c002f00b7000bc0f04002f03c5000bc115c002f0901000bc18dc002f0515000bc1444002f0541000bc141c002f0503000bc1404002f04ff000bc2554002f050f000bc144c002f04ab000bc0f0c002f0523000bc0c8c002f0521000bc1474002f04a9000bc1ea4002f0823000bc2374002f0529000bc050c002f003f000bc014c002f037f000bc004c002f005b000bc07bc002f0395000bc005c00cf012f0033c166400cf07970033c166c00cf00ad02c94016e0a3e005b828d8016e016e005b84aa8016e0a1e005b82898016e0b6e005b821b8016e094e005b82528016e074e005b80128016e0ee6005b82ef8016e0296005b803d8016e0f6a005b8298814ba00a7051b0029c00fc00a701430029c147c00a700b70029c10dc00a705e90029c118c00a704610029c117c00a7045d0029c049400a707870029c168400a7014b0029c01d400a707730029c007c0a59) (ReplayFast.packedGroup 3 0x75803a801ee121a007b8009801ee03e6007b8170801ee0dd6007b80fc801ee074e007b83c4801ee059e007b81ca801ee0b6a007b8266801ee0eca007b82de815da00eb051f003ac0d3c00eb0045003ac146c00eb00b7003ac115c00eb0955003ac143c00eb0513003ac10dc00eb051d003ac240400eb037f003ac049400eb0789003ac1a1c00eb04cd003ac10b400eb05ad046e401a612020069831b801a60a2a00698288801a60002006982a0801a60a0e00698281801a60a020069827f801a6001a00698494801a60062006981e3801a60086006981b4801a600b6006980f3801a60a3a0069823f801a60a3e006981a7801a6008a006981e0801a6078a0069822b801a612aa00698287801a60a26))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x698288801a60a8200698283801a60a0600698280801a609fe00698006801a61252006981e0801a60062006981e2801a6078e0069822b801a6086e0069821e801a607860069816f801a60a3a00698162801a6094e00698252801a600b60069815d801a608fe00698034801d602c2007580b1801d602ca007580b3801d602de0075841c801d60d72) (ReplayFast.packedGroup 1 0x1a60a3e00698000801a6069e00698021801a606d200698022801a60a360069805b801a612020069831b801a60a2a))))
def a19 : List (Nat × Nat) := [(6,0x3880fc07803841800a304e0200060011), (11,0x7102f811c07c03c01800a304001f4080030010007c03a011), (33,0x3880fc07803841800a304f8270100030), (41,0x2c007101f00a304001e40e807102b80a404001f00d0048022004), (45,0x7101f00c0051827013008003e810004001f), (51,0x3880fc07803001500a304882000f205802000f0060014), (52,0x3880fc07803841800a304e0200060020)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f001fc0b34007f00f10543400be08c6002f8230800be08be002f822e800be0eea002f809c800be0276002f809b800be1036002f8348800be0ee2002f800f814b2001b00010006c0d3c001b05210006c1474001b046f0006c11ac001b04610006c1174001b000d0017c00fc005f02cd0017c00bc0087037f0021c11f4008700430022c0c14008b09750022c0104008b03690022c03c4008b00970022c0e54008b04850022c275c008b06db0022c06940c55004380008010e005e004381bf8010e001a004381e38010e069e004380188010e00060043848a8010e0a3a0043800c8010e0366004381b48010e066e0043802c8016a005f003f0017c000c005f000d0017c0a84005f00310017c0004005f03c50017c0f1c005f04570017c147c005f034f0017c10f4005f05210017c1474005f021d0017c2454005f04710017c11bc005f046b0017c235c005f08e90017c092c005f00190017c0e54005f03690017c1214005f07f10017c275c005f002f0021c0114008703bb0021c0ac4008701610021c0404008706bb0021c1db40087082b0021c0cdc008702c30021c0adc0087047f0021c1b34008707bb0021c125408f5003f8006800fe0002003f81e3800fe1202003f831b800fe0a2a003f8288800fe0a82003f8283800fe0a06003f8280800fe09fe003f81a7800fe0062003f8001800fe122a003f828e800fe007e004384948010e0032004381b48010e0086007380d9801ce066e0073802c8016a0087051f0021c00040087034f0021c2454008700030021c0034008709010021c18dc008705150021c1444008705410021c141c008705030021c1404008704ff0021c00fc008709290021c0064008703690021c01140087051b0021c02dc008700490021c0e9c008700310021c0f14008703c70021c115c008709550021c143c008705130021c16dc008704370021c10f4008704ab0021c0f0c008705230021c1474008704a90021c129c008704a50021c0dfc008700430039c059400e7016b0039c05bc00e706a30039c1a6400e7052f0039c14c400e705290039c055c00e70083026b4010e0002004380068010e12020043831b8010e0a2a004382888010e0a82004382838010e0a06004382808010e09fe0043801f8010e1252004380248010e074e0043828d8010e06fe004380398010e0a3e004381a78010e122a004380018010e0032004381b48010e008a0043805b8010e0062004381e28010e078e0043822b8010e12aa004382878010e0a26004382db8010e086e0043821e8010e0956004381e18010e0a46004382908010e0a3a0043810e8010e0952004382538010e094a004380178010e0086007b81ca801ee0a52007b8475801ee0102007b834c801ee0d6e007b8298814ba007f0003001fc0034007f02a1001fc00c4007f0001001fc0f14007f03c7001fc115c007f0901001fc18dc007f0515001fc1444007f0541001fc141c007f0503001fc1404007f04ff001fc2554007f050f001fc144c007f051f001fc0d3c007f043d001fc0c8c007f0915001fc1484007f051d001fc146c007f006d001fc009c007f0337001fc11fc007f0041001fc0da4007f0a69001fc02dc007f0033001fc0114007f007b001fc1ea4007f003f003fc0dfc00ff007f0049c0b840127026d0049c0ee4012708130049c0514011f04370047c1e24011f07870047c050c011f00eb046e401fe0a3a007f8236801fe08d6007f8376801fe0c76007f80fd801fe012e0394803dc058400f70163003dc057400f7076d003dc1df400f7076b003dc0b6c00f702dd003dc0b4c0e8d003f828f800fe008a003f828d800fe016e003f822b800fe12aa003f8287800fe0a26003f82db800fe087a003f8255800fe0786003f8291800fe1202003f8254800fe0f52003f8021800fe0a52003f8034800fe0292003f80a5800fe1072003f83b9800fe007e08dc8034c147c00d3051b0034c02dc00d304570034c10dc00d3051d0034c129c00d304a50034c1a6400d305310034c14bc00d306a30034c048400d3007f0034c1e1c00d300a703b94010e08ae004382908010e0a3e004383448010e105e004380ab8010e072a004382298010e090a0043826b8010e016208ec8006c0004001b00310006c1484001b051d0006c0f04001b000d0021c0b34008708a70021c004c008703950021c026406fd000d8000800360782000d801880036078a000d81e38003608ae000d8480800360c6e000d828a800360a22000d82a0800360a0e000d8281800360a02000d827f8003612aa000d8287800360a26000d82db800360a36000d821b800360956000d81e1800360a46000d81a7800360a42000d828e800360006000d810e800360a3e000d825480036094e000d825280036001a004384948010e0086006981b4801a6016e00698034801ee0586007b802c801ee066e007b8047801ee06fe007b803d8024e024a009380b28024e02d2009380b78024e0d46009383438024e0d72009382978024e0846009382988024e072a009382948024e090a0093844c8024e0d4203a68047c1474011f047f0047c1484011f00030047c0874011f09150047c12ac011f04a70047c1294011f04630047c2434011f01950047c1bac011f06ff0047c1c24011f02490047c1fdc011f04670047c06f4011f06550047c124c011f0a8b0383401ee0956007b81e1801ee0a46007b8254801ee0782007b81e3801ee08ae007b828f801ee1046007b8294801ee0f52007b84aa801ee0a1e007b8289801ee0b6e007b828d801ee086e007b821e801ee0a42007b828e801ee0006007b810e801ee094e007b8252801ee08de007b8235801ee06fe007b8092801ee00ea007b80a9801ee029a007b8475801ee072a007b8242801ee1132007b8453801ee074e007b80d1801ee00e6007b836e801ee1062007b8171801ee0a5e007b82df81de200eb0457003ac16dc00eb0437003ac240400eb04a7003ac129400eb06b9003ac1e1c00eb0531003ac050c00eb052f003ac237400eb012b003ac03fc0bb1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xd82558003608c6000d80e98003604c6000d80e3800360976000d80df800360926000d82348003604a607508000c14840003051d0000c000c0003021d0000c24540003051f0000c146c000309010000c18dc000305150000c1444000300010006c1504001b03230006c0d3c001b05070006c10f4001b05030006c1404001b04ff0006c0034005f02ef0017c1224005f08db0017c0a3c005f029d0017c2324005f02bd0017c1284005f06f70017c2254005f08cf0017c0934005f09990017c1bd4005f02e50017c11cc005f04790017c0da4005f07470017c1b54005f02c30017c082c005f00b70017c0b4c005f01b90017c0b8c005f02790017c0c14005f06fd0017c0f04005f07550017c0abc005f) (ReplayFast.packedGroup 2 0x5f03f50017c00c4005f03fd0017c1484005f04870017c2454005f051d0017c146c005f00a30017c0e3c005f047f0017c1194005f08e10017c0784005f01250017c1bfc005f02e90017c1e1c005f02af0017c02940e41000d8290800360006000d828e80036043a000d847280036090e))))
def a20 : List (Nat × Nat) := [(0,0x3880e1060028c138080), (6,0x1c4070828c13e09d), (23,0xe205e025011807e03c01c20a8051827410007c01c00c0040011), (52,0xe586ed0e205e014608003e81e4060029010007c03400e), (58,0xe586af0be05e014608003e81e40e206802d00f006e01d), (71,0xe046af0bc02000f20740340168092037)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf0041c09740979007f828f801fe0a36007f8059801fe0872007f801c801fe00f6007f8062801fe0182007f805f801fe0866007f8290801fe135e007f83b3801fe1356007f8341801fe0a26007f8287801fe0a16007f8283801fe12a6007f80f78256a00f7016d003dc031400f70159003dc132400f7044b04464007e001a001f80398007e0a3a001f80188007e0026001f80628007e0a36001f828f8007e0166001f82558007e07e6001f81898007e07f2001f82938007e0652001f81a18007e00c2001f82928007e10f2001f82db8007e0a26001f82878007e0a16001f82838007e0a06001f82808007e09fe001f803d8007e132e001f800f818d200f7051b003dc00e400f70061003dc031400f700c1003dc02fc00f70433003dc00c400f70521003dc147c00f709af003dc1d9c00f703b3003dc1a0c00f701ef01d04001e00c2000780678001e018a000780608001e0a360007828f8001e0166000784c98001e000e08ee8039c05b400e701510039c146c00e704330039c147c00e704390039c00c400e700030039c240400e7086f0039c13f400e704ab0039c12a400e704a70039c129400e704630039c14f400e703750039c0ddc00e703730039c0cbc00e705030039c148c00e704570039c1ae400e708230039c19d400e705070039c14a400e7050b0039c14c400e7050f0039c144c00e704030039c16dc00e7000f0039c14bc00e706550039c173400e701590469401660a360059828f801661052005980a880166018e005980628016608660059821c8016601660059800080166001a0059829080166090e0059801880166122a0059828e801660956005982358016608c60059822f8016608ba0059802c801ce05760073823f801ce146200738232801ce11c2007380f0801ce05aa00738129801ce10a60073837f801ce0cb600738174801ce0ea200738158801ce055e00738377801ce05720073815e801ce059e00738039801ee00f6007f803f8020e00c2008381878020e05fe008380928020e0c9e0083805281c8200ff04c5003fc133c00ff02dd003fc1c1c00ff02d3003fc08e400ff07cd0185401ee0562007b828d801ee0a3e007b8414801ee0866007b821c801ee0166007b81f9801ee0626007b804f801ee00c2007b80d0801ee0f9a007b806f80f6200e7016d0039c054400e700c70039c146c00e704330039c147c00e700b30039c00c400e702df0039c17a400e7051d0039c0b1400e703750039c0c7400e703770039c0dcc00e703630039c223c00e705b30039c1a3c00e708230039c23d400e706ab0039c110400e7057703b2401660062005980218016600b200738030801ce00be02f8802cc05b400b30151002cc031c00b300c5002cc030400b3051b002cc10cc00b3051f002cc10e400b300b3002cc00c400b3051d002cc0b1400b30045002cc115c00b3004d002cc1aac00b30699002cc002400b30311002cc0bdc00b3030f002cc0be400b30823002cc23d400b30039002cc19d400b300ed002cc15ec00b30159002cc132400b3044b04464013602a2004d8062801360a36004d8219801360a3e004d821c801360166004d8001801361202004d82558013608c6004d81c4801360662004d84ac801360716004d801c801360cea004d8283801360a46004d8285801360a1e004d8289801360806004d82db80136001e004d816e801360caa004d82648234a0013016d0004c0544001300cf0004c031c001300c10004c146c001304330004c147c001304390004c02cc0013051d0004c12ac001304a90004c129c001304a50004c1aac001306990004c257c0013004b0004c0fc40013033f0004c148c001306750004c0024009b093f0026c03b4009b052b0026c21e4009b05330026c2584009b082f0026c055c009b004d002cc114c09ad004b80a88012e0a36004b834c8012e0a3a004b80638012e0d56004b80608012e0a3e004b84378012e094e004b82528012e01b6004b80928012e0a62004b83278012e0a5e004b80528012e014e004b82db8012e0b86004b82898012e0a6a004b82878012e0a02004b82858012e0a0e05028022c147c008b051d0022c146c008b04ab0022c12a4008b04a70022c1294008b03f30022c0c4c008b03f90022c149c008b008d0022c0e34008b03430022c1494008b09c10022c1f3c008b00390022c257c008b01190022c1d9c008b05330022c10c41045004381bb8010e05fa004381978010e06c6004384478010e00de004380048269a005f051b0017c147c005f08290017c0544005f013d0017c032c005f00c90017c031c005f04330017c02cc005f00310017c1474005f04a90017c129c005f04a50017c23f4005f03fd0017c0fd4005f08790017c16dc005f05130017c143c005f050b0017c141c005f05030017c1404005f04ff0017c00bc008709290021c0384008703a30021c00fc0087038f0021c11f4008700130021c2434008701f30021c0b84008703b50021c16f40087083d0021c257c008705330021c26ec0087012903bc400fe0a36003f8219800fe0a3e003f821c800fe0a3a003f8252800fe0d56003f848f8257a005f00010017c0034005f03790017c0fd4005f051b0017c147c005f08290017c0544005f00c70017c0314005f00c10017c10cc005f04390017c02cc005f00310017c2454005f051d0017c12ac005f046b0017c118c005f00610017c00bc007f047d001fc0094007f0345001fc1194007f01e1001fc214c007f06ff001fc0ac4007f02af001fc0664007f07cd001fc038c07a50025847e8009610f2002582db800960a2600258287800960a1600258283800960a06002582808009609fe002581fe8009606560025828f80096004a003f8025800fe009a003f84cb800fe121e003f8073800fe01da09608012c0184004b08fd0012c21e4004b05b70012c144c004b050f0012c142c004b05210012c1474004b00030012c0874004b051b0012c11bc004b046d0012c2134004b08190012c0acc004b0025001fc0f8c007f0953001fc09dc0c59) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5b70041c003c0107052f0041c09840107012b0041c0474010707b1019e401fe001a007f8039801fe0a3a007f8018801fe0026007f80a8801fe0182007f828d801fe0866007f828f801fe0872007f8059801fe0956007f801c801fe0cea007f803d801fe00fe008381f88020e0a46008382958020e10f2008384b08020e01da08de803fc147c00ff051b003fc02cc00ff0439003fc00e400ff007b003fc054400ff0433003fc19d400ff051d003fc11f400ff000d003fc00c400ff0521003fc000c00ff021d003fc240400ff04ab003fc11c400ff046d003fc11ac00ff007f0041c0abc010707370041c0b840107064f0041c162c010707f50041c0bac010700ed0041c148c0107020d0041c25840107) (ReplayFast.packedGroup 2 0x10704570041c05b4010701510041c04f4010700030041c147c0107051b0041c21bc010704ab0041c12a4010704a70041c12940107033f0041c0d04010705350041c1ae4010708230041c148c010705010041c14a4010705030041c14c4010705070041c142c0107050f0041c144c0107))))
def a21 : List (Nat × Nat) := [(3,0xb001c40a0828c0b604100f8064024011), (4,0xe205041f00f0054028c13008003e81e4082030014808003e011), (15,0x38814107803841520a304e826012008003e81e0082030), (18,0x71023c0fc07c028c10007c020807c032011), (23,0x3880fc07803841800a304001f0082030), (31,0x7400e205e025812805182000f207102080c005a029), (33,0xe205041f00f0054028c13c098048010406001e), (34,0x1c40be04a02300f807802a014609804802000fa07801c00c004001f), (37,0x388141054028c13008003e81e40e203801800a4040011), (38,0x7102820f007082a014609804001f40f204101800a004001f), (44,0x7101e00e106002a014609004001f4082030), (57,0xe205041e00e1051827813008003e810406001e), (61,0x50410007d03c816c07c03c01d808003e016), (63,0xe205041e00e1054828c13a09804001f40f20410180080032011), (65,0xe205041e00e1051826010007d03c80f0060018)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x9384b08024e097a0093843c8024e04ba00938007814aa009b051f0026c146c009b00b30026c10e4009b00830026c00e4009b005f0026c01ec009b04330026c17a4009b068f0026c05b4009b01510026c031c009b051d0026c12ac009b04a90026c129c009b04a50026c0134012706ab0049c257c01270093004bc0fc4012f039d004bc148c012f067d004bc14ac0a65009380a88024e0a36009382198024e0cea0093828f8024e0166009382538024e094a0093806d8024e11ea009382988024e01da009382978258200ff013d003fc147400ff04ab003fc129400ff03f3003fc0fe400ff0527003fc027c00ff03a1003fc149400ff047d003fc004c00ff090d003fc07cc00ff012f003fc19ec00ff02e1003fc0ecc00ff095f003fc26ec0ef1005980f1801660a42005982438016600060059848a8016609560059825480166094a005982378016608d60059823180166033a0059836e801660dc20059812b80166048a005982dc801660caa0706800fc146c003f051f000fc20a4003f016d000fc0544003f013d000fc10cc003f0439000fc02cc003f0001000fc0034003f0521000fc121c003f0031000fc2454003f05e9000fc1474003f0901000fc12ac003f04a9000fc129c003f04a5000fc11ac003f0463000fc0164003f047d000fc007c00ff0a31003fc119400ff08e1003fc078400ff02d5003fc214c00ff06ff003fc0ba400ff065b003fc0ac400ff02af003fc066400ff02b9003fc01fc01270093004bc1a3c012f0097004cc018401330929004cc0c440133030f004cc0c1c013304ff004cc148c01330823004cc205c01330501004cc14a401330143004cc140c01330531004cc141c0133050b004cc143c01330513004cc16dc013308dd004cc14bc0133015902e64025e00620097828d8025e0a3e009780598025e0872009782198025e08c6009782558025e08d6009780008025e10520097802c8025e003e009782328025e10a6009781588025e03c20097848a8025e0a3a0097823e8025e0dfe009781578025e0332009780068025e027a0097803f8025e0126009782908025e090e009785188025e04a6009783a88025e057a0097832d8025e05720097816a8025e058e009780a88025e018a009784808025e00f6009782628025e099e0097816e8025e0b36009783838025e11ba009781698025e14c6009783e68025e14260097809680c3a012703f30049c0c4c012703d10049c0184012700e303e6401fe06ee007f817e801fe06e6007f81b5801fe01c6007f8091801fe0b06007f825f801fe06ca007f8096801fe0342036c800fc147c003f0439000fc0034003f0073000fc007c00ff0083003fc017c00ff0151003fc146c00ff0433003fc007c00ff051f003fc10e400ff0083003fc19d400ff000d003fc01cc00ff0039003fc030400ff00b3003fc240400ff007f0049c01ec012709290049c13fc012705010049c140c012705070049c142c0127050f0049c144c0127001b0049c237c11b9) (ReplayFast.packedGroup 4 0x4d828f801360166004d800680136057e004d84908281a001700390005c000c001702a10005c0314001700c10005c02fc0017000d0005c1474001703130005c0ddc001703430005c2814001703b30005c26bc001702af0005c02340017000b0026c11f4009b091101e8400be0002002f800f800be0072002f801780c5200730003001cc0a8400730915001cc078c0073024b001cc1b340073025303dd400be0002002f8006800be06f2002f8001800be003e002f8150800be0a36002f828f800be1052002f8062800be0866002f821c800be0166002f8018800be122a002f828e800be0956002f8235800be08c6002f8030800be004a002f81a2800be08fe002f8518800be08ca002f80f0800be04a6002f8429800be0dfe002f8388800be0562002f8157800be05a607cc800fc146c003f051f000fc20a4003f0001000fc0034003f0003000fc2454003f051d000fc12ac003f046b000fc118c003f002f000fc007c007301e3001cc0164007300390026c11fc009b0a310026c1194009b02530026c214c009b06ff0026c06dc009b07070026c09940e2100398018800e60a3e0039821c800e600fe003980a8800e60a3600398219800e6016600398290800e60a3a00398001800e6043a00398255800e608e200398236800e600e600398041800e60072004d802f801360cea004d803d80136009a0093823e8024e121a009381708024e0c9e009382c58024e0fea009381758024e01da009382918024e041a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5f84d78017e0a26005f84a98017e0a1e050a8026c00c4009b000b0026c00e4009b00030026c0a84009b016d0026c0544009b00cb0026c031c009b00c10026c146c009b04330026c147c009b04390026c02cc009b000d0026c1474009b09010026c18dc009b05150026c1444009b050d0026c1424009b05050026c21bc009b04fd0026c12ac009b04a90026c129c009b04a50026c14f4009b053f0026c0dd4009b031d0026c0bf4009b032f0026c140c009b04ff0026c148c009b0a050026c141c009b054b0026c142c009b050f0026c144c009b05b70026c013400bf047d002fc25d400bf01fb002fc0d9400bf067d002fc19ec00bf0081002fc14a400bf052f002fc1a2c0a61004d8037801360a36) (ReplayFast.packedGroup 0 0x17e0036))))
def a22 : List (Nat × Nat) := [(5,0x7102820f8078838414609d04c01e0082030), (15,0x1c407e03c01c20c00518200082030), (23,0x1c407e03841800a304001f0082030), (28,0x3880f1070828c13a091), (38,0xe205041e20e1051827413008003e810406001e), (44,0xe203f01e00e1056828c13a091), (47,0x7020e2047823011007082b813a07902d016408203000f8064022008), (63,0xe205041f00f0056028c12208003e81e0078030)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1366 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1366 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 60, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1366 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<188) : outRef i%2≠0 → outRef i/2<1366 ∧ newAt (outRef i/2)=i := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<188 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<188 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<188 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<188 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<188 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<188 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<188 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<188 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<188 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<188 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<188 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<188 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<188 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<188 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<188 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<188 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<188 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<188 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<188 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<188 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<188 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 22, newAt (1344+i.val)<188 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1366) : newAt i<188 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_11 : i<704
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
    · by_cases he5_8 : i<512
      · by_cases he5_6 : i<384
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
      · by_cases he8_9 : i<576
        · have h := newPg8 ⟨i-512,by omega⟩
          rw [show 512+(i-512)=i by omega] at h
          exact h
        · by_cases he9_10 : i<640
          · have h := newPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
          · have h := newPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
  · by_cases he11_16 : i<1024
    · by_cases he11_13 : i<832
      · by_cases he11_12 : i<768
        · have h := newPg11 ⟨i-704,by omega⟩
          rw [show 704+(i-704)=i by omega] at h
          exact h
        · have h := newPg12 ⟨i-768,by omega⟩
          rw [show 768+(i-768)=i by omega] at h
          exact h
      · by_cases he13_14 : i<896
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
    · by_cases he16_19 : i<1216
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
      · by_cases he19_20 : i<1280
        · have h := newPg19 ⟨i-1216,by omega⟩
          rw [show 1216+(i-1216)=i by omega] at h
          exact h
        · by_cases he20_21 : i<1344
          · have h := newPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg0 : ∀ i : Fin 64, outRef (0+i.val)%2=0 → outRef (0+i.val)/2<7687 ∧ wantedMask (0+i.val)=rootMask (outRef (0+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg1 : ∀ i : Fin 64, outRef (64+i.val)%2=0 → outRef (64+i.val)/2<7687 ∧ wantedMask (64+i.val)=rootMask (outRef (64+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg2 : ∀ i : Fin 60, outRef (128+i.val)%2=0 → outRef (128+i.val)/2<7687 ∧ wantedMask (128+i.val)=rootMask (outRef (128+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldEq (i : Nat) (hi : i<188) : outRef i%2=0 → outRef i/2<7687 ∧ wantedMask i=rootMask (outRef i/2) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.H2 := by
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
