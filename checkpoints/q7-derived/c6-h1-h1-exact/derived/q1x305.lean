import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2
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
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x768814631c014331b814231b450212c84b1132c4ca12804d713584a3130dda10d51da00b182c2092089409188922244245767c13f1b6c13d04f06d11b3850407141c80d243430d08123048422b0b042bb0ad02b60ad40b002bc0ae087421c086c1d2072c1ca02980a502901170458115 else (if page < 2 then 0x4911243052927449cdd8403800df496c0dd49540da493924c78e1e307895e0577a5ddb7711da72bbcf1e2ac8ab83bd8abc3bed0162b00efd40950f135a487a228cd8f22746aa1aacc531ba4c7f1b805141480528785de027799da431c9da3760825836202570958255360025435fddbf else 0x78a5e1e7821ded777ddc776ad4202b253982b5539a2b5939b503d43551089b326d49af26e89b24ce49b44fed33526e49b14ce09b850cd337211484321292cd211084c4b3c54a1534548153c5491531e4478a1daa0ce83760dd436c0dad38b0b5c2d676182617909da807b924d49241ec)) else (if page < 4 then 0x5c119a0667d7035add64f59399295931926649564b5ed96f95d995e757996ee5bb56ba57755db480920348394957a71e8f7925e3f78dde2d7889e0c77c5dcb76bd1727a39e487729dae511156043fd108442d43a537902b40b5032504cf063c0d3a54e9d33c4cfddba3545e6f7971e45 else (if page < 5 then 0x715d7177271714725dc965b256c7713966471c966071a12684999c545829a086825a0d6d5d999432d0d06470fee3ff4ff43fbcff040e903d40dd0416b79ae36ca5b565ef9b315c49b0f5c41b0a5c39b065975ac35971ab75965ab6657196a671195567fd92c673999e5c299a8668d705 else 0x30f4b5c2b609bc22a48541bbc69018c85540ddc2de09901f505400e174a9bec7429ba56eadcfa6e09b8a6e25d506d95b686cf9b4372edb4572f9d456bf5c9374c9d3b686da1f678d9df679598b6645c8c6639c8973a9990722dcf57219c817319c8472b179c4e093b84ef17767171c58))) else (if page < 9 then (if page < 7 then 0x37585cc372c5cb17105c116fc5be16f45ba2f98bd22f20b9a16d85b216bc5ae169095c168459e24c859d164c5901f1c58e1ef858d1eac58c1da8588712d2415661562557954154f153254894f753ad4df53494c5525d45b512543b50ad3d84d052f945d50713da8f193954d94356cc84 else (if page < 8 then 0x1cf873c1cec73a1cd87351cbc72e1ca87281c847201c7c7151c5070f1c3870d1c3070b1c0c7021c0462d51dc61f184060f4c3c60c1820605180d1bf18011ba17fd1af180919d17f117f17e50a717cd07a3f085e917985e53ad45dc1768e8f1764e8117605d338405d237d45cf37885cd else 0x23548d423448d023348cb23288c923148bc22ec8b722d48b422cc7f31fa87e91f707db1f3c7ce1f187c51f0c7c11f007bd1ef07b71ec87b01ea47a81eb47a51e8879f1e447801de47781dd07721dc47701da47681d907631d887611d8075d1d647581d487511d4074f1d347451d08741)) else (if page < 11 then (if page < 10 then 0x28d8a2f28b4a292870a0d2814a0428009fe27f49fc27c89f127b49eb27a89e927989e327889dd276c9d8274c9cf272c9c725c895a25649512540948251c94324f093b24dc93524c493024d092e24b0929246890c241890524008fe23f08f523d08ef23b08e923948e123808dc23688d8 else 0x3350cd83348cd0333cccd3304caf32a4ca7328cca13280c9e3248c913234c8b3228c892fd4be42f60bd72f50bd02f34bcb2f1cbc62f24bc32f00bba2ee0bb02e9cba32e84ba02e64b982e54b932e48b912e28b872e14b842e0cb8029f0a632988a55292ca4a2918a4128f4a3b28c8a31) else (if page < 12 then 0x3ad0eb23a5ce963a48e8e3a34e893a1ce8039fce8539ece783838e0537ccdf237c0dea3784de03778dd93760dd53750dd23740dce3728dc93734dc73714dc43708db4369cda63694da0367cd9b3664d98365cd963458d023404cf633d4cf133b8ced33acce933a0ce53390cdc3368cd5 else 0x88c220086813e046c11804500b6029dee154b147651b134b4c9131c4c6d30e4c3530b4be92b44ab12a04a792984a5d2904a3d28c4a2528846e51c146b91be46b519c466d1a0466519245f917d45ed178429508d420d07841f507441c8fbe3e94f9b3e64f943e4cf983e3cf8d3dfcece)))) else (if page < 20 then (if page < 16 then (if page < 14 then 0x5360c8353094bf30ed4aa52b54a922908a722992f350c86ee1bb46ec503468d4fe52594fdc09026b8e4226a113b26b10e9439c83820f8d4820ecd46403c68f30f06871a2cc381a28f7c3dd80d230c40d130bcbab2e34b7f2df86850310680030c67e178c5971610583096824c0928225 else (if page < 15 then 0x66d1d0f7279d0d64f987d63bd8ea74518e973f18e873c124048f19d5675db336615aef6e758fa6459aa76431c0c6a8db936e316056a816035809a9a57cd90557c9903624988462097135c216e8594164058e563658c95f457a15e557795dc5c0564958f15d350054b35498d903648d91 else 0x7b41ecf7b39ecd7b31ecb7b29ec97b1d56700f501c453167c4af50ed653c8595e5562d6789bb1729188021d97966399cbd724156c5861b67347caf56f056a472095bd1a74b2561a0b0e2c8514f646559e4b15cf174e1b927575d5c728dd4d6c65d4b71e5a617539d3d74ddd3072819b5)) else (if page < 18 then (if page < 17 then 0x15a00162de0b772db801415fc57915d402900a00250078019006066b19990013b70e1f348d1f8435c9bf2df0b7b52313e24e1498120014a252dd4bb52f14a752993f44cb058253594d500d405103bd2be54915235495c274e05bd80001b9a401158955e1ee27b81edb7b69ed47b4ded2 else 0x191099b013d0e226500370581b2d015dd605cd1aab47102f203b962368dcab620ad1444b4c2e801893a33489d61014d73d1599d5f57f0f7e6ae9308449d4a11ad4cfa2ea831021704955a6d8971a5c7e07b593a20bb4dda09a58fc6a4161d054c0400151a5f6ddd9175800b196efd9c1) else (if page < 19 then 0x2a20ed861ecf1d20c95c50ca5a5945156960c642260be9b944460a8b0c6034461a417b5cdc32239d55bc12688c32cf883342a4df73adcd04717c8c11c6027346843263ce88156be1a8f4cf5ce445a94a07b6126b571cd29586c983200947a210572a5e006b947fd79a5e515a93958c55 else 0x6a315996c857425cfda9256b95aa6ea16de6ec0ee245211495840b14068416d136daff018003f2ca053406610222ff465343ad8f105b0e5104d84a24894c0043b823c1364edb3b812a43bc8c4344a013243c18960138c5402fc99113550e56a4d042616959f63d18f20171a5c54395a7))) else (if page < 23 then (if page < 21 then 0x5a3dbb659fd67a5e2d8fe63d972e5cb561967b9a3573541835f617315cb17d9575168a5a3968c6a597495b95b025f916925d29bc46f01bbc6ef943c652d6770819ca55e297925e4daac6dedcd66dd02a568c569759e568168cdbbd566967b5f597e15e357875e2179058555a6566d62f else (if page < 22 then 0x57caf23ce01802b8818c5729a5b13000ed20b464714d463744840cd1918b2004b81370a08708039ce9c06ec1b74a6c7b4455d12e44a51260c940492c913c12c98b223010c130a701a806902a1057515045442fd0bd432b05b815b0a5826d05f863905f07d30a0016357ed6076ed00fb else 0x6d482652fecb6101ad7275cbd5e1584cd6a3e0c1354ed06a338fc9b64494c4c06290f83474f1a1fecc0165e80bb09ac6c919e0c57133465543d5b6f6bcdb4168d161659615ce6651ab22e715f7256cff806202033ee42025e15adf62319d46c0d5cb6f5dd0b58919382fe827719244b4)) else (if page < 25 then (if page < 24 then 0x20489976ee03094409153655c0bc04ad8f867ec19608d481b4f8539439a148d3880d2447e52bf4cb532e3884d254e1d48b50c51fa43650033b792c04f8cc9932694604c0d30441f907f20a819943ed0e0064c83640844b52a8d3df2c58ad03a9cef721f145a1914a3843240680bb8fea else 0x1464ffa14210dc12ad5bb56d93dd3fe48c45264cbe05e8b1813a04f33064adb2b90a9c5e44b10133901813edae4148986d14604d12a804f93b8c04c526851612bd3e03250e302c445174f9ca8f2c104d461b826c0b4c1b466313962c6d39243e849345890f40588297201429a0a64acd) else (if page < 26 then 0x1bd4a87282986257104cf346574b51f1b2c01b423a25d87f73f90fe557180be6b84ed269559614add78e6abcbff2d8023904d0045313c0b961b063354cc1337b78b63698d1475684af06d6d8726ca852f31d449914c5119452d0dd14b9a524db5baf1484b153b7cc0b14d851c146cf24 else 0x7b944c95f3853d14ec50061708ac00c806152380f5144c4ee3144b0614693db07e84ad2c75390062cb0813e08ad65698601bc46f43a0997113a84e2694cae30ba4555054454606d84e564c586714f85475b998f7)))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 2 then (if page < 1 then 0x13625684ac002f12a825484a8094e02be0664044802b028a003c02b80a712300134489003f012e197832c01370c68019c2ec05d20a8011e81fa033e0072031c17902f005a40a880f701ec03d405e802281ad009e018400080a101f60274061014b00fa010412481a50026005c03b003100c801801c7802d else 0xa29d052a000300f2002c526008700b2012c51f0a3c062228e80918a3402f601fc5120a22143428605070a00004627f84fe00a502fa27c04f7001b00ea27784ee09da13a8027c4e409c6138826f80bb89a002d2017c4c8010d006a263805480f11a5a06144b9007100d201b4013817112c0003407c8007) else (if page < 3 then 0x2d785938035962400765848b08160c0122058405f95ca012a058c08395b2011e06a41ae817f015601540ff9164019645688ac00c3021e018c0a881890496022c049809900a6033402d8109016600a4010810b00f6009401e80b71be8017407b8df21be037b007e816b017a3788650006f017603440248043 else 0x28ed809aed00c5022e0064039b4a6026606bd9c232fa65c4cad000a815d6190c30002880b1617001dd7cf01670366007c02380b55708004548e00854f6c9ec808ca7200102061c1468083011a028c01b80653c24041405780093a0800740699c7038987110d661a6c34b067b805680cf31446078064813d))
  (v >>> (15*(i%64))) &&& 32767
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x1b800b024c07b03a805f03e4048021004602f404700980d40288012014808e026407700c40aa026c0ed004c02e01d80810394015020000a00b009102ec01f035404f040000400f000000d00960114092019c09503980ce01800fa00180f1001c0e200c804201e80d0010007f01f0011 else (if page < 2 then 0x400089003c0410234100040004c04001000400100040010004001000400100040010004001000334082031009a029c0c100780fc029010002d4087020c10002400e4025c0ec03440c502ac04d00c00640358010016800e00fc09c00ac0b302740b702bc0d7027803501e00e003600db else 0x2b006301bc100015410004000440400100022005303a010002c80b600dc0f00400100040010004000a10400100003010003fc033040010004000c0040010000a010003dc10004001000400100040010001c4100040010004000dd03ec1000400100028c050025009802c40d20400100)) else (if page < 4 then 0x2a4100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100039c10003d801404000ae040000804001000400100040003604001000400100040010004000a0036804a0400100 else (if page < 5 then 0x400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100027c009040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100 else 0x40010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004000d9040010004001000400100))) else (if page < 9 then (if page < 7 then 0x400100040010004001000400100040010004001000400100040010004000ad04001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004000730400100040010004001000400100 else (if page < 8 then 0x4001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000004100040010004001000400100 else 0x4001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100)) else (if page < 11 then (if page < 10 then 0x4001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100 else 0x4001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100) else (if page < 12 then 0x4001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100 else 0x4001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100)))) else (if page < 20 then (if page < 16 then (if page < 14 then 0x4001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100 else (if page < 15 then 0x4001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100 else 0x4001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100)) else (if page < 18 then (if page < 17 then 0x4001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100 else 0x4001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100) else (if page < 19 then 0x4001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100 else 0x4001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100))) else (if page < 23 then (if page < 21 then 0x4001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100 else (if page < 22 then 0x4001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100 else 0x4001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100)) else (if page < 25 then (if page < 24 then 0x4001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100 else 0x4001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100) else (if page < 26 then 0x4001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100 else 0x100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040004b04001000400100040010004001000400100040010004001000400100040010004001000400100)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then (0x252111ce02f013801f380dc052027dc052027003e701780a404f780a404e007dc05e029013e1020808402384042019008c101080640238404201d008c1010807402308074032011c202100f80460808403e0118403e019008c201f00e80463e111be01f00d803e3a111ba01d00d8037a01b00a8037b00f806c0176c07601d00df601d00d802ed807c03a01bec03e01d00dfc03a01b005c642235c06e017003d701b807c02f5c03e017003ee01f00b801eb80dc032017dc03e01900be102880840234402200d004d1008803c0133c05e011007cf00f804401f7807c02200f9e011007801fe011007801e7804401e00ba204d00880371016804401b0807402200d9a01d0088036d00e804401b3402200d002da0110068017a01100680166804401a00bb402200d005f402200d005c9014804401324032011004d2019008802648044012005a4022009002e4022009002c9008802400f48044012007c8044012007,0xafe0ae80aba0a8c0a5f0a310a0409d709a9097b094d091f08f108c408960868083b080e07f807ca07b40786075a072d06ff06d206a40677064b0635060705d905ab057e0550052304f504c70499046b043d041003e203b60388035a032d030002d202a50277024a021e01f001c301970169013b010e00e000b300870059002c0000) else (if page < 2 then (0xd20490238116c812408e0459e049023801f3813c092047ae04f024811e8a10dc5032811400b8a0550228017140ca055022e2813408a005c502a813408b8a0490228017140ca049022e28154092045a084ee82137a084be82129a0847e8211da0846682111a0030008203e01e00e0060020a0030010004101f00f0070030fe03f017807ff80fc06e01ffe03f01b80bff80fc07601ffe03f01d80bff80fc076037fe04101f807ff810407e02ffe04101f80dff810407e03b9d02e80f403e01e00ec06402a9d02e80f403e01e00ec06401abb03d80ec0377607b01d80aeec07602b00dcd80ec03e01c00dc06402600b4d816c03e01c00dc06402600b4d816c07601f00e006e0320135b81dc06e017b703b80dc04f6e037013805f101680a4023880bc052011c405e02d008cbc25b2f094cbc23f2f088fe02f015809e5a111958437580bc05600bd603b01780afb01780ac017ac05a02b005f602d015802f580bc05a02bbc05a02b005f602f01680ae52119,0xb800b520b240af60ac80a9a0a840a550a2609f709c80999096a093b090c08f608e008ca08b4089e08880872085c07f8079407660738070a06dc06ae06800652062405f605c80564050004d104a20473040f03ab0347031802e902ba028d02600233021d020701f101db01ae019801820154012600f900cb009e0070004300160000) else (0x58425f61096d842536108fd8423b6108cd84223840be05d02cff02f813c03ffc0be057027ff02f816c03ffc0be05b027ff030817c03ffc0c205f027ff030817c0affc0c205f02dc081f40c205dfa05d0268077e81740aa01dba0550268077e81840ba01dc205d0268077e81840ba04dc205d02a8077e81840ba055c205d02a8137e81740b601dba05b0268077e81740b604dc205d02d8077e81840ba05bc205d02d813708164092019b20550248067081640aa019c205902a8126c815c092019c205902b8067081640ae049c205102480470814409a011a204d02480470814409e011a204f02480468813c09a011a785069e12fa784469c06e02f014009e04a023003b3c0de04f007e7817c09e00fcf027811c01f7c09e047007e7817c0a204fda04d0228036e813408a00da58436d813c09600ba4850692111b2049022802748164092045b205102481164811c08a009,0xa830a6d0a570a410a2b0a1509ff09e909bb098d095f0931090308d508a70879084b081c07ee07c0079207640736070806da06ac067e0650062205f405c60598056a053c050e04e004b204840456042803fa03cc039e03700342031402fe02e802d2026e023f021001e101b3018401560128011200e400ce00b8008a005c002e0000))) else (if page < 4 then (0xbb04e826c117b609f04e826eec13e09d04dcf827413608bd904c825c113ae09f04b821edc13e097043eb82dc132097b704c825c10fae09f04c825edc13e09904bcf826412e087cf057827c11f9e09f047822f3415a09d046e6827411a085ad04e823410b9a09d046822eb413a08d045e482a4132089c9054822410b920990448216040fa061020c081fc0c20418103f81f40830207f03e8186fe17dbf8586fe141bf84eefe137bf84befe12dbf84a6fe11fbf8466fe1118103f81dc07f7d0b0df42837d08cdf4223f40f606d02ec081fc0fa07bfa07b02d80efe81ec0d603bfe07d03d80eff81f40f605bfe07d03d81afb819c0ae037fe07702b80dff81dc0ce037fe077033815ff81bc09e02fde06702780bff81bc0ce04ffe06f035813fe81b40ca04dfa06d0358136d2117d206702480a6c214fb08526c2141,0x9d409a509760947091808e908ba088b085c082d07fe07cf07a007710742071306e406b506860657062805f905ca059b056c053d050e04f804e204cc04b604a0048a0474045e04480432041c03ed03d703c103ab039503670338030a02dc02ae02800252022401f601c8019a016c013e011000e200b4008600700042002c00160000) else (if page < 5 then (0x6e83341960c5db067832c117d60db067832f3c19a0cb045f5833c19a0cbdb0678334197b20c906282272418e0c5044ec832418e0c5e7067831c10fce0d7067831f3c1920c7043eb833c1920c7d5066831408baa0c90628117941aa0c9062e6832418a085bf05b82bc13f7e0bb057827efc1760b704fdf82ec16e0affa05f02f01760b2055026af81780bb05902a813403afa05f02f01760b204d00ebd817c0b805b82c814c096be05c02dc1640a604b00dbd817c0b805b82c814c036f605f02e016e0b204b00dbd81700b7059029812c036f605f02dc1640a604b00dbdc16e09701bfb82dc14e037b7053825c06fee0bf05b80dfc41620ad054f882c415e0a9f105882bc15be20ef05882bec415e0ab047f883b41620adeb05d82ac117d60bb05782aeec15e0ab045f582ec15a0abbb05682ac117760af05682af9c15e0a7043f382dc15e0a7b7057829c10fce0af054829ebc1520a7043db82bc1520a7e10508274133c20a104f82678414209f04ed0827c13a099e106f828413f7e09f04d825f841ba0a104ed0827c13a09bdb05d826c117b60bb04f826f6c17609d04ded827413608b,0xd1f0cf00cc10c920c630c340c050bd60ba70b780b490b1a0aeb0abc0a8d0a5e0a2f0a0009d109a20973094408ee0898084207ec0796074006ea0694063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x528096840433e01f9d00ecd806e640332e0179500ac9804e440231e00f8d006c5802e240130e00785002c041f20f1070fd83ac1b60bb8083e41ee0d9f907b835c16ff20f707382dfe41ee0e706bf883a41a20b18083c41da0b1f107783b41630107883bc1dbe20ef06782bfc41de0e7057f883b419a0adf1076839415be20ed0728337c41da0eb056f883b41d60cd8083e41e20e9f907883a4153f20f10748327e41e20e9072fc83c41d20e7e106f833c13fc20df06d827f841ba0d504eee836c19a09de106e836c13bf20d90648267e41c20d904cfc83841b20c9f906c8354133f20d906a8327e41c20d906afc83641ae099f906c835c193f20e106c835fc41c20d1064f8834419a0c9f1070834419fe20d10678327c41a20cf066f703781a00cf065031811ddc0de068033c1940c60276f833c18e04fef067832c09fda0cd0628237b41ba0cd062f683341960c5,0xa730a5e0a490a340a1f0a0a09f509e009cb09b609a1098c09770962094d0938092308f308c4089408650836080707d807a807790749071a06eb06bc068d065e062f060005d005a105720543051404e504b604870458042903fa03cb039c036d033e030f02e002b102820253022401f501c60197014100eb00bc008d005e002f0000)))) else (if page < 9 then (if page < 7 then (0x1900ac0498120059900ac02400b0027800ac0498100059800ac02000b0027f80a803e00a0027c00a803000a0027980a802600a0027900a802400a0027800a802000a0027580a801600a0027c0093030008f20126048011e0024c080023ac04980b0047fc09e03f0078027c009e03000780279009e02400780278009e0200078027f809c03e0070027c009c0498180039c009c03000700279009c02400700278009c04981000398009c0200070027f809803e0060027c009803000600279809804981300319809802600600279009804981200319009802400600278009804981000318009802000600275809804980b0031580980160060027c506271408901040fd81efe40f3ee077f503af981cfc40e3de06fed036f581afa40d3ce067e1030ef817f740bbb605bd902ce881473409b9604bbf01fdc80e6c40635e02fad016d580aea40534e027,0xa3d0a0109c50989094d091108d50899085d082107e507b607870758072906ed06b10675063905fd05c105850549050d04d104950459041d03e103a50369032d02f102b502790263024d02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (if page < 8 then (0x7002600c002300c66026009802300c64026009002300c60026008002300c56026005802300c54026005002300c7f027813007e00f0063f013c09803e0078031c009e04c018003c018cc04f026009801e00c57027813002e00f0062b013c09801600780315009e04c00a003c018fe04e02600fc01c00c7e027013007c00e00638013809803000700319c09c04c0138038018cc04e026009801c00c64027013004800e00630013809802000700315c09c04c00b8038018ac04e026005801c00c54027013002800e0063f81f807e03e004ff01c009303e0183f01c007c030004ff819807e026004ff019807c026004f80198093030013380198060026004ff019007c024004f80190060024004f3019004c024004ff818009303f0103f818007e020004ff018009303e0103f018007c020004f00126073020798300080013e0060024c0c0040e00600180080013c8060024c090040c80600120080013e005d024c0c003ae005d0180074013c005d024c08003ae005b024c0c0036e005b018006c013c805b012006c013c005b010006c013e0057024c0c002ee0057018005c013cc057013005c013c8057024c09002ec8057012005c013c0057024c08002ec0057010005c013fe05601f8058013fc056024c0f802cfc05601f0058013e0056024c0c002ce00560180058013cc056024c09802ccc0560130058013,0xfc30f870f4b0f0f0ed30e970e5b0e120dc90d800d370cee0ca50c5c0c130bca0b810b380aef0aa60a5d0a1409cb09820946090a08ce08920856081a07de07a20766072a06ee06b20676063a060b05dc05a00564052804ec04b00474043803fc03c003840348030c02d002940258021c01e001a40168012c00f000b40078003c0000) else (0x2b815009c01700a0039580a804e00b005001cfe04e01f804601cfc04e01f004601ce004e018004601ccc04e013004601cc804e012004601cc004e010004601ca804e00a004601cfe04f02700fc01e00e7e027813807c00f00738013c09c03000780399809e04e013003c01cc804f027009001e00e60027813804000f0073f81f809803f01f0031fc09803f01cc031f809803e01cc031fc0e004c01f80c0018fc07002600f806000c7f033813007e0270063f019c09803e0138031fc0cc04c01f8098018fc06602600f804c00c6602600e604c00c7003301300600260063381980980270130031fc0c804c01f8090018fc06402600f804800c7003201300600240063381900980270120031980c804c0130090018fe06002600fc04000c7e030013007c0200063cc1800980200063001300730200063801800980300100031900c004c0120080018c005d026008003a00c6002d813004001b0063f815c09803f00b8031f80ae04c01f005c018e005702600c002e00c6702b813004e01700633015c09802600b8031900ae04c012005c018fe05602600fc02c00c7e02b013007c01600638015809803000b00319c0ac04c0138058018cc056026009802c00c6402b013004801600630015809802000b00315c0ac04c00b8058018fe05402600fc02800c7e02a013007c01400638015009803000a00319c0a804c0138050018cc054026009802800c6402a013004801400630015009802000a0031580a804c00b0050018fe04c01f8046018fc04c01f0046018,0x118a114110f810bc1080104410080fcc0f900f540f0b0ec20e790e300de70d9e0d550d190cdd0c940c4b0c020bb90b700b270aeb0aa20a590a1009c7097e093508ec08a3085a081e07e207990750070706be0675062c05e3059a0551050804bf0476042d03e4039b0352030902c00277022e01e5019c0153010a00c10078003c0000))) else (if page < 11 then (if page < 10 then (0x1e60c004f010003d8009e039810003dc00c004f018008001ec8060027809004000f6002e813c04001d007b0016c09e02000d803dfc0ae04f01f805c01efc05702780f802e00f7002b813c060017007b3015c09e02600b803d900ae04f012005c01ec0057027808002e00f7f02b013c07e016007bf015809e03e00b003dc00ac04f018005801ecc056027809802c00f6402b013c048016007b0015809e02000b003d5c0ac04f00b805801efe05402780fc02800f7e02a013c07c014007b8015009e03000a003d980a804f013005001ec0054027808002800f5602a013c02c014007bf813c07e011807b8013c060011807b0013c040011807bf81f809c03f01f0039fc0e004e01f80c001cfc07002700f806000e7f033813807e0270073f019c09c03e0138039fc0cc04e01f809801cfc06602700f804c00e7003301380600260073f819009c03f0120039f80c804e01f009001ce006402700c004800e66032013804c0240073f818009c03f0100039f80c004e01f008001cf3060027008001cc004e01cc08001ce006002700c004000e64030013804802000730017409c02000e8039800b604e010006c01cfe05702700fc02e00e7e02b813807c01700738015c09c03000b8039980ae04e013005c01cc0057027008002e00e7f02b013807e0160073f015809c03e00b0039c00ac04e018005801cc8056027009002c00e6002b01380400160072b815809c01700b0039fc0a804e01f805001cfc05402700f802800e7002a013806001400733015009c02600a0039800a804e010005001c,0x11e511a9116d112410db1092104910000fb70f6e0f250edc0e930e4a0e010db80d6f0d260cdd0c940c4b0c020bb90b700b270ade0aa20a660a2a09e10998094f090608bd0874082b07e207990750070706be0675062c05f005b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (0x1f80c005401f0080028f306002a0080028c005401cc080028e006002a00c004001467030015004e02000a3201800a80240100051800ba0540100074028c005b02a00800360147f02b815007e01700a3f015c0a803e00b8051c00ae054018005c028cc05702a009802e0146402b815004801700a30015c0a802000b8051fc0ac05401f8058028fc05602a00f802c0147002b015006001600a3301580a802600b0051900ac0540120058028c005602a008002c0147f03f00fc07c011fe03800f8060011ff03300fc04c011fe03300f804c011f003300c004c011fe03200f8048011f003200c0048011e60320098048011ff03000fc040011fe03000f8040011f98300080023e00600180080023c80600120080023e005d0180074023cc05d0130074023e005b018006c023fe05701f805c023e0057018005c023cc057013005c023c8057012005c023fe05601f8058023fc05601f0058023e00560180058023cc0560130058023c80560120058023c00560100058023fc05401f0050023e00540180050023cc0540130050023c80540120050023c00540100050023ac05400b0050023fe07e02780fc07c00f7f038013c07e030007bf01c009e03e018003df80ce04f01f009c01efe06602780fc04c00f7e033013c07c026007b8019809e030013003df80c804f01f009001ee006402780c004800f66032013c04c024007bf818009e03f010003df80c004f01f008001e,0x107910300ff40fb80f6f0f260edd0e940e4b0e020db90d700d270cde0c950c4c0c030bba0b710b280adf0aa30a670a2b09ef09b30977093b08ff08c308870858081c07e007a40768072c06f006b40678063c060005c40588054c051004d40498045c042003e403a8036c032302da0291024801ff01b6016d012400db009200490000)) else (if page < 12 then (0xfe07002b80fc0600177e038015c07c03000bbf81980ae03f013005df80cc05701f009802ee006602b80c004c0177f032015c07e02400bbf01900ae03e012005dc00c8057018009002ecc06402b80980480177f030015c07e02000bbf01800ae03e010005de60c0057010005dc00c0057018008002ec806002b80900400177f03f015807e03e00b3f015807c03980b3f81c00ac03f0180059f80e005601f00c002ce005601cc0c002cfe06702b00fc04e0167f033015807e02600b3f01980ac03e0130059980ac0398130059c00cc056018009802cce06602b009c04c0167f032015807e02400b3f01900ac03e0120059900ac0398120059c00c8056018009002ccc06402b00980480167f030015807e02000b3f01800ac03e0100059e60c00560100059800ac0398100059c00c0056018008002cce06002b009c04001664030015804802000b3001740ac02000e8059980b6056013006c02cc805b02b00900360166002d815804001b00b3f815c0ac03f00b8059f80ae05601f005c02ce005702b00c002e0166602b815804c01700b32015c0ac02400b8059800ae056010005c02cba05702b007402e0167f03f015007e03e00a3f81c00a803f0180051f80e005401f00c0028fe06702a00fc04e0147e033815007c02700a38019c0a80300138051fc0cc05401f8098028fc06602a00f804c0146602a00e604c01470033015006002600a3381980a80270130051fc0c805401f8090028fc06402a00f804801470032015006002400a3301900a80260120051fc0c005401f8080028,0x11d8118f114610fd10b4106b10220fd90f900f470efe0eb50e790e300de70d9e0d620d190cd00c940c4b0c020bb90b7d0b340aeb0aa20a590a1d09d4098b094208f908bd0881083807ef07a6075d071406cb0682063905f005a7055e051504cc0483043a03f103a8035f031602cd0284023b01ff01b6016d012400db009200490000) else (0x2b006802f600d005f80340173805c00f3802400f7004801fc0120078a00d002d4012005e8072dfe07e01f80f8073fe07e03800fc07c0307e03800f80730307f038019c07e030013bf81f80cc03f01f0099fc0cc03f01cc099f80cc03e01cc099fc0e006601f80c004cfc07003300f80600267003300e60600267003381980600270133f81f80c803f01f0091f80c803e01cc091f80e006401f00c0048e006401cc0c0048fe06703200fc04e0247e033819007c0270123f81980c803f0130091f80cc06401f0098048cc06401cc098048e006603200c004c02467033019004e0260123f81f80c003f01f0081fc0f306001f8081fc0c003f01cc081f80f306001f0081f80c003e01cc081fc0e006001f80c0040fc07003000f80600207983801800600207003000e606002079833818004e0207f032018007e0240103f01900c003e0120081900c00398120081c00c80600180090040fc07002e80f806001d70033017406002600eb801900ba0300120075f80c005d01f008003af306002e808003ae006002e80c004001d64030017404802000ebf01c00b603e018006dc00cc05b0180098036e006402d80c004801b66032016c04c02400dbf81800b603f010006df80c005b01f0080036f306002d8080036e006002d80c004001b64030016c04802000db001740b602000e806dfc0fc05701f80f802e,0xfae0f8e0f6f0f510f310f110ef20ed40eb30e940e7c0e400df70dbb0d720d290ced0cb10c680c1f0be30b9a0b510b150acc0a900a4709fe09b5096c093008e7089e0855081907dd07a10765071c06d30697065b061f05d6058d0551050804bf0476042d03e403a8035f031602cd0284023b01f201a90160012400db009200490000))))) else (if page < 20 then (if page < 16 then (if page < 14 then (0x6f03681afb819c04fdc0de067ee069033ed0328097681a40cbac0cb9c0cb6c09601bbe05b00ddd02d806ee816c0977c0ba05bee05700bdf02b805ec815c02fdc0b2057b205500af502c8156c815408b740b2055a201900a804c0240114009f407a01dfa03d016fa02d00efd02080f6080f403bf407a03b8203d01df202900cc101c8066080e4053c80dc033c80dc05304072037ea015ea0259402be8057d012f2015ea033ec06e033b404a005ca029012d2025002da029012e6023ac0473808e5011d500e8057a015002d500c80572015002f4032015cc027b009dc0275009cb015802e5806c0175806c0172c01a00b,0x77b075a0739071806f706d606b506a1068d066c064b062a060905e805c705a60585056405430522050104e00489046804470427040603e503c403a30383036203410321030102e002cc02b802a50292027f026c02580238021801f701d701b701a40191017e016b014a012b010a00eb00cc00b900a7009500830062004100210000) else (if page < 15 then (0xdd06d826fec1ba0dbdd06d832f7c1ba0dbd7063825fc81b40d606a024bcc127b6093f306deb824fcc1afaa093f306af203501980c80628113901980c806282100897a0ad04ede82ec13b7a0bb056fc82e4133f20b9054fc82e416fe80bc05c02c8148094f504afa82969412bea0bdbd052fa82ceec16e0b3e505282179415a0a5ad0528216a414a085ad05482967412a085d504c82566412a0859d04c82566c1272e09395049e582ac1175609b045c782341174e097043cb823c10f4e089043cb822410f1e089043e2825410b4a08d042ca823410b8a089042d2822410b2608b93043c5821e1c10bf40ea055fa075032f5039eb02580af781ac057b40d602b,0x7f807d607b407920770074e071206fd06e806d306be06a90694067f063605ed05cb05a9058705650543052104d804c304ae04990484046f045a0438041603f403d203b0038e036c034a0328030602f102dc02c702a502830261023f021d01fb01d901b7019501730151012f010d00f800e300ce00b9009800770063004200210000) else (0x34319772f18df2e18d71b17ef1a17e6fd174efc1746e816a6d315ffb483f81f807e03e554043021000c004bf02000fe07d0370178076037bf02000fe07a03b013c07d7009f04e826412c088f30640122fc08003f81f40dc05e01f00efcc1c00d90640262f811c03f81f40c203b0100074035dc0bb05802bc14c08ee606b032018e0868003841bc0db06c034013b0007c83941b00c505c4001f80e106f03681b00d40680333e41e40e106d03641253a03d00f807803b015006bb817c0b0057829811df80e006e8330127c507283378a0e5064f141f80cc064024c0f99c09e048023c1140868003c41d80e806802bea0126028a0030010004101f00c00410007c83d81e20e505c6402a0126090044f1419a0c9cf057828812408f0424780bc03e010007c034016b002000c205e02e0140041e40df06a033c13e0928003f81e80ec06102f01600a003e0105800c205e02e01600a0020bf01fc0f4076037017807dbc0be050027c134096a2049022810c084e28134093f20f506afc83d41cbe60b3f7079fa83cfec1d60cbfb07783afb41d60abfb07683afdc1ce0c7f207503981c80a2f3075f5839fcc1cbce0e5fb06d832f7c1b609b,0xda20d8a0d720d5a0d420d2a0d120cfa0ce20cca0c8b0c4c0be80b910b480b260ac20a860a1509cc0990093908ef087e083507de079507590736071306c906800636061405bd05730537051404cb0474041d03d40357030002a902600224020101df01bd01a80193017e015c013a011800f600d400980083006e0059004400220000))) else (if page < 18 then (if page < 17 then (0x7203501980c805a02b0150044012e406a033019004401200500180096f03901a80cc0640115b40e406a03301900452b03901a80cc0640117202d01580a8022009002800c004bb81c80b405602a004ab207202d01580a8012a281c80b405602a004ada022009002800c004b4808802400a0030012b2022009002800c00495808802400a00300121e022009002800c00486808802400a0030012fa07401e00e006402400a5040e803c01c00c8048014c6c5f905b00db1b17e415c02ebf45d105600b2fd1744150028cbc63506001032f18d417403aba45a7051027804401eba45a9051008ae8169c144022e046ed07001836d1abc1ac0d402b0153581a1c19c04eb5057f04e0072d415fc130018e5c70307303900cc064e8071507503980d4066e7c715073019b961c5c1cc066e5870307201938b1bb41c8064db46b106a0153581a1c19804cafc555049004bab1cb41d406ae8071707501aabf022810c08400500180095501140840050012aa022810c00a00368832e8320091da8e820f203976839f83c80e5d5c1e4072e28338181c5060013b880bae200eb880b6e200dbb583f80fddac1f807ceac72fe7c717e286ede046dbd60689d5c687d1065f,0xddf0d700d010cb70c6d0c230bb40b6a0b200ad60a8c0a4209f809ae0964091a08c3086c083a080807d607a40772074006f406c20690065e061205e005ae057c053004e404b20480044e041c03ea03b803860354032202c9028a024b021901e701b50190016d014a0134011e010800f200cd00a80090007800600048003000180000) else (0x11804c01600ae03801b8080032014b0038010007d03081780b002000ef202d015006e02200c805c014004be03f010007d03a01840b603c01ddf023809c04001f40b603c01d808003b55001400600271009e041018008002200c0047883b01d00d006782bc15b2e05701c80dc06401f00dc06002f016808802400e0026b1079ee02f014009d04d02333c17c0b005782a814dc5079830010a0409702b80dc04101f00bc054011007554042802800de609e04c025c10de20e106f03701b00a0bf03f810007f03d015c07c03700ff002000fa07a03081540a003c01000675787142fc0fe07982000fe07d037017809203eed60f307882e00c2059024f0024010006102f014009e0490180080032011007554042013c02200f00270307981fc0de064027df807982a0051d58e060f3aa811004802100a0049018008003a0110070012f01600ad05502901197e07f02000fe07d03901b80c805e02a00f806e02200970235783cf701780a004e826810bc4019f903a81c80b7054829f8019806a03301900c004cbe02000fa0740360170079d58e0606a03301926c06f03380f8070037019005b901c00a804901a80cc06403000a25c06e01f00c005e023e2050415c07b01800bc04001f00771026c11e02b80e004c02000f806a501180540260070030014809804001900b0047241520a204902281139a0bc05002741271807c83d81d00b804c01e00ea038010006402d7401c00980300063761abfab1c0c1c807f037819009f10048013c092030014808002200eb601c00da06a03201300595809002480f006002d01500900400110070033cc1780b805202539c18e0b805802a41499a0ad051024811a086ac0480140076030016809002200e0058022aa033415809d048023410805001d80c005a0240088038010004aa811004802100a004901800b40400110070013c81e20ef072033c145f20f107703b01a00b0d805c027c13a09904b7982f01700a904e8216c00e004001fc0c20580278124041f20f30788360171f80e006e83681a809c,0x174d16dc166b15fc158b150d14db14771421136f1357130e12c51288121711e511a9116010ef10720fd80f7f0edb0e8f0e430e110dec0d520d090c570c320be90bd30b8a0b340add0a9e0a3a09ca0980090f089e080607bd078106e906aa0692063905c8057104da049e0455040c038202b4021a01d10188013f00f6008500490000)) else (if page < 19 then (0x1e40de06d835019e0be051028013e099049023810801eee07382f81760b0057828812408e04200bbc81c20df06a033c125fc0c004001fc0ec06e02f010407c03c01c00c2500a803381240700300148090033e40d406782f81440a004f8274124084c005702000dc04101f00f007003001780a801de40f1077839015e0a28003f81f40dc06c02f016c09a03ef9074038419e0c906302230015c080037010407c030017809804000eae04801b80a003e01800bc05a02000880380175c09e037017807c030017809804001f00b003b880b3e282ec077e40d406782f814009f04d024811c01ec002080f807803801800bc054026010003aaa04401200500278114060020008803fc81c20df06a027c125550220090042014009e0450180080022008f506e028013a08cc005702000dc04101f00f0070030017809801de20ee06282f81760b705782b41540a204f80e805d9e0a204f824811e0848f02780c204f01f008003e016008f003701800bb04e826012809004600800398009e04c02400c2040010ca01c00c805402400d006001c00c005202400cf003301900ba03000eb8a0e006603201580600167141c00cc06402b80c002ee283801980c805401800510007083781aa0d0062f141980c804f027003c01ce2833019009c04c007003180090028010407c03c01c00a404001900880338a0c004981940812e01f00dc06002f01500a401d0007883b81d00d006002b815a0a80186001d008203e01e00e006403001200740330007883b81d80d0054f883a016e0af05482938a065026f0235783681ac0d4e2010407fd00dda06a0330193811ac7880c5022f903901bc0d0067832818c0af05102481092e03700f806e03001780a8053d80bb05802b4144092046021ad30270039698130018e283f01c00cc06401f00c1c00c004001840bc05c028010407c03c00cee02f013a0930467d03c81dc0e706f03701a80d006783281340920477102fc13607f02000fe07a033810402dc40bf03f80fe07d02c815c083dc0be05802bc15408eee05f02bc1540a604766027012008d0450213880f305e80b78813602f815c082026,0x185117a0171616cd163615c5154814b1146813f813a21318128111ea11d411b1113410aa102a0fe10f540f180e810ddd0d940d230c990c430bab0b620b0b0ab40a5d0a1309bc096508ce0891082d07af072506db0692066f0630060d05ce05b60593050904a50442041d03f803a1031702db023701b90155010c00c3007a004a0000) else (0x1d00b805802a414c0a4a804c02401120860427e03b41d40e406602b3b01780b005682a8119d80bc05682a814808cec05e02c015a0aa0526602b01380900468213301580900468228109f20f3078836016fd40ba05602ac1150007c83a01aa0c505c76b36d1abc1f20f706a030016e07d02a013c08203c01c00c005fd58e0617e07f02000fe07d03481900bc04f01f5f81fc08003f81f40d605e02780fb8a0c9042f1010007f03d01b80bc0410104600ea058010006401110048014005a020008803801150090034013c09203801800bc05202401000479c19e0be05b82c015e0aaaa801f008803c00955038a110042014005a0200088030010004e2030012607d02f0083880c004980c405e0118c01840ae03701000640117e04001fc0f406102b80f806fc0c1e40238e02700c205b01d808003a014bf02000fe076030816c07c03bd620938802400a0031016808002200e00475638181f40da066016cb807c03701800bc054011003f1015c07601800bc05202000f8064023c4049810700150080034010407c03c01c00c00520260125f81fc08003f81d80da06b01f00ee5c0ae01f00ec06002f0130044017c409701ac07c03001780a403e011f107702f81760af056829805dfc0b704001fc0d604101f00ec06e030017da00f007003481980c8048bf02000fe07d03380f8076037017df02500a804001f40f406501e00e00600290135f010007d03981700791e01f00dc04001f00d004400f7e07f02000fe07d03b01b807c03bcd05d828013a093e406a03200dc0520270090028009c409b01640ae0410134a015003801800a404c011002df02380fc05d827010007d02e00f00760250100076c008003f81840b0049010007c0237c07e02000fe07d03a01b007803bf107582ec1600ad05271416e037f206f83501700a004d8264128092afc0920450218109ae0c705c0280132094d805c028013209604a55409702b80dc03e01800bc05a0290070012000f907903c41dc0e406803341600a28003c81e20e8072035019e0c50580288108070de05f028814009f04b0248112084,0x17dd1794174b170216b91670162715de15951559151d14d31405136b12fa12d71273122911c5112e10d81099100c0fc20f780f210ebd0e980e340dd00db80d470cfb0c970c190bf60b5f0aee0a7d0a0c09a9091f08c8085707bf0775071106a0066405f505ab054704a2043103c00377035402e402a5025c02130186010800700000)))) else (if page < 23 then (if page < 21 then (0x7883241700ad0548222000f907b03d01920b8e105c02741320960447082e013209604a02238417c09f04d025811de80dc06c0354188094dc05e028013a09a04a6e02f013a09a04a02337014009d04d02501199c0ae048023c114086fe06002fc1740b604f4001c20de06e03401410007083781b80d80684600b002000c8058011c00c00508270130090dc05e028013a0940465e028013a09a04a0233801800a104f0260121880a404a0230110085e805c02a414c0a40447402e01600a90530223a01700b00548290111e80ec07403941880a4ec06e034019a0c40466502a813408e046022fe81dc0ec0758328155800b105702b0150090e8068032418c0c40447603701a00cd0650232000f907b03d01d00b88003e41ec0f406c02e3e41ec0f407403601710007c83d81d00d805c5f010007d03d01b00b9c00d906b0350190098b8050026412c0940445280d405a026012c015f80e006e83681a80ccde05f027c1340960475f02c015e0aa053023bb81600af055029811ddc0be05802bc1540a68003c41dc0ec07402c2000f107703b01d00d0f107703b01d00d00584b00d803001680a80190007083701b00d00507403601a00c906302236017009904b0250111b00b8050026412c0888003841bc0d80680282000f907a03a01b00b8c804c02401120860426c02e014009904a02230014209e04e0260121c00c00508278138090de05f028013e0960475f028013e09a04b023b7814009f04d025811dbc0be050027c13408ec805402601200890436402a013009004482132015009004482181098c0a604b0238110087,0x124f120611bc1173112a10e11098104f10060fbd0f740f2b0ee10e970e4d0e040dbb0d720d290ce00c970c4e0c050bbc0b730b2a0ae10a980a4f0a0609bc0972092908df0895084c080307b90770072706de0695064c060205b8056f052504db04920449040003b6036c032302da0291024801ff01b6016d012400db009200490000) else (if page < 22 then (0x18005002080f8078038018008002200c0046002000c205e02e014008203e0180082000f107703a01a00c005702a0120030c004c010407c03001000740320160045d02000f404101e00ec06e03001500825e0a802c00e00600290130080032008de06782ec1440a004f826c1320848003e41e20e806c03401700b00514780fe04f01f008003e01a008f202d015804401d00a802800d6004001840bc04f024808003318034812408a03801000640294003f818408203c01b80c00231802480e004001900b0052f808003e81e80aa04501e4700fa061022808003a0058c01840ae03701000640296004001840b80570280082300370100064028011003cb808203701780a80220078e01f40c202000e8050019c00a104f818008001c00c43809c02e00f003c014006b701c00de06a033013805d4803401600a0049023002290058028012408c0440045600f006002c81580a8048ac01e00b205602a01200317e04001fc0f406903380faf808003e81e80e806c01e5f010007d03d01d00b803cbe01f40f407403601700792e03700f806002f013003a1804c016007001a00a00258010006102f01600a0020b002000c205e02e01600a16004001840bc05c02c0082c008003081700b00500104a00d003801800a404c0249601b007803001680a80492c01e00c005a02a01200325006801c00c00520240044a007003001480980480089601b007803001680900191002800c002200e0060022fc08003f81d80dc05e01f5f810007f03d01b80bc03e8f017807c02000f805801d1e01f008003e01a00b003a5c06e01f00c005e02a0074400a0030010004401c0088800c004001100700300111c02e00f004001d00d003220050018008002200e0064600b003801000640280088c016007002000c80580291801c008003201600a0022b007803001640ac05400c4700b803c010007402800c88014006002000880300118a0bc0500274134085c505e02c015a0aa042fc83d81ca0d806482e22c05600f006002e006,0x16ed166315e6156814eb146e13f01380130f12ab124911e51181111d10c6106f10180fc10f6a0f130ebc0e650e0f0db80d610d0a0cb30c5c0c050bae0b570b000aa90a5209fb09a4094d08f6089f084807f1079a074306ec0695063e05e70590053904e2048b043403dd0386032f02d80281022a01d3017c012500dc0093004a0000) else (0x2000f1076034019e0b0057d7e06c03141700a004c82500175f8124023cc06401c80d40660320130090022aa811e01f00dc03e01a00c8044009c4079038414809d04c825012408ce105e02741340940465e02ec14009f04e823010bc50668216c20ba04001f40f405c01f00ec055c5070033c17c09f04c825c0c003a01b4a00d006701800a40220078003841b80d8067828009f1e03f816c07602000f805af808003e81e80ca03c016df01f808003e81e80aa01dbe02000fa06c03081540792e02780f806002f015009a3005801b808003e0190045f010007d036016c09a03bf906482a414c0a404400a2800c004001040760370185b82a414009d04c821c0312802480e00600290130093e41e60f105e02b41520998e00f004001d00d004400b1002480c00400110070032fe07602f01600ae04600b5f40e805c02c01540880148881d80dc068033811804d6003f81f40c204f00e80463807d02d80ec04001d00a5f80fe07d03b017808203b8003c41ca0cf06282c2000f907a03601920a98003c41dc0e806802b7e41c20de06e0340141900c50540240112086e805c02c01520a4043f101a80cc0640314109aa0c505e028013a09af6078839c19e0c90534b00d803c01800b4047b00c505c0280132085ba00e004e02480c001cf305f02dc13e09901b4600b004100e80640112a03500e805c02b0055d80f0077033015806d2a03500e805802b0057101bc09f049823bc41ce0b705682a7e41c20a004c824fc419a0ad0548277a81740ae05602af901580a80528213f81f80fb07502ebf81f80fb075036b5816c09804b821b2018e0a704bd54042008ff819e0c004001fc0f4050027810407c038018008002200c8003f817008203801b80c004001d00d00530015004101f00f00600290130090032011,0x1486142f13c913a4133412c11250120711b1118e111d109f10480ff10f9a0f430eec0e950e3e0de70d900d3a0ce30c8d0c360be00b890b320adb0a840a2d09d6097f092808de0894084a080107b8076f072506dc06930649060005b4056b052104d7048d0443040603ca038e0352031602da029e0262022601f701d20114008a0000))) else (if page < 25 then (if page < 24 then (0x47013806102d80ec04001d00cf101f80c004e02000fa055020808003bf20f607a03c41c20d805c4780fe06101f008003e01a0075f010007f03e81b00b803bbf02000fe07302f00fb6016e09f04e8267000a004902080f8078038018008003a011002f1026c07602080a401e007e106d82ec14009d04a7f03f01f60f107503841b00a004ff102820a803400c005202000c80223803c01d808003a014008802f8811e03f816c04001f00ceec02d01580a9ac41a807f02f815009f8d816c0ae01b00bb8a03800c174c15802cba60a801463706001032f8320091a2419804cd5c0cc0265f805600b2fc02a0051ab819c04edb60e00306db06d016b2e030008197017403ac680b601b63405700bb430320091ac41ac0d402b0152e882b015002c0145fa05602a0058028e2c0e407001900c1a1c19c0cc027013358033819804e02663506002e808003acbc0c005d01000750007f03d01840ae05001f00dc040019e046af08c01840b403701000640117c04001fc0fa06102a80eef808003f81f40c205501e00ef8812808c0160060029010006401141032816407803801900c005202600ceda35784641ac0d404001fc0fa07a03080f8078037e204a023005802080a4032011e205f823c08003f815c04001fe046af02d01580a9c08d5e16006a02000fa06102f01500a00490228083811abc1a807f02f815003fac019c0ae02700bafc08003f81d80bc04f01b80bf8a13a03d00f807803b01b806b43838019c09303f817e3009802f815c0700370100064029fc0c004f024c08201ebb05b82bc15a09301d49824009e01f0078012200900278124082029010004401d7c0b705782a4126036,0x131712b3123511df117b112410da109e10070fb00f670ef70e860e220dcb0d990d4d0d0e0ce90cc40c9f0c7a0c550c300c0b0be60bc10b9c0b770b520b2d0b080ae30abe0a990a5a0a1b09dc099d095e091f08e008a1082407b1075a06f606850607056004fc0498045903b20359031a02b6025202060195014c010300ba00490000) else (0x155025c12808003c41d00d006002b807c03b01c00dc06002f0148046000f907503a01c80be05b82bc1440369401a009203001480980237e0be04001fc0f907883a01a00b804001fc0fa05c01f00f00772808c02dc15007701c00dc06002901000640235e0a204f824811e084f207883b81c80be05782a4144092047021357835012605a02b0153e41ae0be05d82dc13e036cb80fe07e03c81a80cf05f02bc14409f04200e806c02200e70307201c80d406603263407c83c41dc0d005780d8051d58d5e17e094044019e08003f81f40d405e02c81500a004f01f00e006e0300148080022008e046af32e85801a80c804001f40c205e02a014008a020d0c11006402b809e04101480800231007c83c81e20e805d82dc15e0a905100c0040011a081740aa03c01c00c80494104001840bc05501e00e00640240107020e205f823c0fc056027810007f03e01840a803e0160083880fe06002000fe06e02f010406002000ff101f20f707903b81c80af051023b819abc2fc16007c83cc1e20b804001fc0fa06403081580a803e0107030e205f826c12807f03c80fe07a03901a80c806102a010406002900f0046fc0f707702ec16e0af04f82380fe07d02080ec06f6004001fc0c20570248080023f20f1077034016e0af054ca00ca04901c00c0052011f106683241760b805682a4144092aa812e09402b80ca03e01d80e006e03001780a4023da8d5e5540bf04a023c0bb05b827810007f03901900c203e01d80e006e030014808003e011e205f823c08003f81840b603e010007ec008003081700aa04901000478817e09703f810007f03380f806002f9401e00e407003501980c804801800a404c0220090044014004ed46af03901a80cc064a082b80ca05a02b015007c03c01d80e006e03201800bc052011e046af08c01840b40370148080032011d6205a02b0152fc03c41d00cd05d82e014409201600a2f812c04001f40d603c01d80c005bd5cd5e17e0b003e41e20b804001fc0fa07203081580a803e0105f02500fc04001fc0fa07203801a80cc04c02480f007603801b80c005e029008eb103f81840be054ba00a204f024803dc08d5e17e0be05801f80f907402e010007f03e81840ac05401f00ec041c405702780fe06102080c005e02000f8047c41d80c905d82e015a0a9051024a000c205e02e014006002000880380197c04001f40e804d02280f001b2808003e41b00b803a80e00600290044001f20e106f03701a0099e046af03f817c0a804fb002000fe07d030814009e04d01070235781840be054027df01f808003f81f40e804d01dc700fa04d01e008003a014008f141c00de067828013e09904701fc0c004101fdf810007f03e81b80bc04101dc4009e03001000440180088e017007803b010007c03a00ce041c408e046019809c030810404001d00d00678814104001f40c202000e80338814104001f40e805c0100074019c08d5e0e0030817c0a801f,0x2165208a200c1fb51ee91e511e081d7e1d321cdc1c1b1bcf1b691a40198c19191874181d179f16de165315e215071412136d130912b3125c11ec1145101c0f9e0f3a0ebc0df00da40cd80c580c260ba60b350a670967092808e90801077607060689062505a7055005040493044703e3037f02e70283022c01c8012e00ca00590000)) else (if page < 26 then (0x7142800fc07903801a80c0054028013809204701fc0c00410180078038018f907903781a80cd051027c13a099049023810801ee205041f80f207002b01500a204f02480fe06002080c003dc507f03e41e40f1066830015c0a2050027c13a092f907903c41c80d4067833418a0b7051028013e09d04902138814107f03f01c00ae05402780fe078038018009004101800780235541fc0a805102480fc028f1075837019e0cd04655507f038014409203f0183e41e20ee068033415e0adafc110045021810804f02480c005a02000880125803c01800bc05a024008802ed415541fc09c04901f80395541fc0a204c02480fc018f907903a81d00e405f02dc1520a204400da000f907903c41c80d406783341900b7054828812409001b7903c41c80d4067832818c0c5051027c12408488013c08a0300168080022005f907883b81a00cd05682a6aa83f815c0a204901f805dc407983c419a0af056828b880f9074032415209d04cd5507f032014409203f0122f816e09f04e826813208ef907703a01ce0cf06482dc14dda8d5e023aaa0fe057028812407e017008a2005002780c005a020008802e2004f02480c0040011003d5409603a01700a901e00ec06002d013804401200497013c07c03b01800bc05a026880140060020008803800be40f107403341760b805b82b41520a2049702357804f811abc0e710028013c060029010004400fda8e07ac0aaa0fe067028812407e027008be41e40f107503a4145c0c2fc0fe07202000fe07d03301900bc04f01f7101600af053028813e0920430212800c003f81040780380180083e41e20e7067832416e0aff207883341760b705782b4144092f107603941760af056f102820fe07903801900ac05402000fe07d03c01c00cc06002e013807c03c01c00c005c011bf03f816e08003f81e80e407003681980c804e01f00ec06e02e013c780bc04f01f008003e016008f102820fe05702000fe04f01f00c005e011bf05f02000f907402e010007f03e81e80d804f01f00f2fc08003f81cc09e03ebe03f010007f03e819408a03c01dca01e40e4067032015c0a8035013807003701800b8023e40f1072033c19a0bb05682a4145dc0de068033c1940870277c83d81d00d506282e25006702480dc060029008f102fc17c07f03f01f20f107403841a00c903f81f4082020be04a01c00ce05402000fa07a03501980c004e01e00e006e030017ca00d003801b80c005e0290124b81f80e005702a00fe07c030013c07c03701800465c07f02780f806e03001780a40232e037013c07c03701800bc052011e205f825c10107f03f01f20f207882b80fe07c0320180082030,0x1e3b1d481ca41be51b401a8219a91950190718ae185817be175a170116a8161e155f14c81464140e13b5135e130712ae125811f511d0116a110610af10080fa40f4d0ec30e9e0e790e150dfd0d8a0d410ca70c360bd20b7c0b0c0ac3099c08c3085f07d4072206d8066705b5054504ef04a6044f039002b7025301ae013d00cc0000) else (0x7101fc0fc07c83c81e20cd06002b814409203f81f404001c008f101fc0fc07c83c81e20cd060028812407f0100074023f20f207883341760b705802bc1520a20490243e41e40f107003341800bb05b82880c00400188047880fe07e03e41e40f10668300144030008f101c00c00498100042011e203e41e40e8066828013a0990497101e40cd06002bc1580a2050024808002c00f00735783c80e406a033019004400a0030012aa00bc02200f0026b10e205f82f80fc04001fc0fa066030d5409704b02200e805c02b815203e01e00ec06002f0168080022006aa81c409402000fe07d030815406002d0148046c00c806002b810007f03e81840a80400170080023c404001fc0fa06b02f00c005e0268003f81f40c20550280124076020fe04001fc0f406702480f806e03001780a4023abc1c006002d01580a95502500a801c00c00520260120044015c08d5e1c40bf04a02300a804001fc0c20300148080032011eac7030e203f81f80e004001fc0fa06102d814009e020d5e0e003f81800be054027eda35783e41b20d406481f40ac03c01c00c804802000c8022000fe07d03081780aa05001d808358858010007f03e81840a80490100047601800b7056026408002c00f00736c19a0bb0500274133f20f206d0364132092cd06002ec1500a002000a003c01c00c6683001760ae050010005c01e00e0062d3830015c0a202000bb8810007c83a01b00a004cd54088014009e04901800b4040011aa8110028013c06002d01480800230007903c41d00b705782a4145f80c005702b00fe06102c014009e04001f00ec05802088013c092030010006402200efe07e03e41e20e10668300144011aa811802c00e006e02000c8028011c407e030013c0930200047961c5c25010007f03e41e20ee068030015c0a804801f80800300047f027812407c03701780a4040011ee07303781a00cf065032018e0b704f825f8a0f907903ac1a80bb05b82b413e092c005702b01500400188047f81f80f907883341800a20208046ec14009d04a02301179a0bb050027c13a094,0x17af16e31631159a14f6146b141413a312fe127e123f11bf10e4104a0fa50f340ec40e2d0de10d610ca00bec0b930ad20a6209e20972092908e0086307e6079a074306d0065d05f9054804e40474040103aa02cf026001d601580102009200490000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1712 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<7909 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6MidBank) i else 0x1000000000000000000000000000000000000000000000000052060000000020010000400400040000a0000000000000000000000110020000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<7910 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<7910 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<7910 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<7910 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<7910 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<7910 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<7910 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<7910 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<7910 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<7910 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<7910 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<7910 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<7910 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<7910 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<7910 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<7910 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<7910 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<7910 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<7910 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<7910 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<7910 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<7910 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<7910 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<7910 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<7910 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<7910 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 48, refAt (1664+i.val)<7910 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1712) : refAt i<7910 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_13 : i<832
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
          · have h := seedPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
  · by_cases he13_20 : i<1280
    · by_cases he13_16 : i<1024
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
      · by_cases he16_18 : i<1152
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
          · have h := seedPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
    · by_cases he20_23 : i<1472
      · by_cases he20_21 : i<1344
        · have h := seedPg20 ⟨i-1280,by omega⟩
          rw [show 1280+(i-1280)=i by omega] at h
          exact h
        · by_cases he21_22 : i<1408
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
      · by_cases he23_25 : i<1600
        · by_cases he23_24 : i<1536
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
        · by_cases he25_26 : i<1664
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<7910, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1712) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<7910, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1712
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1cd004dc05940137012b004dc1d5c01370265004dc2f1401370bd5004dc2094013704a5004dc215401370805004dc078c013707f7004dc248c013707f3004dc19f40137009b03c1c16e40f0701b703c1c02640f0700ef009b419f60e8e067d8187819f6019e067d8614819f603f6067d8637819f604a2067d83ba819f60efa067d83c18291a0b730bc502dcc20940b73080502dcc06540b7301cd02dcc05940b73012b02dcc026c0b7301b702dcc05cc0b730aa302dcc2a940b730abb02dcc06840b7306df061a4026e0756009b829f8026e17aa009b842a8026e0fee009b83f98026e109a009b83f78026e1062009b80ca8026e0066009b86608026e1972009b854d8026e152a009b83f58026e11ea009b81728026e001a009b833e8026e0cfe009b821a8026e153a009b80f78026e013605b983f2816e615de0c288124c07340493012b0124c17940493024902dcc03940b73017306a2415de04ca057785e2815de0ffe05778401815de114605778176815de075e05778317815de0a82057785e4815de109605778312815de0bce057782dd815de0af205778253815de01ca05778074815de01ce05778019815de032a05778163815de0eba057780f1815de106a0577844f815de100a0577804c815de10020577842a815de0fee057783f9815de109a057783f7815de1062057782bb816e6153a05b9855f816e600ea05b9803b816e611ea05b98048831aa0aef074702bbc0c3c0aef00cf02bbc13ec0aef01fb02bbc31bc0aef025102bbc1dd40aef077d02bbc1e0c148d010d840d804360672010d816180436021a05ba8161c2f5c058707f90161c0bb40587012b0161c0594058701cd0161c055c05870b430161c05dc058701730161c2b84058702c302bbc15940aef057502bbc215c0aef051b02bbc0dbc0aef003302bbc232c0aef084d02bbc1fbc106102c3809580b0e05da02c3865c80b0e049202c3801980b0e113e02c3861080b0e0a7e02c385ea80b0e075602c3800980b0e10aa02c3847a80b0e0fee02c3841880b0e0fe602c3842681fba049302ed0124c0e3c04930d230124c1794049307ef0124c00440493083104ac404361036010d819d804360672010d85e2804360ffe010d8401804361146010d81d7804360c5e010d82a0804361792010d8425804360c4a010d82f3804360af2010d8094804360022010d80728043601d2010d8073804360066010d80ca804361536010d869a80436106a010d804c80436100a010d84008043610aa010d83fb804360fe6010d8426804360fde010d841880436021a0249821b80926049202c3854e80b0e157e02c3803a80b0e00ee02c3847a80b0e01220c6a8124c1d1c049307570124c26440493030f0124c033c049304fb0124c07ac04930d090124c0924058702d703c6404de032a0137855f804de00ee0cb08086c04a4021b00330086c0044021b0a9b0086c0484021b007f0086c011c021b06c50086c1a44021b0ae90086c2a4c021b0c7b0086c04dc021b00fd0086c01d4021b0d3d0086c047c021b010d047a406ee1a0a01bb8176806ee102a01bb840c806ee0eae01bb86ab806ee061601bb80dd80b0e077a02c38161815de0bda05778654815de1ab6057782e1815de014a05808161c204405870cb70161c248c058708050161c2004058708550161c1fdc058703bd0161c028c058700a10161c1604058702bb0619406ee1aae01bb868a806ee1a0a01bb85e2806ee0ffe01bb80dd80b0e077202c3868880b0e1aaa02c384e880b0e13a602c381c880b0e063a02c385c680b0e03ce0b1a80ddc341403770d1500ddc20540377081900ddc355c03770d5900ddc0c2c037702ed00ddc06ec058702fd0161c01bc0587006b0161c0194058702c302bbc34940aef0ca902bbc356c0aef0d5102bbc02941a4d02c3840a80b0e0eae02c3840c80b0e014602c3805080b0e1a4e02c3815d80b0e197e02c3824680b0e1aa6041680ddc355c0377030b00ddc20640377081500ddc3414037702ed00ddc357c03770ca900ddc356c037701bb0161c1704058700a502bf406ee05da01bb840a806ee103201bb86ab806ee061601bb86af806ee1ab601bb812b806ee195201bb86ae806ee102e01bb8409806ee018a01bb8682806ee1a2a01bb86ac806ee0eae01bb84b2806ee17ae01bb83fc806ee039a01bb82dc806ee014a01bb8240806ee10ae01bb828d806ee0af601bb85e6806ee109a01bb840f806ee0fee01bb842a806ee100201bb8402806ee037602c382bb80b0e051e02c3816580b0e111602c3816182eae057e0bab83c682eae19560bab811082eae05ae0bab82ba82eae0fb60bab812782eae02620bab86a082eae1a5e0bab817582eae03ce0bab817982eae18560bab80bc82eae15420c2880ddc248c037701cd00ddc205c037701a300ddc204c037700c500ddc20540377012b00ddc059403770d3700ddc34c403770c3500ddc27340377019b00ddc2eac037701bb0650c1eb4194309170650c0c5c194306e10650c2fcc19430ca10614416e61a0a05b9868a816e6102a05b9840c816e61aae05b986ac816e6039a05b9812b816e6102e05b98409816e6018a05b98185816e60eae05b984b2816e6179e05b982de816e60fee05b9840f816e610aa05b98400816e6100a05b98696816e60b720d6181478358605960d6184458358605860d61815f835860f1a0d6186558358604420d61816b835860b6e0d6183ed83586049e0d618098835861a820d6186978358605d60d6180f38358605e60d6186158358602f20d618550813721a5b0bcf0696c1fdc1a5b08550696c20041a5b08050696c248c1a5b048d0696c07341a5b08170696c068c1a5b08130696c03141a5b08150696c04ac1a5b01650696c34dc1a5b0d310696c30d41a5b09cd0696c066c1a5b0bab0696c06ec1a5b07ad0696c105c1a5b03170696c1b841a5b0d2d06b0c2fcc129d0d5f86ae8357e1aae0d5f86828357e1abe0d6182f583586095a0d6180518358601420d6182bf83586162a05c086afc35741abd) (ReplayFast.packedGroup 3 0x311869780c460392031180bf80c46154a0311865880c460dfa0abe804dc0734013702ed004dc092401370033004dc026c06230bcf0188c16dc062307f70188c03940623089f0188c2154062301730188c200406230d2f04024026e032a009b80198026e039a009b80b28026e0256009b83a38026e0eae009b81328026e178a009b83ff8026e1006009b81768026e058e009b804d80c4601ca0311807380c46113e031180db80c4600fe0311804c80c460242031180b980c46110a031183d880c46172e0311808280c4601fa0311818d80c46026e0311863d80c46023e0311818780c46019e0311818080c4606220783812681e0e148e078380f181e0e112a078380f98118a0137075d004dc00cc0137))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9b819d8026e04ca009b85b78026e0f92009b83db8026e1036009b85eb8026e0ff2009b80868026e0aee009b80b28026e039a009b804d80c460aca0311824080c46179a031182ba80c4610ae031182ac80c460066031180ca80c460ebe031180f180c460fee0311807280c4601ce0311816380c460cfa0311842a80c4610020311840280c461246) (ReplayFast.packedGroup 0 0x26e1322009b84b18026e103a009b81478026e0672))))
def a0 : List (Nat × Nat) := [(77,0x1c507f03e41e40f107003341800bb05b82b81500a204901fc0fa04001800b0040011), (155,0x38185f825c0fe07202000fe07d032017809e03e01800bc05200e), (221,0x3880fe07e03e41e40f10668300144011), (292,0x1900c506002b814409204201fc0fa061027811408003001700a4040011), (353,0xc806002b81500a204902100fe07d030813c08a040018008003a011), (732,0xc806002e016e0a204e824810807f03e81840a804f024010007c03001780a4040011), (1686,0x3ab07101fc0fc070030015807f03e818409e0400160080038011)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2ed0125c0e3c04970d230125c1794049707ef0125c0394049700e90125c20c404970d450125c234c04970173044740926011e024983ac8092606720249819d8092604ca024985b7809260f92024983db80926103a0249840d80926178a024983ff8092610060249817680926075e024982a080926179202498312809260bce024980948092601ca024980748092601ce02498019809261a6a0249841a80926100a024984008092610aa024983fb809260fe602498426809260fde0249841880926111e024980db8092601320249812580926018e0249812481862049705e70125c065404970bc50125c1ffc049708030125c228c0497084b0125c15040497062f0125c0ebc049708ef0125c025c049706070125c0cdc19c10249840e80926061e024980678092609f6024980c2809260196060680c2c0ce4030b033b00c2c0994030b07af00c2c2dbc030b095100c2c1f24030b088d00c2c0a3c030b07b700c2c2644030b074700c2c31bc030b077500c2c09d4030b020500c2c337c030b0a3300c2c2c24030b0d0b00c2c0b5c0495009780ca8025e154a009786588025e0dfa0abe8047c1b44011f03070047c2074011f07c90047c2234011f028f0047c0ce4011f033b0047c0994011f0b6f0047c1edc011f081b0047c2f5c011f07f90047c0bb4011f008f004bc292c012f0963004bc2614012f088b004bc0cdc012f0327004bc0afc012f078d004bc0c84012f0185004bc04ac012f02c3004bc0924012f0033004bc025c0acb0bcd02b2c15d40acb085702b2c146c0acb036f02b2c1fdc0acb00e502b2c03a40acb084d02b2c21540acb07ef02b2c20040acb083102b2c20140acb088f02b2c05cc1a5d009780198025e02ca009780958025e0da2009785e28025e0ffe009784018025e05da009783518025e0cfa009783ab8025e0aca009780728025e01ce0097844f8025e036e0097803f8025e012a009780b98025e1562009785cb8025e110a009786588025e020a0097804b831ea0acb074702b2c1a8c0acb012b02b2c1b440acb053f02b2c2f540acb03ab02b2c12940acb085502b2c1d7c0acb07f702b2c1fcc0acb084d02b2c1fbc0acb083102b2c34740acb009502b2c06b40acb0aa902b2c33a40acb0ab102b2c2d7c0acb001b02b2c20a40acb030502b2c16e40acb01ff02b2c0c3c04a50249812481592030b0bc500c2c1ffc030b080300c2c228c030b062f00c2c212c030b062500c2c179c030b057900c2c04a4030b001100c2c039c030b003300c2c1a8c030b0a9b00c2c31ac030b009500c2c021c1561009b80dd8026e103a009b83e48026e111a009b81478026e0f6e009b840d8026e0676009b819c8026e1a2a009b86828026e0136018582e08061619b60576804dc026c030b01bb00c2c2074030b07c900c2c2234030b028f00c2c0ce4030b033b00c2c0994030b0b6f00c2c1edc030b081b00c2c3454030b0d0500c2c023c030b0cdb00c2c16ec030b05a300c2c16dc030b05b500c2c04ac030b016500c2c0734030b003300c2c0654030b00c700c2c3464030b07e100c2c041c030b01b7054d4023e011e018582bc806160aca018585e6806160aea018582b98061602ca018580e680616032a018583fb8061601ca018580638061610aa018583f0806161002018580e4806161a5e08048047c2f14011f07ff0047c200c011f02ed0047c19f4011f07570047c023c030b012b00c2c0594030b01cd00c2c0b0c030b024900c2c00cc030b018502b8c03940ae300e702b8c227c0ae301b702b8c02640ae3017302b8c34bc0ae30b9702b8c20140ae3013702b8c20040ae300c705d640616039a018580b280616025601858252806160c2e0185869880616018e05b88047c1864011f03af0047c18bc011f05410047c1894011f05e70047c04a4011f00110047c03a4011f00e70047c00cc011f01950047c031c011f0a9b0047c0264011f0a9d0047c2afc011f008d0047c023c030b007500c2c01dc10f9009b80dd8026e0f92009b83db8026e103a009b840d8026e0676009b819c8026e1a2a009b86828026e17ae009b83fc8026e013601858181806160576018583ac80616192a01858619806160b76018582928061606f20185842c806160b82018582d1806160b6e018583fb806160256018580b280616039a01858426806160066018580ca8061601ca018580748061610aa018583f78061610020185841880616100a018586978061602e6018580c2815c6198e0571854d815c6152a0571847a815c60202057183408047a013701bb004dc2074013707c9004dc22340137028f004dc0ce40137033b004dc099401370b6f004dc1edc0137081b004dc345401370d05004dc15dc0137009b02b8c19f40ae3057902b8c15940ae30bcd02b8c15d40ae3051b02b8c0dbc0ae3057b02b8c15c40f07016503c1c07340f07019503c1c1fdc0f0700e503c1c039c0f0700cb03c1c231c0f07085503c1c07240f07080103c1c34bc1009067d85e2819f60ffe067d8401819f605da067d833e81e0e0256078380b281e0e039a0783812481e0e0066078383c18274601ca09d1807382746113e09d180db82746013209d180b9827461a5e09d185cb82746100a09d1809b82746100209d180658274610aa0bc083c1c06540f0701cd03c1c05940f07012b03c1c2f140f07060503c1c20940f0700cb03c1c320c0f07080503c1c07040f07017f03c1c2e440f070aa303c1c1ec40f07019b03c1c06840f07014f061a419f60c4a067d82f3819f60c0e067d8065834320aef0bc502bbc1ffc0aef080302bbc228c0aef02ed02bbc203c0aef063702bbc18cc0aef05eb02bbc15fc0aef062902bbc32dc0aef082302bbc04ac0aef016502bbc00cc0aef019502bbc03940aef00e702bbc227c0aef066d02bbc20dc0aef007f02bbc04840aef017302bbc0c440aef0afb02bbc0cdc0aef088502bbc1ec40aef0c4f02bbc03f40aef0b9902bbc1ba4023d0311819180c46056a0311863d80c4600ee083a8086c1ec4021b0c4f0086c05141731) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xcc302b2c07040fc1038f85e280e3e104a038f840280e3e039a038f80b280e3e0256038f80db80e3e02e6038f85a180e3e0f62038f855d80e3e1232038f80a180e3e071e056580a7830d2071f031701c7c0654071f016501c7c1b7c071f013501c7c2e44071f0aa501c7c10d4071f060501c7c033c071f0bf3027c40b0e075602c3829f80b0e17aa02c3842a80b0e0fee02c383f980b0e109a02c383f780b0e106202c380ca80b0e006602c3817680b0e199202c3866080b0e13ba02c3854a80b0e11ea02c3841480b0e0cee02c3817480b0e003e02c3833a80b0e000202c3848c80b0e086a02c383af80b0e03fe02c3839a80b0e14be02c3810880b0e185202c380678259a049701cd0125c04ac0497) (ReplayFast.packedGroup 2 0x58701950161c00cc058701cd0161c05940587012b0161c0bb40587053f0161c2f54058703ab0161c2154058707f70161c1fcc0587084d0161c1fbc058708310161c0e3c05870cc90161c3304058709dd0161c0b0c0acb08f502b2c19dc0acb0bad02b2c031c0acb))))
def a1 : List (Nat × Nat) := [(71,0x7141fc0f907903c41c00cd06002b81500a204901fc0fa04001800b4040011), (75,0x1c0c2fc12e07f039010007f03e81900bc04f01f00c005e00e), (77,0x3f81f80f907903c419a0c0057028812407f01800b0040011), (134,0x702357858010007f03081780a8050024808003a011), (194,0x1c507c83c81e20cf06682f81760b805b828813e092), (292,0x7141fc0f907903c41c00cd06002b814409203f81f40c004001800b4040011), (293,0x1900c506002b814409204201fc0fa061027811408003001700b4040011), (353,0xc806002b814409204201fc0fa061027812008003001780b4040011), (392,0x1cb0e2e12807c83c41d204901800bc052011), (699,0xfc07c83c81e20ee07203801a00c8062830015c0a803f81f009e04502000c0040011)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10f804d8043e032a010f80198043e0f92010f85e28043e0ffe010f84018043e0496010f80878048e036e0123804c8048e0242012385518048e13ca012385528048e19360123809b8048e157e0123854e8048e1166012380d08048e0dfa0123865e8048e17320123803a8048e10fa0123807b8048e0d0e011e8087c0ce4021f033b0087c03a4021f081b0087c0654021f02650087c2dbc021f07c90087c2074021f010f0091c07040245024b82408092e19f204d08091c22cc024700330091c2a7402470abf0091c0c4c024700110091c320c024700750091c2a9c0247067f0091c2af4024708f50091c218c0247035d0091c0e7402470cf701a84043e0672010f819d8043e01ce010f80748043e01ca010f840d8043e032a010f83e48043e178a010f83ff8043e1006010f81898043e0fc2010f864d8043e103e010f81258043e013a010f80918043e021e027f8693815ca021f01950087c2a8c021f01a10087c2794021f00330087c0044021f0aa70087c09fc021f0b990087c03dc021f011f0087c1a04021f0a370087c043c1579027f8658809fe13ce027f803b831ea0497081b0125c326c049701950125c2a94049709e50125c1f84049703390125c0cec049700e70125c00cc049707c90125c025c04970abf0125c2a74049708b30125c248c049706fd0125c2014049708770125c200404970b1d0125c2eb40497067f0125c349c0497001105534027e0f6e009f82528027e19f204f8804dc125c01370cf902744021e05fa0087840e8021e0f92008784468021e051e0087819c8021e0676008781328021e0f6e0087840d8021e178a008783ff8021e1006008784518021e05da008781d78021e0c5e008782a08021e1792008784258021e0c4a008782f38021e103e008780728021e01d2008780738021e0066008780ca8021e1a6a0087841a8021e1072008784028021e10020087842a8021e0fee008783f98021e109a008783f78021e10620087813f8021e0136008782dd8021e04960087815d8021e0eb20087803e8021e03820087804f8021e051a0087819b8021e0352008785148021e0f52008781938021e057e008781418021e050a008781988021e105e008785228021e010e02c384ab80b0e144a02c380118129a00fb0abf003ec2a7400fb0085003ec021c00fb08f5003ec01f41171028d869a80a361146028d842580a361546028d855280a361962028d80d080a36032e0d3c8125c16ec049705e70125c06540497062f0125c207c04970a4b0125c15e4049709850125c222c049709870125c0cdc049702bf0125c0704049709e504174026e0bce009b813f8026e178a009b83ff8026e1006009b840d8026e0676009b819c8026e0f6e009b83128026e01ca009b869a8026e0c5e009b840f8026e101a009b80198026e01ce009b80948026e1146009b84258026e103a009b83e48026e111a009b81478026e05da009b866d8026e0136024b82bc8092e0022024b85538092e036e024b804c8092a04ff081d013fc0c3c04ff00cf013fc032c04ff04fb013fc181c04ff0757013fc031c04ff0185030c4092e032a024b804b8092e157e024b819b8092e00ee024b857d8092e056a0840804dc20740137028f004dc1f240137088d004dc336c013702fd004dc0ce40137033b004dc099401370b6f004dc1edc013702ed004dc0ba401370023004dc129c01370761004dc33e4013704fb004dc018401370437004dc1d6c01370735004dc298401370a5f004dc0ab40137027f004dc263c01370775004dc34a40137098b004dc28540137028d004dc1c7c1405008f80dd8023e103a008f83e48023e111a008f81478023e0f6e008f840d8023e0676008f819c8023e1a2a008f86828023e178a008f83ff8023e1006008f804d8023e011e024b82a28092e101e024b831b8092e0c66024b81db8092e0bd6024b83148092e0aee024b865b8092e0256024b80198092e032a024b80748092e01ce024b83ac8092e1246024b84028092e1002024b842a8092e0fee024b83f98092e109a024b83f78092e1062024b868f8092e0132024b81248092e061e024b80678092e0196024b82808092e0c16024b80c28092e018e061c8124c0bb4049309690124c2afc04930a9d0124c23d4049300870124c01f41875008f819c8023e0676008f81328023e16de008f83e48023e0f6e008f840d8023e178a008f83ff8023e1006008f8047809260eb2024981248092e0256024b80b28092e039a024b812580b0e006602c381618132601ca04c980748132601ce04c98264815960aca057180db815c60132057180b9815c61a5e057185cb815c6100a0571804b815c610020571806382eb20acb01cd02b2c0bb40acb016502b2c04ac0acb003302b2c23540acb0bc502b2c1ffc0acb080302b2c347c0acb0cc902b2c27740acb0cc702b2c2a540acb02e502b2c041c0acb001f02b2c22140acb01c902b2c05fc0acb038f02b2c033c0acb00cb02b2c031c0acb035d02b2c180c0acb043302b2c128c0acb01eb03f241326067204c9819d8132601ce04c9807281326103604c9801981326039a04c980b281326025604c98132813260f9204c9840e81326178a04c983ff81326100604c9826481596036e0565804c8159602e60565869781596172e0565840281596012e0565840081596061e056580678159601960565842a815960fee056585e0815960fe6056580c2830a2099301cd0264c0bb40993081b0264c05940993012b0264c00cc099308d50264c0ce40993033b0264c039c099300e90264c099409930b6f0264c207409930bc50264c1ffc099308030264c347c09930cc90264c277409930cc70264c2a54099301070264c007c099308850264c07240993017f0264c0e3c0993030f0264c033c099300cb0264c0d74099309510264c1ebc099301850264c10c409930cfd025040d7617ae035d83fc80d760fea035d826480d7610a2035d81ae815960fde083081c7c0654071f0c9b01c7c22cc071f0abf01c7c2794071f0aa501c7c1bf41a9d) (ReplayFast.packedGroup 3 0x39d865880e760342039d849180e761732039d840280e760336039d840080e7610aa039d85d680e760fee039d85e080e7604fe039d83f980e7604b20c288087c2074021f07c90087c2234021f028f0087c048c021f0cdb008740b0e05fa02c3804d80b0e061e02c3806580b0e018e02c3813f80b0e09ee02c3867c8128a04ff02fd013fc0ce404ff033b013fc099404ff024b013fc252c04ff0463013fc13d404ff075b013fc1cd404ff0d2b013fc1dd404ff0d29013fc07c41311024b819c8092e0676024b81328092e16de024b840e8092e12a2024b83d78092e12c2024b867c8092e15e603d88091c123402470cf9026e4043e0672010f819d8043e013e010f80738043e01d2010f80728043e1036))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1a1013fc066404ff0197013fc30d404ff0805013fc200404ff0855013fc2eb404ff07f7013fc2f0404ff027f0264c1fcc09930259061440e760586039d819c80e760676039d817e80e76013e039d807380e7601ca039d840d80e760136039d80ca80e76039a039d80b280e760f92039d85e280e760ffe039d840180e760fc2039d855180e76154a) (ReplayFast.packedGroup 1 0x13fc0b0c04ff033b013fc0ce404ff02fd013fc027c04ff00e5013fc206c04ff009b013fc065404ff01cd013fc059404ff07e1013fc2a8c04ff0aa5013fc0e7404ff))))
def a2 : List (Nat × Nat) := [(62,0x3ab1c0caa812e037019007c03001780b401c004), (67,0x38a0fe07c83c81e20e0066830015c0a204901fc0fa06002000c0042011), (71,0x1fc0fc07c83c81e20cd06002b814409203f80c0040011), (77,0x7141fc0f907903c419a0c0057028814009202000b803c01c), (79,0x7141fc0f907903c419a0c00570288140092024010003c01c), (135,0xe283f81f20f207883341800ae051028012408003f81f40bc05002000f806002c00f0070030011), (145,0xe283f81f20f207883341800ae056028814009202000b003c01c), (292,0x76a357955025c0ae03901b80c805001f00c005e02d010004401c004), (293,0x38a0fe07c83c81e20cd06002f81760ae051028013e0920200078038018), (319,0xe285f81fc0f907903c419a0c0057028812409003f81f40c20400108078038018), (326,0xd5e17e07f03901c008003f81f40dc064030015009e03e), (353,0x7141fc0f907903c419a0c0057028812409003f818408003f0108078038018), (430,0x15541800a204f024808001e), (455,0xd5e17e09703f81e408003f81f40c805e02780f806002f007002800c004)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x119809580466178a011983ff8046610060119868f8046603fe0119867e80466049601198575804661a2e0119809f80466001e011980ba804660392011980c180466023a0119808c809fe14ca027f8567809fe1546027f8552809fe0df2027f80d0809fe0dca027f865882e6204970bd70125c1fe4049707f50125c0d04049703f90125c20c40497084f0421407fe17ae01ff83fc807fe0fea01ff81a8807fe08e201ff8418807fe109e08448087c0ce4021f033b0087c206c021f07b70087c1f24021f081d0087c0a3c021f088d0087c33b4021f009f0087c2dbc021f03090087c019c021f01cd0087c0594021f012b0087c1ed4021f02650087c2f14021f03330087c14fc021f0bd50087c2094021f03ab0087c189c021f04a50087c2154021f08050087c1fdc021f07f30087c2134021f07ef0087c20c4021f08d30087c043c03ff091700ffc1d6c03ff073500ffc06a403ff02fb00ffc07fc0497005d0125c05cc0497094f0125c2fe4049707b10125c2aec049706e10125c1bac0497014f0125c21c4159101ff85b7807fe103601ff8469807fe0fee01ff840e807fe0f6a01ff83e4807fe111a01ff8147807fe067601ff819c807fe05da01ff84ac807fe1a3a01ff854a807fe199201ff8172807fe18d201ff85e6807fe05d201ff8414807fe132201ff815d807fe047201ff8639807fe14aa01ff8445807fe14d601ff83a5807fe050601ff80ff829c203530c2900d4c1ebc19f9010f80958043e01f6010f80b98043e0f62010f855d8043e0286010f809a8043e029e0c34807dc0bb401f70959007dc332401f70001047a4027e039a009f80b28027e0b6e009f85e78027e0b7a009f80728027e01ce009f83fb8027e103e009f842a8027e1002009f84028027e1246009f86978027e1142009f80e48027e1546009f85528027e1962009f80d08027e032e0c348033c073400cf01650033c04ac00cf06d30033c2d0c00cf01770033c072400cf01730033c05f400cf0ae10033c279400cf00610033c007c00cf0cc90033c302c00cf0a950033c2b5c00cf06730033c047400cf06890033c1ad400cf07e10033c2abc00cf0b210033c1a7c10cd006185eb801860ff200618176801860b6e006182928018606f20061842c80186109a006183f7801861062006184698232a004701bb0011c207400470b6f0011c0214004707b50011c0ce40047033b0011c0994004707c90011c1edc0047081b0011c345400470d050011c18cc004706250011c0394004700e90011c039c0047009f0011c0bf4004700230030c0c3c00c3005f0030c129c00c309750030c13ec00c300610033c033400cf00c90033c10dc00cf06070033c186400cf075b0033c1cd400cf0d2b0033c1dd400cf0d290033c07c41311005f817e8017e00be00678033803ee09f600fb821b803ee0f5e008f84bf8023e141e008f80f681dd2004703af0011c150400470bc90011c20d4004708050011c2004004708550011c1fdc004707f30011c2134004707ef0011c20c4004708d30011c2f14004707ff0011c200c004708a30011c212c004708390011c18bc0047081f0011c228400470d350011c0a3c0047088d0011c33b4004705bb0011c1b44004706250011c04a4004707b50011c023c00470023007dc129c01f700fb0087c0c0c021f02390087c31a4021f09850087c222c021f03370087c0afc021f08c70087c1e34021f082f0087c06fc021f01cb0087c0874021f0c310087c1f6c0c3100fb817e803ee0c4a00fb8176803ee0af200fb8008803ee154e00fb8174803ee002a00fb847a803ee105200fb8171803ee166a00fb807d8043e00c2010f821b8043e0eb6010f839a8043e142a010f86948043e055a010f8100829ba01f70279007dc13ec01f707af007dc33dc01f701f9007dc337c01f70cfd007dc282c01f7077705854008e00ce00238011803ee086e00fb8553803ee0eb600fb8172803ee002200fb8002803ee0af200fb83f5803ee057600fb811c803ee04360a56804fc0ebc013f0541004fc2f24013f0835004fc2014013f0801004fc2154013f07f7004fc1fcc013f084d004fc1fbc013f0831004fc234c013f0625004fc04a4013f062f004fc207c013f028f004fc2234013f0ced004fc16ec013f0bc5004fc1ffc013f0803004fc228c013f084b004fc1ed4013f02ed004fc347c013f0047004fc01fc013f0095004fc023c013f030f004fc31cc013f0579004fc1a8c013f0011004fc027c01f702e9007dc005401f7001f007dc20a401f704a7007dc09e401f700fb0087c13ec021f00c90087c1864021f022b0087c07fc149d00fb83d7803ee12ea00fb80fc803ee15aa00fb8519803ee0d8a00fb8179803ee129200fb808282992013f06a3004fc1b44013f02ed004fc226c013f0aa9004fc0c14013f09c1004fc241c013f0187004fc0c0418f5008f80908023e012a008f803f8023e036e008f83178023e103e008f85e28023e0ffe008f84018023e1146008f84258023e1142008f869a8023e19da008f82dd8023e0da2008f80948023e051a008f819b8023e0352008f84c28023e0f52008f811c8023e0af2008f83518023e010e008f84e08023e18d6008f85588023e0e0a008f80458023e023e008f807d823d2010f01870043c1bf418f5008580dd802161a2a0085868280216011e0085817e80216010a008783198021e00d6008780328021e095a0087867c81402010b02fd0042c206c010b02ed0042c021c010b012b0042c0594010b01cd0042c01bc010b006b0042c0194010b009b0042c00cc010b01950042c0b0c010b010f0042c09fc010b01c10042c2a74010b00830042c0214013f04f7004fc33e409450085817e8021601360085854e80216010a009f819c8027e0676009f804f8092e01d2024b85b78092e0496039d84a580e7608c6039d81ae80e760e6a039d841480e7603ba0d028125c026c049708b30125c0ce40497033b0125c027c049700e70125c03a404970cf90125c092c073b04a901cec0d44073b025901cec23bc0941) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xd1f008cc046402f301ff00bcc0bec02f3003100bcc235402f309dd00bcc2a5402f3024b00bcc0b9402f3010700bcc0ba402f3075b00bcc1cd402f3088500bcc05e404eb01c9013ac05f404eb094f013ac326c04eb09e5013ac0bcc04eb0a1f013ac34a404eb0275013fc0ab404ff0a47013fc33c404ff0327013fc1e3404ff0b2b013fc0c841a9d01198095804661a3e0119808c80d72030701cd00c1c05940307012b00c1c2f14030707ff00c1c200c030701b700c1c05cc03070c9b00c1c279403070d2f00c1c2e5c0307081f00c1c2014030708a100c1c20e40307080100c1c1f8403070aa300c1c20bc03070bad00c1c0cd4030702bf00c1c08b4030702770526404660f5e011980e68046602ca) (ReplayFast.packedGroup 2 0x33c0ce400cf033b0033c206c00cf07b70033c1f2400cf081d0033c0a3c00cf088d0033c33b400cf009f0033c1b4400cf0b6f0033c0c2400cf00670087c0734021f01650087c04ac021f07b50087c0994021f0bc50087c1ffc021f08030087c0bb4021f010f008cc0394023300e7008cc060c02330cc7008cc33240233))))
def a3 : List (Nat × Nat) := [(17,0xfe07e03e41e40f1066830014409203f8180060011), (47,0x3c81c00d4067830017c0a20490238108060020008403a011), (48,0x8803201800ac0510248108050027810006002c0100074022004), (51,0xe283f81f20f2078838019a0c0057828812407f03e818408003e0180080022004), (66,0xfe07e03e41e40f1066830015c0a204901fc060011), (67,0x4a00ee06702480c0052011), (71,0xf206f035019e0be051028013e099049023810801e), (79,0xfe07903901900c506002b00fe07d030813c08a04001f00b0040011), (125,0x2aa0440108050027811406002d0100064022004), (193,0x4441fc0f207883b81c80d406783341800af03f81f40c806102a013c09204502000f8040011), (212,0x5d007c83c81a80cf066828813a099049023810801e), (255,0x15541800a204e024808001c), (293,0x15541800a204c0248080018)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf185eb803c6095200f181a8803c6123200f18231803c607b200f1840f803c6109a00f183d7803c6011e00f183f9803c604ba00f1812d803c60fee00f1842e803c6094600f1842a803c6100200f18402803c6124600f1841c803c6114200f18463803c6037a00f180df803c6039600f18618803c6105e00f18635803c6057e00f18647803c6111600f1811c8120200bb01ff002ec092c00bb035d002ec1ebc19f9004785eb8011e0ff20047842c8011e082e004780d481232003f0435000fc1294003f04f9000fc1ebc19f9001b80dd8006e1036001b80118006e0256001b840e8006e051e001b83e48006e111a001b80428006e19da001b85b78006e0f6a001b819c8006e0676001b81328006e0f6e001b868a8006e1a0a001b85e28006e0ffe001b84018006e1146001b81768006e0036001f82a28007e101e001f831b8007e076e001f83148007e0b82001f865b8007e1046001f80728007e01d2001f80738007e1246001f83368007e106e001f84028007e1002001f842a8007e0fee001f83f98007e109a001f83f78007e1062001f868f8007e11a6001f80238007e00fe001f80908007e02e6001f808c8007e00ba001f81878007e18e6001f82bf8007e0d46001f80088007e021e001f800f803c6095a00f180d4803c6019a00f18064803c60c1600f1830e803c600ce00f1819b803c6036a00f18078803de0f1200f78116803de107600f78483803de01f200f780c3803de06020b448078c32cc18f9006780b28019e0256006786278019e0f620067855d8019e17320067807e8019e0dd2011e800fc0c3c003f08a3000fc0464003f0173000fc0254003f0165000fc04ac003f02ed000fc1b3c003f001f0033c043400cf089b0033c2aa400cf03370033c06d400cf03050033c0c9c00cf07010033c241c00cf07c10033c249400cf03010033c0c8c00cf00f905a240176178a005d83ff801761006005d8451801760c6e005d8407801761046005d808c801760c52005d809580176051e005d84468017619da005d82e080176076e005d82a280176196e005d849180176100a005d84008017610aa005d83fb801760fe6005d8426801760fde005d8418801761a3e005d80b9801760242005d804a8017600fe005d80db8017600ba006780238019e11a60067841b8019e0cda006780b28019e0f6a006781768019e00ce00f18256803c601e200f7819b803de130a00f7811c803de0afe00f78351803de002200f78087803de035200f78550803de01ee0bf8808cc06440233018f0492403de008200f785cc803de0dd600f78377803de0f5600f7807e8047a008300f70020c01040233011f008cc1a1411e9010f82bf8043e0c52010f821e8043e140a010f809f8043e0d8a010f85328043e12ee010f85a88043e05e6010f833c8043e1076010f81808043e0fd6010f81368280201e3080f0078c32dc01e309230078c201401e308010078c215401e307f70078c1fcc01e301650078c04ac01e30bc50078c1ffc01e308030078c0bb401e308d50078c313c01e307b10078c10f401e30b990078c06a401e306eb05fc4019e178a006783ff8019e1006006784518019e106e0067831b8019e101e006784118019e196e006781478019e111a006786768019e0b82006780b28019e0256006781768019e0d9e0067800f8019e021a0067819b8019e130a0067811c8019e0afe006783518019e1136006785548019e060a006781938019e0e02006784928019e105a006780c88019e010e0067813b8019e149a0067819a81ea20037081b000dc05940037012b000dc20740037028f000dc1f240037088d000dc33b400370b6f000dc1ed400370339000dc0cec00370265000dc1edc00370bc5000dc1ffc00370803000dc07340037001b0033c0c3c00cf0c730033c019c01e300f10087c0394021f010f008cc01fc02330173008cc2d0c02330d2f008cc2e5c02330aeb008cc2aec02330805008cc272c02330105008cc041c02330801008cc2154023307f7008cc1fcc02330bcd008cc2134023306a3008cc31ec02330aad008cc246402330917008cc0c040233030d008cc1af4023301a9008cc241c02330bc1008cc032402330bad008cc08ac02330747008cc1e94023301ef01264043e039a010f80b28043e0256010f85eb8043e0ff2010f81768043e1a3e010f80878046603fe0119808c805e600620179844f805e610ae0179828d805e606de01798426805e60fde0830808cc0d74023307af008cc25d402330cfd008cc08240233024b008cc28cc02330aeb008cc04fc0233000f008cc0bcc0233017505324043e0256010f868f8043e17ae010f83fc8043e1686010f800f8043e02ee010f86058043e15ae010f80088043e0d12010f842b8043e0a36010f84188043e109a07ee8078c1b4401e3030f0078c073401e301650078c04ac01e30bc50078c14fc01e30bd50078c209401e303ab0078c15d401e308550078c201401e306a30078c1fdc01e307f30078c213401e307ef0078c20c401e30d1d0078c025401e301730078c2d0c01e307b10078c2aec01e309190078c0c6c01e3014f0078c050c01e308350078c30d401e30bc70078c04d401e304350078c1cd401e301a90078c033401e300c90078c181401e306170078c1d1c01e3075f0078c080c01e302530078c29c401e303050078c0ba4155d006780e68019e0256006785eb8019e0ff2006781768019e0b6e006785e78019e0a4a006781bc8019e10b2006782ac8019e01ca006783fb8019e109a006780088019e10aa006783f78019e1002006784188019e100a006784ac8019e02e60d2e800dc07340037081b000dc05940037012b000dc20740037028f000dc1f240037088d000dc33b400370339000dc0cec00370265000dc1edc00370bc5000dc1ffc00370803000dc027c003706d1000dc019c003706a9000dc006c01e30cdd0078c03a401e300f30078c03c4021f01b70087c0254021f01730087c189c021f0aa90087c3194021f07b10087c207c021f01ab0087c22841545) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xf1819c803c6067600f1840e803c60f6e00f18132803c60f6a00f18037803c600d600f18032803c6003e00f18074803c600ba00f18469803c6051e00f183e4803c6111a00f18676803c6008e00f18073803c601ca00f1817e803c602ca00f18095803c617ae00f183fc803c605da00f18078803de01ee010f83ad8043e0e6a010f80d48043e0fe6010f83fb8043e10aa010f84008043e100a010f84918043e01fa010f842b8043e002a010f80db8043e00fe010f86588043e0322010f804382a9201fb02bb007ec08e401fb088b007ec0afc01fb0283007ec0a1401fb078d007ec298401fb021d007ec1d2c13fd0015839a800560eb6001581768005610ae0015800880056154e0015817480056002a00fd8414803f60e1e00fd859a803f6142a00fd8694803f6055a00fd8100829ba01ef06d1007bc073401ef0b6f007bc2c1c01ef02fd007bc206c01ef0165007bc207401ef07b5007bc0ce401ef033b007bc099401ef07c9007bc252c01ef0917007bc0d0401ef0439007bc25d401ef0cf7007bc213401ef081f007bc096c01ef0431007bc1fcc01ef0433007bc1fdc01ef01a3007bc1aac01ef0855007bc200401ef0805007bc248c01ef0839007bc228401ef08c7007bc06fc01ef01c5007bc072c01ef0c31007bc2e3c01ef00bb007bc20bc01ef02f7007bc0c1401ef0683007bc09dc01ef0829007bc0774149d00f183da803c6051e00f18446803c619da00f18023803c60da200f1802e803c6160e) (ReplayFast.packedGroup 0 0x3c6039a00f185b7803c61036))))
def a4 : List (Nat × Nat) := [(10,0xbf45d12aa04401f20f2066832018a0a805002741320920420140092030016804401c004), (13,0xfe07e03e41e40f1066830014409203f80c0040011), (15,0x7c83c81a80cf06683201800a204902381080480200078038018), (32,0x5540a701b80bc057028013c09201f00d805c01c004), (35,0x7c83c81a80cf06683001580a204902381080400160078038018), (46,0x15541f20f206a033c19a0c0051024811c0840200078038018), (51,0x1c08d5e1600a702000fe06e030815009e049022808002200e), (120,0x38a0fe07c83c81e20cd06002bc14409203f81f40c204001f00c0042011), (126,0x3e41e40f107703901a00cd06282e015e0a9051028013a094), (140,0xe806ed03f81bc0c804f)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b800d8007e003e0047817e8011e00de004780358011e00ca004780428011e0f6a004780238022e014a008b804580256043a0095804a8026e145e009b83ed8026e0f5e009b85878026e13da009b83958243a01170bd70045c1fe4011704810045c215c011701a9020340216103a008583e480216111a008581478021606160085844580216058e0085804d8021601420122800fc0054003f001b000fc06ec003f07c9000fc2074003f088d000fc0a3c003f030b000fc222c003f02bf000fc1e34003f033b000fc0a0c003f0281000fc0b1c003f0339000fc0994003f0b6f000fc3454003f0d05000fc0214003f07b5000fc007c011705c10045c02940117057f0045c0874011700950045c28bc011707db0045c1ebc01170b0f0045c27b40117072b04874007e103a001f85b78007e0f6a001f81848007e0f92001f84468007e051e001f81858007e1116001f815f8007e0f1a001f81908007e058e001f81938007e130a001f819b8007e0672001f819d8007e04ca001f83db8007e1036001f80118007e0116001f80528007e004a001f800f8032605f600c9801880326012a00c982ba80326179a00c980728032601ce00c983fb8032610aa00c9840080326100a00c9849180326019600c9818780326019200cd84be815ca019701650065c04ac019702ed0065c060c019709c30065c041c019708850065c072419610095862680256043a00958639802560fb60a6a800fc0ce4003f033b000fc206c003f07b7000fc1f24003f0b6f000fc2074003f088d000fc0a3c003f088b000fc0b1c003f02bf000fc1e34003f07b5000fc022c003f0165000fc04ac003f0985000fc0cdc003f0265000fc2f5c003f07f9000fc0bb4003f001f004ac0394012b00e7004ac0254019701730065c060c01970aeb0065c0c3c01970c730065c101c019704810065c215c03510095819c8025606760095817680256103a009583db802560f92009585b78025604ca0095800f8025601d2009583da80256111a009581478025611160095815f802560f1a0095814080256058e009584c280256057a0095804a8032e05ea00cb83ad8032e00ba00cb84ea8032e05ca00cb80028032e0fd600cb81118032e04da00cb852b8032e19be04d0804ac2074012b07b5004ac0bb4012b00950065c1d640197021d0065c295c01970a2f0065c1f6c01970a170065c1c3c13d90095819c802560676009580748025617ae009583fc80256080e0095842b802560a36009581b780256001e009584268025613aa009583f7820c2003f07b5000fc2234003f028f000fc222c003f02bf000fc1e34003f0281000fc2614003f02bd000fc13e4003f001f004ac15d4012b0cdf004ac0bd4012b0759004ac0874012b026d004ac285c14ad008b81848022e013e008b81878022e0f9a008b84be8022e0442008b82da8022e018a05ae8042c0054010b001b0042c06ec010b081d0042c1f24010b088d0042c0a3c010b030b0042c222c010b02c70042c3454010b0d050042c0214011705eb0045c02840b810085840e802160f920085844680216051e0085818580216111600858163802161a0e0085840d8021602ca0085809580216057e008583c6802160642008584c280216057a0085819b802160f6e0085819d802160672008585eb8021605da008580428022e0062008b8045802560142009585df802560bca0095842a8025601ca00958073802561002009586a280256100a009580e48025602e600958491802561386009586588025605ca0095818780256019a0095867182f7a011705a30045c033c013d0085840d80216103a008583e480216111a00858147802160616008584c280216066e0085844580216064e0085816380216057e008583c680216064200858011802161a0e008583ac8021606760085814080216057a0085819c8021604ca008585b7802160f6e008580428022e0142008b824b8022e0136008b82748022e0422008b866f8022e04d6008b844b8022e0f1e008b851d8022e0ea20a408042c1f24010b07b70042c2074010b081b0042c0cec010b03390042c168c010b0bcf0042c027c010b04dd0042c1fdc010b030f0042c032c010b00c70042c2ebc010b018502d74008e0da6002380ab8008e1686002380bb8008e0366002384d38008e147a0023845d8008e103e002380cf8008e0d72002383848008e11720023856b8008e1246002380128008e100a002385e78008e10020023842a81fda003701bb000dc1f240037081d000dc22340037028f000dc0c2c0037088b000dc0afc0037078d000dc0cec00370283000dc0a04003702c7000dc0ce400370265000dc2dbc00370d15000dc3414003705bb000dc0294003700a1000dc15e4003705e7000dc31340037021d000dc1ed4003707cd000dc28bc003707db000dc27b400370a6b000dc2c3c0037072b000dc1ebc121d001580dd8005606720015819d8005604ca001585b780056103a0015868280056010a001583da8005600460015800d8005600de001580358005600ca0015800a8022e087a008b82568022e0a02008b83d7833f2002b0b6f000ac206c002b0339000ac0cec002b081d000ac1edc002b0265000ac1ed4002b006f000ac01ac002b0065000ac007c002b00e9000ac0174002b08d3000ac2c1c002b028f000ac1f24002b088d000ac33b4002b0047000ac039c002b02fd000ac04ac002b0bd7000ac1fe4002b07f5000ac0bb4002b01cd000ac03c4002b030f000ac31cc002b00f7000ac25d4002b094b000ac13f4002b0c29000ac2144002b04d1000ac1d6c002b0735000ac207c002b07f3000ac0054011707ef0045c1a8c011700110045c1fdc0117007f0045c0254011701090045c06b4011708550045c2004011708050045c248c0117008b007cc03e4021f01870087c2b3c021f0b690087c0c5c021f0b7d047a4022e09fa008b83688022e1382008b86358022e1552008b85588022e1862008b80458043e05d2010f827b8043e1a060828807bc118c01ef03d9007bc1ebc011d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x15844680056051e0015819c800560676001581328005616de001583db8005610360015868a800561a0a001585e2800560ffe0015840180056002a001f83b68007e0ee2001f81dc8007e0762001f81da8007e126e001f81d68007e1252001f80e68007e103e001f80728007e01d2001f84508007e003e002381858008e130a002384458008e057a002381938008e058e0023815f8008e0506002381428008e06f6002383c68008e014a002380508008e0642002383df8008e0722002383ac8008e043a002384ff8008e0e96002384888008e06a6002380358008a003f0367000fc2714003f0805000fc2004003f0855000fc1fdc003f07f3000fc2134003f07ef000fc0594003f01cd000fc0eb4003f0731000fc1cbc003f02ed000fc007c008f02fd0023c01bc008f006b0023c0d0c008f03530023c1d6c008f0a390023c22a4008f09a10023c1ee4008f07610023c0e94008f00fd0023c0dec008f03910023c00cc008f00c70023c020c008f07e10023c07041539001f80b28007e0256001f83898007e0e22001f85e28007e0ffe001f84018007e05da001f800d8007e02e6001f86758007e198e001f81bd8007e1056001f866d8007e0052001f844f81efa003701cd000dc313c003707b1000dc050c18e1001580dd80056103a001583e480056111a001581478005606720015819d8005604ca001585b7800561a0a0015800a8006e0616001b84458006e058e001b815f8006e0502001b81418006e0f1a) (ReplayFast.packedGroup 0 0x5603760015840e800560f92))))
def a5 : List (Nat × Nat) := [(10,0x1fc0fc07c83c81e20cd06002880fe011), (13,0x6af0b0035012607f03e81840bc0540280124040011), (123,0x3c81a80cf06002f81440a004e024811c0840200078038018)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x33b0040c206c010308e70040c1edc0103012b0040c0594010307e30040c03a4010308d30040c23540103043b0040c1d6c010308d70040c2aec010301730040c347c010308cb0040c227c010305bf0040c12ac01030b150467400961a0a0025800a800960766002583b9800960a860025847680096100a002584008009610aa002583fb800960fe600258426800960fde00258418800960c7a0025868a800960c620025831c80096039a002585e2800960ffe0025840180096118a002583b7800960ed600258196800960ece002583c38009610260025840a80096102e002584608009613de002583648009603460025818b80096004a00818045802060fc60081814a802060572008181548020608760081835f80206012a008180408020e010600c985d3803260e1600c980a7803260d2a00c9846d80326035e00c985a38032610c200c985498032615b600c9809580326124200c983548032605ca00c983f5803260c5a00c9813482922010709ef0041c2f14010707ff0041c200c010707870041c1d9c0107032d0041c1dac0107076f0041c2314010703170041c022c010707e30041c0aa40107043b0041c0ae4010700c50041c1b24010707570041c0734010700850041c026c01070bc70041c050c01070ab70041c0724010707e90041c020c0193032906264020e02fe008380be8020e02e6008382f48020e010600c984df83522013706bf004dc0314013701a3004dc1b24013701cd004dc212401370b9f004dc273401370adf004dc00f40137019b004dc273c013701bf004dc070c01370693004dc331401610081840980206102a008184f780206178a008183ff802061006008183c3802060ece00818196802060ed6008183b780206118a0081840b80206062e00818045802060fc6008181548020608760081835f8020612060081818380206018a008180d1802060eae0081846680206039a008182be80206162200818006802061132008180638020605e200818549802060102009b80dc8026e1a8e009b84e6830ba012b0813004ac2054012b09ef004ac2f14012b07ff004ac200c012b0787004ac1d9c012b032d004ac1dac012b076f004ac18c4012b0639004ac2314012b0817004ac0c5c012b008b004ac1f8c012b02a9004ac10ec012b06bf004ac1e6c012b0799004ac1d5c012b0a7d004ac0ae4012b0903004ac1b24012b08c1004ac2064012b01cd004ac0bb4012b0095004dc15f4013706a3004dc0034013700c7004dc026c019301610064c058c01930bc706994031e02ea00c780bd82e8a01370631004dc23f401370ab7004dc12ac0137031b004dc1cec013701e104a64025604be0095814a802560ede009583b380256110e0095839f8025603ae009584408025611320095852a802560e320095816882942011700c50045c068c011706c90045c0734011701310045c3504011700850045c1eb401170abb0045c06640117017d0045c06cc01170c310045c2d8c18d50025800a80096102a002584f780096062e00258682800960c7a0025840980096102e00258062800960c72002580d1800960d920025840c800961a2a0025831880096039a002583b7800960ed600258196800960ece002585e2800960ffe0025840180096062600258195800960b7e0025866b800960eba002582f480096004a008b83f18022e0fbe008b80988022e1a82008b85a78022e0afa008b835e8022e1a7e008b80398022e010a008b855d8022e1a86008b80bd8022e03660c2c8042c0584010b01630042c2f1c1091004783a08011e0e6e08988012c16fc004b0cd70012c17a4004b08150012c27bc004b03170012c204c004b08170012c0314004b01a30012c1b24004b07570012c2064004b03b30012c1dcc004b05430012c23b4004b08050012c2004004b08550012c1fdc004b07f30012c2134004b07ef0012c20c4004b01cd0012c2f14004b07ff0012c200c004b08c50012c0ae4004b02a90012c3124004b0c330012c10ec004b06bd0012c01cc004b000d0012c2bd4004b09b50012c344c004b00810012c05d4004b01af0012c06e4004b0c470012c2e94004b09cd062a4007e0e82001f838e82262002b0d15000ac3414002b0bc5000ac1ffc002b0803000ac228c002b01bb000ac0ce4002b033b000ac206c002b081d000ac1edc002b07c9000ac2dbc002b0265000ac0a3c002b088d000ac0054003f03bd000fc0eec003f0811000fc18fc003f0547000fc18d4003f062b000fc32dc003f012b000fc0394003f00e9000fc039c003f0923000fc3054003f0837000fc2014003f0801000fc2154003f07f7000fc1fcc003f084d000fc1fbc003f0831000fc234c003f0023000fc007c004b030b0012c2614004b088b0012c0cdc004b02bd0012c0b1c004b02bf0012c2e5c004b05c30012c1e34004b01730012c0294004b00a10012c0094008f09d50023c1604008f05ed0023c0b94008f07590023c087414ad002384088008e196e002384918008e100a002384008008e10aa002383fb8008e0fe6002381de8008e00de002380358008e00ca0023821f8008e095e002382818008e12a201a8800fc0eec003f03bd000fc151c003f0811000fc32dc003f0923000fc2014003f0801000fc2154003f07f7000fc1fcc003f084d000fc1fbc003f0831000fc2f14003f07ff000fc200c003f0c15000fc18ec003f0823000fc19b4003f0807000fc04ac003f001f0011c170c00470d1f0011c01fc004701730011c2e5c004703370011c057c004707ab0011c0c5c004701330011c0414004701070011c04fc004708490011c10fc0047075b0011c008c008f05810023c1a8c008f0c7b0023c2ab4008f03010023c1af4008f060d0023c0b64008f01f10023c290c008f074901234008e0576002384978008e147e0023815f8008e05aa078c800fc2044003f0cb7000fc2f14003f07ff000fc200c003f0c15000fc04ac003f02ed000fc33b4003f0cdb000fc1604003f0011000fc227c003f007f000fc05cc003f0d0f000fc0cdc172d) (ReplayFast.packedGroup 3 0x81839a802061a020081840c8020610360081831e80206178a008183ff802061006008184628020606720081819d8020601ce008184688020602ca00818473802060c36008180e6802060f3a008183cd802060ee6008183b08020603c60081852f8020614c2008180fc802060636008183d2802061572008180f48020603920081851c8020611b2008183f4802060e460081818780206048a06088012c3414004b00150012c0ecc004b07730012c150c004b08ed0012c2014004b08010012c2154004b07f70012c1fcc004b084d0012c1fbc004b08310012c2f14004b07ff0012c200c004b08c50012c32dc004b063d0012c3454004b06310012c18e4004b01cd0012c0bb4004b00250040c0ce40103))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8e70041c206c010703390041c0cec010707e30041c03a4010708d30041c05940107061b0041c068c0107081d0041c0734010702ed0041c15f4010706a30041c0044010708910041c224c010708290041c1c3c010702790041c07e401070b350041c29bc01070a4f0041c28e40107031b0041c0c14010701eb0041c2ae401070b6d0041c03140c11) (ReplayFast.packedGroup 0 0x10705bf0041c1cd401070d010041c20640107))))
def a6 : List (Nat × Nat) := [(10,0xfe07e03e41e40f10668300144011), (15,0x1e60c505e02e015a085), (17,0x1fc0f9079035019e0cd060028810807e0308100042011), (18,0x1fc0fc07c83c419a0c005100c0040011), (35,0x1e60bc05c02b4132085), (64,0xfe07983341800b8056828814009f04e82640fa06102c0140092040), (65,0x55407983341900c005c02b01500a004f827413208e03f81f40c20580280100060011), (66,0x35783681ac0d403f81840be054), (77,0x36d1abcaa80e806b03501700a903f81f40c205401d80dc0640300168080032011), (99,0xe205840b00300148080032008)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc130037c2b0c00df03490037c113c00df06e70037c1b5c00df08710546401ae063a006b8008801ae0e82006b840c801ae0eba006b816f801ae102e006b80d1801ae039e006b8409801ae0d76006b8363801ae124e006b8069801ae038e006b80d8801ae0216006b806e801ae01aa006b840a801ae0eae006b84b2801ae000a006b8035801be0112006f803780286183a00a1814980286158600a1818d8299a012b0817004ac068c012b01cf004ac1b1c012b0813004ac1aec012b0927004ac2054012b09e1004ac2cfc012b0bf5004ac02a4012b0b51004ac1a6c012b06b7004ac304c012b0995004ac1bfc012b0879044e402261376008983e880226053200898008802260e820089840c802260eba0089816f802260e1a008980e78022610260089835d80226102e0089836380226124e0089806980226038e008980858022601aa0089840a802260eae008984b280226000a0089818e8022600d600898037802260526008980418022616720089815a802261966008983ec8022604f6028a8041c0ca40107088d0041c268c0107033103dd401be039e006f8363801be01a6006f80d8801be0896006f8096801be1826006f857f801be065e006f8010801be0eaa006f839d80f7a00d700110035c205c00d701a30035c073c00d708150035c1d5c00d709270035c0bb400d7089f0035c1f9c00d701290035c23cc00d701170035c0cc400d702e90035c2b3400d70acf0035c248400d703230035c296c00d707530522400e600220039816f800e6102e003980d1800e6039e003980e3800e603620039806e800e601ae0039840a800e60eae00398409800e60d7600398493800e618ee003985ce800e617d2003984d1800e60fce0039818b800e612160039809e800e6064600398194800e6183a0039859c800e614320039851f800e6182600398149800e60f420039816c800e617760bb0800ac1d04002b0819000ac1d74002b0817000ac068c002b01cf000ac071c002b01b1000ac0374002b00d9000ac1b1c002b0815000ac1d5c002b0813000ac1aec002b0965000ac2ef4002b0039000ac0094002b00150035c1cdc00d707550035c0cbc00d70c130035c265400d70ac30035c191400d705490035c0c6c00d700650035c278400d70b3f0035c1bec00d706ff0035c02a400d709a905bc40196054e0065816f80196063a0065860d8019611be0065814980196042a006583208019602de0504801cc2f54007307fd001cc1fe400730583001cc215c0073051d001cc304c0073084d001cc1ae40073032f001cc304400730755001cc1cec12310025816f80096102e002580d180096039e002580e38009603620025806e8009601ae0025840a800960eae00258409800960d76002584938009618ee002585ce80096001a002584d1800960fce0025818b8009617d20025819480096183a002581918009618260025859c8009605260bb2800ac1104002b0c13000ac1ae4002b032f000ac3044002b0755000ac1cec07b50005868280016178a000583ff8001610060005868a80016002a000583b98001611da000582a18001607660005831e800160c620005831c80016118a0005840280016196e000584008001610aa000583fb800160fe600058426800160fde0005841880016004a000581858001600720005819c8001606760005840d80016103a00058473800160f6e000580958001602ca00058147800160fc6000580748001601ce000584698001611a200058037800160b7e0005805280016014200058467800160bd20005815d800160eb200058165800160f6a000584418001611ae00058445800160fbe0005814180016050a000580028019605fa006580358019600ca008382558020e09fe0083839a8020e14c2008385378020e0e96008380fc8020e166607a48002c0ce4000b033b0002c03a4000b030b0002c0734000b02ed0002c2aec000b01c90002c05cc000b08d90002c270c000b030f0002c0014010707cd0041c086c0fd5006f801c801be103a006f8147801be1036006f8185801be11da006f8402801be1002006f842a801be0fee006f83b7801be0ee6006f83b3801be058e006f8445801be0596006f8143801be0bd2006f8051801be119e006f815d801be0eb2006f839e801be162a006f8599801be1102006f844a8291a0073030b001cc23b400730805001cc200400730855001cc1fdc0073079d001cc1e6c00730773001cc205400730819001cc1d5c007309ef001cc00e400df00a50037c028400df08cf0037c17a400df02bb0037c095c00df02190037c24b400df0a570037c093c00df073f0037c1c8400df01f70037c32bc11c10039840a800e60eae0039840c800e611da00398402800e610020039842a800e60fee003983b9800e60b7e0039866b800e60bd200398051800e6119e0039815d830ca004b0d050012c0054004b03b30012c1dcc004b05430012c23b4004b08050012c2004004b08550012c1fdc004b07f30012c2134004b07ef0012c20c4004b063d0012c3454004b06310012c18e4004b01cd0012c2f14004b07ff0012c200c004b08c50012c0094007302fd001cc01bc0073006b001cc0194007300390041c10ec010704ab0041c13fc0107075b0041c1cd4010708830041c3404010703170041c0aa4010708190041c186c010707e30041c0ce40107033b0041c206c0107081d0041c239c010706c90041c068c010700e90041c039c010701650041c2544010708d10041c0204010705bf0041c020c0113008b0044c1fa4011300c50044c1aac011301c50044c0724011300bb0044c2e3c01130ab90044c0224012b02f7004ac0c6c012b0829004ac077414dd008b821d8022e0e6a008b86808022e1032008b840e8022e0ee6008b84738022e12a2008b83c58022e0c12008b85928022e16a6008b812e8022e0f4a008b85898022e04f2008b80ee8022e03f20a4e8022c068c008b06c90022c1fa4008b00c50022c1aac008b019b0022c0714008b00bb0022c2d24008b00890022c011411e9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x6c70035c249c00d700d30035c005400d707410035c206400d7075d0035c0b7c00d701a30035c073c00d701c70035c06c400d700db0035c035c00d700d90035c205400d707570035c259400d7006b0037c2f3400df07f70037c1fec00df07ff0037c022400df006f005dc0c5c0177090b005dc04f4017700a5005dc0cbc01770c13005dc2b0c01770833005dc0c6c01770c35005dc052c01770be5005dc120c017704d3005dc084c017701df04ab402960e8200a5840c802960eba00a5840a802960eae00a584b2802960eaa00a5850c802960e3200a5865980296058200a58114827da014701a30051c304c01470ac30051c20cc014706e7061a40286198e00a1864d802860fce00a180b4802861a2e00a1860c80286015600a1801480286139600a18572802860d1208748044c102c01130c130044c1ae40113032f0044c3044011307550044c1cec07a5006f83a0801be0346006f80e7801be0d8e006f835d801be001e006f8549801be13be006f85ad801be1646006f8178801be1826006f8561801be09a6006f8241801be0eaa006f818d801be0426006f80ef8255a00d702ed0035c1c3400d70a070035c001400d708130035c1aec00d708170035c1b1c00d709270035c034c00d700150035c0b7c00d701a30035c073c00d701c70035c06c400d700dd0035c205400d707570035c0cac00d703330035c004400d70c8f0035c312c00d700390035c025400d7006b0037c0c5c00df090b0037c307400df) (ReplayFast.packedGroup 0 0xd700050035c204c00d706bb0035c205c00d7))))
def a7 : List (Nat × Nat) := [(2,0x7f03f01f20f10668300144011), (10,0xe205041fc0fc07c83c41c20cc06402b41500a204281fc0fa04802080c0040011), (18,0x1a1c38814107f03f01f20f1070833015a0a803f81f40820300148080032011), (28,0x7102820fe07e03e41e20e106602b415007f03e81240820300148080032011), (34,0xaa80ba04001fc0fa06e02f01600ae04601d80dc05a004), (50,0x3e41e20e106e033019009903f817c098048), (53,0x3880fe07e03e41e40f107083201800ad054028813008503f81f40c004101800b0040011), (65,0x5f82000fe07c83c81e20ef06782e014408003f81f407c03b), (68,0xbe04701f80cc05e02e01640a8052026010a08003f81f407803b0140080030011), (69,0x7983341800ac054828814009f04e810006c018), (74,0x1c40bf05f02500fc03f81f40e0066032017809204101800b0052020), (80,0xd5e17e08c04401e40b704001fc0f405f02b015009e04901f00e006e0300100064022004), (81,0x6870be03f019808003f81f40e805f02b015007803b), (82,0x38810007c83d01e40f106c02b4144085)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa1e8064c073c019308130064c1aec019308170064c1b1c019309270064c034c019301b10064c0364019308150064c1d5c019309650064c20640193075d0064c1d04019300c90065c163401970c130065c1ae40197032f0065c3044019707550065c1cec090900c983a080326103200c983ae80326039e00c98409803260d7600c9840b803260d8e00c984938032601a600c9806c80326102a00c983ab80326137600c984b280326019200cb835c8032e0d6e00cb81978032e0eaa00cb839d8032e0e6e00cb80538032e089a00cb860880f82014f08130053c1aec014f08170053c1b1c014f09270053c034c014f00d70053c2054014f000d0053c2a3c014f00a70580403260e8200c9840c803260eba00c9840b80326034600c980d880326102a00c983ab8032612ca00c9817680326182600c984ca80326158600c9818d80326019200cb82268032e055200cb80ea8032e0e6e00cb850a8032e143e00cb83aa8032e03e200cb80f58032e0f4200cb83ba8032e142200cb81018032e03be0a708064c071c019300dd0064c035c019308170064c2054019308130064c31dc0193000d0064c2fa4019309b70064c2b1c019306f5045e401ae0572006b814b83232002b02e1000ac073c002b0813000ac1aec002b0817000ac1b1c002b0927000ac034c002b01c7000ac06c4002b00dd000ac036c002b00d5000ac0014002b032b000ac0ccc002b00150035c01ac01930bcf0064c157c019305c70064c0e140193052b0064c1744019307f70064c004401930c8f0064c312c0193012d0064c304c019307fb0064c2bfc01930a9b0064c0254019306b70064c1c2c019307ff0064c19ec01930b510064c200c019300730064c01e401930d350064c3294019308650064c051c01930ad30064c2e6c1a79006b80e7801ae1026006b835d801ae102e006b8363801ae124e006b8069801ae0362006b806c801ae102a006b83ab801ae12ca006b840c801ae000a006b83ae801ae0e82006b803580326019200cb82c68032e182600cb835c8032e065e00cb86088032e0eaa00cb839d81212019307410064c20640193075d0064c073c019308130064c1aec019308170064c1b1c019309270064c034c019301b10064c0374019308150064c1d5c019309650064c0014019300110064c323c01930c4b0064c0324019700cb0066c1cdc019b07550066c0cbc019b079f0066c304c019b08bd0066c0c94019b09af0066c1e34019b05f70066c0b24019b02210066c08dc019b02250066c095c145900cb80e78032e0d8e00cb80698032e036200cb82268032e025a00cb86098032e15fe00cb81978032e004200cb83aa8032e0e7603e08064c037401930c4b0064c323c019300d70064c31dc019300c50064c1ae4019306b70064c2b94019300a705a840316038e00c580d880316182600c584ca80316136e08bc8035c190c00d70c130035c1ae400d7032f0035c304400d707550035c1cec09650015817080056039e00158409800560d760015840b800560d8e001584938005601a6001580d88005601b60015806c80056102a001583ab800561376001584b28005610320015800280056002a006b803580316018a00c982ae8032606da00c985dc803260a3200c9860980326109a00c9835c80326065e00c983f780326182200c984188032608fa00c9839d803260ebe00c983aa803260e3600c9838a8032616e600c9817b80326040600c980fd803260fa200c982678032617f600c985bb80326048600c9853c81012018b0bcf0062c1fdc018b07fb0062c1ffc018b02df0062c205c018b01a30062c073c018b08130062c1aec018b06c70062c249c018b00d30062c071c018b01b10062c0374018b08150062c1d5c018b00050062c0cac018b00110062c323c018b0c4b0062c0254018b031d0062c01bc018b00c50064c0a9c01930c1d0064c304c01930ac30064c0c6c01930c1b0064c237c019302930064c085401930bb30064c05bc09c100c580088031617b600c580e780316102600c5835d80316102e00c5836380316124e00c5806980316036200c5806e80316137600c5820d8031607ee00c5819e80316025a00c5860980316109e00c5857f803160d6e00c5842180316002e00c585a880316106200c5803c8238a00df00110037c073c00df01c70037c06c400df00dd0037c035c00df08170037c1b1c00df08150037c1d5c00df08130037c1aec00df0b9d0037c0c5c00df090b0037c04f400df0c1d0051401ae05c2006b83ab801ae0b8a006b85ea801ae0a4e006b81be801ae1826006b83fe801ae0d72006b8197801ae0ff2006b8608801ae10b2006b8247801ae109a006b839d801ae0ebe006b83f7801ae0eaa006b8418801ae0e36006b838a801ae16e6006b817b801ae0406006b80fd801ae0fa2006b826f801ae17f6006b85bb801ae0486006b853c81062002b02df000ac1c34002b0817000ac068c002b01cf000ac204c002b06bb000ac1b1c002b0927000ac034c002b01c7000ac06c4002b0815000ac1d5c002b08c1000ac2064002b0005000ac1d74002b0741000ac005400d7006b0037c0a9c00df00a50037c0cbc00df079f0037c304c00df09950037c2b0c00df03270037c0c6c00df006f0062c2f34018b058f0062c1fdc018b081f0062c1fec018b07ff0062c20cc018b09230062c02ec018b09e10062c2cfc018b06fb0062c1bfc018b03310062c066c018b08b90062c28fc018b06f70062c32cc018b0c5f0062c08a4018b0c350062c27dc018b014b0062c077c090500bb8153802ee05be00bb818e802ee183600bb846f802ee052600bb810a802ee0b1600bb80b78134a00df02a70037c206400df075d0037c0b7c00df08130037c1aec00df08170037c1b1c00df09270037c034c00df01c70037c06c400df00dd0037c205400df07570037c26ec00df032b0037c004400df0c8f0037c312c00df00950037c0c7400df0c1b0037c0c5400df0aff0037c0ba400df09f70037c246c00df02290037c0b4c00df078d0037c0b5c147d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x6c7001cc249c007300d3001cc009400730819001cc1d74007301b1001cc071c0073006b001cc0b7c007301a3001cc073c007300e3001cc0374007300d5001cc205400730757001cc0cac00730c13001cc265400730ac3001cc0c9c0073031b001cc00e400af0011002bc323c00af0c4b002bc025400af031d002bc019400af02a7002bc306c00af08df002bc0c5400af0215002bc085c00af0aff002bc2a6c00af02e9002bc015c00b707cf002dc0c1400b709f7002dc27e400b70751002dc0b4c14310057802b8016e00b604668032c249c00cb08190032c205c00cb08150032c204c00cb044f0032c0ff400cb09170032c207c00cb084d0032c1fcc00cb07f70032c1fec00cb07ff0032c20cc00cb09230032c22e400cb03250032c26bc00cb0cb30032c109c00cb02370032c329c00cb09710515400e6102e003980d1800e6039e00398363800e610260039835d800e6102a00398322800e60a9200398220800e600ca003984f0800e6167e0039837d800e60dfe00398054800e613520b788012c06c4004b01c70012c01ac004b0025001cc00e41779001580e78005610260015835d80056102e0015836380056124e0015806980056038e001580d88005601b20015840a800560eae0015800280056002a00c9815c8032600d600c980648032e0abe00cb82e88032e182600cb835c8032e0d6e00cb81978032e182200cb80538032e092200cb820f8032e0e7600cb81548032e03aa00cb85208032e0486) (ReplayFast.packedGroup 0 0x730005001cc204c007306bb001cc205c0073))))
def a8 : List (Nat × Nat) := [(10,0x3880fe07e03e41e40f106002a014408503f81f40c004101800b0040011), (18,0x38814107f03f01f20f1070833015a0a803f81f40820300148080032011), (28,0xe203f81f80f907903c41c20c005682a014407f03e81d008203001600a4040011), (50,0x7102000fe07c83c81e20ec06602b414409804001fc0cc0640260104060018), (53,0x1c40bf05f01fc0fc07c83c41c20c903f81f4082020), (55,0x6870e205042000fe07e03e419807f03e817c09204101800a4032011), (83,0x7101800a802080c00520240100064028011), (93,0x3e41e20e106e033015009903f817c098028), (98,0xa083f81f80e006602000fe07d03b01d00cc06403000f807803b)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcb847a8032e196600cb84188032e058200cb81148032e13f200cb81698032e14ce00cb850d8032e041600cb82378032e109e0844805dc2f34017707f7005dc1fec017702df005dc1d5c01770825005dc201401770923005dc01bc01770bfb005dc286401770331005dc09040177023d005dc0b5c017702b7005dc268c01770841005dc0ca4017709ab005dc26c40acd006f817a801be062e006f814f801be0532006f847f82eea007b070b001ec0cbc007b06b9001ec2f34007b07f7001ec1fec007b07ff001ec0b7c007b0817001ec068c007b01cf001ec2054007b0757001ec204c007b06bb001ec249c007b0583001ec20cc007b000f001ec2b94007b0039001ec00f400df00ab0037c2fec00df0c350037c2cfc00df07e70037c0b6400df0b410037c0c7400df058b0037c2eec00df04830037c0a4c00df02af05334015e179a005783fb8015e0ff6005783ff8015e05be0057840b8015e0346005780e78015e10260057835d8015e0d8e005784938015e01a6005780e38015e03620057806d8015e102a005783ab8015e11820057840c8015e000a005786098015e132a005785618015e0b1e005784198015e06360057840f8015e12460057802b801be0816006f8153801be0176006f84f0801be167e006f837d801be0dfe006f8198801be0336006f8055801be1172006f851f801be17f6006f837b801be1966006f83a8801be18be006f84c9801be186a006f8169801be16ca006f8533801be1446006f81078134a00af01cf002bc204c00af06bb002bc205c00af06c7002bc249c00af00d3002bc06c400af01a3002bc2b0c00af031b002bc265400af0327002bc2f3400af07f7002bc1fec00af07ff002bc001400af0c13002bc20cc00af01c7002bc01ac00af0583002bc206400af075d002bc035c00af0815002bc1d5c00af0965002bc003c00af00cb002bc1ad400af02f1002bc1a5400af0691002bc01bc00af0755002bc120c00af0743002bc00e400af0bfb002bc015c019b0a750066c24840ec50039814f800e2019701cf0065c205c019706c70065c204c019706bb0065c205401970a930065c2b940197090b0065c04f4019700ab0065c028c167d006f83d0801be0ea2006f8007801be06e6006f84dd801be0a3e006f85e9801be1002006f83fe801be0ff2006f842b801be109a006f83f7801be1062006f85e6801be0fee006f83fd801be0ffe006f8419801be039e006f8409801be0d76006f840b801be0d8e006f8493801be01a6006f80d8801be0346006f8561801be1032006f83ae801be05be006f80e3801be01ae006f806a801be102a006f83ab801be1182006f8498801be10be006f862f801be0906006f8349801be0072006f802b801be147e006f8659801be0452006f84c9801be13ee006f811b801be05d2006f82b4801be1a9a0b4a802bc0b7c00af0817002bc068c00af01cf002bc26ec00af0927002bc205400af0331002bc0b6400af0b3f002bc1f9c00af0775002bc0c7400af058b002bc0a4c0fad0039818b800e6053200398532800e6007a0bba8012c204c004b06bb0012c205c004b06c70012c249c004b00d30012c06c4004b01c70012c01ac004b02df0012c068c004b01cf0012c0374004b00d50012c0364004b08150012c1d5c004b09bb0012c2064004b00050012c009400730bdb001cc00e400af06b9002bc1adc00af0707002bc0cbc00af00a7002bc207c00af080d002bc015c00df00110037c2d4400df0c1d0037c2ab400df069d0037c01cc00df00a90037c0a9c00df03230037c213c00df04150037c268c00df07e70037c106c00df08430037c0cf400df0a450037c0ca400df041d0037c04b400df08310037c1ed400df0aff0037c2a6c00df0c510037c007400df09d701f44015e0e12005781978015e0d6e0057835c8015e05be005783ab8015e00ae006f820c801be1822006f8153801be091e006f860e801be042e006f839a801be05ca0a14801cc2f3c007307f7001cc1fec007307ff001cc06c4007301c7001cc01ac007302df001cc073c007300dd001cc205c007306c7001cc205400730757001cc204c007306bb001cc249c0073032b001cc304c00730995001cc1714007305d3001cc20cc00730c8f001cc312c0073081f001cc248c00730095001cc22e40073006f001cc0c94007309b7001cc106c00730cb3001cc0cc4007302a7051f4009610260025835d80096102e0025836380096124e00258069800960362002580e38009600d60025816f800960346002580e78009601ba0025840a800960eae0025840c80096000a00258012800e6007200cb835b8032e065e00cb80648032e019600cd80088033616a200cd860e80336155a00cd81808033600e600cd805480336054e00cd819180336134600cd83f380336148a00cd819480336047a00cd859c80336136200cd8149810a2019707070065c207c0197080d0065c1c240197032f0065c1adc019706b90065c0b7c019708170065c068c019701cf0065c071c019700dd0065c0364019706c70065c2054019707570065c204c019706bb0065c249c0197032b0065c015c01970c110065c016c019702a70065c307401970bfb0065c2864019702e50065c0cc4019702430065c0c8c01970cb30065c268c019707e70065c29ec01970c890065c0c94019704730065c21ec15a1005b848b8016e07f6005b802d8032e109a00cb845c8032e0fe600cb84918032e0fee00cb84028032e104a07fa8064c205c019301a30064c073c019306c70064c204c019306bb0064c249c0193007b0064c2b1c1371005b840b8016e0346005b80e78016e038e005b80d88016e0d8e005b840a8016e0eae005b84938016e1032005b84098016e064a005b80c58016e135e005b86598016e193a005b82128016e148a005b82218016e046e005b81128016e04ae005b8120823a200af0bbd002bc0b7c00af0757002bc110400af0833002bc0a9c00af0923002bc2fec00af0a19002bc0b5c00af0323002bc0adc00af0ab3002bc01ec1081) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7fb0065c1ffc019702df0065c1d5c019708330065c102c019709230065c0a9c01970bfb0065c2864019703310065c09040197023d0065c0b5c019702b70065c268c019708410065c0ca4019709ab0065c26c40ad1003d8383800f6103e003d8406800f60e16003d8384800f6065e003d835c800f61032003d83ae800f617b2003d816f800f6039e003d8409800f60d76003d840b800f60d8e003d8493800f601a6003d80e3800f601ae003d806a800f601b2003d840a800f60eae003d84dd800f615b6003d801e8032e182200cb805d8032e001e00cb85728032e025a00cb84ef8032e0d1600cb80558032e15fe00cb854d8032e062e00cb859f8032e05d200cb833d8032e003a00cb850c8032e063a) (ReplayFast.packedGroup 2 0x19f03d30067c1034019f02930067c299c019f020b050d40336053e00cd814c80336054e00cd81fa80336122e00cd81e980336109a00cd842b803360ff200cd83fe80336100200cd840280336177600cd846e80336033600cd81f3803360fce00cd812c80336042600cd84ba8103201970bcd0065c1fdc0197))))
def a9 : List (Nat × Nat) := [(18,0x7101fc0fc07c83c81e20e106002a014408403f81f408203001600a4040011), (28,0xd6211807c83841b205401b8080032008), (30,0x1c407f03e41e40f107083301900c005682a014407f03e81d40820300140080032011), (43,0xe203f81f80f907903c41c20c005682a014408403f81f40e804101800a0040011), (45,0xeac1c40a084001fc0f907a03c81e20c8056828813007f03e81980c804d0240104060018), (55,0x1ac42300f907083640a803801b8080032014), (93,0x1cb82fc11807f03e41e80f107083201760b705682a010007f03e81900a804801f00ec0700370140080032014), (100,0x7102fc0c005401fc0fa06702080c0052024), (101,0xe5c17e07f03e41e80f107083301760b705682a010007f03e819009803e01d80dc050018), (102,0x17e07f03e41e40e106c82ec16e0a8051024810808003f81e80a803e01b80a0038018), (103,0x4001e20e106f036015009802700a0038018)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x117835d8045e124e0117840a8045e0572011780878045e167e011783f38045e1716011782ca8045e1a7a011781488045e16b2011781938045e0316011784788045e1172011784d5815aa021f07570087c0ccc021f03310087c02ac114d010785e68041e0fee010783fd8041e0ffe010784018041e1032010783ae8041e102e010780d18041e039e0107840a8041e0eae010784dd8041e124e010784b28041e10260107839a8041e0eaa010783a18041e020e010f859f8043e0fce010f82ca8043e0216010f85f98043e09aa010f85cd8043e02d60d3c8085c2f34021707f70085c1fec021707ff0085c200c02170bc90085c0a8c0217029d0085c34a4021708490085c080c021708dd0085c1354021702590085c254419a1010785e68041e0fee010783fd8041e0ffe010784018041e0332010780cd8041e116a0107869e8041e03160b58801dc204c007706bb001dc206400770817001dc20540077000f001dc2b9400770a9b001dc0bcc0077003b0083c02ac020f02eb0083c1354020f0b3f0083c0964020f01fb0083c0c74146500f98002803e6102600f9835d803e6102e00f98363803e6124e00f98069803e6002a00f98012803e601e200f98383803e6103e00f98385803e60e1200f98197803e60d6e00f9835c803e6039e00f980e3803e601c200f9806e803e601b600f9806c803e6102a00f983ab803e612ca00f98460803e6103200f98195803e6066600f98053803e6019200f9807c8041e1822010780838042e01fa010b815c8042e0212010b85208042e0662010b81208042e047a010b859f8042e1346010b81948042e0216010f84d78043e00e6010f86448043e1172010f84808043e1556010f80588043e135a010f84258043e0006010f80c48043e17c6010f80b582a02021708190085c2054021709b10085c10ac02170bbf0085c126c021707fb0085c2fcc021707ff0085c13bc021708030085c2e6c0217016b069e40426039e010980e38042601c2010984dd80426124e0109840b80426102a010984098042605420109814d804260552010983ba80426114a0109818c804260fe6010983fb804260ff6010983ff80426100601098451804261a7a010984258042603360109845c80426167e010984d180426135e010984808042606520109821580426060201048083c205c020f01a30083c073c020f08130083c1aec020f06c70083c249c020f00d30083c071c020f01b10083c0374020f00d50083c2054020f032b0083c0044020f0b510083c04b4020f03010083c1a74020f00730083c02a4020f00790083c2bfc020f0a9b0083c268c020f07e70083c19ec020f001d0083c0ca4020f0ca30083c2d64020f01050083c0e64020f08650083c21d4020f08dd05694041610320105840a8041604ae09b0807ec1d7401fb080d007ec111401fb0bbd007ec12cc01fb0803007ec1cd401fb08a3007ec1d5401fb084b007ec1d0c01fb08b9007ec210401fb09af007ec17c401fb0257007ec25c401fb022104d8403e6039e00f980e3803e6036200f9806e803e6102a00f983ab803e6124e00f9840c803e6102e00f98409803e6065600f98065803e6089a00f9845e803e60bee00f98192803e6046e00f98112803e604ae00f98659803e601f200fd8321803f6055200fd8520803f6066200fd8120803f6134600fd8194826c201f30815007cc206401f30257007cc2f4401f30813007cc1aec01f30b51007cc025401f30301007cc34d401f308e9032b403c6039e00f180d8803c6102e00f18363803c6137600f1840c803c6102a00f18176803c6182600f184ca803c60b1a00f1832c803c60ba200f18193803c6103e00f183ae803c6007a00f18321803c6019600f182fb803c6046e00f18112803c604ae00f18653803c612e200f18445803c6145a00f18484803c613f200f18148803c6043e00f18394803c618ea07c28065c1634019708170065c068c019701cf0065c071c019701b10065c037c019700dd0065c1b1c019708130065c1aec019709270065c2054019709af0065c01cc01970c3f0065c26a4117900c583ae80316046e00c58112827d2007b01cf001ec06c4007b0817001ec304c007b0bd1001ec228c007b084b001ec2064007b075d001ec1b1c007b0995001ec0c9c007b00dd001ec204c007b06bb001ec249c007b0815001ec323c007b0c4b001ec22e4007b00c5001ec26bc007b00a9001ec17dc007b0b51001ec08dc007b0225001ec0bfc13e90025840b800960346002580e78009610260025835d800960d8e002584938009601a6002580e38009603620025806c80096102a002583ab8009613760025840c80096000a0025803580096004a003d801e8032e0ab600cb82ae8032e06da00cb85dc8032e0a3200cb86098032e109a00cb835c8032e065e00cb83858032e0fde00cb86088032e106200cb823e8032e00ae00cb82028032e019a00cb810b8032e0e6a00cb85fd8032e04860988802bc04b400af0813002bc1aec00af0817002bc1b1c00af0927002bc034c00af00d7002bc035400af0adb002bc003c00af0aff002bc2a6c00af067b002bc007411e9003d8409800f60d76003d840b800f60d8e003d8493800f601a6003d80d8800f6038e003d8035800f605be003d80d1800f6039e003d8070800f601ba003d806c800f6102a003d83ab800f61376003d840c800f6000a003d802b800f60d72003d8383800f6065e003d8384800f60e16003d840f800f6101a003d801e8032e019600f18608803c6019a00f185fd803c6143200f18198803c6048200f1811e803c605ae00f1816c803c6056e00f18659803c6167e00f184d1803c60fce00f18192803c6063a00f18194803c6019e00f18078803e6124600f98420803e6121a00f984d5803e60dc600f984d8803e6192e00f9823f803e6177600f98149803e6055e0a668078c2f3401e307f70078c1fec01e307ff0078c201401e308470078c200401e302930078c1ff401e30a1b0078c1fe401e302170078c215c01e3046f0078c21341231) (ReplayFast.packedGroup 3 0xf9820f803e6092200f983ff803e6100600f98451803e6109600f9845c803e6031600f984d7803e616b200f982d4803e61a7a00f9812b803e611ba00f9867d803e603f600f9863a8334200770005001dc204c007706bb001dc205c007706c7001dc249c007700d3001dc005400770025001dc03c400770707001dc207c0077070b001dc1c240077032f001dc1ae4007701c7001dc06c4007700db001dc035c007700d5001dc0364007700f9001dc163400770c11001dc121400770107001dc103c00770117001dc16140077012d001d4045e081e011785e68045e0fee011783fd8045e0ffe011784018045e1146011784258045e0e16011783848045e0d720117840b8045e0346011780e78045e1026))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x15835d80056102e0015836380056124e0015806980056038e001580d88005601b2001584dd8005610320015840a80056000a001580e78005603460015800a80096004a003b8078800ee0d72003b835b800ee0e0e003b8384800ee0e16003b840f800ee007600f985e7803e60abe00f982e8803e60fee00f98053803e6019200f98608803e60ff6) (ReplayFast.packedGroup 0 0x561026))))
def a10 : List (Nat × Nat) := [(10,0x1c407f03f01f20f207883001500a203f81f40c004101800b0040011), (30,0xeac1c40a083f81f80f1070033015a07f03e81d00c004902080c0052011), (43,0x15503880c002681240820300100064028011), (98,0x1e20ec05d82bc15a0a4), (101,0x1c40a083f81c00cc05401fc0fa060026010406002f), (126,0xeac0fe07a03c81e20e006402ec1700b705902b414408003f81980c8060024010407c03b01b80c0038018), (130,0x7101e20ee05782b414c02e), (131,0xe205f82f811e07f03e41e80f207002b41500a204e826410807f03e81900c00540268104050020), (132,0x3ab07102820fe07c83c81e20e006c832415a07f03e81980c806002a0104060018), (133,0x5f81fc0f907903801b20cf05d82dc1500a204e826412408404001fc0f406002a00f806e028), (135,0x4601f20e805b82600ee07501c00dc040019)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16b8243805ae05ca016b801082bfa027b0377009ec26ec027b0523009ec203c027b0cb7009ec248c027b0805009ec2004027b07fd009ec1fe4027b0857009ec2134027b07ef009ec20c4027b0bcd009ec1fdc027b07fb009ec0b7c027b0815009ec1d5c027b013d00b5c057c02d7082500b5c0ae402d702a5050c4057e1026015f835d8057e102e015f83638057e124e015f80698057e01aa015f80968057e001e015f807c8057e15fe015f854d8057e10b6015f81748057e05d60168809ec0ddc027b09bb009ec148c027b080f009ec32dc027b0923009ec2014027b0801009ec1ff4027b07f9009ec215c027b084d009ec1fbc027b0831009ec2f34027b07f7009ec1fec027b0819009ec1d74027b02df009ec204c027b06bb009ec205c027b06c7009ec249c027b00d3009ec0354027b0815009ec1d5c027b0751009ec1e7c027b0133009ec15b4027b00f9009ec2094027b02b9009ec0a5c027b02a5009ec28fc027b0b39009ec2bc4027b02d7009ec2234027b02cf009ec1e34027b0597009ec08a4027b0033009ec049c027b09f7009ec0ba4152900f98409803e60d7600f9840b803e60d8e00f98493803e601a600f9806a803e6025a00f98007803e600ae00f9854d803e60d260d4c8012c2064004b075d0012c0b7c004b08150012c1d5c004b09bb0012c2594004b08130012c0bb4004b00f90012c045c004b013d0012c0ae4004b02970012c0a94004b0a3f0012c2ce4004b0af10012c2864004b023d0012c0b5c004b02d90012c0b3c004b07510012c1e7c004b07a10012c009402bf078d00afc1dd402bf022900afc1e5402bf09f700afc095402bf020300afc081c1209013d840c804f60eba013d816f804f61026013d835d804f6102e013d8363804f6124e013d8069804f601ba013d806a804f6102a013d83ab804f61376013d84b2804f602be013d809e805ae0022016b8096805ae15fe016b854d805ae05d2016b800e805ae05d6016b80b4805ae0296016b8153805ae1432016b8191805ae1966016b8556805ae0582016b8114805ae05fe09f680b4c206402d3075d00b4c205402d3023700b4c089402d3025700b4c242402d309f900b4c0b1412e1013d816f804f60eae013d8223804f6054e013d85fd804f61432013d8120804f6047a013d815b804f6027a01698184805a612e209b0809ec0b7c027b0447009ec0a9c027b0a19009ec0adc027b0323009ec1d74027b00df009ec0374027b013d00b4c17cc02d3073900b4c322402d302ff03aa4057e101e015f865b8057e1246015f84028057e1002015f83fe8057e0ff2015f83fa8057e1026015f835d8057e102e015f83638057e124e015f80698057e01be015f806a8057e1376015f840c8057e0ea2015f83a98057e0f3e015f83d08057e0266015f809e8057e0022015f80968057e15fe015f854d8057e05d2015f80108057e003a015f80a58057e16ea015f823c8057e06b6015f824e8057e109e015f86a68057e108a083080a5c203c02970cb700a5c248c0297080500a5c2004029707fd00a5c1fe4029707f500a5c10040297034f00a5c10b40297084f00a5c3534029708430418400960ea2002583cf800960266002583d0800960ea60025808b8009601f20025840780096196e0025849180096100a00258400800960ffa002583fc800960fea00258409800960d760025840b800960d8e002584938009601a60025806f8009601aa002584dd80096103200258176800960e1a0025817080096004a014b809e8052e0022014b80968052e15fe014b854d8052e05d2014b80108052e028e014b852d8052e140e014b85ba8052e08f2014b81ad8052e093a014b84278052e1a9a014b8422820c2028f092103b2400960ea2002583cf8009602660025816f8009610260025815c80096052e002580128051e1672014782168051e111a0147864281152027b02df009ec111c027b05f3009ec0a9c027b0c85009ec192c027b0293009ec25ec027b088d009ec2ce4027b0c1b009ec1f4c027b0cb3009ec1df4027b077b009ec0b04027b02290526404ce10320133840a804ce046e01338112804ce04ae013384b8804ce132601338516804ce0442078c8091c037c024700dd0091c205c024708130091c048c02670c4705df4048e0de6012383788048e10320123840a8048e046e012381128048e04ae012384b88048e1326012385168048e0442083e808bc2064022f075d008bc0b7c022f0813008bc1aec022f0817008bc1b1c022f0927008bc034c022f00dd008bc035c022f0815008bc1d5c022f09bb008bc2594022f02ed008bc0bd4022f0b9d008bc0034022f0be9008bc0c5c022f0323008bc2864022f0a3f008bc1e7c022f07a1008bc08f4022f02d7008bc0b64022f078d008bc1dd4022f0229008bc0b74022f0255008bc080c022f0205008bc1dfc022f0781008bc284c11bd00f9816f803e6101e00f9865b803e6124600f98409803e60d7600f9840b803e60d8e00f98493803e601a600f9806e803e6102a00f983ab803e6137600f985e8803e6079200f982a8803e60cbe00f98419803e60ffe00f983fd803e60fee00f983f9803e6109a00f983f7803e6106200f9801d803e608a200f98153803e601e200f985de803e6191e00f98625803e6187600f98192803e6196600f9850c803e6147e00f983cf803e605ae078c8078c0b7c01e300df0078c037401e302b90078c0a5c01e30a190078c2ce401e3079f0078c25c401e30c7f05df400ee0fee003b83f9800ee1032003b83ae800ee01ba003b806b800ee102a003b83ab800ee1026003b835d800ee1376003b84b2800ee18ee003b85ce800ee001a003b85f4800ee062e003b8191800ee1432003b851f800ee0ea2003b83cf800ee0f42003b811e800ee05ae003b816c800ee0f1a003b83ba800ee0582003b8114800ee05ba003b8062800ee04aa003b85df800ee137a003b8102830a2004b07370012c0a9c004b02df0012c2054004b07570012c204c004b02b90012c0754004b0a3f0012c090c14f1) (ReplayFast.packedGroup 3 0x1778069805de01aa017783aa805de13ee0177839a805de05d201778243805de1696017785f8835320017012d0005c04f4001704110005c0ddc001709bb0005c148c0017080f0005c32dc001709230005c2014001708010005c1ff4001707f90005c215c0017084d0005c1fbc001708310005c20640017075d0005c0b7c001708130005c1aec001708170005c1b1c001709270005c034c001700d50005c1d44001707530005c1e7c001701330005c15b40017016b0005c32cc001702c10005c08a4001709f70005c0ba400170b4b0005c2bfc0017000b06a6405ae054e016b840b805ae0d8e016b840a805ae0eae016b8409805ae0d76016b8493805ae147e016b8690805ae0486016b810b805ae143e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb83638002e102a000b83ab8002e1026000b835d8002e124e000b84b28002e025a000b8005805de17f60177850c805de04820177811e805de04860177815b805de196601778160805de0452017780bb805e610b6017984b8826c202ef00d300bbc035402ef017700bcc1d3c02f3098900bcc287c02f3021500bcc0b9402f304d700bcc00bc1535) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xb84078002e196e000b84918002e100a000b84008002e0ffa000b83fc8002e10ae000b84268002e0fde000b84188002e179a000b840c8002e0eba000b816f8002e102e) (ReplayFast.packedGroup 0 0xb809e8002e0822000b81538002e06ee000b84dd8002e0a46))))))
def a11 : List (Nat × Nat) := [(5,0x3880fc07c83c81e20e106002b41500a203e013409204101800a0040011), (18,0x3880fc07c83c81e20e1066030015a0a805101fc0f804101800a4040011), (29,0x31a071028210007c83c81e20ad05402880820300148080032011), (120,0x31a15502820f907903c41c20d806483001700ad05100f807603801b80c0052011), (124,0x15503880c002681240820300178080032011), (139,0x7101f20f207883841800ad05402880820300148080032011), (145,0xe8071531a155038814107903c41c80ad05202880ca03e01c00c0052011), (153,0xe203c81e20e405782b41480a2), (158,0x3880fc07c83c81e20e106002b41500a203e01340820300140080032011), (163,0x3880e406a03301900c5), (165,0x1f80ae051026012407c00c004401e004), (175,0x31b17e4aa81c407903c41800ad05101340920410180080032011), (180,0xe203c81e20af056828811c08c), (181,0x38810007e03e41d00e106002a013209403e014009a04101800a0040011)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3b8258800ee0a0a003b8220800ee054e0bf28005c205c001706c70005c2054001707570005c204c001706bb0005c26ec001709270005c2594001708190005c0014001700d30005c03540017000b001dc0c0c007702bb001dc318400770015001dc2f3c007707f7001dc1fec0077003b0091c203c024705d50091c17740247052d0091c0e24024705ab0091c32dc024702df0091c248c024708050091c2004024707fd0091c1fe4024708590091c2134024707ef0091c20c402470123009ec2094027b02a5009ec2cec027b0a3f009ec1d34027b0751009ec1e7c027b07a1009ec0904027b023d009ec0b5c027b02d9009ec2d5c027b078d009ec1dd4027b08ab009ec0b74027b0207009ec08bc04a9012384098048e0d760123840b8048e0d8e012384938048e01a60123806a8048e01f2012382108048e054e012386908048e042a0123810b8048e09ca012382498048e005e0123801082d2a007709bb001dc0054007702bb001dc035400770819001dc205400770c61001dc071c007701b1001dc04f40077006b001dc048c0075013d80e7804f6179e013d83fb804f60ff6013d83ff804f61006013d8451804f6124e013d840b804f6102a013d8409804f61096013d82ed804f60ba2013d82d4804f6103e013d8609804f61356013d84d7804f60e1208b88091c205c024701a30091c073c024709bb0091c005402470bcf0091c1fdc024707fb0091c1ffc024708030091c2f6c024702bb0091c0354024708190091c205402470c610091c071c024701b10091c035c024700d90091c1b1c024707570091c204c024706bb0091c249c024702df0091c048c027b0c13009ec1ae4027b0707009ec0cbc027b0709009ec1c2c027b0c11009ec207c027b0a19009ec2914027b0317009ec0a7c027b02a7009ec1f44027b0331009ec2cfc027b07e7009ec0c74027b000f009ec245c027b03f7009ec1054027b03d5009ec1074027b09ab009ec26bc027b02ab009ec0a4c027b08b9009ec29a4027b0b95009ec084c10a1000f800782a4a024702df0091c073c024709bb0091c005402470bcf0091c1fdc024707fb0091c1ffc024701c70091c06c4024708170091c1b1c024708150091c1d5c024709270091c204c024705d30091c20cc024705a70091c207c024709230091c26ac024709af0091c327c024708b90091c173c024707090091c0a4c024700830091c2654024703270497400ee039e003b85e7800ee0fee003b83fd800ee124e003b840b800ee102a003b8409800ee0b8a003b82e4800ee104a003b82d2800ee1826003b840f800ee100a003b84d5800ee135e003b8384800ee11720922800ac0aec002b0815000ac1d5c002b0819000ac204c002b0b19000ac1cf4002b023b000ac264c002b0a55000ac27fc002b078d000ac0904002b079f000ac0b14002b0a53000ac308c002b0c91000ac1c5c1661000b84098002e0d76000b840b8002e0d8e000b84938002e01a6000b840a8002e0eae000b84dd8002e1032000b80028002e002a000b84078002e196e000b8005800ee0cb6003b82aa800ee079a003b82cd800ee0bba003b8425800ee1146003b8401800ee0ffe003b83fd800ee0fee003b83f9800ee109a003b83f7800ee1062003b809e800ee0ca2003b815c800ee0246003b80b5800ee0612003b812b800ee00760177822c805de05520177850c805de148201778120805de136201778166805de194e0970801dc205400770819001dc095c00770309001dc0374007700d7001dc1d5c00770813001dc2e740077003b00bbc0c5c02ef0a4100bbc090402ef09b100bbc0b3402ef0ca704b8405ae0572016b8407805ae196e016b8425805ae1146016b82cd805ae038e016b806f805ae01ba016b8409805ae0d76016b8493805ae102e016b82fe805ae190e016b8623805ae1796016b8640805ae05220c7e8091c0ae4024703cd0091c26ec024705550091c203c02470cb70091c212c024708a30091c200c024707ff0091c1fec024707f70091c1fcc0247084d0091c1fbc024708310091c199c024708230091c166c02470bdd0091c071c024700df0091c0374024708130091c1aec024709270091c205c024707510091c1e7c0247012300b5c04cc02d705fd00b5c320402d70c8700b5c31fc02d7029105e5404f6079a013d84dd804f60aaa013d8407804f6196e013d8425804f61146013d8401804f60ffe013d83fd804f60fee013d83f9804f6109a013d83f7804f61062013d8409804f60d76013d840b804f60d8e013d8493804f601a6013d806a804f60022013d8096804f615fe013d854d804f605d2013d800e804f605d6013d86a6804f602d205fc8005c203c00170cb70005c248c001708050005c2054001707570005c26ec001709650005c2064001708130005c0bb4001702df0005c002c027b05d5009ec2f3c027b07f7009ec1fec027b0025009ec2094027b02b9009ec0a5c027b02a5009ec2bc4027b0a3f009ec2864027b0a4b009ec08d4027b023d009ec0b5c027b02d9009ec1d34027b079f009ec1e84027b07c1009ec315c027b078d009ec1dd4027b0233009ec1e44027b0255009ec1dfc027b07810533400960712002584dd800960a5a0025840780096196e0025849180096100a00258400800960ffa002583fc8009610b200258426800960fde00258418800960ac200258409800960d760025840b800960d8e002584938009601a6002580708009601ba0025806b8009601aa0025840c80096102a0025800880096025a0025857f8009615360025833d8009600420025800e8009605d60025847a800960926002586a68009613ae002585f7800960b56002586148009618ee0025812b8009603f60025866881082001702df0005c203c00170cb70005c248c001708050005c2054001707570005c009400170bcd0005c1644001707f70005c1fec0017013d0005c1044001702a70005c002c02d7082500b5c0ae402d7029700b5c286402d70b3900b5c1d4c02d7079f00b5c223402d7016b00bbc049c0b2d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xa580368029605fa00a5840b802960d8e00a58409802960d7600a5849380296102a00a584d580296135e00a58052804f6054e013d8690804f60646013d8091804f60906013d85f98134a02470073063d40296081600a58227830b200b70499002dc13b400b70427002dc0a9c17e5003b816f800ee1026003b840b800ee039e003b85aa800ee038e003b80d8800ee102a003b83ab800ee1376003b801d8016e1826005b835b8016e0e0e005b81978016e0e12005b840f8016e00b600a581538029617f600a580528048e06620123811e8048e04860123859f8048e13120123850e8048e063a0123839a8048e13020464802dc204c00b70817002dc073c00b70b55002dc071c00b70409002dc032400b5) (ReplayFast.packedGroup 2 0x196039e0065840b801960d8e0065840a801960eae00658409801960d7600658205801960022006586478019618960065860e8019600ca016b819382652027b02a7009ec1f44027b03ed009ec0f74027b02ab009ec080c027b02b1009ec230c027b0c75050440296039e00a580318029600d2))))
def a12 : List (Nat × Nat) := [(5,0x7101fc0fc07c83c81e20c005101fc0c004101800b0040011), (7,0x8c01600920380100064028011), (10,0x1c407c83c81e20cc05682a4144092), (18,0x3880fc06002b01500a203e013409204101800b0040011), (29,0x3880fe07e03e41e40f107083301900c005682a01440a003f81f40900410180078038018), (45,0x1f20e106602dc15c04c0170078038018), (50,0x7102f812808003f81f80f907903c41b00cc05682a014409803f81f409804902080c0030011), (82,0x1c40bf05f025010007f03f01f20e106602a00fe07d038013009204101800bc042011), (145,0x9401a009203701800bc052011), (158,0x7c83c81c20d906602f81780bb05782881400920260078038018)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f100bcc07ec02f3025500bcc2fac02f3079500bcc264c02f3090900bcc1d0418e9016b816f805ae102a016b83ab805ae1032016b8409805ae02d601798690805e6019601798191805e602f2017d80bd805f6090e017d85f98135a02f7012300bdc02741909017980bc805ee08d6017b8288805ee0e6a017b8149805ee1312017b85f6805ee1446017b80f8805ee055e077480bcc096402f301eb00bcc2fcc02f3098900bcc287402f304bf00bcc1cdc02f302b304c0405de0976017785f98143202d702df00b5c203c02d7045d00b5c104402d7091700b5c100402d703f100b5c10b402d7082300b5c213402d707f300b5c1fdc02d707fb00b5c1ffc02d7080300b5c228c02d7010900b5c027402d70c8500b5c115402d7029300b5c0acc1435010983ab80426191e0109862580426024601098492804260646010981928042614320109851f804260f3e0109816b81e320197049d0065c2fcc09e1005b814f8016e054e005b83e88016e07c6005b81f88016e17da005b81558016e0406005b81588016e04b2005b839d8016e1412005b84758016e0f4e005b84ba8016e0e4a005b863a8016e0e520a6c801ec111c007b0509001ec12d4007b02a705f9400ee00c6003b8034800ee00da003b840a800ee0eae003b8493800ee1032003b840b800ee1026003b8002800ee039e003b85aa800ee0362003b80e3800ee0076003d801e8016e00b600cb815c8032e0196010981848042604ae010980858042618260109835b804260e0e01098197804260e120109838580426103e01098084805ae1482016b8198805ae0482016b84d1805ae065209b08084c204c021308170084c073c02130b550084c071c021302a90084c042402d700c902074042e089a010b825c8042e0a16010b815482fca019708130065c205c019701cf0065c2d54019701b10065c20540197032b0065c0ccc01970cf50065c019401970c130065c1adc019707070065c0cbc019707090065c1c2c0197081f0065c032c021704850085c103c021702a905f94032e057200cb84098032e102e00cb80e78032e16aa00cb80e38032e01c200cb806e8032e102a00cb83ab8032e0d7600cb84938032e118200cb81958032e066600cb80648032e021200cb807e8032e148200cb86448032e00e600cb81988032e135a00cb85558032e167e00cb80588032e031200cb80018032e12020a80801ec071c007b01b1001ec0374007b01cf001ec2064007b075d001ec2054007b0757001ec204c007b06bb001ec26ec007b0927001ec2594007b0817001ec032c007b0257001ec033c007b003d0085c304c021706b70085c0cbc02170b510085c1214021704d50085c103c021707350085c07ec021707550085c334402170741063a400f601ba003d8409800f60d76003d82c6800f60cb2003d85a8800f6103e003d835b800f2019701b10065c0374019701cf0065c204c019706bb0065c205c019708150065c019401970c130065c1adc0197032f0065c1c240197070b0065c032c021700fd0085c04f4021704850085c135402170bf30207403f6085600fd824d803f617e604ee8065c071c019701b10065c0374019708170065c068c019701cf0065c1b1c019708150065c1d5c019708130065c1aec019709bb0065c249c019709650065c2064019700cb007ec26ac01fb09af007ec327c01fb013d007ec322c01fb08b5007ec121401fb04d5007ec103c01fb010b007ec0adc01fb02c5007ec1d1401fb0a53007ec07ac01fb071703f24032e179200cb83ae8032e0eae00cb82b58032e085600cb824d8032e09de00cb85a88032e054600cb839a8032e04b200cb80fd8032e015200cb841a8032e0eaa00cb86688032e0fce00cb85c98032e0e8209508032c032c0bed005b84098016e102e005b80e78016e16aa005b80e38016e0362005b84938016e12ca005b840c8016e102a005b83218016e0b0a005b83278016e1826005b840f8016e0d6e005b81978016e0e12005b8064803f200770813001dc205c007701cf001dc2d54007701c7001dc06c4007702fd001dc1b1c00770815001dc1d5c00770927001dc0b7c0077003b002dc0ae400b70297002dc0a9400b70c79002dc0c6c1445003b816f800ee1026003b840b800ee039e003b85aa800ee038e003b80d8800ee01ba003b80d1800ee00c6003b8034800ee00da003b817e800ee102a003b83ab800ee0d76003b84dd800ee124e003b840c800ee000a003b801d8016e00b600658609801960d6e0065838380196065e00658384801960e160065840f8019600ca016b8184805ae04ae016b8067805ae16a2016b80b5805de1432017785fd805de056e01778120805de12e209b080b5c1d7402d702a700b5c033402d703d300b5c0f9c02d701df05b84033e04ae00cf81848033e060200cf80548033e136200cf81948268a00cb02df0032c205c00cb01a30032c073c00cb00630032c01a400cb006d0032c0bf400cb08150032c1d5c00cb08130032c1aec00cb09270032c206400cb02ed0032c0194019f0a190067c2fec019f02b70067c32cc019f03310067c090c019f03250067c2cfc019f07e70067c0c74019f0a1b0067c0a4c019f02d30067c325c019f09930067c04f4019f074f0067c2624019d006580e78019610260065835d801961376006584938019610320065840b80196102a0065814f80196054e006583e880196122e00658032805ae1356016b84d7805ae1172016b8491805ae100a016b8400805ae0ffa016b83fc805ae027a016b81fa805ae10ae084c809ec01cc16a1006583ae8019607ae006581f58019617da006581558019604060065812c8019612b60065839d8019611d6006583d3801961412006584ba8019603b6006580f9829b200b702df002dc206400b7075d002dc018c00b70069002dc01b400b702fd002dc205400b70757002dc26ec00b70813002dc0cac00b700a5002dc016c00cb02570032c04f400cb006500b5c348402d702b700b5c04cc02d7097100b5c1d4402d7010500b5c090417f5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2a705f9400ee00c6003b8034800ee00da003b817e800ee1026003b835d800ee1376003b8493800ee1032003b840a800ee0eba003b801d805ae02d60179822c805e6098601798289805e60e6a017980fd805e604b2017980f5805e617e601798539805e60f4e017983bc834a202d7081900b5c1d7402d7081500b5c1d5c02d702ed00b5c0b7c02d7005b00b5c05e402d7016b00bec00f402fb02b900bec0a5c02fb0a1900bec348402fb0a1b00bec1e8402fb095b01f8405e605be0179840a805e60eae017984b2805e6103201798409805e606120179812b805e602f2017d8690805f6056e017d8099805f612e2017d83a8805f6020a017d812082fea02f3022500bcc08dc02f3075d00bcc0f8c02f3) (ReplayFast.packedGroup 2 0xbec101402fb041b00bec304c02fb032f00bec307402fb0a1900bec004402fb02b9020c405e6054e017983e8805e607aa017981f4805e6055601798101805e60562017983af805e604b201798461805e611d601798504805e60e5209f080b5c123c02d704df00b5c106402d7))))
def a13 : List (Nat × Nat) := [(29,0xe203f81f80f907903c41800ad05402880fe06002080c0042011), (30,0x1f80f9070832016e07c0240078038018), (45,0x7e03e41e40e106c82f01760b7051028012409003e0078038018), (50,0x1c40a083f81c00cc05702a00fe07d0300130082030), (101,0xfc06c02dc15c09903e00b803c01c), (103,0x2fc0fe07882ec16e0af05682000fe07d01f00ec06e027), (126,0xe006c02dc15c0600170078038018), (132,0x3a01bb425010007c83c81b00b7051012407003701800bc052011), (133,0x1f20e0066032416e0600260078038018), (158,0x94012407003701800bc052024), (181,0x1f20e106402dc1580480160078038018), (187,0xfc06c033016e09903e013003c01c), (188,0x3e41e40e106c83301760b705602801240900160078038018), (189,0xfe068027812407c03701800bc052011), (190,0x17c09404001f80f907883601980b805602a013008003f81f407603801800b0030011)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3b83fe800ee0ff2003b801d805fe0056017f85e6805fe10ae017f83fb805fe0156017f83fd805fe0ffe017f8401805fe02fe01ad8419806b6062e01ad8097806b602a601ad857e806b602ce01ad80b0806b6185201ad85cc806b617e601ad84e5806b6109a09168015c249c005701d10015c204c005708170015c1b1c00570ae70015c06c4005701c70015c2e94005701a30015c2734005701870015c0604005700710015c26ec005708150015c00ac035b012f00d6c054c035b0c1300d6c05f4035b0bf700d6c269c035b0afd00d6c1adc035b070900d6c0c5c035b018b00d6c207c035b016700d6c0584035b00c900d6c22e4035b0b9900d6c200c035b07ff00d6c1fec035b07f700d6c1fcc035b07f100d6c30a4035b00ab00d6c2fcc035b091700d6c210c035b0b7b0426402ae0fe200ab848c802ae108a00ab85bd82132005701d10015c204c005708170015c1b1c00570ae70015c071c005709270015c068c005709cd0015c06c400570ba50015c0604005700dd0015c036c005700d50015c01c4005706bb0015c26ec005708190015c205400570bd10015c20cc005707ff0015c1fec005707f70015c1fcc005700550015c0624005701ab0015c2fcc00570c290015c059c00570c430015c2cfc00570bf50015c2e64005700ab0015c02a4005709cb0015c1ecc00570aa10015c266c0057068d0015c014c0057002b043a406ae0ffe01ab83fd806ae0fee01ab83f9806ae062e01ab8154806ae1a5201ab85de806ae040601ab8098806ae132e01ab8008806ae185201ab854d806ae04b201ab8175833420313091700c4c0ff410990055848c8015608ea084c801dc074400770813001dc071c00770927001dc205c007701a3001dc2734007706c7001dc06c400770ba5001dc037c007700d9001dc01c4007709bb001dc2064007702f9001dc055c00770c05001dc23dc007707dd001dc2fdc007702e9001dc004c00770021001dc02cc00770055001dc0c9c00770833001dc00ec031307ff00c4c0b8c03130ad900c4c1fec0313091b00c4c08dc177d01698409805a6102e01698363805a615ce016980e3805a60362016980c0805a601ba0169806b805a603a20169818f805a6124e01698002805a60666016980c2805a602760169809f805a6026a016980c4805a6101e0169865b805a602d201ab85e6806ae0b2201ab83fb806ae025e01ab83fd806ae0ffe01ab8401806ae173201ab80a0806ae02c2091280b4c0bd402d3081300b4c205c02d306c700b4c2b9c02d301c700b4c038402d300df00b4c037402d300d700b4c035402d301d100b4c01c402d306bb00b4c249c02d308c100b4c205402d3032b00b4c0bb402d30c7700b4c003402d30be900b4c34e402d309c700b4c200c02d30bd100b4c1ffc02d3012f00b4c1fec02d3093900b4c2a6c02d302e900b4c19ec02d3001d00b4c0bac02d30bef00b4c05a403570bbf00d5c01cc03570c3f00d5c30e403570b0100d5c22b4035709ad00d5c1a6c0357068b043540666101e0199865b8066612320199823c80666090e01998426806661a72019983f9806661006019983fb806660ffe07fa80c4c204c0313081700c4c1b1c03130ae700c4c035c031300dd00c4c0604031301b100c4c071c0313018500c4c04d40313013f00c4c04ec031302f500c4c07440313007100c4c20540313075700c4c1aec0313092700c4c05c403130bcd00c4c1fdc031307fb00c4c1ffc0313080300c4c061c0313080500c4c20cc0313080100c4c20940313012f00c4c054c03130c1300c4c1ff4031302b900c4c305c03130bf700c4c269c0313070900c4c043c03130c2700c4c211c0313032700c4c26dc0313081f00c4c0a44031308b900c4c23c4031309ab042d4061e102e018784098061e1a960187861a8061e033209c680b8c205c02e301a300b8c204c02e306c700b8c2b9c02e301c700b8c06c402e300dd00b8c035c02e301d100b8c01c402e306bb00b8c205402e30c7700b8c2cfc02e3017100c3c2b0c030f06b900c3c1adc014d018580e88061600e20185840b806160d8e0185849380616173a018585e6806160fee018583fd806160ffe018584018061602fe01858407806160b220185865b80616025e0185855d80616156a018580b08061602c6018580a682e6202ff081700bfc204c02ff01a300bfc2e9402ff09cd00bfc05f402ff083300bfc352c02ff0c3500bfc0664138d017d8097805f602a60ab4801dc304400770157001dc2b5c007707dd001dc2f44007709a7001dc00640077068d001dc2e64007709cb043a4002e1376000b840c8002e102a000b80028002e05da000b8005800ee05fa003b8036800ee00d2003b8031800ee0076017d815d805f6002a017d80b5805f6083e017d8248805f609c6017d83af805f60e6a017d812c805f603d6017d85f9805f603f6017d8694805f60f4e017d83bc829ca02d7081500b5c1d5c02d7081900b5c0b7c02d7017900b5c348402d70a1900b5c28fc02d703d500b5c1d4c02d707a100b5c0b6402d70bed03ba400ee0016003b8031800ee00d2003b8036800ee05fa003b84dd800ee1032003b840a800ee000a003b801d805ae02d6017d820f805f60922017d8271805f60ebe017d839a805f604b2017d80f5805f617e6017d80fd805f61a52017d83d3805f60ef20a7280b5c018c02d7006900b5c01b402d702fd00b5c26ec02d7081900b5c205402d702ed00b5c05e402d7016b00bec108402fb049300bec2fcc09c9016b8176805ae102a016b840c805ae1376016b817e805ae00da016b8034805ae00c6016b80bc805ae05be016b83ab805ae1026016b835d805ae102e016b80e7805ae16aa016b806e805ae0362016b80be805ae1a42016b8191805ae0572016b80b5805fe02fe0185812b8061603060185827080616099e018586098061600220c1c80c1c07ac0307098900c1c28740307073700c1c1ce40307095b04c0405fe102a017f8409805fe02fe018385f98060e099e018380918136a02ff047d00bfc048c0915) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1b385e8806ce101e01b3865b806ce124601b38409806ce102e01b38363806ce15ce01b380e3806ce030201b3806f806ce01b601b3806c806ce03a201b38038806ce0d7601b38493806ce103201b380bf806ce173201b380b1806ce033601b384e6806ce12f201b3855d806ce016e01b3805a806ce065201b38095806ce169a01b385d8806ce035a01b382fc806ce046e01b38112806ce035e01b385cd81432035f081900d7c2054035f025900d7c079c121101ad86a6824d202ff016100bfc0514156d003b8409800ee102e003b8363800ee15ce003b80e3800ee0362003b80c0800ee03a2003b8038800ee1376003b8493800ee102a003b80d1800ee174a003b84e6800ee030e003b8402800ee1002) (ReplayFast.packedGroup 2 0x51617a20145840780516196e0145840980516102e014583638051615ce014580708051603a20145835d80516124e014580d9805161732014580b180516133a014580cd8051612f2014581808051600e60145819480516020a05f88054c0be4015301450054c271c015309c90054c0144015300a900dac1ad4036b0a9700dac004c1a75))))
def a14 : List (Nat × Nat) := [(5,0x3880fe07e03e41e40f106002880fe06002080c0058011), (21,0x1c407e03e41e40cc06002a014407f03e81840820300148070030011), (29,0x1c407e03e41e40f1066030015a0a805101fc0fa06102080c0030011), (42,0xba00cc051027009801c), (84,0x2aa05f825011c05b82a010007f030816c07c03c01d80e006e030014808003a011), (85,0x5d0051027012401c), (162,0x15503880fe07e03c41980c005681fc0f806102d015009804101800a403a011), (180,0xe203f81f80f907903c41800ad05402880fe06102080c0032011), (181,0x7101f20f207883a01c20cc05602801240900160078038018), (184,0xe2030015007f03e81840b204101800a4032011), (190,0xb002000fa06102c0134040011), (191,0xb002000fe06102d816004001d), (193,0x3c81c20d805f02e016e0a2050027c132092), (194,0x7102fc17c0b004a02300fc06602a00fe06102c0104032011), (195,0x35887102fc17c07e02000fe07d03081580a803e), (196,0xba00cc0510260098018), (204,0x1c40bf04a02300fc054028813808003f81f00c20300100070032011), (213,0x1a182c011007c83c81b20bb05b828813a09904902000fe06101800a4040011), (214,0xaa812e01f00dc06002f01500a4022004), (215,0x7101dc0cf05802bc15409f)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2370012c0894004b0cb30012c0c9c004b09f50012c1d441431000b840b8002e0d8e000b84dd8002e124e000b840c8002e102a000b84098002e000a000b80058009600e2002580e88009615ce0025806c8009601aa0025806b800960302002580d880096038e00258012805360576014d800a8053618c2014d85e7805360fee014d83fd805360ffe014d8401805360076014d8407805360baa014d8296805360bc2014d81c4805360b56014d865b80536025e014d84918053602c2014d84028053602d2014d8400805360926014d83fe805360ff2014d842c80536109a014d83f7805361062014d8003805360842014d866a805360b96014d8627805361732014d80a683102000f012f0003c2ea4000f000700b3c000402cf0d4d00b3c23d402cf0017054a400ee0fee003b83fd800ee0ffe003b8401800ee102a003b83ab800ee102e003b8409800ee0346003b85d2800ee139a003b8613800ee030e003b8402800ee1066003b8400800ee02a6003b8609800ee0ffa003b85fb800ee134e003b8384800ee10b6003b80c5800ee103e003b84d5822e2004b08130012c205c004b06c70012c002c004b0ae70012c071c004b01810012c0374004b00db0012c035c004b00d50012c0364004b01d10012c01c4004b09270012c2054004b00050012c00ec004b0bcf0012c1fdc004b07fb0012c1ffc004b08030012c01e4004b080f0012c1584004b05d50012c14b4004b05e10012c32dc004b002500b3c04bc02cf0d3900b3c172c02cf016100b3c108402cf02a900b3c05a402cf049300b3c2fcc02cf0c5b00b3c139402cf014d00b3c059c15f901698097805a600e20169840b805a60d8e01698409805a60d7601698493805a60042016980aa805a615fe0169854a805a615160169854b805a615ba01698339805a6009e0aec803cc2f3c00f307f7003cc1fec00f307ff003cc200c00f30813003cc205c00f306c7003cc2b9c00f301c7003cc06c400f300e1003cc037400f301d1003cc01c400f30927003cc068c00f30ba5003cc273400f30187003cc201400f30833003cc200400f3012f003cc054c00f30c13003cc1ff400f30161003cc2fdc00f309a7003cc2bf400f30709003cc1fe400f30b99003cc062c00f30167003cc314c176d003b8409800ee102e003b8363800ee15ce003b80e3800ee0302003b806d800ee03a2003b8038800ee0d76003b84dd800ee124e003b840a800ee000a003b80b4800ee007600798407801e6196e0079803c806ae028a01ab8097806ae02c201ab80d5806ce179a01b38208806ce090e01b383fb806ce0ff601b383ff806ce100601b380b1806ce173201b380a6806ce15fa01b3855a806ce02ce01b3818b806ce17e604d680b1c205402c7016300d9c2e6c03670abb00d9c135c0367031705f9406ae124e01ab8038806ae025e01ab80b0806ae101e01ab865b806ae124601ab8409806ae102e01ab8363806ae15ce01ab80e3806ae030201ab8070806ae01be01ab806e806ae01b601ab80e8806ae0d7601ab8460806ae103201ab8195806ae066601ab80d5806ce100601b38666806ce197a01b3865d806ce036601b585cc806d6029a01b5857e806d6188201b5855a806d602ce01b580b2806d6062e01b5836d806d60dba01b58423806d610be01b5817f806d60d4e01b58352806d6036a01b780db806e6026601b9816280312036f092700dbc205c036f081500dbc204c036f00cb00dbc01cc036f09af00dbc30fc036f09b5061e406d6103201b58195806d607e201b580da806de046e01b78112806de059601ae80dac249c036b081700dac2054036b081300dac10b4036b007300dac26bc036b0c3f00dac26d4187901b380e8806ce124e01b3840a806ce102601b380b1806ce173601b380cd806ce154a01b3855d806ce065201b3818b806ce133a01b38180806ce00e601b38082806ce0196042c80b0c074402c3014100b0c058415f901ab8409806ae102e01ab8363806ae15ce01ab80c0806ae01aa01ab80e8806ae00e201ab840a806ae0eae01ab84dd806ae103201ab83ff806ae0ff601ab83fb806ae0fe601ab8055806ae02a201ab839a806ae035601b385f9806ce185201b380b3806ce18b201b38194806ce02ee01b38184806ce046e01b38112806ce04ae01b38484806ce020a01b38175806ce047e01b3854d806ce05ca0a1e80bbc01c402ef0c2505df40546122e0151820082132028b080f00a2c32dc028b092300a2c071c028b018100a2c0374028b00db00a2c0354028b08c100a2c2064028b081700a2c2054028b081300a2c2f44028b03c900a2c1644028b055100a2c197c028b045100a2c12ec028b083300a2c06ac028b07ff00a2c05dc028b0bf300a2c1fec028b016700a2c310c028b0b9b00a2c1fdc028b0b9900a2c1fcc028b0c5d00a2c2134028b06a700a2c1fbc028b08310622401e6101e0079865b801e610260079840b801e60d8e00798573801e603020079806a801e601b2007980e8801e600e20079835d801e6137600798493801e610320079840a801e600f201458097805160042014580aa8051615fa0145857f80516152a014586048051615160145854b8051615ba0145818e8051602c201458339805160cde01458175805160d120145834c8051605ee014580278051617320145847a80516100601458418805160ffe014583fd805160fee014583f9805160fe2014586148051610860145812c8051603d60a32803cc203c00f30cb7003cc248c00f30819003cc1d7400f30813003cc205c00f306c7003cc2b9c00f301c7003cc037c00f300dd003cc036400f301d1003cc01c400f306bb003cc26ec00f30927003cc205400f303c9003cc164400f30551003cc20cc00f307ff003cc1fec00f307f7003cc1fcc00f3084d003cc1fbc00f30831003cc02a400f30145003cc054400f30699003cc2c0c00f30a8b003cc2f9c00f300b3003cc0ba400f30019003cc23d400f301ad003cc000c00f3007900d9c17e403670aab00d9c08dc0367022500d9c0bfc1191) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x14d859c805360ea2014d83cf8053605ae014d811b805360462014d8446805360f1a014d82b7805360b32014d8114805360066014d80938053613ee014d817482a52004b08190012c1d74004b08130012c1aec004b08170012c1b1c004b09270012c034c004b01b10012c0374004b08110012c32dc004b09230012c2054004b07570012c26ec004b065d0012c2f44004b03cb0012c164c004b08330012c154c004b06610012c0b7c004b08a30012c045c004b07ff0012c208c004b04530012c1fec004b02a70012c1fdc004b07f30012c2134004b07ef0012c20c4004b00f10012c2ef4004b0c8f0012c312c004b00110012c0424004b09250012c3074004b05fb0012c0c94004b01a50012c2b14004b) (ReplayFast.packedGroup 2 0x14d840c805360eba014d8409805360d76014d840b805360d8e014d84938053601a6014d806a805361022014d865b805361246014d8402805361002014d83fe80536102a014d83ab805361376014d816f80536022e014d867980536179a014d80af805360b12014d815c80536052e014d8152805361432014d851f8053615e2))))
def a15 : List (Nat × Nat) := [(3,0xe046af2aa046022006102d013406e0300178080032011), (5,0x1c407f03f01f20f2078830014407f02080c0058011), (18,0x7101fc0f907903c41980c005682a014408003f01f40c004c02080c0040011), (29,0xbf21c40bf05f02c00fc07c83c81d00cc05702000fe07d03080f8078020), (60,0x7101fc0fc07903301800ac05401fc0fa06102080c0058011), (162,0x38814107e03e41e40cc054028812408003f81f00c204c01f00f00700300100070030011), (166,0x1c407f03e41e40f1070830015a0a805101f809a0410180080032011), (168,0xba00fc05102600f8018), (176,0x18007f030816c0a004d02080f8060020), (177,0xe205f82c011e07e02a013a09904001fc0f806102b8140050020), (180,0x7102c011c0880300100072030816809a041018008803a011), (187,0xc681c405702780fe06102080c003e011)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2783638009e124e002780698009e01ba002784088009e196e002784918009e102a002783ab8009e13760027832e8009e17a2002781e58009e0b26002784198009e0aa6002783308009e11460027808b8009e0ffe002784118009e08a6002783fd8009e054e002783fb8009e0fe6002784268009e0fde002784188009e01e2002785de8009e191e002786258009e0022002780848009e124a002782fd8009e064a0027811b8009e0366002786598009e15e2002781748009e062a0afe8012c204c004b06bb0012c205c004b06c70012c249c004b00d30012c2054004b07570012c26ec004b08190012c0094004f014d0013c00d4004f00270029c122400a704130029c167400a702a70029c085c00a707350029c262400a70bed0029c07c400a702430029c1dd400a707a105fd4009e102e002783638009e10260027835d8009e124e002780698009e006a002780a68009e01aa002784dd8009e10320027840a8009e004e00538029806de100601b783ff806de0ff601b783fb806de0fe601b78055806de016a01b7811b806de044a01b7812b806de036601b78174806de03be01b780ed806de152a01b783d2806de05d601b7810f828c20367081900d9c08940367023700d9c0c240367075d00d9c2054036708c900d9c27e40367074300d9c0b040367097100d9c1e34036702210082406ae05be01ab840a806ae103201ab812b806ae102601ab835d806ae102e01ab8363806ae124e01ab8069806ae01aa01ab83ab806ae15fe01ab854a806ae002201ab8175806ae177a01ab8518806ae057201ab8152806ae04820a3e805ac26ec016b0803005ac1ffc016b07fb005ac1fdc016b07f3005ac02ac016b0819005ac1d74016b0813005ac1aec016b0817005ac1b1c016b0927005ac034c016b00df005ac0374016b00db005ac0354016b0815005ac1d5c016b0bbf005ac01cc016b099b005ac26d4016b00b500d5c0ba4035701a500d5c33bc03570ce500d5c0a9c0357021700d5c1cd403570bf300d5c262403570a5f00d5c30a4035702f300d5c0bdc0357002f054f406961a9a01a5847a8069600060a9a80c9c0ae40327081700c9c204c032702df00c9c0a5c032702a500c9c06dc032702170690402d6100600b583ff802d60ff600b583fb802d60fe600b583f8802d6102600b5835d802d6102e00b58363802d6124e00b58069802d601aa00b584dd802d615fe00b5854a802d6002200b58019802d61a9a00b585de802d6179600b58677802d6052e01b88029c249c00a709bb0029c204c00a706bb0029c205c00a706c70029c034c00a7014d0029c009c00a700350029c206400a7075d0029c205400a700090029c0ba400a70053005ac0c24016b0237005ac0894016b08c9005ac27e4016b0743005ac0b04016b0971005ac1e34016b022100824014e029a0053840b8014e0d8e005384098014e0d76005384938014e01a60053801a8014e1376005380138014e00120053800e8014e002e005384088014e196e005384518014e10960053816f8014e1976005384118014e03620053806e8014e102a005383ab8014e00a600b58647802d6189600b58008802d6124a00b580c5802d6034a00b58562802d60d6e00b5860e802d6027a00b58153810ba00a708110029c32dc00a708a30029c212c00a70cbb0029c32f400a70ccd0029c204c00a706bb0029c205c00a706c70029c249c00a700d30029c06c400a700df0029c037400a700d50029c26ec00a708190029c0cac00a703330029c06d400a700730029c014c016b0abf005ac257c016b0a9b005ac02d40327070300c9c000c032709a900c9c30f4032708f500c9c064c03570cd300d5c0a5c03750009840880026196e0009845180026109600098409800260d760009840b800260d8e000984938002601a60009806a8002613760009840c80026102a0009857f80026152a00098004806ae002201ab8175806ae00a601ab80da806ae046e01ab8112806ae04ae01ab8484806ae12e201ab81628329a00a708110029c32dc00a708a30029c212c00a70ccd0029c248c00a700330029c353400a701bb0029c0a4c196900358010806ca004f00dd0013c036c004f00d50013c2054004f07570013c205c004f03150013c049c004f0027001ac04b4006b01b3001ac06ec006b0803001ac2f2c006b07ff001ac2ef4006b07fb001ac1fdc006b07f3001ac1fc4006b00ab001ac06e4006b045b001ac33bc006b02a9001ac1cd4006b0bf3001ac06ac006b0515001ac0b94006b00350029c002400a700030029c287c00a708f50029c0bcc00a70053054f406ee102201bb865b806ee124601bb8402806ee100201bb83fe806ee0ff201bb83fa806ee114601bb8666806ee109601bb8427806ee05be01bb80dc806ee08ae01bb8260806ee0c9a01bb8153806ee042e01bb815c83482037302df00dcc20640373081500dcc06e40377023700ddc08940377025700ddc2dfc037709d900ddc0b14037702c103c6406e605be01b9840a806e60eae01b9840b806e6102601b980da806e6036e01b98153806e6037201bb80dd806f6042e01bd8157806f612f60a1a80ddc037c037700dd00ddc12dc03770ce700ddc0ae418fd01b98153806e605be01b98533806e6144601b984bd806e6042e01b983d0806e6096e01b9815c82862036f00df00dbc0374036f0ce500dbc1124036f02b9063f406d605be01b58217806d6093e01b582fa806d6054e01b5810b806d605720d2080d9c036403670c1100d9c0574036706b90601405361026014d835d80536102e014d836380536124e014d80698053601c2014d806e8053601ae014d806a805361376014d840a80536029a01b382ce806ce19de01b3863b806ce001a01b380d5806ce15fe01b3854d806ce002e01b3800e806ce17de08f480d5c16740357081300d5c049c0357002700d5c199403570a9900d5c0bac0357016700d5c17fc0357007300d5c266c1a990167840c8059e102a0167811b8059e044a0167812b8059e0596090880afc1a441821) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6b50001c1ae4000702f10001c1a64000706970001c2a5c000702f70001c0144000700b70001c02cc0007004f0001c2b04000703270001c06340007018b0001c014c000708030001c1ffc000707fb0001c1fdc000707f30001c30a4000700b10001c096400070aff0001c2a54000700030078c0bac01e308f50078c33bc01e30ce50078c07ac14ed00b183ff802c60ff600b1818a802c6025a00b185de802c6057200b183e0802c6167200b185df802c60652091c8029c038400a700dd0029c204400a70cb70029c228c00a70cbb0029c2e6400a7084b0029c267c00a70c3b0029c34ec00a70aab0029c067400a70ce50029c0b9400a700b10029c0a9c00a702f3050f4009e10260027835d8009e102e) (ReplayFast.packedGroup 2 0x14e085e0053824f8014e054e0053810b8348200a300d50028c06d400a301a50028c339c00a3019306694013e062a004f80938013e025a01ba8001c1aec000706c70001c034c000701b10001c037c000700d50001c0364000707570001c008400070c110001c057400070c090001c1a240007))))
def a16 : List (Nat × Nat) := [(1,0x2000fe07c83c41800bb05b82b41500a204901f80fa060026810407c03b01b80c80600290100074030011), (4,0x35787101fc0f907903c41800ad05101f80c005002080c005202000e006002200c), (18,0x3880fe07c83c81e20cc06002b41500a204001f80fa06002080c0040011), (19,0x38810007f03e41e40f1066030015a0a805101f80c004c02080c0040011), (26,0x1c40a082000fa04d01e008003a011), (39,0xd5e1c40a083f81f20f2078830015a0a204901f80c005102680f80700300148070030011), (40,0x2d407102820fe07c83c41c20c0057028812407e028012007c03801800a404001c00c0044014004), (41,0x7102000fe07c83a01c20ae03f00b8038018), (90,0x6ae0e203f81f20f2078830015c0ad05402880fc06002801040600290100070030011), (166,0x1c407f03e41e40f106002b41500a203f018009a0410180080032011), (175,0x8e01f409a03c0100074032011), (179,0x3880f106782bc15a08e), (210,0xaa811002800c005e0290100044014004), (213,0x34307101f20f107083001600af0550140082030014808002200c), (217,0x7101e40f105782b414408c), (220,0x16a038814107f03e41e40f1070834019e0c0056828812407e02400f80700300148070030011)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9840a800260eae00098409800260d76000984938002610320009806980026029a0009823080026054e00098058800260a2e00098025800260012004f84018013e009e009d805a80276046e009d8112802760366009d8174806aa009708130025c1aec009708170025c1b1c009709270025c034c009700e10025c037c009700db0025c0364009700050025c198c009708150025c1d5c009700210025c012c013b0c09004ec2d34013b0149004ec0564013b009d0096c08dc025b01170096c1954025b00110096c04b415fd0117816f8045e05720117814b82bc2013b0813004ec2694013b066b004ec0f44013b0557004ec205c013b0601004ec01cc013b09b5004ec22bc10e9000380058000e13760003840a8000e000a000381768000e0006009d815d80276002a009d82eb802760bbe009d816f802761a36009d82d680276013a0117817e8045e00da011780348045e00c6016a804ec205c013b06c7004ec2054013b0757004ec204c013b06bb004ec26ec013b0927004ec2064013b00d3004ec0364013b009d008bc108c022f02a7008bc02c4022f0d21008bc139c022f0217008bc03c40929009d8409802760d76009d840b802760d8e009d84938027601a6009d806c80276071a009d84dd802760a5e009d840880276196e009d849180276100a009d8400802760ffa009d83fc8027610b2009d8426802760fde009d841880276102a009d83ab8027612ca009d840c8027602be009d807c80276092a009d82e6802760ebe009d8152802761432009d851f802760ea2009d83cf802760f42009d812080276047a009d816b8027605b2009d852c802760f1a009d83ba802761156009d81018027605ba009d8117809520007000b0001c2054000707570001c204c000706bb0001c26ec000709270001c2064000700050001c0bb400070003004ec0bf4013b006d004ec01a4013b0063004ec0094013b0027004ec177c013b0423004ec139c013b017900584009e102a002783ab8009e1032002781768009e0eba002780848009e004e009d804e8045e082601178058813620213045b0084c1314021305150084c1cd4021302590084c2fcc021301fb0084c07ac02130d290084c29cc0213077903d340276102a009d83ab802761032009d84098027605da009d801380276013a010980588042608da0109839a804261312010985f68042603e201098121804260eea010983d082fea013b02ed004ec2054013b0819004ec009c013b02df004ec1d74013b0811004ec32dc013b0923004ec2014013b0801004ec1ff4013b0757004ec2594013b0813004ec245c013b0403004ec117c013b03e5004ec0fcc013b084d004ec208c013b0259004ec07ec013b07f3004ec1fdc013b07fb004ec1ffc013b0117004ec0574013b0449004ec01fc013b085b004ec08dc013b0225004ec06cc013b0255004ec077c013b0beb004ec31d4013b07950484401fe0022007f8401801fe1146007f80fd801fe04b2007f816f801fe0eba007f8084801fe00fe009d804e8060e0306018b85538062e126a018b81748062e060a018b85b98062e04aa018b83a78062e17d6018b83c8827da030702eb00c1c00cc03070a0900c1c0acc108d015d816f805760572015d814b805761432015d850d805760f42095a808bc0c54022f0127008bc286c022f02b304234009e0eba0027814f8009e054e002783e88009e07ca002781f98009e0556002781018009e04b2002784ad8009e1186002784758009e0f4e002785048009e12ea002780ed8009e03e60027863a829b2004b065d0012c114c004b04bd0012c143c004b02a705f94000e102e000383638000e102a000383ab8000e10260003835d8000e1376000384938000e1032000380698000e01b200038001800960bae002582ef8009605be002580128009e0846002781538009e0162002782738009e01e20027824a8009e042e0027839a8009e1312002785f68009e03e2002781218009e0eea002783d082fea004b05630012c0374004b00d70012c0364004b08170012c1b1c004b08150012c1d5c004b08130012c1aec004b09bb0012c2594004b08190012c057c004b0c770012c2e74004b000d0012c2fa4004b04950012c0c5c004b03230012c1d7c004b0a190012c28fc004b07530012c1e7c004b07a10012c08f4004b02d70012c0b64004b07750012c1e34004b0bed0012c080c004b02dd0012c084c004b02550012c139c004b022d0012c26f40b59000384098000e0d760003840b8000e0d8e000384938000e01a60003806c8000e102a000383ab8000e13760003840c8000e004a0003819b8000e004e000380a68000e0006011782098045e0b3a011781538045e01620117826c8045e01e2011782448045e042e0117839a8045e1312011785f68045e03e2011781218045e0eea011783d082fea01e300210078c0574181100b1812c80146042a01828001c0534000708130001c1aec000708170001c1b1c000709270001c034c000700d50001c26ec000708c10001c2064000708150001c000c00a300090028c200c00a307ff0028c1fec00a307f70028c1fcc00a300ab0028c013c00a300b50028c08dc00a302250028c095c00a301b30028c0ba400a301df0028c076c00a30a950028c1e9400a302eb0028c087c1461004f84018013e0ffe004f83fd8013e0fee004f83f98013e0fe2004f806f8013e01ba004f840b8013e1026004f818a8013e024e004f80968013e1796004f85de8013e0372004f815c8013e19de004f859c8013e0596004f863f82efa001308130004c1aec001308170004c1b1c001309270004c034c001300dd0004c0354001308110004c32dc001309230004c2014001308010004c1ff4001307f90004c1fd4001309bb0004c2054001308a30004c333400130cbb0004c212c0013084f0004c208c0013004f0004c002400a302e90028c005c00a3001d0028c06cc00a300510058c323c01630c4b0058c2494016303250058c32cc016300530058c0694016301090058c0a9c19c9) (ReplayFast.packedGroup 3 0x2785fe8009e1332002786028009e17a2002782c98009e05d2002785cc8009e03660027856e8009e0bf60027801b8009e00e60aaa8004c0be4001300710004c204400130cb70004c205c001306c70004c204c001306bb0004c249c001308190004c0bb400130bff0004c1a4400130c070004c2b7c001300b70004c0024004f06630013c167c004f012f0013c00841271000980388002603a6000986088002616c2000985cc82f420007000b0001c204c000706bb0001c26ec000709270001c0014000700030004c198c001305e30004c0054001300090013c0bf4004f006d0013c01a4004f0063001340026000a000984dd80026002a000982cf800260cd20009816f800260cc60009840b800260d8e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x12f001bc0084006f0155001bc2bfc006f0c09001bc2a2c006f02e5001bc0044006f0517001bc0bc4006f0655001bc07ac006f02a9050f4009e05f2002784098009e0d760027840b8009e0d8e002784938009e00e2002780698009e0362002780c08009e01ba0027806c8009e10220027865b8009e1032002780e98009e02ae0027801a8009e11ee) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x6bb0004c205c001306c70004c249c001300710004c034c001301b10004c035c001300d90004c2054001307570004c0024004f0027001bc198c006f059f001bc1184006f) (ReplayFast.packedGroup 0 0x1300050004c26ec001300150004c204c0013))))))
def a17 : List (Nat × Nat) := [(1,0x1c407f03f01f20f2078830014406002080c0058011), (4,0x7101fc0fc07c83c81e20c005682880fc06102080c003a011), (18,0x1fc0f906602dc0fc0600260078038018), (40,0x1e40e106c02f81700b7051027c132092), (63,0x1d00d6068707f03f01f20f207883841b00bb05b82c815a0a2050027c13a05002480f807003701800bc052011), (88,0x1e40e106c02ec1700b7051027c132092), (120,0x11c03e813407803b010007c03a011), (132,0x1fc0f907903801780bb05b828012407e0300078038018), (139,0x7c83c41c20d806482e01600a2), (174,0x1f20f207883841b00c905c028013e092)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d80d88007601b6001d806a80076063e001d840880076196e001d8460800761032001d840a800760ac6001d8013800760846001d85f98007609ce001d8600800760e16001d836e800761586001d842f80076016e001d835280076134a001d84eb8007611ea001d800b82a52001308130004c1aec001308170004c1b1c001309270004c01c4001300d30004c037c001300dd0004c036c001300d50004c2054001307570004c26ec001308190004c0014001300150004c0024003b001d0017c155c005f03d10017c198c005f07ed0017c19ac005f059f0017c131c005f012f0017c2084005f00b50017c202c005f06010017c01cc005f099b0017c26d4005f01a50017c20c4005f07ef0017c2134005f07f30017c1fdc005f07fb0017c1ffc005f08030017c228c005f00370017c1184005f07350017c012c005f06550017c0aa4005f009d0017c00bc009f09350027c2a6c009f00b30027c0b94009f0a9f0027c0bcc143d004b84048012e1016004b86478012e1896004b841e8012e0f0a0836801bc228c006f059f001bc204c006f06bb001bc205c006f06c7001bc249c006f0071001bc034c006f00dd001bc035c006f0811001bc32dc006f0807001bc2054006f0757001bc2304006f0b9d001bc04ec006f013f001bc0034006f0be9001bc2c04006f0317001bc04d4006f0ba1001bc1954006f0323001bc0bfc006f0837001bc1e7c006f02c5001bc294c006f0a83001bc0984006f02d90424400760012001d8002800761376001d800a800761026001d835d80076102e001d836380076124e001d80388007601a6001d80d8800760302001d806a80076063e001d840880076196e001d840a800760eae001d8460800761032001d80e980076006e001d80978007602a6001d80be8007615fa001d818b80076003a004b805a8012e0096004f82b78013e179a004f82098013e0912004f83fb8013e17e6004f83fd8013e09b2004f83ff8013e005e004f84018013e1162004f86008013e0e160ac28025c01c4009701d30025c1aec009706c70025c034c009701810025c05f4009703170025c04bc009701530025c2bf4009700df0025c0374009700db0025c03540097004f0025c012c025b009d0096c1cd4025b012d0098c01cc0263002f0098c257c02630a9b0098c02cc026302e50098c2a7c026302f3050f404b60302012d80be804b602a6012d8097804b60362012d806d804b601aa012d818f804b61022012d865b804b60a6e012d85df804b61996012d83fd804b60ffe012d8401804b61802012d8385804b60dba012d8561804b610be012d805b804b60d4a012d84d2804b613ae012d847a804b6002e0a948025c3394009500b5840c802d6102a00b5811b802d6044a00b5812b802d6036600b58174802d6152a00b58175802d6121200b584b8802d6058a0ca6804ec2044013b0cb7004ec248c013b0805004ec2004013b07fd004ec1fe4013b07f5004ec013c013b0bf3004ec1334013b0363004ec2144013b04f3004ec1fbc013b0073004ec20c4013b099b004ec26d40349004f84088013e196e004f84918013e100a004f84008013e0ffa004f83fc8013e0fea004f823d8013e093e004f84278013e00e6004f86738013e1336004f84da806920097042f0025c01cc0097099b0025c26d40349001d849380076006e001d80978007600e2001d80e98007602a6001d857e80076063a001d8409800760d76001d840b800760d8e001d8069800760302001d80be80076062e001d856e800760012001d8002800761376001d800a800761032001d83ae800760362001d80718007601ae001d818f800761022001d865b80076102a001d83ab8007612ca001d809d80076027e001d800e8012e19e6004b85e68012e0b12004b82448012e0fee004b815c8012e0ff6004b83ff8012e1006004b85cc8012e1802004b860a8012e0632004b85ac8012e11f2004b80d38012e0dda004b826c8012e0b32004b81938012e0d72004b81978012e0f9e004b812c8012e03f6004b81488012e15b6004b85208012e060a004b812a8012e11e2004b81218012e161a004b83cb8012e0f2a004b82b78012e1466004b86498012e011a004b80f28209a003b02f5000ec249c003b012f000ec01c4003b01d3000ec054c003b0afd000ec0c74003b0813000ec1aec003b0817000ec1b1c003b00d3000ec0384003b00dd000ec035c003b00d5000ec2044003b0cb7000ec26ec003b0819000ec2054003b02ed000ec009c003b0c77000ec0034003b0939000ec200c003b0a9b000ec0ba4003b0017000ec0074009707ff0025c0bac00970bef0025c06cc009708f50025c1fec00970cd90025c26f4009707f70025c01cc009707f30025c22b4009700ab0025c30a4009702f30025c0964009701fb0519400de03a600378004800de000a003784dd800de002a0037840c800de0eba00378409800de0d760037840b800de0d8e00378493800de00e200378069800de01c20037806f800de01ba00378408800de196e00378491800de102a003783ab800de17a2003781e5800de0b2600378419800de0aa60037825e800de0ffe003783fd800de0fee003783f9800de109a003783f7800de106200378013800de08a60037839a800de006e004b85f98012e0a1e004b80258013e046e004f81128013e04ae004f80d98013e03be004f80ed8013e0f4a004f80f78013e043e004f850f8013e0e3e0a308025c1984009705930025c2f44009708110025c205c009706c70025c204c009706bb0025c249c009708c10025c17ec00970c470025c01cc0097002f0025c26cc0097099b0025c26d4009709550025c30ec009708f50025c00fc116d0037839a800de00e200378069800de03020037818b800de055200378694800de0c9200378101800de026200378008800de156a0037857f800de063600378174829c2004f01d30013c204c004f06bb0013c205c004f06c70013c249c004f00710013c034c004f01b10013c035c004f0c370013c23e4004f06b90013c1adc014d) (ReplayFast.packedGroup 4 0xe000a000384098000e102a0003840b8000e1032000384938000e13760003835d8000e0d8e000380058000e10220003865b8000e1246000384028000e1002000383fe8000e0ff20003800180026063e000980388002601a60009806a8002601ae00098071800260302000980d8800260012001d82eb80076179e001d82f180076071a001d82978007610b2001d80978007602a6001d83fb8007603a6001d8426800760ff6001d801a8007615fa001d855a800760fde001d848c800760ffe001d818b800761062001d840180076003a002f815d800be18c2002f82d6800be005e00378211800de17e60037866a800de09ce003782e6800de02720c008017c2f3c005f07f70017c1fec005f07ff0017c200c005f038d0017c14bc005f08110017c32dc005f09230017c2014005f08010017c1ff4005f07f90017c2164005f084d0017c1fbc005f08310017c0c5c005f031d0017c178c005f031f0017c1d5c005f013b0017c001c005f0c010017c3054005f08f90017c069c005f06ed0017c139c005f05d90017c1ae4005f032f0017c1f3c005f02590017c07ec005f0adb0017c2904005f008d0017c090c005f08e30017c25441465001d85e7800760fee001d83fd800760ffe001d840180076025e001d82f18007602a6001d8409800760d76001d840b800760d8e001d84938007600e2001d8069800760302001d80e980076156a001d818b8007615fa))
def a18 : List (Nat × Nat) := [(1,0xe203f81f80f907903c41800a202080c0058011), (19,0x70235787101f80c005401f40c204101800a4032011), (37,0x73e37684a009203801b80c0052011)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f806f800be01ba002f806d800be01aa002f840e800be0676002f819c800be005e0037801b800fe046e003f8165800fe00e6003f8309800fe011a003f8310800fe0eba003f8112800fe04ae003f8542800fe0f6a0908801bc1b04006f0005001bc2f44006f08a3001bc073c006f081b001bc1ef4006f01c7001bc326c006f081f001bc2034006f01b1001bc037c006f00db001bc0354006f06cd001bc2074006f033b001bc0ce4006f02ed001bc0044006f0033001bc0654006f089f001bc22cc006f096b001bc25cc006f0301001bc01dc006f0075001bc00dc007f0bc9001fc212c007f0613001fc0234007f0643001fc32dc007f0757001fc1884007f07c7001fc0ae4007f0263001fc1d1c007f088d001fc333c007f078d001fc2104007f0d09001fc03bc007f050b001fc34d4007f09e9001fc2a84007f02f30123400de17a6003780e7800de1036003783de800de038e0037864d800de103e00378406800de03620037806d800de01aa00378366800de103a0037819d800de06720037816f800de05260037800c800de088200378631800de104a00378307800de077e003783ad800de054e00378419800de0ff6003783ea800de1246003783fb800de111a003783f9800de126600378426800de056a003783f7800de108200378418800de193200378079800de11ea003785e1800de0d0600378058800de15de0c288017c1b04005f0bd10017c228c005f01cf0017c326c005f081f0017c1b34005f033b0017c0ce4005f032b0017c0bb4005f0c850017c0044005f02370017c0b2c005f00730017c212c005f03c50017c153c005f008d0017c1134005f06210017c1d6c005f075d0017c0894005f0a850017c1ed4005f09090017c28bc005f025b0017c0c04005f050b0017c266c005f00310017c05bc005f0aef0017c2a84005f003f0017c010c005f089f0017c2794005f02f30017c190c005f02b90017c0aa4005f02910017c004c005f04b90017c1cd4005f07c70017c289c005f0a1f0017c0b04005f02e50017c20bc005f0aab0017c1a9c10710013819d8004e0672001380268004e00920013843a8004e10da001383858004e02b6001380778004e113a08ba8008c00bc002305f70008c302c002300190008c00440bdd000b80028002e17a2000b80e78002e0006000b840d8002e0f7a000b80e38002e1936000b840f8002e0362000b806a8002e0d9a000b840e8002e0676000b819c8002e0d86000b801b8002e001a000b80058004e1816001381748004e0026004f80278024e046e009381658024e003a009380398024e0c42008d8451802361096008d80e7802360d9a008d80d1802361932008d83f38023615c6008d869a80236181a008d84f2802360df608b88039c0b2c00e702370039c0b7c00e702930039c2dfc00e70b390039c0b041965004f819c8013e1036004f80e78013e0f7a004f806a8013e1816004f83388013e038e004f83668013e103a004f80178013e0066004f80ca8013e1536004f84b98013e022a004f833f8013e181a004f84f28013e157a004f804982c72002703390009c206c002701cf0009c1ef4002700d50009c2074002700370009c003400270c0b0009c19c4002702e90009c0bd4002701c70009c06c4002700dd0009c035c002700d90009c1b340027033b0009c0ccc00270b230009c2be4002706d90009c1a2c002706e10009c004c009f02370027c0b2c009f001d0027c013c00e706210039c0b7c00e702930039c2dfc00e70b390039c0b041965004f817c8013e1936004f80d18013e1932004f847b8013e0fce004f84398013e10de004f858f8013e010e06d48009c1ef4002700d70009c003400270b230009c0bd400270af90009c1b840027068b0009c0ce4002706d90009c206c002700d50009c302c002700130027c19c4009f00df0027c2074009f03330027c00bc009f00330027c0654009f0d170027c22cc009f096b0027c2b2c009f06790434400de17a600378400800de0ffa003783fc800de067200378176800de10ae003782c6800de06e60037828f800de109a0037800c800de0fde003782c1800de106200378094800de12ba0d168005c002c006f01cf001bc1ef4006f01b1001bc038c006f00df001bc0354006f06cd001bc2074006f081b001bc0cec006f0c85001bc0034006f0c0b001bc0ba4006f002f001bc08dc006f02cb001bc0074006f00370027c1884009f02df0027c0a4c009f0b7f0027c2ce4009f02c10659400de067200378338800de039e00378366800de03460037864c800de15ee003785c7800de15c60037834f800de0cfe00378346800de157a0037807a800de10c60037866381b52005f03390017c19c4005f0bd30017c0bb4005f05f70017c0e5c005f0bbf0017c0024005f00190017c1fec005f07ef0017c2094005f08310017c2e0c005f0cc70017c19ec11e9000b83618002e17a6000b84008002e0ffa000b83fc8002e039e000b83de8002e01ae000b806a8002e103a000b840d8002e0672000b81768002e0d22000b8005800be10ae002f82c6800be06e6002f828f800be109a002f83f7800be1062002f800c800be0b06002f8007800be0206002f84ae8345a00330293000cc0b7c003307c7000cc0ae40033088d059c4002e039e000b83de8002e01ae000b83488002e15b6000b817a8002e17a6000b84008002e1036000b80e38002e1936000b80d88002e01be000b806a8002e01b2000b83668002e103a000b819d8002e0672000b86428002e001a000b85918002e15f2000b86058002e0db2000b83458002e05d2000b80098002e0032000b847a8002e1062000b83f78002e0012000b811b8002e0596000b8005800be003a002f829d800be10a6002f8426800be0fee07f2800ec1d74003b0225000ec2a14003b08c9000ec1ed4003b02ff000ec28bc003b030105804002e05f2000b80e78002e0d9a000b84b18002e0346000b847b8002e15ee000b834f823ea00130bd30004c2004001307fd0004c216c001305330004c1fcc1099) (ReplayFast.packedGroup 3 0x2f8360800be024e002f80e7800be0f7a002f80e3800be0362002f806e800be01ae002f806a800be0d9a002f8176800be001a002f849c800be1536002f860f800be0236002f84ef800be13ca0c668005c073c001707bd0005c037c001700d50005c000c0017081d0005c206c0017033b0005c0ce4001700050005c2f4c001708010005c1ff4001707f90005c002c005f08570017c1634005f03730017c147c005f084d0017c0064005f00730017c1fbc005f05830017c15a4005f08310017c03a4005f01290017c331c005f00330017c0654005f08f50017c2a54005f067f04724002e0016002f8002800be17a2002f80e7800be0006002f840d800be0f7a002f80e3800be1936002f840f800be0362))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x378451800de005e0037801b800fe1286003f8425800fe0a6a003f81cc800fe1a6a003f83e3800fe114208c6801bc2efc006f07fb001bc326c006f081f001bc0cec006f02df001bc0a4c006f0019001bc1094006f0825001bc0e4c006f0531001bc1d6c006f02a7001bc2014006f07d5001bc248c006f08a1001bc231c006f031d001bc24fc17c1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3783de800de01be00378642800de06720037819d800de01d600378495800de0f46003780e3800de19360037840f800de103a003785df800de0ff6003783ff800de1006) (ReplayFast.packedGroup 0 0x37840d800de039e))))))
def a19 : List (Nat × Nat) := [(4,0xb4e0cc057028809802e), (5,0x7f03f01f20f2078830015a0a805102480fe07d030013008203e01800b0040011), (8,0xe284401f20f2078833c1980ae0568288124060027813008203001700a4040011), (9,0x38a17c04001f40e4070035015809803c016008803e01d00d804800c004), (12,0x1c507c83c81e20e1067832415a0a2), (14,0x3b819e0c506002ec1600af05682a0144092046010407c03c01800a4032011), (23,0x1d58d5e0fe06783000fe07d02a013c09a04502080f806e0300148080032011), (27,0x1c507f03e41e40f1066030015c0ad05101fc0fa060026810407c03701800a4040011), (57,0x7c83c81e20e106782bc15a0a2), (70,0x1d58d5e17e0be03f81f80e003f81f40c004f022810407c03b)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x30f003dc030c00f700c1003dc02f400f700bf003dc01ec0bed00b785e8802de039e00b783de802de01aa00b780d8802de038e00b78605802de011a00b78174802de0c4200b783ae802de044e08c8805ac0cac016b09eb0008c2cf41305000b83668002e0006000b840e8002e1036000b819d8002e0672000b80028002e001600118177800460f7e0011836080046195a0011806a80046002200b583d1802d6125600b58075802d601da00b5805a802de005200b78060802de017a00b7805f802de016e00b981cd802e6075200b985c380e8a016f0019005bc01cc072900b581b4802d60032036a8008c2714002303c70008c20cc002300190008c01cc18c5000b83668002e0006000b840e8002e1036000b819d8002e0672000b80028002e0016001181878004601860011806080046017a0011805f80046002200b583d1802d601d600b58076802d6024e00b58049802d60fe600b58614802d6016600b58027802d6179a00b58426802d60d8200b583f7802d6195a00b58418802d601aa00b5865c8005a009f033b0027c013c016b02cb005ac01cc016b0539005ac00740a7900b3819d802ce016600b581d0802d6073200b581d3802d60596001c8059c00640167007301c94024e06760093819c8024e0fee00938049802ce179200b38057802ce046e00b38165802ce016600b584f1802d604c600b583da802d6106a00b58484802d6100a00b58112802d6100208528059c251c016706110059c00740a0d00af85e4802be067600af819c802be10b600af84a1802be0ffa00af8131802be100200af841a82012012700190049c01cc01270bd50049c1ff410b5001780938005e05da0017847a8005e12ba0017800b82a520023081d0008c206c0023033b0008c01ec002305690008c0044012706c10049c03541959007b8165801ee00e6007b8309801ee0a16007b831080076044a09528005c073c001700030005c20740017081b0005c0cec001703390005c0014001707bd0005c0354001700df0005c06c4001701c70005c326c0017081f0005c002c003b07a3000ec24ac003b00eb000ec03b4003b001d003dc2f3400f707f7003dc1fec00f707ff003dc200c00f708a3003dc01ec012700930057c0274015f00ad0057c2504015f084b0057c1f1c015f08a10146402b6003200ad80398159a013b0127004ec00cc013b0195004ec2a6c013b0a95004ec2afc013b0677001b401360676004d819c8013601da004d8075801361256004d80e7801360d9a004d84c8801360d76004c8049c148401270019028e401ee06e2007b800c80dd2009b01270026c00fc009b0a9b0026c2a54009b0c1f0026c00dc009b06ad0026c19d4009b06770057400760676001d819c8007601da001d8075800761256001d83d180076039e001d83de8007601be001d806e8007601b6001d806c800760d9a001d840e800761036001d836080076003a004d801780136009a007b8014801ee0d36007b834e801ee0d3e007b8559801ee16ba007b8191801ee009e007b8039801ee0a72007b82a5801ee0f8e007b8655801ee0522007b83c6801ee058208f08027c14c4009f0019029a401360f46004d8344801360d1a004d86088013615de004d8021801360032004d81a28013606be004d81cf8013606aa004d815382fca008703a10021c0f040087034d0021c0d5c008703610021c0aa417e5002980e7800a60f7a0029806a800a6024e0029865c800a60d82002980e3800a61936002980d8800a6006e0029854a800a6160a0029808d800a6023a002980148010e033e004380d08010e154a0043843e8010e032e0874801bc326c006f0017001bc044c006f0111001bc28f4006f019f001bc0684006f087d001bc21d4006f0191001bc05b4006f01970552400c615360031854a800c605ca0031800b800c600420031847a800c6106200318422800c610860031810b800c60e6a003183ad800c6054e0a148017c1b04005f01270017c073c005f07bd0017c071c005f0c9b0017c06c4005f00d70017c0354005f06cd0017c0bb4005f000d0017c24e4005f0a9b0017c044c005f0c1f0017c046c005f011d0017c25bc005f06b90017c1adc005f09df0017c2794005f0aa50017c2a3c005f0b010017c1b7c005f068b0017c1a74005f06fd043f400760d82001d819d800760672001d80768007601d6001d8495800760f46001d80e7800761036001d83de80076038e001d864d80076103e001d80d88007601c2001d806e8007601aa001d806c800760d9a001d840e800761322001d801b80076046e001d81658007600e6001d800e800be005e003180188010e0c3e004385e18010e074e0043829e8010e0f8e004383ff8010e0086004d84018013600f6004d8451801361a6a004d86588212a006300ed0018c03ac0063075d0018c089400630a850018c1ed4006309090018c28bc0063025b0018c0c04006300310026c0124009b00430026c1a6c009b06a10026c152c009b03ff0026c11dc009b0aab0026c02bc009b02a90026c1d6c009b07350026c0b94009b02f3050f401260d1600498347802ba008701270021c32e400870c9b0021c00fc00870a950021c005c008701130021c044400870c1f0021c28f4008706b70021c1ab40087019f0021c2acc008700ad0021c1be410f9003f864d800fe0236003f808e8231a006301270018c326c006300210018c304400630a950018c1a2400630031001fc046c007f011d001fc132c118d002f840d800be039e002f83de800be01aa002f8093800be1972002f8360800be0676002f819c800be01da002f8075800be038e002f864d800be0362002f8071800be0d9a002f840e800be12c6002f8355800be0346002f857b800be0172002f83f3800be160a002f834f800be0d1a002f8341800be0336002f8089800be16b20874800ec1b04003b0127000ec03ac003b01cf000ec1ef4003b01b1000ec1b34003b02ed000ec24e4003b002f000ec0ba4003b0113000ec0444003b0803000ec0074007f0bf7001fc1ffc1785) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xb381cd802ce170203a28027c206c009f01270027c0ce4009f033b0027c03ac009f07a30027c1b34009f081d0027c0bb4009f07a50027c024c009f07f30027c30a4009f00b30027c013c016f0951005bc2134016f07ef005bc20c4016f0959005bc0164016f00d5005bc32b4016f06af005bc1b0c016f0c11005bc2294016f0b27005bc2dac016f0211005bc07e4141900378093800de01da00378075800de05ca003780e7800de0d9a003783de800de01aa003780d8800de038e00378605800de15360037860f800de02360037808e800de005a00378197800de154a00378198800de148200378139800de0a96003781e0800da00f70005003dc0f1c00f70659003dc1e9400f7081f003dc02dc00f7) (ReplayFast.packedGroup 2 0x2e0006000b840e8002e1036000b819d8002e0672000b80028002e00160037815d800de0eb20037839e800de04760037852a800de166600378172800de0e2e0037805a800de05be0037803d800de0f4600378495800de006e004f81878013e0186004f80608013e017a004f805f8013e009e))))
def a20 : List (Nat × Nat) := [(5,0x7f03f01f20f2078830015a0a203f81f40c004101800b0040011), (8,0x4001e40f1074035019e0c50580288108070), (11,0xaa8110027813408a030010004400c004), (14,0x7883b818a0be05d82dc15e0ad051027c07402e), (20,0x3f819e0c003f81f40c8054027813408a04101f00c00520220100048022004), (23,0x1fc0cf06002a00fe07d032015009e04d022810407c0300148080032011), (24,0x16a02200f907082480a004d0180080030012008803800c004), (31,0x2fc0fe06782000fe07d032015009e03e01b808802400f), (33,0xf9070018009003600f0070030013), (36,0x4d816c03e01c00dc04c013), (38,0x7142fc17c09b04401fc0cf03f81f409e04d02080f806e0300110080024011), (73,0xbf21c507c83c81e20cf06602f815a0a204901800a804801d00d805c01e), (78,0xbf05f025c11004001fc0fa06402a013c09a04501f00c005e0220100048022004), (86,0xe283e41e40f1070833c15a0a8051012005c028), (87,0x2fc87141c00cc05701800a802e), (90,0x4001f20f207883a019e0c505c02c0144084)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9384f18024e103e009384468024e1142009380488024e061e009380618024e0182009382718024e0b52009380f3831ca012301cf0048c1ef4012301c70146401ee039e007b8001801ee1036007b8093801ee0676007b819c801ee01da007b83d1801ee0eb2007b815d801ee103a007b8176801ee05be007b84f5801ee00f6009181598024612f600918144802461712009181bf8024612da0091806180246170a00918172802460f7a0091806a82a6a00f70003003dc0cec00f70759003dc0aec00f702df003dc27ac00f7081d003dc0a4c00f707a3003dc001400f7007b0048c0c3c012300c10048c02f4012300bf0048c0244012709e30049c0a9401270b3b0049c02d4012707d30049c299c0127074d0049c1d24012702390049c1df40127077f0049c09440b41009182d2802461a3605b0803dc207400f70293003dc0b7c00f701cf003dc1b3400f702bb003dc206c00f707bd003dc035400f700df003dc038400f701b1003dc071c00f7007b0048c1f1c012302a50048c2cec0123088d0048c299c0123032f0048c24bc0123031b0048c0c9c1175007b80e7801ee0676007b819c801ee01da007b8075801ee1256007b83d1801ee179e007b85ea801ee0a4e007b81be801ee0ffa007b8026801ee013a007b842e801ee1a36085a803bc00a400ef02bb003bc002c00ef0bcf003bc000c00ef0005003bc174400ef0bd3003bc175400ef02df003bc200400ef07fd003bc01dc00f700c1003dc02fc00f7085b003dc346c0b65007781c0801de070600778294801de17a600778400801de0ffa007783fc801de10b200778426801de0fde00778418801de103a0077819d801de0eb20077815d801de05be007784f5801de12f6007782e9801de103e007780e7801de0d9a00778149801de179e007783fb801de0ff6007783ff801de10660077840d801de0672007783de801de01aa00778092801de0362007780e3801de00ea007782e2801de0f8e00778152801de167600778446801de14ce00778197801de125e0077818d801de064e08ba803ac248c00eb02ed003ac039400eb00e7003ac03a400eb0129003ac331c00eb0be1003ac257400eb08f5003ac279400eb0a9b003ac2d2c00eb0681003ac22e400eb0101003ac0644023d00298005800a6000600298002800a605da00298014801d60716007582ea801d60bba0075801b801d60f4605ca8014c002c005300030014c206c0053033b0014c0ce4005300050014c1b34005300750014c03ac005300ed0014c00a400ef0945003bc2f2400ef0387003bc0e1400ef052b003bc157c00ef0263003bc1b0400ef0835003bc32b400ef0805003bc035400ef0801003bc013c00ef07fd003bc20c400ef07f9003bc1fbc00ef08590426400a600060029819d800a6067200298076800a601d600298495800a60f4600298366800a6103a0029840d800a6000a0029816f800a605260029803b800a60ed200298177800a60ee2002981b2800a606fe002983df800a6054a00298014801ee0fa6007b8061801ee05660b88803bc0cec00ef0339003bc03b400ef07a3003bc206c00ef02ed003bc00dc00ef055b003bc2f5400ef0527003bc0df400ef06c1003bc1ff400ef0cad003bc1fe400ef00d5003bc216400ef004f003bc213400ef07ef0418401d6179e007583fb801d60ff60075840d801d6067200758176801d60702007582e8801d617a6007582ae801d60a52007581c1801d6100200758360801d60ffa00758656801d60ff20075806a801d610b200758426801d60fde00758418801d6006e00758412801d617060075809482572006f081d001bc0a4c006f02df001bc0cec006f0339001bc1f1c006f09e3001bc0ae4006f02a5001bc098c006f088d001bc25ec006f0afb001bc28a4006f07d3001bc299c006f07b5001bc27ec006f027b001bc1f5c006f077f001bc1e4c006f091f001bc27cc006f0a4f001bc09a40f49000b80018002e103a000b840d8002e0676000b80028002e001600378407800de006e0075815d801d60eb20075839e801d604760075852a801d613fe0075838b801d606020075805a801d6066e0075816f801d6122a0075832d801d60cce007583e3801d6052200758495801d6104600758446801d6176a00758445801d60582007583c6801d6105a0075845f801d6043a007580c7801d60c2a007582fe801d6017e00758019825aa006f081d001bc01dc006f033b001bc0ce4006f0037003ac1e8c00eb00eb003ac01d400f7030f003dc030c00f700c1003dc02f400f700bf003dc024c00f707f3003dc30a400f7007b0048c17f4012306230048c1854012302cb000e401ee0032007b8039817ca00ef07c5003bc0064079d0075819d801d606720075801b801d601da00758407801d6196e0075840e801d610360075803a801de122a007782aa801de079a00778425801de0b36007783e3801de057200778148801de114600778446801de10060077859c801de0ffe0077819b801de0ff6007783de801de0fee0077806a801de0fe600778027801de109a007783f7820c200eb033b003ac0ce400eb00ed003ac24ac00eb07a3003ac203c00eb0cb7003ac248c00eb0805003ac006400eb0073003ac161c00eb03c3003ac194c00eb054d003ac2ef400eb0825003ac17cc00eb0823003ac200c00eb07fb003ac00cc00eb0195003ac228c00eb07f7003ac1fcc00eb084d003ac1fbc00eb0831003ac013c00eb0099003ac239400eb0abf003ac01dc00eb0075003dc249400f70091047a4013e024e004f865c8005a006f080f001bc32dc006f0923001bc2074006f081b001bc0cec006f0339001bc0bb4006f0bd1001bc1644006f065b001bc197c006f0833001bc228c006f06c1001bc0064006f0073001bc208c006f0647001bc318c006f05f9001bc0394006f00e7001bc04a4006f00d5001bc0264006f0121001bc0304006f0033001bc0654006f0c19001bc32b4006f08e5001bc2afc006f06b1001bc01dc006f09db001bc2494006f00ff001bc1c14023d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x21815580f72001700030005c20740017081b0005c0cec001703390005c00140017000b0010c00a4004302bb0010c1d64004300770010c1e8c004301270010c01ec0043038b0010c1774004305cb0010c0b7c004302930010c278c004302a50010c098c004300b50010c25ec004302390010c1f4c00430a670010c16ac004307d70010c0c6c004300330010c124c004306cb0010c008400b30a95002cc0164012700d50049c2a2c012706af0656401ee0006007b819c801ee0676007b803b801ee01d6007b8495801ee0052007b8005801ee179e007b83fb801ee0ff6007b83ff801ee1006007b8451801ee103a007b840d801ee000a007b803d8024e128a009384258024e070e009382ed8024e0f8e) (ReplayFast.packedGroup 2 0x2cc073c00b306cd002cc1b0400b300d1002cc037400b301c7002cc279400b308bd002cc021c00b3019104bc400a605be002981498008600420029858b80d2a004300210014c0acc0053097b0014c119c0053029f0014c0abc14450021850d80086166e00218153800860fa2))))
def a21 : List (Nat × Nat) := [(5,0x1fc0fc07c83c81e20c005101fc0c004101800b0040011), (16,0x8003e41e40e1068033c1980a00260078038018), (20,0x3e41e40f1070833c1980a00260078038018), (27,0x7141f80f907903c41c20cc06483001580a80510248120030), (39,0xaa8110027813408a0300148080022004), (44,0xfe070033018007f03e81900c005e027813009204101f00c0052011), (58,0x1d58d625540bf05382200fe06a031410007f03e813c09204501f00c0040011), (72,0x35783f81c80e006001fc0fa06e03201800a804f02080f8060020)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa9b0016c0b9c005b078d0016c2e64005b06710016c2af4005b00330016c00b40173021d005cc272c017303970431401c6103600718034801c60d860071817a801c602ca00718095801c603a200718038802e6063e00b9840e802e6067600b9819c802e605da00b98531802e614ba00b983b0802e6041200b9805c8030601d600c1807680306017e00c1840780306196e00c18000803060f8e00c184f180306057200c1813180306111a00c184a8803060f5e00c180608035e0eb200d7839e8035e047600d7853f8035e04e200d784558035e19be00d780ed8035e0e5a08c88060c0a44018308070060c1b0c018302f50060c0744018300710060c0bb40183000d0060c32b4018307bd0060c1acc018306c70060c0c3c018300c1006bc28cc01af02f3006bc034401af0317006bc04d401af00d3006bc1ffc01af0803006bc212401af0267006bc07d401af09fd05104034e0ff600d385e18034e177e00d3811b8034e044a09088068c2aec01a3017505484003601aa000d80c0800360f62000d8061800360222000d8401800361512000d83ff80036001a00d183fd803460fee0bcc8000c203c00030cb70000c248c000308050000c04ac000302ed0000c2ef4000308030000c0f0c0003054d0000c2094000307fb0000c1fdc000307f30000c2134000307ef0000c20c4000300c30000c05cc0003095d0000c005c00030001054d4030e0f6200c3855d8030e028200c3809a82e62017f01d1005fc1b34017f0c17005fc0604195900b9818f802e605da00b9817a802e614c600b983b0802e614ba00b9840d802e600d200b980b2802e6025600b98038802e6103a00b9819d802e6067200b98002802e600c600b983e3802e613c600b98131802e6017200bf83ac802fe0e7a00bf811d802fe14fe00bf8138802fe115600bf866f802fe03b600bf8396823220173031f005cc0bb4017302f5005cc298c017302f9005cc2974017306c3005cc04ac017301d1005cc01c40173006d005cc203c017303c9005cc164401730551005cc32dc0173000d005cc248c01730833005cc1ffc017307fb005cc1fdc017307f3005cc2134017307ef005cc20c401730959005cc035401730cad005cc1ef4017306c7005cc0c3c017300c1005cc02fc01730c6d02fc401b617a2006d8361801b602ca006d8095801b603a2006d8038801b605da006d8366801b6195a006d806a801b601ae006d80c0801b60f62006d855d801b6029e006d80a1801b6026a006d85cc801b6186a006d84e5801b61066006d83ff801b60ff6006d83fb801b60fe6006d85e6801b6109a006d8006801b60fde006d84ac801b61062006d8345801b60d120a8e8034c1b0c00d301650034c074400d300710034c2bac00d3013f0034c060400d301750034c003c00d306b306564018e0d86006380e88018e0c8e006385de8018e0d9a006384198018e195a006380c08018e0f620063855d8018e029e006380a18018e026a0c348005c000c0017081d0005c206c0017033b0005c0ce4001700050005c002c00c702fd0031c01b400c700690031c018c017300b90061c02f4018709450061c0e1c0187041f0061c1244018704e30061c1f1c018709e30061c098c0187075b0061c0aa4018707350061c222401870a150061c07a4018701ed0061c09c4018707a50061c1dd40187027d066f402f605be00bd8149802f6016600bd858b80cfa0167033b0059c0ce4016700b3005ec0a94017b0263005ec25ec143500b9840e802e6103600b9819d802e6067200b9803d802e60f4600b9805b802e6018600b9805c802f6017a00d183e38034613c600d18131803460eb200d1839e80346047600d1853f8034604e200d180ec80346115600d181f78034607c200d180ed8034619be00d183b0803460e5a08c88061c1ccc0187072f0061c1f2c018703590061c1d8414e500bd840d802f6103a00bd819d802f600f600bd83d1802f6016e00bd85e4802f6067200bd8076802f601d600bd8495802f6017200bd83e3802f613c600bd815c802f6052200bd8131802f6111a00bd841a802f6167200bd8402802f6066e00bd8400802f60ffa00bd83fc802f60fea00bd805e8030e01a200c384a88030e0f5e00c380618034e08b200d382618034e0eb600d380478034e00ee00d381068222201a303ef0068c132c01a303610068c214401a304690068c1d6c01a307ef0068c1d8401a307350068c20c401a30b7d0068c20a401a301db0068c298401a30a5f0068c1dfc146900c3840e8030e12a200c3806180346061e00d186078034612ea03e08061c2074018709510061c206c0187033b0061c030c01a3075b0068c023c01a300d10069c01dc01a7020d044440346103600d185938034619fe00d183f980346038e00d183fb803460ff600d183ff80346100600d18451803461a6a00d1814680346109600d180c8832c2018706cd0061c103c018708a50061c1b04018707f30061c0344018707f70061c071c018707fb0061c1ffc018708030061c228c01870d350061c0a340187084b0061c0644196100bd816d802f6055200bd814d802f604de00bd81ff802f607de00bd81f0802f60eea00bd8427802f619be00bd84a8802f60f5e00bd80fe802f6108600bd813e802f604f600bd8505802f6131a00bd83c6802f60e4e0b2c805cc141c01730445005cc12cc0173075b005cc1cd401730077005cc07f4017301f9005cc34a401730b29005cc262401730a15005cc1c840f4900b7816f802de052600b7800c802de016600b7858b80d1a016700990059c0acc0167097b0059c24f40167029f0059c0abc16cd0099859b80266143600998153802660fa200998155824ea012704250049c13ac012702a70049c0acc1435007b8014801ee078e007b8226801ee0a16007b825c801ee0eb6007b839a801ee00ee007b80fe801ee03f2007b8694801ee1652007b84c4801ee142a007b839081e9200ef0761003bc1cd400ef0a87003bc297c00ef0b2f003bc254400ef01db003bc1ebc00ef07a5003bc07a41415) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x23b0016c0354005b01810016c29fc005b09ff0016c222c005b0b430016c1ec4005b0abb0016c0b94005b08ab0016c0b04005b014f0016c050c005b01350016c2a24005b) (ReplayFast.packedGroup 0 0x16c1b34005b006d0016c32b4005b07590016c1cf4005b))))
def a22 : List (Nat × Nat) := [(0,0x1f80c8051024810007c03081780a804f026812008a0300100064022004), (5,0xfe07e03e41e40f106002880fe06002080c0058011), (6,0xe0414105402000c205e02a014009a0450180080032011), (22,0x1abc1f20f207883b81d00e406803301920c0056828812408404001fc0fa06102f014009e04c02281040700300160080032011), (49,0x1f80cc06403000fe06102f014009804802080c0040019), (52,0xc003f818409e04902080c0032011), (54,0xf206603001500a204902100fe07d030813c09804502080c0032011), (56,0x1c507f03f01f20f2078830015a0a205082480fe06102080c0032011), (59,0x3c819e0c5056828814009f04e8268132092), (61,0x1f20f2078833c1980c505682881400600260078038018), (73,0x8003e41c20d0067832015c0a002400b803c018), (76,0x1c508003e41e40e106f03401980c80500248038018), (89,0x38a10007c83c81c20d006783301400920278078038018), (91,0x7141f20f2078838419e0cc056828814004f0240078038018), (94,0x38a0f907903c41c20cf06602b014004f0160078038018), (95,0x3000fe07d030814009e04d02080e0060020), (97,0x1c08d5e16004001840bc0540280134040019), (104,0x10006102f01600a0038010006402c014), (105,0x32e03c41dc0be056823807402e)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1713 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1713 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1713 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1713 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<256) : outRef i%2≠0 → outRef i/2<1713 ∧ newAt (outRef i/2)=i := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<256 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<256 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<256 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<256 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<256 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<256 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<256 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<256 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<256 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<256 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<256 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<256 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<256 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<256 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<256 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<256 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<256 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<256 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<256 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<256 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<256 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<256 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<256 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<256 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<256 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<256 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 49, newAt (1664+i.val)<256 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1713) : newAt i<256 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_13 : i<832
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
          · have h := newPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
  · by_cases he13_20 : i<1280
    · by_cases he13_16 : i<1024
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
      · by_cases he16_18 : i<1152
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
          · have h := newPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
    · by_cases he20_23 : i<1472
      · by_cases he20_21 : i<1344
        · have h := newPg20 ⟨i-1280,by omega⟩
          rw [show 1280+(i-1280)=i by omega] at h
          exact h
        · by_cases he21_22 : i<1408
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
      · by_cases he23_25 : i<1600
        · by_cases he23_24 : i<1536
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
        · by_cases he25_26 : i<1664
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg0 : ∀ i : Fin 64, outRef (0+i.val)%2=0 → outRef (0+i.val)/2<7910 ∧ wantedMask (0+i.val)=rootMask (outRef (0+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg1 : ∀ i : Fin 64, outRef (64+i.val)%2=0 → outRef (64+i.val)/2<7910 ∧ wantedMask (64+i.val)=rootMask (outRef (64+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg2 : ∀ i : Fin 64, outRef (128+i.val)%2=0 → outRef (128+i.val)/2<7910 ∧ wantedMask (128+i.val)=rootMask (outRef (128+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg3 : ∀ i : Fin 64, outRef (192+i.val)%2=0 → outRef (192+i.val)/2<7910 ∧ wantedMask (192+i.val)=rootMask (outRef (192+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldEq (i : Nat) (hi : i<256) : outRef i%2=0 → outRef i/2<7910 ∧ wantedMask i=rootMask (outRef i/2) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.H2 := by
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
