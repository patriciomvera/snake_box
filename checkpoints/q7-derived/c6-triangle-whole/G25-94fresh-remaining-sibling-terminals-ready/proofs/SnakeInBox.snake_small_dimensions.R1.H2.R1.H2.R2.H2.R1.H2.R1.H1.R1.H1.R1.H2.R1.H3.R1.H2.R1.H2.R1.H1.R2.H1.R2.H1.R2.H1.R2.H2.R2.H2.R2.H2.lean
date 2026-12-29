import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2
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
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x4cfd30e059c3c605b016a0f7818d063933e04683a80474122146d30c02483a4024c09502500bc0ec80bb0ec40770f6c0750f5c08d023808f045809102400ae02c40ab068c188060c0470658189061418401a8069056c1520524145051002803a80e903300b7000c0c202e00b402cc05e else 0x220c2d724d02da21fc2d521f89c122042d6220087d4f213a84dd53424c441701f3817405cc1724e9d3414c401281edc12b04b08a522793734d853404c3c09a1ed409b027009e02740c71f7407e1f6872a0b4c4f80b242c80b342cc13d44f40b182d00b3c4f713d82c717fc5fe0b2c4f3) else (if page < 3 then 0x5d817a06b4cf233b8cb204e0c693148bcf0100bdc2f6803d2f4d41550213fc4f713cc4eb13794d9d3464c546f71be07001cac9f12ce4b3827146db1b909c729c06df270c6dd1b809c42bf89c629bd3db1430510149c5264f693aa4ddc3c90f287d10f383cd0fb83e729d87e94f653a9 else (if page < 4 then 0x2738df624f893d25094b551213074b30ddd30a488d2230892317c88f224547d50e929851893e34f453b24dfd36d4d3131b1c347151c4470f36006eb1bc06ea33dccf5183460c3540502141c5013164503347c2eb0b942e40ba02e70b88c4d0ba82e90b8cc50313c2e632c4cb04c60cf8 else 0x36d0e252e90ba736ccbaa36d4e262eacdb6389ce5a53654b450513ea4ee13864dc93524c88b302cb0b2a2ca4b27360d4d84d44b18398cb052c1cd6437ad4b250c14124fa13d64ed93702a4ca8e2a40a8f3550d56377cde03908a7f350d3d54ed49da376d4b738089cd2728cfb272c9cc))) else (if page < 7 then (if page < 6 then 0x1b550604174f4817cc5fa17d4f5f145503013884f11390fc73edc2b90ae82bd0af02bb3be4ef83d4ceee3bc8ef13d34f4c3d2cf9205ec17c05f4f903e0cf7f3df813904e813b04f0f603d40f093bd40a402940a63c1cefb3bdd4bb4a7cb732da0b652e84ba22e94db12e8cba636c8ba9 else 0x2788fc64390fc1442cfc04374fc44470fc33ef1109442111d3de49b226ec9b926d49b44334f9443390fa432d10c24a092f24b492a24acf6542e50b842dc8983cfd0fd43e10f421d487721d90b33c287d343450c91eec7173ee502f3ec0faf417cfb240a90703ed102d40b10591b286cb) else (if page < 8 then 0x2fa90882e4cb9d2e5cb962e54b942ec8bae2ee0baf423d08a424508b2eecbb14248bb54230bb7455d08e44bd16e424107b448914b44790754531078447d16541e912145291664100aef2bccaf02bc4b102c4d1032c48b0e2c451624404a954020a602990a612988a862a28a892a109e1 else (if page < 9 then 0x47ecd6c359cd6841a106d419d1eb352cd463528d4740e903f40e51ca3f44fcb47111e546f8fd03f3d1f547051c047891e147f11f63de8cea3398ce933a0d033408cff341d1b032a8cac3dbcf6e4684f72467d19e46751d34714c49310cc473114f173c5919a465d19246a8be52fb0beb else 0x44a512b47f920044a112e480512a47f525b44b11ff49a4df237c4def37c111444591ee444d11944551ed4949118445d1ef499cdd337550ec47411cd473124f473d0f047392583718db836bcdac36acdaa425109542612024259203481522535f8d7935f508242111f842191fa421d081)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x1fbc7cd1cd46f1184c5080e8c2ec06d0166035d186462918c463d2783a1ce863a14e843a0d241491127339f0e7a48ed23d49bce60397116b45a916c3960e573958e55395115b48b126338fce3d4549151454d25e38dce233884e1d3880e1f387913548352094981137483126d3800dfc else 0x9f427b08a0226088c22208782b50ac82ae0a9029d0a5428c0a04271092823b08181f30778ba053854dd47c8cec4640bc6460cb9f4584af74518a6a3a50e8b3a00e64396ce4438f0e283818dfa37b0de13744dc536dcd8735d8d583498cc13180c0b2d10b252a849fc274c94422c4893) else (if page < 13 then 0x26b09a8269099e265898b25fc97525a8925248891e2464913242c90323e88ed00008be1ec87b01eb47a01e4c7821d886c71b106c01ad86ae1a8468c1a04658191c5f017b45e9177c5d8173c5c616e45ae161c57715104dd13684d613304c512bc4a5125846d117842710402a10a24287 else (if page < 14 then 0x5425660597c6d6596d65a5959655594965153bd64f59382c253880153994e4a391ce3438c8e17384ce0f3678d9b365cd933634ce2337ccdb3324ca6328cc9f326cc953234c3f30f0c3830b8c263050b8a2e1cb832df8b782dbcb612d60b4e2ba0a5c2964a552930a4428c4a2728709af else 0x1ce87390ecc0e8017402539fd6c556e0e295b056c056a16bd37915a05ae559f5ae0dc7567159b5acd6b236e56b05abd6ae562d58a356d5825a94d3955f0d295a7569b55bd6985a58caf5a4d6925a4555c556d6862e796825a0567d59f167859dd67359c966e59b566959a1514544c738))) else (if page < 17 then (if page < 16 then 0x40d10e745250334520ff3430917442f915f42f515642e90b642d10a44284fea3f64fd53f50f253f7cf313b50eaf34ccdc238e8dc82f88be11cdc2f001540102f28609180c60824e460724d8af913f888813e8a9a221ca6e13ec8860eb43c21f303bb1f203bc1f18a0227fc7c100d87bf else 0x2c04e1c2fb95c556e4e9500191105370ebf2c90c4e536d21a5a3968c5a2d256495527d441d10649a910549a126643610db46ed0da49710d9496525742fd1a743051a6494d0c0469525049390a0496925149350573f4cff03fbcfee3fb4e992f00bc3418d10e4591062443516340d9159) else (if page < 18 then 0x38883a7369ce4f0b00de224b0b142a30d0f46fd09e3fd01071850e52047c1190eb03c71c504ed21c8b9139b44e52e6cb901f40b922e384eb2e3c4ea1384fd239d03f6102818c1f3c6d039bc6cf1c1c70e2a486ce39c0b281cd900939c87122a44b821be5125456012d2ef009745e1007 else (if page < 19 then 0x3830e6a39b01820b38fa805b84ef13c0e1b0e94a06537cae93f90fe54554feb3eacff20f1507e5378fec21e8fdb05acfdd3f601a43fa4fe03f14e6b0b14a8b3bd03c41b88096297ca872ef4ff13938a772d0cf743bf8fe65ad4fe13f885322eb4aa039a4fe71b5cf753f5cfde3f08f1d else 0x16c722247b63a4ce892e350bb3a287ba2eb0879)))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x4b812c004c0170d54113004410a042010603e00f603c80e6039000103880de03580ce03300c803080ba02d80b402b80ac02a80a8029809801c807001b806c01a806801980640188060017805a015004c0128046010003800d803400c802e00a002600900220080069007000c93e9ce6 else 0x1fc5881618582160057e15f0197097c06514000630c6049d0b782da01dc2d607d498d266426a0988260097825a094824c00642480918242090023c08d823208c022e0684215087020e083020a08181fa07e01f607d01f007a81e207781d807401c807181c407081c0262c0db04c001b) else (if page < 3 then 0x20e882c20a88262050808201880420087f81fd07ee1fb07ea1f907e21f807de03bc7901e3878a1e200091e107821e0077e1df077a1de07761dd076c1da87661d687581d587541d4874e1d3074a1cc871a1c607161a9865018385e817985e21780027177836117085bc16705940574105 else 0x3020c0603ac0cd3000bfa2fd8bf22fc0025029cb482c18ad82b58aca2990a622980a5e29700bb289005d2858a1428489fc27e89f827d89f4003c07501ac04b27809de277006d27689d627509d227409ce27289c22700195261098025f897801bc92624788982240886220887e21f0854)) else (if page < 6 then (if page < 5 then 0x3b20e9039d0e7239b8e6c022c08538a0e243880e1c3860e163850e123840e0e3830e0a382003502cce063810e0237f8dfc37e8df637c8dec37a8de83798de402b427d3738dae0284da63688da03678d9c36600053578d563548d503528cf03230c683160c4e3128c123040c0e3030c0a else 0x4db936c4c993224c7130a040d27449c927049b926c498815f497125801ec05f48e80a3458115e457115a44a11104438047443110a44110f243c10e442c90ae42a107040e10163f70fda3f60fd6083cfa002bcf9e3e60f963e50f923e40f8e3e30f8a3e08f7e3dc00373d50f483d18f44) else (if page < 7 then 0x597965c5969656594000b5931648591964058f963201e561258095fa57e15f657c95e802fc039026553e54e953454b9524548951a016d518545950e53c94ee53994dc53614ce53314ca019d4be5031408501940450093fe00cc04d4ef13b84ec93b04eb93ac4ea937e4df137a4dd1370 else 0x62318146049810603980c60297ea5fa17e45f897e05f717c65f117c25f017bc5ee804f5e5178a5e197845e097805de80e95de00235d686eb014c1f1081499d0984983049575007e45070a157385cd97345cc973002d57245c897205c7971c0584071000d7045bb96cc5b21690021d686))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x6e61b966e41b886e19b846e09b806df1b7a6dd9b74010db5a6d41b4e6d31b4a6d21b466d11b426bc1ac66b01abc6ae1aa26a11a7e69e9a7869d1a6a69a1a666991a626981a5c6969a566951a1e0435a08032c01d661990e63d98f463c98f063b98ec63398cc63218c663118c26271890 else 0x74b1d2a087c153007dd1402c40510165d0273e9cee73b1cea73a02117391ce2738021d7379cdc09b5cda00a402f001dcd67351cd27341cc27291ca27281c9e7269c8a71d1c607159c5406cc345096c2c9084dc4405adc380115c3670d1c2c7061bda6f51bd26f39bca6f11bb86e79b9c) else (if page < 11 then 0xa3de9c7a49e8279d1e7279b9e627981e5c7959e4e7929e4478f1e3a78e003b77f1de800c405502740f3775802d7721dba76e1db476a1da67689d9c7651d927639d887601d7e02342c175c1d6e75b1d6a75a1d667591d627581d5e7571d587549d4a7521d4474f9d3674d1d3274c1d2e else 0x3ddfde7f71fda7f6009f031408100f4089015dfd47f49fd002ac041026c0a9033dfca7f21fc67f1026f7f01fbe7ef1fba0255fb802dc2897ed1fb20295fb07eb9fac7ea9fa87e9808f025dfa47e29f8400fdf6c7d61f567d51f520055f500125f4e7be9ef602e40617bc1eee7bb1eea)) else (if page < 14 then (if page < 13 then 0x858a160857a15c856a158855a154854a150853a14c852a148851a1448508093850213e84f20fc83920c8831a0c4830a0b882da0b082ba0ac82aa06c81a206601f6064818a050813a04c812a016805200e803200a802200680120028001ffe7ff1ff47fc1fee7fa1fe67f89fe00034091 else 0x8dca3708dba36c8d3a34c8d2a3488d1a344088630a8c222f0020e2e88b7a2c88b1a2be8aca2ac8aa80218a4a2908a2a2888a1a28289f898f892a220887a21c88681c700ae20e883220a88221d287421ce87321c486fa1b686d21b286c21868612182860217e85f217a85e217485b2168) else (if page < 15 then 0xadb2b64ad72b54ad32b44acaaaf4aad2aa6a6f29b8a6da4f693d24f2935a4d493424cc92ea4b892d24b292ba4ac92aa4a8929a4a2928249c926a46c919a462917a446910243c90ea43690d243290c242e90b242a909a424908241e07f40d18f023be8ef23ba8ee23b601ce37e8dda374 else 0x2d1eb472d18b45ad14ae3ab8cae2ab86ae0ab7eade2b72))))
  (v >>> (14*(i%64))) &&& 16383
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x1fc31b05bc1b301bc0de0e0c1c803240d80374004065407601d02c405b80e806842770bd42aa077c27807b018c03702c9059024d08cc2f00b442f70ab81aa051012a06342ab09982a60d6426702200f6078836809ec210010006300f02cb00f4039037c30106e80a80994110071c030 else 0xf343cd0f343cd0bfc3cd0aa03cd02b43cd03f41e40f343cd0f343cd0f343cd01083cd0f343cd0f3438a0bb40fc08443cd0f342f90f343cd06ac3cd03a82c50b841cf04a4279054411b0bc42ee03d42dd05b01170be82a90bbc1a90b542e30cb83000b5829704e42f607041380dc42f8) else (if page < 3 then 0xf343cd0f343cd0f343cd0f343cd0f343cd093c3cd0f343cd0f341c905c80810f343cd0f343cd09f03cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f341d90f343cd0f343cd0f343cd0f343cd00e83cd0f342130f343cd0f3408005e43cd else (if page < 4 then 0xf3438b0f341d70f3406d0f341de0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0d683cd0f343cd0f343cd0f343cd0f343cd09543cd0f343cd0f343cd0f343cd0f340590f343cd0f343cd01e00ce0f343cd0f343cd0f343cd0f343cd0f343cd else 0xf3411a0f343cd0f343cd0f343cd0ba02690f343cd0f343cd0f341db01dc3cd094c3cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f3437509f426c0f343cd0f340580944270054c3cd0f343cd0f341dd0f343cd))) else (if page < 7 then (if page < 6 then 0xf343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f342520f343cd0f342960f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0afc3cd0f342e00f341d50f343cd else 0xf343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f340860f343cd0f343cd0f3403b0f343cd0f343cd0f343cd0f342540f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd) else (if page < 8 then 0xf343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd else (if page < 9 then 0xf343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd else 0xf343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f340720f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0xf343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd07583cd0f343cd else 0xf343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd) else (if page < 13 then 0xf343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd else (if page < 14 then 0xf343cd0f343cd0f343cd0f343cd0f343cd07803cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd else 0xf343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd))) else (if page < 17 then (if page < 16 then 0xf343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd else 0xf343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd) else (if page < 18 then 0xf343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd else (if page < 19 then 0xf343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd0f343cd else 0x3cd0f341dc0f3406b0f343cd0f343cd0d8006c010c3cd0f343cd07683cd)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then (0x8f84663e1118f027807c02000f806802c00e8f02780bc03e010007c0340168f02780bc03e010007c03400e8f02780bc03e010007c02c00ebe01f00d805fe01b00b803e100f805c01f1d08cc7013803c010007403401400647013805c01e008003a01a00a47013805c01e007403401400647013805c01e008003a0140067601f00e806e321118c026007002000c80580280088c02600b0038010006402c0148c02600b003800c80580280088c02600b0038010006402c0088c02600b0038010006402800884032015004d900c805c02b900b80540130806402e015dc03e017003d701b806402fb806402e007dc03e01900bc40120030010004401c00c004440120050010004401c00c004440120050018004401c00c004440120050018008002200e006440120050018008002200e004440120050018008002200c0045100880340134402200f004c401e00d004ef02780bc01f880bc02200f8403e011007c3811c04e00f004001e00a0034f017807c01f3c05e011007cf00f804401f7807c02200f9e011007801ef008803c00fb409a02d006cd016807401b3405a011006cd00e804401b6807402200db402200d002da011006802fa011006802f48124052009c4052011004c2011004800c004001200600249014806401324052011004c900c804401348064022009c8044012007,0xf740f5e0f480ee40e800e1c0db80d8a0d5e0d310d1b0cb70c530bef0b8b0b5e0b480ae40a800a1c09b80954092708f908cd08a008730845081807eb0787072306bf065b05f7059305650537050b04dd04b00483041f03f103c303950368033a030d02df02b102830255022801fb01ce01a20174014700e300b500870059002c0000) else (0x1c4082031014c101880a4023c4082031016c101880b4023c406202d014e202d0148046080c405a029e204101880bf880c405e029c405e029008c101880bc053880bc05a0299784b65e12997847e5e1199784465c0ae01f00c005e02a013003a5c0ae03700f806002f015009a5c0ae03700f806002f015003a5c0ae03700f806002f013003a5c0ae03700f805e02a013003a5a1299684665a1119602b007803001680a804800c9602b00d803c01800b40540249602b00d803c01680a804800c9602b00d803c01800b404800cd603b01780afb01780b40572908fca423b2908cca42232805400e006002901300900112805401a007003001480980492805401a006002901300900112805401a007002901300900112805401a007003001480980112805401a00700300148090011a4052025004e701b80a404fb80a404e007dc05e029013c08184082021c2041010804708104042019c202100c804608084032011c202100e80460808403a011c202100e80660808403a0198403a019008e1010807c0230404201f008e1010807c0330404201f00cc201f00c80470808403e01d8202100f8076100f80740230807c03a019,0xd810d530d250cf70cc90c9b0c6e0c400c120be40bb70b890b5c0b460b300b1a0b040aee0a8a0a2609c2095e08fa08e408ce08b8085407f0078c072806fa06cd06b706a1068b0675061105ad054904e50481041d03ef03c1039403670338030a02dc02ae02800252022401f601c8019b016d013f011100e300b60088005a002d0000)) else (if page < 3 then (0x53819c05e028013c09404600753819c06e02f014009e04a00767813c09600fcf037814409fbc0be051027e102e814409b4c06601b00b805002681280196c09e04d025e902c8144093a40a2049022e2813408a005c5032813408b8a055026811714092045002e28194092045a084ee82137a084d68212fa084b682129a0847e8211da0846682111a0020008203e01e00e0060020a0030008203e01e00e0060020a0030010004101f00f0070020c104081040438208102080c70410204101fc081fc08203ffe03f01b80bff01b80bc03ffc07e03b00fff01f80ec05ffc07e03b01bfe03b01b807ff01d80dc05f0407e02f00fc101f80dc03f0407e037017ff02080fc0770407e03b017c101f80ec06f3b097ce80f403e01e00ec06402a00d4e817407a01f00f007602a00d5d80ec05601bf603b015806e6e12f9b84a66e11f9b01d807c03801b80c804c0169b02d807c03801b80c804c0169b02d80ec03e01c00dc0640269b02d80ec03e01c00dc0640169b02d80ec03e01c00dc04c016b703b80dc02f6e037013805edc0ee03f01bdb80fc06e0279a84be6a129,0xccb0c670c030bd40ba50b770b490ae50ab70a890a5b0a2c09fd09ce099f0970095a0944092e0918090208ec08d608c008aa0894083007cc07680739070a06db06ac067e0651062305f505c7059a056d053f051104e304b504870459044303df037b034c031e030802f202dc0278021401b0014c00e800b9008a005b002c00160000) else (if page < 4 then (0x71037819c05f0207d03881b7e81b409a02de206d02680b7e81b40d602db4858ed2147b4843ed21098103c81c40d36807401e00e00690330190091e40d2049014f10348124053e40e2069014f903881a4093e40d2065014f9034819c053630a9d8c28b63081d8429b61097d8425b61094d8423f6108ed8423361088d801c006102f01700b00500105801c008003081780b80580105801c008003081780b00500105801c008003081700b00500104081fc0c205ffe05f027807ff81840be01fc205f027807ff81840be04fc205f02d813fe817409a01dc205d0268076040f206102cf902c8124033e40c205900ce102c8124033e40c2059024e102c8154033020710308147881840a2011e2051024804708144092011e205102680470814409a011a204d02480478814409a049e205102780470814409e011a204f02480478814409e049c205102781268813c09a011e205102781370814409e04da78447f81bc0be04f,0xb130ae50ab60a880a5a0a2c0a160a0009ea09d409a50941091308e508b70889085b082d0817080107eb07d507bf07a90793077d07670751073b06d70673060f05ab057c054e052004f204c404960468043a040b03dd03af03810353032502f602c8029a026c023e021001e201b401860158012a00fc00ce00a000720044002e0000) else (0x4081f40f20618103e81e40e30207f0308106040fe071020c081fc0e20618103f81e40830207f03c8186040fe079038c081fc0fa0418103f81f40c30207f03e81c6040fe07d03cdfc2f37f0b0dfc26f7f097dfc2537f08fdfc23b7f08cdfc2237e07f02000fe07a03b01b807d7e07f02000fe07a03b017807d7e07f02000fe07a037017807d7e07f02000fe076037017807d7e07f01fc0f4076037017807d0207f037817efa179be8466f80fc04001f40f407402e00f2040fe07d03dff03d816c077fc0f606b01dff03e81ec0b7fc0fa07b035de42c3790a0de426f79097de425b79094de423b7807c02000f207603a01600717807c01e40ec07403401600717807c02000f207603401600717807c02000f20740340160071020790348166040f207502cc081e40ea0698103c81dc0d30207f03c81dff81e40ee037fe07903b815ee212db884a6e00f003881b80d806802800c2040e206f034dbc2c70207f03881bff81bc09e02fde06702780bff81bc0ce04fde06b02780bf881bc09e02f,0xbef0bc00b910b620b330b040ad50aa60a770a480a1909ea09bb09a5098f09790963094d09370921090b08f50891082d07c90765070106d206bc06a60642061305e505b70589055b0545052f0519050304ed04d704c1045d03f903950331030202d302a402750246021801ea01d401be015a012b011500e600b8008a005c002e0000)))) else (if page < 7 then (if page < 6 then (0x1bc0be050027c13409600f70837414209dc105e828413bb80bc05002741340940465e028013a09a04a0230039b80bc050027413409400e6e02f013a09a04a0230039ba0a104e82376813c09c04d824811401ae106c8284133700a004c825812808800c6c02e014009904b0250031b00b804c825812808800c788344162091c10588284123a00a004882381180880086802c012208e0460220021a00b0050024411c08c0086802c01400910470220021a00b00500244118088008688284122089b10508244113a20a104882368412208d044d8824411e089a1048823c113a20910478236c412208f046d0824411e08ddf067827c11f5c09e048023c11408600767027812008f045021801d9c0ae048023c1140860076782bc13e08fcf057824411f9e09f048823ebc13e091047d6027012008d04502100199809c04802341140840066602b012008d0450210019980ac04e02341140840066682b413a08dad04e824411bb20c904c822684132091044d40260120089043021001190098048022410c0840046402a01200890430210011920a904c822724152091044e48264122089c0858f02103c0040010207e03e01e00e0040c0040010207e03e01c00c0040c0040010207c03c01c00c0040810388184083020790308106040f2071020c081e40e20618103e81840830207d0388106040fa071030c081f40f2041,0xfd50f7f0f500f210ecb0e750e1f0dc90d9a0d440d150cbf0c690c130be40bb50b5f0b090ab30a5d0a0709d809a9097a094b091c08ed08be088f0860083107db0785072f070006d106a20673061d05c70571051b04ec04bd048e045f040903b3035d032e02ff02d002ba02a4024001dc01780149011a00eb00bc008d005e002f0000) else (0x7802c415c0ac0540240061e20c10588247c41820b1054f882c415a091f106082c415b820b10568247041620ad054f882c415e091f106082c415f820b10578246c415e0a9048f882c415e0adc105882bc15be20ef05882bfb817c0b005782a814c08ebe05802bc1540a604700bbb817c0b005782a814c02eee05f02c015e0aa04700bbb817c0b0057829811c02eee05f02bc1540a604700bbbc15e0ab053d882bc14e08fbf05882bc14f7e0b105782aec415e0ab053f883b41620adbc05802b41540a404600b3b01780b005682a814802cec05e02c015a0aa04600b3b01780ad055029011802cec05e02c015a0a404600b3b415a0a5046f682c415a0a5ed05682ac14b620ad0558297a815c0ac055828811402aeb05782ac117d60bb05782afac1760ad055dd82bc15a0abe805c02a414c0a404400a3a01700b00548298110028e805c02c01520a404400a3a41520a7052d4829c14a089b605702a014e0a2043009b9c16e0af053f382dc1520a7e405602a014a0a204200938014209e04e0260120020e10608284123c20c1050826784142099048e08284132091e1060828413b820a104e82470414209d04cf0830414209fc1050827c123c20a104f82670414209f04ce0828413e09dbe050027c134096047007b7814009f04d025811c01e,0xef30e9d0e6e0e3f0e100de10db20d830d540d250cf60cc70c980c690c3a0be40b8e0b380ae20a8c0a360a0709d809a9097a094b091c08c60870081a07c4076e073f071006e106b2065c062d05fe05cf05a0054a04f4049e046f044003ea03bb038c033602e002b102820253022401f501c6019701680139010a00db00ac00560000)) else (if page < 8 then (0x72832418a04580030417c0bc05c02c0141820be05e02e01600a00204001820be05e02e016004080030417c0bc05c02800810006082f81780b00500102000c105f02e01600a00204001820bc05c02c0140040808304142041c105882840830106082e4083820b90508106020c105c8287041720b1050c041820bd050e082f41620a180830417e041c105f82840830106082fc143820bf05881070417e0b1050e082fc17204180830417e0b9c105f82e4143820bf05c82c6020c105f82f70417e0bd050ff82fc17609fff05f82ec15ffe0bf05d82defc1760b7057e082fc15e09fff06082fc16f820bf05b827f0417e0b7057ff830417e0bbc105f82ec13f820bf05d82bf0417e0bb05bff83ec17e0bbfa05f02f01760b2055026af81780bb05902a813403afa05f02f01760b204d00ebe81780bb05902a813403afa05f02ec1640aa04d00ebec1760ab01dfd82fc17603bfb05f82ec157f60bd05d80eef41760ab01ddf82f417603bfb05f82f41777e0bd05d82afe01800b905b02a0130038f605f02e016e0b2053025af81700b7059029812c036f605f02e016e0b204b00dbd81700b7059029812c036f605f02dc1640a604b00dbdc16e0a701bfb82fc16e037f705c82dc06f720b705380df001620ae05602a0120030,0xeb30e840e2d0dd70d800d290cd20c7b0c240bf40bc50b950b660b360b070ad70aa80a780a490a1909ea09bb098c095c092d08fe08ce089f08700841081207e307b407850756072706f806c9069a066b063c05e60590053a04e4048e045f0430040103d203a303740345031602c0026a021401be0168011200e300b4008500560000) else (if page < 9 then (0x3fc1c20df067fe03801ba0da06a03300b9c00dd06d035019809c02e7e03741b40d406602700b9fa0dd0668277f41c20dd04ef0837419a09dfd070837419bf00e006c83581a80c802c7003641ac0d406402600b1f00e006c83581a809802c7c03641ac0d406402600b1f20d90648267e41c20d904cf08364192099f90708364193e20e10688247c41a20c9048f883841a20c9f1070834419be20d10668327c41a20cf048f0834419e091f1070834419fe20d10678327841a20cf064f8834419e0cde1068833c19bfe0ef06f833fc41de0d1067f703781a00cf065031811ddc0de068033c1940c602777034019e0ca063023809ddc0de068033c19408e0277703781a00cf063023809dde0cf047813f7c19e08f027e7831c11e04fdf067831c09fbe0cf065831fb01a00cd065031011804cec06e034019a0c40460133b419a0c5046ee833418a08ded06e833418bba0d10668237b41a20cd062ee834419a0c5ed066832c18bd60cf066832fc41d20d1064f403601a00c90630310091d00d006483181880880247403601a00c90630220091d00d8068032418808802474832418a089d90648314113d20d90648317641a20c9062ec832418e0c5e7067832418f9a0c504281179419a0c5022ea833418a045,0xe7e0e4f0df90da30d4d0d1e0cef0cc00c910c3b0be50b8f0b390b0a0adb0aac0a7d0a4e0a1f09f009c1099209630934090508d608a708780849081a07eb0795073f06e90693063d060e05df05b00581055204fc04a604770448041903ea03bb038c035d032e02ff02a9025301fd01a701780149011a00eb00bc008d005e002f0000) else (0x1fe0ef06782bffc1de0e7057ff83bc1ce0cfff07783ac19fe20ef06782bffc1e20ef057ff83c41de0cff1077839c15fe20ef073833ffc1e20ef073f883bc1d60aff107783ac19ffe0f107783aff01e00ed075039015806cfc07803b41d40cc05601b3f01da0ea072033015806cfc07803b41c80cc05601b3f41da0cd056fe83b41ca0adfd076839419be20ed06682b7f41e20ed056f883b41ca0adf1076839419bfa0f10768397f41da0eb056f883b41d60adf107683ac19bfa0f107683afe01d20e60720320150068f807803a41cc0c805401a3c41d20c9054fc83c41d20c9f90748394193e20e90728327e41e20e9072fc83a41ce0c9f1074839c153e20e90738327e41e20e9073fb03b81d00e706302980cde80ec07403941880a40324001c20de06e03601a00608003841bc0dc06802800c10007083781b00d00500182000e106e03601a00a00307083641a20a1e106e8344143c20dd06c8287841ba0d9068f0837c1a20a1e106f83641a3c20df06e8347841be0dd06cff03801be0da06b03380bdc00df06d035819c09e02f7f03801be0da06b02780bdfe0df067827ffc1be0d704fff837c1ae0cfff06f836c13ffe0df06d833ffc1c20df04ff0837c19e09f,0xe0d0dde0daf0d800d510d220cf30cc40c950c660c370c080bd90baa0b540afe0aa80a520a2309f409c5099609670938090908da08ab087c084d081e07c807720743071406e506b606870658062905fa05cb0575051f04c80471041a03c3039403650336030702d802a9027a024b01f5019f0149011a00eb00bc008d005e002f0000))))) else (if page < 15 then (if page < 12 then (if page < 11 then (0x29c04f4a025a1010cf807e7403b3201993009c880463c01f1a00d89004c041e20e1060c041f20f1060c041fe0f1060c041fe0fd060c041fe0fd078c001fe0fa07b03b81bc07e8003fc1f40f607702f80fd0007f83e81ec0de05f01fa000ff07d03b81bc0be03f4001fe0f6077037817c07eff07b83bc1bffe0fb07b837ffc1f60f7077c001fa0fa07a03b017807c8003f41f40ec06e02f00f9fa0fb0768377f41f60f506efe83ec1ea0edfe07e03ec1e40ea06d01ebf01f60f2075036817407aff07d83ac177fa0fb07582effc1fa0fb05dc001f20f607a03a01b00788003e41ec0f407402e00f10007c83d81e80d805c01e2000f907b03a01b00b803c4001f20f40740360170078f907b8364173f20f707a8367e41ee0f5074ff03e01ee0f206b02d80edf00f707903981ac0b603b7f83dc1ce0b7f907b839c16ffe0f907b82dffc1f20f7073fe03e01ea0f207203500e90007883b81d80e806801c2000f107703b01d00b00387883b81d80e806802c00e10007883b81d80d005801c2000f107703a01a00b00384001e20ec0740340160070f107483441630107883b41a3e20ed0748346020f107683a7c41de0d1058f883bc1da0d18083c41de0edfe07803bc1d40e606701bbf81de0ea073033815c06e,0xe8a0e750e600e4b0e360e210e0c0df70de20dcd0db80da30d730d430d130ce30cb30c5c0c050bae0b570b000ad10aa20a730a1c09c509960967093808e2088c085d082e07ff07a8075106fa06a3064c061d05ee05bf0569051304e404b504860457040103aa035302fd02a6024f01f801c90199016a013a010b00dc00ac00560000) else (0x7c03201200780240043c01900900380120021f00a804801e0050010f005402400e00280086602a012004c01400432015009002400a00215c0a804800b8050010fe04982400fc010fc04982400f8010f804982400f0010f004982400e0010e004982400c0010ce049824009c010cc0498240098010c80498240090010c00498240080010ae049824005c010ac04982400580109e049824003c0109c0498240038010980498240030010cf062830409e045020f10383ba0dbf3c19dcf027714189c5022704181c10206ec175bb01d6dc16db701b404103fe07ffd03efd81efe40f3ee077f503af881c7bc0dfda06deb035f481a79c0cfca065e1030ef817f740bbb2059d1028e68137240938e047bf01fde80f6e407362031af017d680b6ac05752029,0x90f08c6087d083407eb07a20759071006d40698065c062005e405a8056c053004f404b8047c0440040403c8037f03690353033d0327031102fb02e502cf02b902a3028d02770261024c02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000)) else (if page < 13 then (0x3f015c09303e00bbe015c09303c00bab81260730177802b81260700177002b81260600176702b812604e0176602b812604c0176402b81260480176002b81260400177f02b012607e0167e02b012607c0167c02b012607801656024c0e602cf0056024c0e002ce0056024c0c002cce056024c09c02ccc056024c09802cc8056024c09002cc0056024c08002cae056024c05c02cfe04981f8047f809303e008fe0126078011f0024c0c0023cc049813004780093020008eb812602e011ff027812607e00f7e027812607c00f7c027812607800f78027812607000f70027812606000f67027812604e00f64027812604800f60027812604000f57027812602e00f56027812602c00f7f027012607e00e7e027012607c00e7c027012607800e78027012607000e70027012606000e67027012604e00e66027012604c00e64027012604800e60027012604000e57027012602e00e56027012602c00e4f027012601e00e7f026012607e00c7e026012607c00c7c026012607800c78026012607000c70026012606000c66026012604c00c64026012604800c60026012604000c57026012602e00c56026012602c00c4f026012601e00c4e026012601c00c7c03c01200780380043e019809003c0130021e00cc04801c0098010,0xeb20e760e3a0e0b0dcf0d930d570d1b0cdf0ca30c670c2b0bef0bc00b840b480b0c0ad00a940a580a1c09ed09be098f09600931090208d30897085b081f07e307a7076b072f06f306b7067b063f060305c7058b054f051304d7049b045f042303e703ab036f033302f702bb027f0243020701cb018f0153011700db009200490000) else (if page < 14 then (0x16e8b4a21fb745a7b705a587813c01eb4c593b48591b2457fb2057dafc56baf8569ad4555108d6a2abd682aac2009000852a102c080840027f03f012607e03e7f03e012607e03c7e03e012607c03c7f024c0fc073fc04981f00e7fc0f004981f80e1f80f004981f00e1f00f004981e00e1fc0e004981f80c1f80e004981f00c1f00e004981e00c1c00930398183c01c00930380183f819c09303f013bf019c09303e013be019c09303c013b8019c093030013bf819809303f0133f019809303e0133e019809303c0133301260730267803301260700267003301260600267f032012607e0247e032012607c0247c032012607802478032012607002470032012606002466032012604c0247f030012607e0207e030012607c0207c030012607802060024c0e6040f0060024c0e0040e0060024c0c0040ce060024c09c040cc060024c098040c8060024c090040fc05d024c0f803afe05b024c0fc036fc05b024c0f8036f805b024c0f0036f005b024c0e0036e005b024c0c0036cc05b024c098036c805b024c090036c005b024c080036fe057024c0fc02e,0xcbd0c980c800c680c440c2c0c140bfc0be40bcc0bb40b8f0b770b5f0b3b0b230aff0ac30a870a4b0a1c09ed09b10975093908fd08c108850856081a07de07a20766072a06ee06b206760647060b05cf05930557051b04df04a30467042b03ef03b303840348030c02d002940258021c01e001a40168012c00f000b40078003c0000) else (0x13808e5011f4032015f006802fc0120078a009002cf80fc03e77e3b5f6a3aa89ce7207901cbab1d0faa1d07a01cac4d7d00e5b3503a80d5cb0e2e267e58719e54715133f2a38bccc0e603371838189978b1c044cbc58e07c50e033203900c9c10de3c08ddfc00ddbbb8db225bdd86d712dcb40da02d6d8361895f6b1b0e5606b015b611ab44ab2a03500a9ac0d3bab0d33a70d0e24dd38689d3068593019804cd10675d0c673d08671cbc649120e5c32389072d191e4006001032418d72318cf1a188719187f1018370f182f0617e70517defc1796fb178ef21746f1173ee816ec447738b72223888144022,0x75907460733071406f606d806b70693067b06560632061a060205dd05c505a1057c0564053f0527050304de04b904a104890465044d0435041d03f803d303af038a0372034e0329030502ed02d502b002980280025c0244022c021401ef01ca01b2018e0176015e0146012e011600fe00e600ce00b6009e0086006e004900240000)))) else (if page < 17 then (if page < 16 then (0x304172099c105c82a7e41720b7b905b8267041720b7f405e02e01640a404a7a8297d417b7a0a5f505cdc8296f4173ca0ad052f282a414b5a0a9052d5828e94147660939b049cb824e541275608d045d1824e4c1172608793042f903a8157c81d40cbf40f2075de069033ed03281174819408b6203901a80cc0640115480e405a02b01500254606301980ac048023801a8806402a013009004500251018806402a0130090045fa03d00efa02d00ec101e8076080f405be80ec03be80ec05b0407a03bf203900cf901c80a790148067c810407304072029f203901bf203700cf2037014cd00e803c01c00c8048014ea015ea0259402be8097300ae6025f4067d80dc06794052025a404a005b4052025,0x8720850082e080c07ea07c8077f076a07550740072b0716070106df06bd069b06860671065c06470632061d05fb05e605d105bc05a70586056505440523050204e10497044d03f6039f03480327030702e602c502a50285026402430222020201e101c0019f017f015f010800f400e000cd00ba00a7009400810061004000200000) else (0x6082ec08203b8003f41e20ee0678334160070db831408bdfc4fbd5c4e744092045021810902011004801400600273817a0ade206db981ac0ce063821b9c07d01ef1409a049e7070036dfc0f807b83c81cc0d6ce865fce465dce065bfd07a8397e41ea0e5fd07c83d7ec1d60abef07582afec1de0ebed07582afec1da0ebef07683af9c18e0a7f7073829fdc1ce0c7ef073829fdc1de0e7e9073829fdc1d20e7ef074839f9418a0a5f50728317b41ca0a5ed0728317d41da0e5e90728297a41ca0c5f50748397b41d20e5f207503981c80a2eb073f583979c1cbbe0db04df903681ac0d404979824f6c127ae093d5049f203501980c80628213501980c80628210089c80d40660314108044c105e82770417a0adfd05e82eef417609dbd05d82b70417a0bbf905c8267e41820b9,0x967093808d408b108990881084507fb07d807c2078607630740071d06d406bc06a4068c066a06480626060405e205c0059e057c055a0538051604f404d204b0048e046c044a0428040603e403c203a0037e035c033a031802dc02c702b2029d027b023f022a0215020001eb01a20159011000ee00cc00aa00880066004400220000)) else (if page < 18 then (0x2000fd07883b81d00cf06681c230098034812408a03801000640290007683841b00cd06282800c10007c83c81e20e806c03401700b005101e3401920c1054828012208e0087f83b01d60cf06502ec15406aec06082b415208c01670036c0bb01df0036c0b701bedc19e04fe28334193e40ef07483901560a2f406082ec16e0a404a4b815c06e01f00c005e026005cf0270130093020808403d0007c83d81e80c905c01e26a0bb01d80c005a024010007402800cbc03e01d808003e01d00b00500193403e81e407803701900900291e02f00f804001f00d005ac008003081780b80500106c030417009d04c8220031e40ea05f02dc1640b0054829814409604400a2000e106082f81760b804e8102000fd07a03b01c20bb04e81f38417009904b0250110018e106082f81780b805782b4081b708003841820990206ec2fc12e04001fc0ec06e01f00c005e0268003841820be05e02e013e04080030417c0bb05c027c132040e105c02741320960440062000e106082f81760b804c81030417009d04c8258110018c105c027c13209604a0220031e40df06a033c13e0928003f41f40f407602ec0f9820a104f018003c01c00c70030414209f03000700316e03f01c00de06a033004401f2e03700f806002f015009b6e0e104f826812c08e00f4001fa0f407883701780ad03e6dc1bc09f04d025811c01e8003f81e80ec06102f01600a003e0105800c205e02e01600a0020bc01e40ec0740388160071c20be04f826812c08e00f4001fe0fd07a03701780bb03e5f80fe07a03b01b80bc03eb101fc0e406f032013c045b7073831c1820a904b4001fa0f4076037017607cb002000c205e02c01400417804001e40ec06802c00e3e018008a04302100f0040dd850008203e01e00e0060020db82fc15fb705f82e65803c01d80c005e02d0148033760c1020cbc15009802c00e00600290130080032008db830417fbc0be050027c134096,0x161215ae153d14d9144e13eb1388133f130f12df12bc12991250120711a3114d10f6107810090fa50f4e0ef70ea10e0a0da60d420cec0c890c3f0bb40b500aec0a960a3209dc0979093008d90883082d07c90772071b06b7066005e3058c053504df047b042403cd0383032c02d5027e022801c401a1017e011a00f7006c00490000) else (if page < 19 then (0x4001fa0f907883b81ca0e105d82e00f80780384001fa0fa07a039817c0bb057829412607cdb84001fe0fd07882bc12607caac1c008c0260126038010007c032011007e002dc15c09e02f010407c03c01b80bc05402000f80477017809d04982470016e0ae04f017808203e01e00dc06002f015008003e00ed805c026412609100c7c838417009904982440310007e83e41e20d006783141600930384600c205701c00dc04001900a6dc067c10ddc001fa0fa07a03c417e0bb04981f00750007f83d81cc0e405f02ec1500a7049c001fe0f6070833c17c0a8053824e000f907b03c41ca0b8db83fc1f20bf049f0833c13e093048ef0358824e3c04f01f008003e01a00b6dc17e09fe786dfc41de0e4067824f0415009301467830415e0a004f824e7813805c01f00f006e02000f80740340190077f838418209f049ec0304140099049d56295824c09e02f007c001f20f107083241700b0049e282b01500a5049c001c20c105f02f01700af048c001fa0f406e03341780b8054024c0f90006102e016009a03c0100074028011db030416e037c8054024c120089b082000f207602c0080032016e002dc07e03700fc60130058010006402c008be05c02dc15c0a804980db841820be05b82c006fcf0608106aa024e000f907b03d01820bc05c02c41500a704981e30416e04101bedc0fe03fc1057828013e0930476402a0130093044f0036c0ff07c839816e0a8049f42382edc1fe0f9053024f9815c0a8053824f7607b00dfa03c418a0c105e02c4150093020fa03141780ac054024c0730007f83f41e80e005e02ec13809303e6dc1fe0fd05e02a81276004001840b804f026808003f7c0a004f824c11db00b80500264127f00e006c83141700a0049c001e20ee074034015a091ea06d033019608a,0x147713df135412f0126311b2117610b8106f10190f9b0f370f210f0b0e8d0e0f0d9e0d540d170cdb0cb60c5f0c3c0c260bea0bbb0b720adb0a9f0a630a1709b3097709130895081807e807ac0748070b06b4065e061505f205da0542051304f004a7046b040703ef03b20376035302e3028d020f01c50161012500e90093003c0000) else (0x1b708003f01e80f1074034419c0c005f02f01700ac04d0258128093045021810808103f81036e0fc07a03c41d00d106002e015809304081fc082029e703f81f80f407883a01a20c005c02b012608103f00a4049b707e83c41ca0bb05802bc1500a504982076e0fd07c03d01e20ec06883381800be05d82e015809304702040ffb706703301800ac04f027013009304801fc081bb080030417c0b0052fc038018009304081ff6e0fe07003301580a804c024c12007e02c0140049b707c83c41ba0d906883381700ac054024c11e08103f8106a0126028,0x6ad058604d40415038a02b1021901cf018600e100220000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1227 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<5831 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank) i else 0x80000000000000000000000000000000000000000000011012010000024001510010000458045280000000000000010000000000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<5832 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<5832 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<5832 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<5832 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<5832 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<5832 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<5832 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<5832 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<5832 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<5832 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<5832 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<5832 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<5832 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<5832 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<5832 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<5832 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<5832 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<5832 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<5832 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 11, refAt (1216+i.val)<5832 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1227) : refAt i<5832 ∧ rawSeed i=rootMask (refAt i) := by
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

theorem seedOk (f : Nat → Bool) (h : ∀ j<5832, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1227) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<5832, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1227
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x72b0017c218c005f07250017c1c74005f07190017c1c54005f07110017c1c34005f07090017c1c14005f06fd0017c1bdc005f06f30017c1bbc005f06e90017c2234005f05870017c1744005f09670017c1704005f05bd0017c1e64005f05bf0017c16b4005f05bb0017c1f74005f07d70017c071c005f00b90017c1694005f057f0017c00bc087b0597021ec0664087b0197021ec0624087b069b021ec1a54087b0699021ec13dc087b051d021ec20cc087b098f021ec0114087b056f021ec0d64087b043d04bcc0e7412f3048104bcc11fc12f307f504bcc18ec12f306a504bcc1fe412f307fb04bcc25e4132f0269030c4263e0fae098f83ed8263e0af6098f84848263e0126098f83128263e101202f68484c1f64121307d70484c183c121304630484c1fe405d1002f82b8800be0076002f8020800be0af6002f82b7800be005e09098484818ea12fb058504bec21c412fb036904bec0cc412fb04d301a44071e130201c7832d8071e0f0201c7800d8071e03f601c7807a8071e015e01c780698031a014705d10051c1704014709810051c16f4014707990051c16fc014705ad0051c16ec014707ef0051c1fac0147057d0051c1f9c014708310051c20dc0147098f0051c16240147036f0051c0d94014703710051c1474014701c70051c028c12fb065b04bec1a9412fb05e104bec1eac12fb099504bec1a8412fb02f904bec1a8c12fb027f04bec1a6c12fb045904bec116c12fb069704bec263412fb093704bec1a5412fb01fb04bec262c12fb01e904bec031c12fb00d3005740be60b6e097a8051c071c014705ad0051c16ec014708310051c20dc0147098f0051c0d940147051d0051c165c014703710051c0dbc014705890051c1f9c0147057d0051c1fcc014707eb0051c2234014705870051c1744014705c10051c2604014705bd0051c1e64014705bf0051c208c014707a90051c049c014702f90051c265c014705b70051c25ec0147097d0051c225c014705f10051c1b3c014703a50051c0a34014700a304cdc1b741337014b04cdc257c1337014f04cdc0e241337035904cdc15bc1337003f04cdc19b41333001704ccc006c1333063504ccc11dc0d79099784a98265e0b7e099782dd8265e1322099784ca8260e1306099781408265e051a06cc84c1c1b6c13070287036540be60ba202f982e080be60b7a02f9809380be60f5202f980e380be60b5a02f982dd80be6106202f9841b80be6131e02f981b280be60a3a02f982cb80be606e202f981b780be60b1202f983f380be60afa02f983f980be60fd602f983f780be6130202f983cc80be612a602f982df80be608b202f9822d80be6126e02f9817c8260e13220983845b8260e0502098384ca8260e0cd2098382f68260e131a098384c58260a132b052304af426360ada098d83eb826360fb6098d800b826360036098d83148263605e6098d817e80bda130707d104c1c1f34130702b104c1c260c06a9098b83ec8262e0fae098b80018262e000e098b846681842130707eb04c1c1fbc130707d904c1c1f5c130707db04c1c15ec1307009d04c1c0264130708cd04c1c0bdc0c0d08b783ec822de0fae08b78335822de0bde08b7835d822de0d5e08b7800d822de000e08b781aa822de013a08b784668186a06ab014b01aac053c007502f982e880be60b8202f982de80be6024e02f983d480be60f3202f982db80be612f602f9846780be60cda02f982f880be60d7a02f9835880be60c6a02f9800d80be6000e02f9804c80be6007602f980a78052a038f05ad00e3c16ec038f083100e3c20dc038f098f00e3c0d94038f051d00e3c0dc4038f036f00e3c1624038f07e700e3c15f4038f07f300e3c1fac038f07ef00e3c2234038f05d100e3c1704038f05bf00e3c208c038f098100e3c2074038f081900e3c1f74038f07d900e3c16e4038f01c7017cc09d405f3026f017cc264c05f30897017cc22dc05f303a5017cc0be406ab045101aac25fc06ab086501aac263406ab035501c940be6130202f984c980be604ea02f9813d80be60ba202f982e080be60f5202f9849180be60b2e02f9844680be60b0e02f982de80be60f3202f982df80be60b5a02f982dd80be6130e02f9833180be60bd202f984af80be60a6602f981c480be606b202f982b780be6130602f9815e80be611fe02f9832080be60d6602f9804780be6003602f980a580be6029e003e80e3c16b4038f05bb00e3c1474038f059700e3c2234038f058700e3c1744038f05c100e3c16fc038f05bd00e3c196c038f05e100e3c0be4038f098700e3c1a6c038f05b300e3c257c038f01bf00e3c09b4038f053300e3c0e24038f06a300e3c225c038f08b700e3c1664038f059b00e3c0e94038f035900e3c15bc038f049d00e3c115c038f047700e3c1a54038f062500e3c001c038f009b00e3c005c038f004100e3c0724038d049d82cd812760d36049d82f0812760cb6049d840d812760fa2049d83eb812760f9a049d840b812760fb6049d823d812760d2e049d82bb812760036049d81588127605ee049d82bd81276038e049d80e4800fa05f305d1017cc170405f3065b017cc1eac05f305e1017cc16ec05f307d9017cc1f4405f307cd017cc1f6c05f30459017cc116c05f30451017cc1a5c05f30695017cc006c05f30007017cc0ac405f302f9024ec1a8c093b0897024ec233c093b049d04c5c12841317049704c5c22041317090704c540be60cb602f982f080be6003602f982cb80be60b7602f983e880be60f9e02f983eb80be60f9a02f983ed80be604d202f980fd80be6112202f9806380be60a6602f9806780be6093a02f9823280be6094602f9801d80be605f209958307826560126062484c7c20dc131f083104c7c1f9c131f057d04c7c1fcc131f07eb04c7c1fbc131f088d04c7c254c131f05d104c7c16b4131f05bb04c7c2604131f07d904c7c1f44131f07cf04c7c1f5c131f07cd04c7c1f6c131f051b04c7c144c131f04f504c7c13dc131f098904c7c263c132b099104cac264c1329) (ReplayFast.packedGroup 4 0x2f82df800be12f2002f834d800be1302002f84a9800be0146002f84be800be0cb6002f83c0800be10d6002f8446800be0b7a002f83cc800be12d2002f82dd800be0ae2002f807a800be087a002f80178041e0d2e010782688041e08b2010784c78041e0b4a010784168041e09720107825d8041e015e010783508041e126e0107834a8041e0182010780808041e045e010781348041e0f8e0107846d8041e0d4a0107827a8041e132e010783fc8041e070a010783078041e0aae010780d68041e0b3a010782418041e08fe010781148041e0c760107834c8041e020e099b80858266e004e099b8044801d2132f07dd04cbc1f64132f07d704cbc1fd4132f080904cbc1894132f077b04cbc23340c1d098f82d68263e0a3a098f81b28144a12f305bb04bcc1f4412f307cf04bcc1f3412f3026d04bcc09fc12f306a504bcc224412f307fb04bcc148c12bd043d83ec810f60fae043d82b5810f60006043d8003810f60c1e043d834a810f60ff2043d8173810f6119a043d8233810f60d36043d813f81a82005f09810017c254c005f00a30017c25f4005f065b0017c03d4005f086b0017c006c005f07810017c07ec005f00c70017c034c005f00cf0017c0344005f05710017c1f34005f07d10017c1654005f02b10017c2094005f081b0017c2404005f07d30017c1934005f07010017c1c7c005f081d0017c1a7c005f076d0017c21dc005f076b0017c246c005f074d0017c2564005f07370017c1cc4005f))
def a0 : List (Nat × Nat) := [(23,0xdb83c41ca0c005d82bc15009304081f4080011), (81,0x1b707883941760af0540294126081), (227,0x6002b015009303e81a009a04001e00e0022008), (380,0x6dc2000ff07e83c415e093), (426,0x6002400a004101f00f00700300100044018008), (542,0xc005b824c10207d02000a4022009), (590,0x1c00dd06603001780ac04982400bc058028010006000e), (1115,0x1f80e106603201800b8056024c12008803e014008203e01e00e0060029), (1156,0x7083241800b7050024c080018), (1212,0xf1072830016e09304081f40c2040), (1214,0x7381e20e505d82bc15a0a4), (1217,0x1f80f8070024c102041), (1221,0x70832017009304400a4022009), (1222,0x3841980bc04980b402200d), (1223,0x2000f107603a01a00af), (1226,0x4001fe0f907883941700b7), (1227,0x1e80e106002ec1700a40498220080015), (1228,0x7f03f41ba09303f00b402200d)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10780798041e1332010780018041e013a010781aa8041e0296010782cb8041e02ae010784c78041e0b4a00ae807cc16ec01f305b7007cc225c01f3059b007cc202c01f30987007cc09d401f30471007cc233c01f305ed007cc19a401f30619007cc18c401f300f90083c2634020f009d0083c1dec020f00650083c054c0295002f84a9800be0146002f84be800be0ba2002f82e0800be1302002f82de800be0f32002f82df800be0b76002f83ee800be0fae002f80178041e110e010783d48041e024e010780838141e0b12050781b88141e0a0e06e582d981b960ff606e5842d81b96097206e5829981b96132a06e583fa81b960b3206e584ce81b96101206e5823281b9608c206e583728264e1326099b81378266e131e099b82d48266e09a209908372c18d40dcb06b10372c18740dcb05f10372c02640dcb00090372c1dec0dcb014b0372c054400ad050784c08141e0146050780178141e020e050781b88141e06ca050782c48141e0ba2050782e08141e0b7a050780938141e0f52050784438141e12a6050784be8141e111a050782c38141e0f32050782df8141e0b5a050782dd8141e0fba050783ec8141e0fa2050783e78141e0fae050783ed8141e1306050783758141e0b720507828381b960dca099b81c48266e1336099f81ac8267e133e09a1816082686090609a182ac82686110209a181cf826860af609a183fa82686106609a18416826860a3a09a182cb8268608b209a1822d82686126e09a1845b82686050209a182f6826860cd209a184c582686131a035484cfc16e4133f07dd04cfc1f5c133f045104cfc11fc133f055904cfc0e7c133f07f504cfc20cc133f082d04c74266e0b76099b84c08266e0146099b80178266e020e099b81b28266e06e2099b84c18266e0dd6099b82838266e0b72099b82c48266e0ba2099b82e08266e0b7a099b80938266e0f52099b84438266e12a6099b84be8266e111a099b83cc8266e0fba099b83eb8266e073a099b81d28266e0fea099b82ac8266e1066099b84168266e131e099b82cb8266e08b2099b822d8266e0932099b824d8266e126e099b84838266e116e099b81408266e0bda099b83348266e0c32099b84c58266e131a099b804e80d520dcb05bb0372c26040dcb00a30372c00bc0dcb01070372c0d940dcb03710372c260c0dcb06eb0372c141c0dcb05b90372c16240dcb05d10372c17040dcb05bd0372c049c0dcb07a90372c221c0dcb09530372c25f40dcb088d0372c1e640dcb07dd0372c1f5c0dcb055d0372c155c0dcb039f0372c1fd40dcb08330372c20b40dcb098f0372c165c0dcb04590372c116c0dcb04990372c126c0dcb09370372c241c0dcb08b70372c0a040dcb05ed0372c19a40dcb06190372c262c0dcb098d0372c027406a9050782dc8141e111a050782c38141e0ba2050782e08141e0b7e050782de8141e0fa2050783e78141e070a050781c18141e0aba050782ab8141e074a050782418141e08fe050781ac80b060ade02c08083c2234020f05870083c1744020f05c10083c16fc020f05bd0083c16ec020f01070283c1fec0a0f03850283c0e0c0a0f06eb0283c16e40a0f04f50283c15740a0f03a501af4041e12a6010784be8041e111a010782c38041e0ba2010782e08041e0b7e010782de8041e0b76010780838141e0fe2050781cf8141e073a050784048141e0a0e06e5825c81b960dd606e582dc81b9609ea06e582ae81b960712035e8283c17440a0f05c10283c16f40a0f01270283c1ea40a0f08870283c1e640a0f05bf0283c16ec0a0f05070372c16cc0dcb05330372c26540dcb099d0372c1b94133705a904cdc13441335099d84ce8267e04f6099f813781b32133b06df04cec0a1c0d9d099b82cc8266e0b76099b84a18266e08ca099b84c88266e04de099b831a8266e0d7a099b83368266e0c3a099b800e8266e0366099b80798266e0ef6099b804a8266e00ca099b80a98052a1323066b04c8c1aec132306af04c8c18cc1323061b04c8c1e04132300f304c8c00741323000904c8c1dec1323009504c8c031c132300d1002b4141e0b5a050782dd8141e1306050783728141e0a0e0991828a8264609ea06eb83758264604ea0991813781b6a0dd706df0375c0a040db9050782e88141e110e050784468141e0b0e050784a98141e0b7e050782de8141e0b760507828381bae132606eb81af81bae071206eb82ae81bae132206eb83c0819b20dcb05ad0372c16840dcb07cd0372c205c0dcb04ad0372c144c0dcb087b0372c11640dcb045b04094041e0b5a010784128041e10460107840e8041e10360107840c8041e0fba010783ec8041e0fae010783ed8041e0fea0107842d8041e1066010784168041e0a360107827a8041e10ca010781c98041e06ae010781d78041e0b6a05448017c2234005f05bf0017c16ec005f002f0083c2014020f07f70083c0dbc07f1002f84a9800be0146002f84be800be111a002f82c3800be0ba2002f82e0800be0b7e002f82de800be0b5a002f82dd800be1252002f840e800be0fba002f83e8800be0f9e002f83eb800be0f9a002f83e9800be0e3e002f834f800be0c9a002f8351800be0cb6002f83b6800be0e02002f843b800be0ed6002f848d800be0e9a002f84ac800be0e6e002f8398800be0e56002f8431800be0e4a002f838e800be0e32002f838a800be0e22002f8386800be0e12002f8382800be0dfa002f837b800be0de6002f8377800be0dd6002f84bc800be0d36002f80178041e0dca010781b88041e08be010780838266e0a26099b828a8266e09a2099b84198266e09ea099b827b8266e0d2e099b83528266e0d32099b84918266e04d2099b84488266e0ff6099b84af8266e0a66099b84a18266e0fea099b81c48266e08ca099b81ce8266e1012099b848f8266e0c1e099b81b08266e0c4a099b84cb8266e056e099b800e8266e0c76099b80de8266e0102099b802382372020f05ad0083c16ec020f04b90083c20ac020f06a10083c145c020f02690083c13d40d49) (ReplayFast.packedGroup 3 0x10784c38041e0f560107810d8041e037a010782388041e119e0107844e8041e0d2e010783128041e04b60107800e8041e0ef6010780408019201f305bb007cc16dc01f30897007cc166c01f302f9007cc202c01f305d1007cc170401f30981007cc16f401f30799007cc25a401f300f90083c1a94020f065b0083c183c020f06a10083c1784020f09870083c1e04020f07ab0083c000c020f00f50083c11c4020f08cf0083c2634020f06250083c024c020f077b0083c237c020f00650083c1e5c020f006d0083c088400ad00f982dd803e60b6e00f9844b803e605f200f982e8803e60b8200f984c0803e60b7a00f983cc803e60f5200f98093803e601f2010783368041e0c3a010782f88041e0f02))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8970110c261c044302750110c11c4044308cf0110c19a4044306190110c1b04044306450110c1ae4044306310110c06f40443008b0110c011c0443001d0110c1dec11b9010782dd8041e0b6e0107844b8041e0b36010784058041e0a9e010782da8041e0ba2010782e08041e0d4a0107832d8041e0c1e010783508041e0d320107831d8041e1246) (ReplayFast.packedGroup 0 0x44305d10110c1704044305bd0110c049c044305bb0110c16dc0443))))
def a1 : List (Nat × Nat) := [(23,0x1b707e03c41ca0bb05782a0126081), (124,0x6dc1fa0f807a03c41d80c005d82bc1580a804c024c120081), (131,0xdb83f81fa0f807a03b019c0c005d82b013c09804982040dc040), (272,0x6dc1fa0f807a03b019c0c005d82b013c09804982040fe041), (352,0x19c09e048023c114086), (885,0x1fc0fc07c024c102041), (1224,0x1f80cc06402b013809804981f00d805802080f0070029), (1230,0x1fc0fc070024c102041)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5c10016c2604005b05bd0016c1e64005b05bf0016c16ec005b081d0016c2064005b07dd0016c1f64005b05b70016c202c005b085d0016c133c005b054f0016c225c005b05b50016c14f4005b03a50016c0e8c005b002d007cc03e402bf086500afc0e4c02bf07eb00afc1fdc02bf06a500afc19bc02bf06a100afc248c02bf098700afc029c02bf021b00afc11c402bf08cf00afc117c02bf069700afc189402bf015f00b0c161402c3037901a44057e0f5a015f83378057e0b5a015f82dd8057e1302015f832d8057e0f02015f80748057e003a015f800f8057e1112015f82d58057e01a6015f828e8057e0b4a00b6807cc133c01f3085d007cc16ec01f305b7007cc153c01f305b5007cc174401f305c1007cc16fc01f305bd007cc16b401f307dd007cc1f5c01f307fb007cc12e401f3095f007cc1fd401f305b1007cc15f401f307e7007cc01c401f306a5007cc19bc01f30923007cc029c01f3001f007cc16ac01f3051b007cc0b940a39001f83378007e0cb6001f80618007e01d2001f83d58007e01b6001f81308007e01ce001f844e8007e1112001f80658007e037e001f800f803e60d3600f9823881a5a00e3037d01fc400b60ba2002d82e0800b6099e002d8405800b610ba002d82dd800b60b6e002d82a7800b60746002d81d2800b60a7a002d82da800b60ae2002d8411800b6005e002d848b800b61302002d82de800b60f32002d84b4800b60b7e002d82d6800b60b42002d83ee800b60fae002d8443800b60f52002d8093800b60146002d82d9800b60ff6002d825c800b612be002d8299800b60fea002d82d8800b60afa002d83f3800b60442002d8340800b60cda002d8075800b6005a007180a5801c6014a00718367801c608ca00f88016c030c005b00a70016c1e64005b01570016c0564005b015b0016c057c005b01610016c02e4005b00b70016c2224005b00dd0016c036c005b01150016c048c005b000f0016c1f14005b01eb0016c15bc005b07790016c1ddc005b00330016c01c4005b01f100164088610160221842e808860fba022183eb808860b7e022184c0808861046022182de808860f320221801780886122e02218267808860ba2022182e0808860b76022182db808860a9e022181d280886074602218443808860f5202218093808860146022183fd808860fea022183f3808860afa0221825c808860b66022182998088604f60221807c8088608ce02218232808860d520221833b80886014e0221807580886020e0221805c80886001e00b68083c19dc020f06630083c030c020f05ad0083c034c020f00e50083c2224020f00cb0083c036c020f001f0083c16ac020f02090083c1acc020f08ff035f403e610ba00f9825c803e60b7e00f983fd803e60b6600f98299803e60b3200f982e8803e60b8200f98267803e6101600f982db803e60a9e00f981d1803e60b5a00f9840c803e60fb200f983eb803e6102e00f983ed803e601f2010782bd8041e020e0221804a808860116022181108096e08da025b83168096e0c82025b822e8096e05ee025b81818096e059205128110c16dc044308970110c1f64044307db0110c233c044304950110c22040c3d010782bd8041e0b6e0107844b8041e0fb2010783ed8041e0c2a010784678041e092a010783038041e1102010780428238a01f3080b007cc217401f307dd007cc1f5c01f305bf007cc1fec01f307f5007cc1f9c01f304b9007cc16cc01f30533007cc174401f305c1007cc16f401f30127007cc1ea401f30887007cc133c01f305b7007cc153c01f303a3007cc16d401f30897007cc1e6401f30969007cc16b401f307d9007cc1f6c01f30107007cc233c01f3045f007cc125401f3049f007cc03e4044305130110c22040443060d0110c182c044306070110c1824044305890110c030c044300630110c052c0443016100914041e0b32010780938041e0f52010783cc8041e0b5a0107840c8041e102e0107833b8041e08da010783318041e014e010780758041e08ba010780618041e02960107828e8041e02b6010782d58036a01f3080b007cc217401f307dd007cc1f5c01f305bf007cc1fec01f307f5007cc1f9c01f304b9007cc16cc01f30533007cc166401f305d1007cc170401f305bd007cc049c01f307a9007cc221c01f304cf007cc16dc01f30897007cc166c01f3054f007cc0e8c01f30799007cc16b401f307d9007cc1f6c01f308cf007cc25fc01f3045f007cc125401f3049f007cc118401f305ab007cc144c01f30881007cc162401f3014b007cc054c01f30151007cc056c01f300f90083c1884020f06230083c030c020f00a7006d403e60ba200f982e0803e60b7a00f983cc803e60ef600f98034803e600ae00f98031803e60012063c8051c16ec014705b70051c225c0147059b0051c202c0147054f0051c14f40147081d0051c2064014707dd0051c1f64014708650051c0e4c014707eb0051c1fe4014700a3007cc261c01f30275007cc11c401f308cf007cc186401f3067d007cc1ae401f30631007cc03ac01f3077b007cc025401f3014b007cc054c01f30065007cc15b401f3001d007cc0d140cd100a382dd8028e0b6e00a3844b8028e0b3600a384058028e0a9e00a3829e8028e0d0200a3836e8028e0c3a00a380758028e051a00a383678028e08e200a384678028e0d7a00a3831a8028e0ef600a3804a8028e029600a380a98028e00ca00a382b68028e003a00a381a2819b2005f05d10017c1704005f09530017c16fc005f05bd0017c16ec005f07dd0017c1f5c005f05870017c2234005f00a30017c25f4005f002f007cc16dc01f3080b007cc217401f304cf007cc153c01f302f9007cc225c01f308e7007cc1fd401f303a5007cc166c01f307f9007cc1fec01f30383007cc03e4020f03710083c0d7c020f03610083c16ac020f04f70083c15bc020f02b70083c041c044307a90110c049c04430221012dc1b7404b7061d012dc192404b7028d012dc022c04b706cf012dc233c04b70635012dc018c1295) (ReplayFast.packedGroup 4 0xd8602c20361841180d86122e0361835280d8612320361835080d860b7e036181e280d8608be036182e880d860b82036182de80d860cde0361809980d8613020361805380d8612a60361841280d860fba036183ec80d860fa2036183e980d8607260361812d80d860cb6036183c080d8601d20361806180d8606720361816480d860fde036183f880d86073e036181b08117601ba045d806d811760b56045d8019811760ab2045d823f81a6206c3095301b0c21ac06c3098101b0c16f406c3079901b0c25a406c300e501b0c040c06c300b901b0c236c06c3056b04cb40b260fba02c983ed80b26044202c982a880eba04b705ad012dc0de404b704d3012dc03e404b7082d0289408860b5a022183ee808860fae022180f8808860fea0221841980886105a051c80f8c16b403e3083100f8c20dc0a39016182df80586110601618402805860fee016181be80fe202bf098100afc1e6402bf05ad00afc16ec02bf07d100afc1f3c02bf07cd00afc1a8c02bf066f00afc21ac02bf097900afc09a402bf00a700afc1a6c02bf089100afc117c02bf07fb00afc216c02bf04b900afc14cc02bf046100afc119402bf069500afc183c02bf000900afc03e402bf065b00afc1e0402bf00e900afc030c02bf00b900afc034c02bf00e500afc032c02bf00db00afc16a402bf05ab028e403e60fba00f983eb803e610e200f983f381fd2005b08230016c00bc005b09170016c1744005b))
def a2 : List (Nat × Nat) := [(15,0xfd06e830015c0ac04982040fe07a03b01b808003e01d80a404c024), (22,0x1b707e83c41ca0bb054024c122081), (23,0xdb83c41ca0bb05782a0126081), (56,0x8003c41820be05e02e0122040), (81,0x3f41f00f407603981800be05d82dc15c0aa053024c10204101f00f0070029), (124,0x39c0f407282e015a093), (131,0x25210007e83c41d00e005702b012607f03000f807803b01800a404c024), (175,0xe703f01e20e506002dc15c0a8049824410207f02000f8076037), (176,0x6dc2000f106082ec122040), (248,0x2000f107703941a00a5), (272,0x8003c41dc0e506802f0170093), (301,0x1ce08003c41ca0d005c02b4126091), (356,0x8003fc1ee0f1072834017c0bc05d82e0154093), (432,0x36e10007883941c20bb05c02b815009304881f80fa040)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x21f82cc8087e0b36021f82d68087e1036021f840c8087e102e021f847f8087e089e021f823d8087e061e046c810ec030c043b07ab010ec2604043b0781010ec1afc043b05e7010ec2294043b01d1010ec074c043b01d5010ec02e4043b0889010ec00d401b9001f82d68007e0b76001f84c08007e0cde001f83528007e0702001f80538007e0266001f800f808760b56051a8028c161400a3002d0028c00bc00a305d10028c170400a305bf0028c16f400a305ad0028c209400a308230028c16ec00a309810028c1f7400a307d70028c221c00a300f30028c0e0400a30051010ec16dc043b080b010ec2174043b04cf010ec153c043b07f5010ec14f4043b0831010ec144c043b051b010ec16ac043b04450280401460b0a005184c08014601e6005181c080146024e005183d5801460f02005183cc801460b76005181b080146014e005180618014600a2021d82d98087610b6021d825c808760a66021d84ca80876133a021d823280876043a021f80ae8087e0c3a021f81378186a043b05f1010ec09bc0bdd005184c08014601e6005183c0801460b76005184c18014600a2021d802a8087600de021d80ae808760bda021d8140817ba02bb009d00aec000c02bb014b00aec055c0171006f830d801be05020618802ac1f6400ab07d7002ac15d41199005184c0801460f02005182c2801460b5a005182b580146126e0051805c8014609760051822d8014601a600518289801460b5200ca8016c208c005b002f0016c245c005b05d10016c1704005b09810016c16f4005b07990016c25a4005b05bf0016c2094005b05bb0016c1f74005b07d90016c1f44005b07d70016c1f6c005b07d30016c00b400a30051002ac221c00ab07a9002ac049c00ab021d002ac096c00ab0585002ac1e0400ab00f3002ac0d8400ab00a7002ac030c00ab0339002ac117400ab06eb002ac260c00ab05b9002ac0f1400ab045f002ac0e4c00ab05b1002ac0b2400ab039f002ac202400ab00550037c15d400df08cd0037c15ac00df00b90037c055c00df00e50037c046400df014b0037c037400df00db0037c045400df006f00aec15bc02bb003300aec16ac02bb08a100aec18fc02bb047f02ac4015613060055837580156130200558053801560f32005582dd8015600aa015d8140805760c36015d831980576012a015d83bd805760296015d80ae8087e02ae021f83cb8087e043e00b6802ac16e400ab0631002ac186400ab0095002ac01540aa3014b02a8c15640aa3015b02a8c16ac01b5050783568141e050206ae822ec0d8408bb0981022ec03cc08bb0781022ec16ec08bb05b3022ec216c08bb04b9022ec14cc08bb0995022ec267408bb045f022ec118408bb0465022ec247c08bb02e1022ec02e408bb00b7022ec003c08bb06af022ec09bc0d6102e1806180b8601e602e183d480b860ae202e180ab80b8601a602e1807280b86029602e1844480b8601ba02e182bd80b860ada02e182b780b8206c305bb01b0c19fc06c3010301b0c09bc06c3099503404096e12a6025b82df8096e0b76025b812d80d8610b6036184ca80d8601f20361833680d8604de066a812dc0d8404b705bb012dc260c04b70669012dc117c04b5036182dd80d860b660361814080d8613060361833580d8608be025a810ec1744043b05c1010ec16f4043b0127010ec1ea4043b0887010ec16fc043b07e9010ec1fac043b07f9010ec1fec043b0385010ec222c043b0103010ec0204043b0583010ec030c043b015f010ec19a4043b028103354057e06f2015f826980d220207067d0081c0a040cfd008184c1802060dd6008183cc802060b76008180538020601d6008180408040e05020103830d8040e0206015f82ce8057e0906015f823f8057e0c8e015f83618057e0116015f8015825ca020705b90081c1f64020707db0081c155c020705ab0081c036c0207015b0081c052c0207057b0081c022c020708810323402060b72008183ec802060fb60081830c8020600aa008182ab802060b560081806d8020602b6008180a5802060af6008180458020611020644802ac167400ab0483002ac11fc00ab0645002ac1b0400ab008b002ac00ac12e5005180168014610460051801780146122e005182e8801460b82005184b48014612a6005182df801460b7a005182dd8014602c200518351801460cde005184358014612f200518099801460d36005180af801460d4a005181e2801461232005183508014606c2005183f4801460fd6005183fc80146070a005183078014600aa005180618014200ab0929002ac1b9c00ab06ed002ac1bc400ab06f5002ac1f4c00ab0161002ac193400ab0701002ac1c7c00ab081d002ac1a7c00ab076d002ac21dc00ab076b002ac246c00ab074d002ac256400ab0737002ac1cc400ab072b002ac218c00ab0725002ac1c7400ab0719002ac1c5400ab0711002ac1c3400ab0709002ac1c1400ab06ff002ac16fc00ab06a5002ac0f1400ab05d1002ac170400ab05bd002ac196c00ab0379002ac134c00ab0349002ac0d0c00ab03a5002ac15b400ab02ab002ac156c00ab0625002ac167400ab0483002ac1dec00ab06f9002ac011c00ab0081046e4014613020051833780146014e005183cc801460b76005183c08014601d20051802a8014601b6005180728014602060051808d8014601720051805b8014611b60051810e8014600a20114802ac19bc00ab0981002ac03a400ab0781002ac24a400ab06e7002ac1bb400ab06f1002ac1bd400ab07d3002ac193400ab0701002ac1c7c00ab081d002ac1a7c00ab076d002ac21dc00ab076b002ac246c00ab074d002ac256400ab0737002ac1cc400ab072b002ac218c00ab0725002ac1c7400ab0719002ac1c5400ab0711002ac1c3400ab0709002ac1c1400ab06ff002ac1a9400ab00a7002ac1e6400ab05ab002ac155c00ab059d002ac120c00ab047f002ac1be400ab0699002ac011c00ab0033002ac037400ab00e3002ac039400ab0103002ac01d400ab00b9002ac015411b5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xa984c0802a60ae600a982d5802a603e200a982cb802a6043e00a980fa802a60efe00a98053802a601520205833d808160bbe02058340808160cee0205833a8081604960205844d80816114a020580ec808160392020581018081600760205800980816002a08728101c000c040700070101c1834040704670338407d6130201f583c0807d60f3201f580fa8080e0266020280fac260403eb067b00fac192c03eb05df00fac1a0403eb067700fac19d403eb024b00fac226c03eb020500fac229403eb01f5010ec0744043b00b9010ec02dc043b000700f54080e0b760203810e8080e0412020381018096e040e025b836c8096e0cae025b814a8096e053207be810ec1b14043b024b010e4087e093e) (ReplayFast.packedGroup 2 0x82c1664020b010500f8c029c03e3010900f8c177c03e3068100f8c19dc03e3020300f8c06fc03e3089d00f8c096403e3026500f8c229403e3019d00f8c19c403e3046700f8c24c40c1900a9824f802a60af600a982cc802a60b6600a98418802a60b3600a982db802a60b5a00a982d0802a60b76))))
def a3 : List (Nat × Nat) := [(15,0x7f03f41e20ec07403741800ae05602a012609004081e80ec04001d80dc060024), (22,0xdb83c41ca0bb054024c122081), (40,0x36e0f107282ec1700a8049820408202d), (42,0xe105c0264126088), (55,0x3f01f00980498204082018), (64,0xfc07c03d81800be05b82b8130093040810407c03c01b80bc054029), (84,0xfe07e83e41e20e506e83641820ae054029414209304802040de04001d80dc06002d), (129,0x3f01f00ae049820408202e), (130,0xfe07c83801b20b7057024c12008103d01d80dc05c01b80a404e020), (174,0x6002a008203e01e00e00600290130090032011), (175,0x7883941780ad055029012202c), (257,0x7c836415c09301700a4022009), (271,0x8003f41e20ee07403741b20d10678304142093), (368,0x2520d006002b812208802080f807603801780b4052026), (432,0x1f80f107282e016e0ae049820408202e), (643,0x3f01f00c80498204090041)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x20582cb808160d2a0205820b8081608320205815480a92024b05e10092c19bc024b04830092c1554024b063b0092c0884024b00250092c165c024b00dd0092c037c00790105802880416005a0105841180416005e0105848b804160ba2010582e0804161302010582de804160f32010584a9804160b7e010582dd804160fba010583ec80416110e010583d480416024e010581b080416014e010580758041601d20105807c8041610b601058375804161306010582dc80416078a010581c980416024a01058140804160bde01058082808160b06020581d280816040a021d82ac808760b3a021d8241808760c8e021d8047825da040b07d90102c1f6c040b05ab0102c1554040b08af0102c056c040b014b0102c15ec040b008f0102c22040c8d012582df804960fba0125841180496005e0125848b804960fb2012584a98049600a2012580748049601f20125842d804960dd6012581e2804960726012584c08049606c201258075804960b7a01258053804960ba2012582e080496024e012583d480496110e0125803980496005a012583cc804960b76012583ed804960bda01258082804960b0601258092808160442020582d5808160aaa020584578081602b6020580a5808160af60205804780816110206448092c17b4024b09830092c2604024b00eb0092c116c024b04510092c24dc024b06c10092c0154024b00290092c01bc024b00dd0092c0274024b015b00a5404160b7e010583ee8041610460105801780416122e010583ec8041612a6010580288041601d20105807c8041610b60105837580416078a010581c980416130601058269804160fce010584c08041606c201058075804160ba2010582e0804160b7a01058093804160f52010584438041600e601058016804160f32010582dd80416068a01058164804160ada010582cb8041608b60105849b8041613160105802a8041606aa0105804e801ba01d305bb0074c19ac01d302810074c09bc01d306690074c26540cd9007384a9801ce0b7e007382dd801ce100a00738438801ce10160073832d801ce0cd600738140801ce04de00738334801ce132a066c8028c00b400a308230028c00bc00a309170028c174400a305c10028c209400a307dd0028c1f6c00a305850028c1eac00a300510039c01cc01d300a90074c041401d301250074c07d401d303af0074c201401d300e902f0407d60b7e01f582de807d60b7601f58441807d6078a01f581c3807d60d4601f58352807d612be01f5813481a8201d309810074c03a403eb05bd00fac029c03eb05d100fac170403eb07ab00fac1e0403eb079900fac16fc03eb080500fac202403eb06a300fac10f403eb062500fac02e403eb001700fac034c1111012582de804961302012580178049610460125848b80496005a012582e8804960b82012583d58049600a20125803980496104a012582c28049601520125808280496014e012583cc804960b7e012582dd80496103a0125840d804960fba012583ec804960b6a012581cf804960746012582a28049607260125848c804960592012582a98049603ea01258351804960bc2012584bc80496024a069a80fac165c03eb05d100fac170403eb00c300fac16f403eb013300fac260403eb00a700fac16ec03eb07d900fac1f6c03eb03f700fac15ec03eb01f50102c17bc040b02030102c15bc040b00250102c22a40c8d020382f78080e01d2020383ec8080e01ba0203806f8080e007a0203801f8080e0ad6020380018080e002e0203830d8080e117a063280fac15ec03eb05d100fac170403eb05bd00fac04cc03eb07ab00fac07d4040705ed0101c09fc040705e90101c0c34040703190101c0c4c040704590101c1144040705db0101c175c040705d90101c1794040705e70101c00ac040700630101c06cc129501f582cb807d6130201f58074807d60ba201f582e0807d6018601f582de807d6026601f58053807d60f3201f58092807d603ea0203806e8080e01be0203801e8080e007e020380038080e0036020380f88080e08ae020383548080e04fe06ac80fac1f6403eb07db00fac15bc03eb002500fac22a403eb064500fac09fc0c8101f1835c807c604fe06b28092c2604024b00e90092c1eac024b07810092c116c024b04590092c24dc024b098b0092c2634024b00b90092c034c1111010582e88041612ce010582e0804160b7e010582de80416104a010582dd80416103a0105840d804160fba010583ec804160fb601058337804160cfe010582ef804161106010584028041607ee010581c9804160af6010581d7804160b6a010582a280416123201058164804160cfa0105813f804160cee01058186804160632010581898041608b201058228804160c7201058306804160c4601058339804160cea0105849980416004e01058031804160366094a8054c1f44015307d30054c160c067100738028801ce005a00738017801ce0ba2007382e0801ce0b76007384c0801ce0fba007383eb801ce0b6e00738405801ce10ba00738267801ce0a9e0073844b801ce0fea0073829e801ce074600738039802a60b1200a98074802a61312066e8039c217400e707dd0039c1f5c00e707f50039c20c400e705bb0039c208c00e7081d0039c206400e705bf0039c245c00e707d90039c0e4c00e708650039c16cc00e705330039c16c400e7059b0039c133c00e705b70039c153c00e705b50039c174400e705c10039c1eac00e709810039c1e0400e705850039c16f400e707990039c25a400e7001f0039c0fdc00e7057b0039c127c00e700a90039c041400e701f10039c04cc00e700c30039c22bc00e702610039c039400e700e70039c046c00e701250039c02e400e708890039c045400e701230039c01cc03eb05e900fac17c403eb01bf044e401ce133200738001801ce002e0073844e801ce037e00738039807d6116608b480f8c260403e305bd00f8c1e6403e305df00f8c1a0403e3067700f8c080c03e3092300f8c06fc03e300b900f8c097c1139) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x12580538049602660125807680496087a012584168049610720125834d80496040a0125810e804960b06012581d280492043b065b010ec134c043b07e7010ec1784043b0981010ec0d14043b02c9010ec15b4043b0597010ec116c043b003b010ec1a54043b00bb010ec07a40161020583ec808160fb6020582bd80816040a021d831d80876090608808102c15ec040b05e10102c1f64040b00830102c0224040b06250102c183c040b09090102c24dc118101258337804961302012582f08049601da012582dc8049610460125840c804960f9e012583e680496024a020582ac808160b560205827980816115e02058436808160d320205806f8081601ca020580148081601620205801e8081603d2) (ReplayFast.packedGroup 2 0x4960b7e012583ee8049610460125801780496122e012583ec80496020a012580fa804960726012580288049600e601258016804960ba2012582e0804961302012582de804960f32012584a9804960b760125832d804960d4601258337804960bc20125807c8049612f2))))
def a4 : List (Nat × Nat) := [(40,0x1b707883941760b8054024c10202d), (57,0x1b7078839417a0bb05c024c10202c), (84,0xea05702b0156093), (116,0x1f80f107282e016e0ac049820408202c), (130,0x36e0fc07883941760b8054024c102041), (146,0xdb83fc1f80f107283001760b8054024c102079), (248,0x3e01c00cc04982040fa04c), (250,0x36e0fc078839417e0bb05c024c102040), (257,0x7e03041700ae04982400f805001f00bc05a02a014809804000e)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7382c4801ce0f62007383bd801ce012a00738338801ce0b56007380a5801ce014e007380a9801ce02b600738032801ce115e007382b6801ce003a007382c1801ce068a065c8016c007c005b05c70016c219c005b05cf0016c21bc005b05cb0016c20e4005b082f0016c1724005b03ff0016c20ec005b08350016c100c005b05ad0016c16ec005b07dd0016c1f5c005b002d0039c115400e7051d0039c13cc00e700510039c09bc00e702750039c00bc00e7080b0039c1fd400e707fb0039c1ae400e708690356401460d7a0051843481ac2005f06bb0017c21a40d5d002d800f800b60b8e002d8477800b610ce002d82e7800b611e2002d8437800b60b96002d841c800b6105e002d841d800b6106a002d82e4800b60806002d82d6800b61046002d82dd800b61302002d83ee800b60fae002d8016800be0fea002f8405800be100e002f8074800be01e6002f80178014608a2005184c780146070205128017c16ec005f09830017c26541339002d82d6800b60b76002d83ee800b60fb6002d83f4800b6005e002d81e1800b609ee002d81d6800b6005a005181a78146a005f07fb0017c1fa4005f05bb0017c245c005f002d0017c0f14005f06eb0017c16dc005f054f0017c0e84005f002f0028c261c00a306dd0028c0a340d9d002f82db800be0b5a002f83e8800be0f9a002f8467800be08a2002f8289800be0b12002f81c0800be0b0a002f81a2800be0ada02b28016c1fec005b07e90016c16b4005b05bb0016c2074005b08190016c1f74005b07d90016c1f6c005b038b0016c0eac005b08650016c14f4005b04f30016c260c005b0451028e4007e1302001f83ec8007e0fb6001f82de8007e0b7e001f82e88007e12a6001f83cc8007e0b82001f80178007e005a001f800f801460fd2005183f5801460fee005183fc801460ff6005181c280146111600518028801ce00e6008183d480206024e0081803780206130600818081802060102012580538049601d6012582c1804960186012580518049609a6012581a2804960ada012580928071e0bda01c7804e8071e000601c780a58071e029e01c780228071e0ade01c780128071e114206448092c2604024b02810092c17bc024b015d0092c0274024b00030092c1e44024b014b0092c0544024b01570092c015c024b022300584028e0cd600a38140819a200e709810039c1e6400e705bb0039c1f3c00e707cd0039c1a8c00e7066f0039c178400e706a10039c10f400e7060f0039c21ac00e709790039c04cc00e702690039c0a9400e7069b0039c1a9400e700a30039c088c00e700730092c1344024b04d30092c071c0d2d00a383078028e0d4a00a380828028e0cde00a384c08028e01da00a380538028e0f3200a384428028e0146012582ab804960b3a01258241804960c760125801280496008e0125802c8049600fe00748082c1f64020b07db0082c15ec020b00890082c18ec020b048304404028e0cde00a382d58028e09e600a3806b8028e005206988039c16b400e708230039c206400e707cf0039c166400e701ad0039c1a5400e704bb0039c116c00e7051d0039c105400e704f3043640146003e00518445801460b7e005183fd801460ff2005183fb801460fda005183f480146005a0051841180146005e0051848b801460ba2005182e0801461302005182de801460f32005182dd801460b6e00518267801460a9e0051844b801460a7a005181d2801460b3600518028801ce0cde007382f0801ce0d4200738307801ce0d4a00738053801ce01da00738001801ce130e00738238801ce119e0073834b801ce0c4a007383d6801ce0032007383bd801ce012600738032801ce00da0073805f801ce00ae00738111802c200a307990028c1ea400a3012700514007e005a001f84118007e005e001f848b8007e0ba2001f82e08007e1302001f82de8007e0f32001f84a98007e0b7e001f82dd8007e103a001f840c8007e0fba001f83ec8007e0fae001f80288007e00e6001f80828007e0b6e001f842e8007e099e001f82a78007e112e001f807c8007e0fea001f829e8007e0746001f832c8007e0bba001f82be8007e1062001f83368007e0726001f80538007e0266001f80768007e0b62001f84328007e0b66001f82998007e003e01258443804960f520125813d8049602ba012583318049608ca060a800fc1664003f0659000fc2604003f05dd000fc03b4003f0133000fc029c003f066d000fc1f74003f07d7000fc2174003f07f5000fc20c4003f057d000fc166c003f04cf000fc16ec003f05b7000fc153c003f05b5000fc1e64003f001f0092c0fdc024b03f90092c15ec024b049f0092c198c024b01bf0092c049403eb022100fac16ac03eb089d00fac097c03eb026100fac099403eb00b900fac035c03eb0037045240496093e01258331804960af6012582cc804960b36012582cb804960a120125810f80496114a012583308049604ca0125810482272020b00510082c01cc020b002f0082c254c020b05bf0082c2094020b05bb0082c2074020b081b0082c1f74020b07db0082c0414024b01f50092c0494040b085b0102c2654040b00f90102c19b4040b066b0102c02a4040b02430102c1514075d012582df804960fba0125841180496005e0125848b804960fb2012580828049603ea012581c98049600a201258039804960b760125840e804961032012583e8804960f9e012583e68049610ca01258092808161122020583348081606ee03f88092c16fc024b07dd0092c208c024b002f0092c245c024b07d90092c0414024b01f50092c0e4c024b00510092c01cc024b002d0092c1744024b05c10092c254c024b05bd0092c2094024b05bb0092c0494040b03f70102c0fe4040b057b0102c0ddc040b066b0102c1964040b00a90102c1774040b086b0102c09fc040b01330102c0b24040b06630102c1164040b04510102c0c34040b03190102c0c4c040b065f0102c1984040b06370102c182c040b06210102c00a4040b01b30102c018c1295) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8183598020610d206a88039c260400e7079f0039c172c00e705c90039c16b400e705bb0039c1f7400e707d70039c00bc00e7080b0039c153c00e7053d0039c1fd400e700510039c050400e7027b0039c09d400e700730040c1a1c010306b30040c1a9c010306b90040c233c010304510040c200c0103096d0040c18a40103098f0040c184c010305890040c1ec40103077b0040c0254010306730040c00240103014b0040c029c010301510040c055c010308fd0058401ce112e007382cd801ce0fba007383eb801ce1016007383fa801ce0f3e007382e5801ce0b5a00738434801ce0d5200738356801ce0d0a00738467801ce08a200738401801ce12da00738313801ce131e0073828e801ce0c22) (ReplayFast.packedGroup 2 0x39c16dc00e702810039c141c00e70869035c400b6003e002d8437800b60b96002d841c800b6105e002d82e4800b607fe002d841d800b6106a002d8201800b60b5a002d82dd800b60b8e002d8433800b60b9e002d8016801ce00e6008181438020604de008180288020609e60081828e8020608a2))))
def a5 : List (Nat × Nat) := [(15,0x6dc1e20e505d82a0126081), (22,0x7883941800bb054024c102041), (23,0x38a0fc066032012607c), (40,0x38a0fe066032012607e), (57,0xe283e01980c804982040fa041), (81,0x3f01f00ac049820408202c), (130,0xff070830017c0930200084032011)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x24382c18090e01ee024383c08090e0f56024380658090e01a600ae8110c26040443001f0110c0494044302150110c21740443080b0110c16dc0443002d0110c21bc044305d10110c1704044305bd0110c1e64044309530110c16fc044308230110c16ec0443081d0110c2064044307dd0110c1f64044307d70110c1fd4044300f90110c15f4044308370110c153c044303a30110c14f4044308650110c0e4c0443057f0110c245c0443021f0110c2624044305890110c0db4044302210121c19b4048706b10121c17c4048707ab0121c07e4048701e70121c006c048700b70121c034c018d022184c08088604e20221813b808860d5a02218365808860cd2022182f68088603ce022183d58088603f2022184c680886016e022180698031a043f06a1010fc09c40d490215842e808561016021582db80856005a02158437808560ba2021582e08085612a6021582df808560b7a021582dd808560fba021583eb808560b66021583fd808560fea0215807c808560afa0215841880856106e0215829c808560a660215844b80856070e021582918085602a60215834a808560d3a0215832d8085603ce021580ca8085601ee021583d5808560d4a0215834e808560cb6021580fc808560b6e021582dd8085604ee02158105808560d360215810880856119e0215810a8087e0c4a021f800e8031a02a7059b00a9c166402a7081b00a9c206402a7081700a9c0fdc02a7049f00a9c11ec02a7030f023640496003e012580168049610de012582e8804960b82012584c0804960b7a012583cc8049612a6012582df804960b76012583ee804960fae01258492804960f520125809380496040a012580928054e04f2015381378054e04f60153813a8054e0da6015383638054e0da2015384058054e0ff6015383fa8054e01f2015384188054e106e015383328054e0a660153844b8054e119e015380798054e08ca015382cd8054e0c5e0153830b8054e003a015383bd8054e012a015380328054e02a6014a8092c007c024b02050092c00b4024b086f0092c1744024b05c10092c1ea4024b09810092c16f4024b07990092c16fc024b05bb0092c0494043f07ef010fc1fac043f057d010fc1f9c043f0831010fc20dc043f021d010fc16dc043f054f010fc14f4043f06b1010fc1b54043f066d010fc03fc043f028f010fc0a2c043f01e7010fc07e4043f06cf010fc1b74043f08cf010fc14cc043f0635010fc1194043f001d010fc1874043f00c7010fc0024043f00d30057408760b76021d80f8808760b66021d829c808760a46021d836a80876050a06de8102c2174040b085b00f8c07c4040b028b0102c0a040da501f18368807c6050a06da8092c007c024b002d0092c21bc024b05bf0092c1f74024b07d70092c049403e306d500f8c0a2c03e3028500f8c1b7403e306df00f8c1fec03e3080b03fa40496003e012580168049610de012582e8804960b82012583d48049600e6012584c0804960b7a012583cc8049612a6012582df804960b4201258412804961046012582dd80496024a01f183f4807c610e201f18405807c6101201f180e3807c6095a01f182d2807c6010201f182d9807c6123201f18291807c60afe01f1829b807c603e2020580fa80816050a020580fc819aa03eb066500fac07ec0da501f184c0807c603e201f58332807d60c5e01f583c0807d601e601f5800e807d6016e01f580698031a03e3059900f8c0a3c03e3028500f8c1b3403e3046504c84071e0b5204e28092c16fc024b03c50092c1744024b05c10092c1ea4024b05bd0092c007c024b05a10092c208c024b05bb0092c2604024b07dd0092c1f5c024b07f50092c1fec024b03850092c1fe4024b00810092c12b4024b05a90092c03a4024b00ff0092c0a2c024b02850092c1ab4024b06db0092c079c024b01950092c14f4024b090d0092c136c024b055d0092c160c024b06690092c16ac024b07810092c0844024b02150065403a60b7e00e981e2803a60ba200e982e0803a60b7a00e98093803a60b7600e98368803a60c2e00e98140803a6051a00e98369803a60d8e00e9829e803a6113e00e9826d803a60ab600e9823a803a60cca00e982ce803a6090600e98317803a6003a00e98321803a60ef600e9804a803a6008e08dc8040c16940985007383e6801ce102e0073843d8204a005b05bb0016c172c005b08690016c20d4005b083b0016c20e4005b06ab0016c00b400e706950039c09e400e702850039c014400e7002f0039c202c00e7053d02a7400b60b76002d83ee800b60fae002d8402800b60fea002d8400800b60d5a002d8138800b604fa002d8028800b6005e002d829e8153a003f0825000fc16ec003f07dd000fc1f5c003f05ad000fc007c005b086f0016c1724005b05cb0016c100c005b08350016c20ec005b03ff0016c20bc005b08390016c00b400e705c50039c219c00e708f10039c173c00e700810039c03a400e708690039c1a5400e708050039c1fd400e708010039c01cc024b06ad0092c0144024b027f0092c13cc024b06a90092c11440a3900e982d6803a60b7600e983ee803a60fae00e9834b803a6100a00e983fa803a6100200e9835c803a603e200e98134803a608a200e98028803a609e6051c8040c16b4010305bb0040c1f74010307d70040c1f6c0103002f0040c202c0103054f0040c14f4010307f50040c0144010300730040c21a4010306970040c2004010306b90040c09cc010306b30040c11440103098f0040c144c010303770040c0f3c010300a901d6401ce0b5a007382dd801ce0fba007383ed801ce0d2a00738400801ce0d5a00738139801ce0d5200738228801ce131e00738289801ce06ee007381e7801ce015203ac8016c007c005b086f0016c172c005b08390016c1724005b03ff0016c20ec005b04030016c1f74005b07d70016c1f6c005b002d0039c201400e7087f0039c1fd400e703d50039c200400e703ab0039c01cc0103002f0040c14f4010300510040c09d4010306b90040c21a40d59) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1f0039c00b400e7086f0039c16f400e707990039c16fc00e705bb0039c1f5c00e7080b0039c217400e702150039c01cc0103069d0040c1aac010306d10040c220c010308e70040c1fdc010303f70040c0fe4010301e90040c15f4010307e70040c15ec010302e30040c1624010306650040c17ac010300070040c006c010301970040c02bc010300bb001d401ce10460073800f801ce130200738092801ce042a00738040801ce10ba00738405801ce005a00738437801ce00e6022182e8808860b82022182de808860f32022182df808860b42022181108090e0fd6024383fb8090e0ff2024382568090e0d2a0243810f8090e0c1e024382d48090e09b6024380f38090e121a024380048090e0cb6) (ReplayFast.packedGroup 2 0x81834e80206100a008182dd8020607f2008181fb8020605c6008182f580206032e008182c4802060af6008181348020604fe0081836a802060d8e0081818c80206129200818468802060c2e00818321802060c5e008180d680206008e0081800c8020600b200818030800ea00e701250039c260400e7))))
def a6 : List (Nat × Nat) := [(15,0x1e20e505d82a0126081), (22,0x1c507803941980c805d824c10204d), (57,0xfd07283301900bb054024c10204d), (64,0x3c017c0bb05c024c10207d03c81c009a04902000e006e008), (116,0x1b707f83e01ec0f407803b41ca0bc05d826012608103f01c009a041), (146,0xe506603201760a8049820409a041), (169,0x4001ba0d906603201820be05e02e0126040), (227,0x1f80f007683a81980ac), (248,0x1f80f8078024c102041), (250,0x3f01e00ac04981c00da04d), (258,0x1ea0f0072824c102041), (270,0x1f80f407803a01700b704982040fc041), (271,0x3f81f00c004982040e2040)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x25b810f8096e0b26025b82dd8096e1302025b83e78096e0f9a025b813c8096e04e2025b80a98096e07ee025b818c8096e127e025b824f8096e0942025b80ca8096e0bda025b82098096e000602a48110c087c044305930110c16ec044309810110c1f3c044307cd0110c1b54044306d10110c09d4044301530110c0fdc044303190110c24fc0443049f0110c1284044306170110c17ac044304130110c000c0549021f80d98087e0daa021f83688087e04e606c680d9c066c036706dd00d9c0a240d9d019b81388066e04ee06ca80cac1874032b0271030c4054e043e069c8068c166c01a307dd0068c1f5c01a307f50068c15f401a309810068c16f401a307990068c16ec01a3081b0068c205c01a305b30068c14cc01a305990068c118401a304670068c11ec01a301250068c034402a7069d00a9c1b5402a706c700a9c185c02a703f700a9c0fe402a7030500a9c06fc02a7057b00a9c0b8c02a7064300a9c17ac02a7004700a9c000c02a7019900a9c016402a701cb0452403460ba200d182e0803460b7a00d182dd80346130200d180688054e04ee015380d18054e0d4a015384c28054e062203f68068c1e6401a3069b0068c198c01a306150068c0fdc01a303f90068c0c1401a300f70068c1eac01a301f90068c15ec01a302e30068c190401a305e90068c011c01a3001b0068c000c01a300590068c0344018d012580928054e051e0153813c81b3a024b06d50092c09ec0d8d008180168020600e600818437802060b7e0081800f802060b760081804080496040a012580f8804960b660125825e804960ff601258470804960a66012582918049608c2099c8040c00b4010300730040c21bc010305d10040c1704010309810040c16f4010307990040c254c010305bf0040c007c010305bb0040c0204024b08830092c2014024b07f70092c0fdc024b03f90092c15ec024b02e30092c1624024b012500a9c088402a7015300cac097c032b019b00cac0654036706db00d9c0a24036706cd00d9c0c640367094900d9c23440367061b00d9c191c0367063300d9c000c0367077b00d9c011c0367001900d9c00ec03670061002f40656033601958402806560b76019581fc806560b12019581fb8065605c6019582bd806560f32019581418065604fa01958134806560d960195800c806560632019584a4806560c3201958322806560006019583bd80656008e0195801d8065600c2005e80a9c201402a705bb00a9c0fe402a703f700a9c0b8c02a7057b00a9c1e6402a706d300a9c17ac02a706d100a9c21ac02a7027f00a9c1b1c02a7031900a9c252402a708d100a9c185c02a7064300a9c18bc02a7000300a9c011c02a7006300a9c06cc02a7077b00a9c01a402a7006d002f40496003e01258016804960102012580398049610de0125844180496100a012582df804960fee012582dd8049607f2012581fb8049605c6012584a9804960fae012582d98049610b60125825e8049611c2012584738049601f201258299804960a46012582be804960b32012582308049608ce012580928054e0da60153836a8054e04da06c68092c065c024b019b0092c2614024b026b0092c09dc0d99008180398020610de008182df802060b76008183e8802060f9e008183e6802060d3a008183518020604d6008181418020604fa00818352802060d3600818448802060a46008182308020610b6008183fd814da00e705c90039c0ffc0b95002d800f800b61302002d8016801ce10de007382df801ce024a00738039802060102015380a9806560ff6019583fb806560d420195813e81a8a02a7098100a9c007c02a7002d00a9c21bc02a7012500a9c01cc02a7008100a9c174402a705c100a9c16f402a7079900a9c254c02a705bf00a9c16ec02a707dd00a9c1f4402a707cf00a9c1f5c02a707cd00a9c054c032b069500cac1a8c032b01e700cac065404b7026b012dc07f404b7027d012dc1a9404b70891012dc0f1404b70919012dc148c04b7085b012dc15fc04b70539012dc03e404b70831012dc196c04b707f5012dc03dc04b70781012dc0e7c04b700b7012dc157404b70213012dc16ac0421015384c08054e003e015380168054e10de015380928054e00e6015380408054e0b7a015382dd8054e1106015384028054e07ee015381fc8054e05c6015380a98096e0486025b812f8096e04b602c9800c80b2604d202c9836d80b260c6602c9814480b2611a206cc8134c16ec04d302830134c09f404d306cb0134c23440c61025f82f68097e04fa05ee812dc260404b701e7012dc16ec04b703f9012dc162404b703f7012dc0b8c04b7057b012dc1e6404b7019b012dc085404b70007012dc1e0404b7003b012dc02ec04b700b1012dc029c04b7024b012dc19ac04b70367033f4092e0506024b813e8092e0cd2024b83658092e1196067c8121c1ab40487027d035740886104a0221841180886103a0221840d808861032022183ee808860fb2022183ed8088610ca022181c980886122e022181a780886075e022182da8151202a7001f00a9c00b402a7086f00a9c220c02a7012500a9c201402a705bb00a9c0fe402a7058900a9c0fdc02a702e300a9c15ec02a7098100a9c01cc02a7008100a9c16f402a7079900a9c254c02a705bf00a9c1f5c02a705b300a9c216c02a708e700a9c03e402a7057d00a9c20c402a7053900a9c14cc02a7052300a9c054c044301970110c07d4044302150110c1ac40443026b03574085603ce021580ca80856000e0215801d80856017600ae80fac1f5c03eb07db00fac15b403eb001900fac006c03eb02f303104065e0bde01978135817c2010305bd0040c1e64010309530040c16fc010305bb0040c1f5c0103069d0040c1aac010306d30040c220c010308050040c1fdc010303f70040c0fe40103086b0040c15ec010302e30040c1624010305eb0040c001c010301970040c020403eb06d100fac216c03eb08e700fac03e403eb057d00fac199403eb01f5010ac006c042b00c7010ac033c0075) (ReplayFast.packedGroup 3 0x497020c403a602a600e982dc803a601d2069c80a9c054c044301f90110c1b54044302750368407e604f201f9814581b7201a300810068c217401a3080b0068c16dc01a3002d0068c01cc01a3086f0068c174401a305c10068c260401a305bd0068c1e6401a309530068c16fc01a3001f0068c208c01a305bb0068c207401a308190068c1f7401a307d90068c1f5c01a300f90068c1fd401a3057d0068c20ec01a308310068c20dc01a3054f0068c225c01a303a30068c14f401a300d100fcc219403f3039300fcc15fc03f3091700fcc087c03f308cf00fcc088403f3025b00fcc1b7403f3066d00fcc18d403f301ed00fcc03dc03f307ab00fcc07e40593001d0164c02dc059300d300634096e0442))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x80b0068c217401a300d10074c1fec01d307f70074c1fe401d3088b0074c0e1401d301530074c16e401d3053d0074c227c01d3054f0074c157401d3055b0074c20d401d3082b0074c111c01d3086d0074c03a405930221012dc096c0593028b0164c0a240d35025b83e88096e0f9e025b83e68096e1122025b814781b2a044305930110c12540443) (ReplayFast.packedGroup 1 0x5b001f0016c208c005b05bb0016c2064005b07cf0016c00b4010300730040c21bc010305bd0040c16fc010300810068c16dc01a3))))
def a7 : List (Nat × Nat) := [(22,0x3941980bb054024c10204d), (57,0x7141ca0c9), (146,0x1fc0f0070024c102041), (169,0x1fc0f80780300126081), (202,0x3f81f009804982040e2018), (203,0x3f81f809304802040e2010), (205,0x1f00e004982040fe071), (217,0x1fc0f8070024c102071), (250,0x3701780ac049813402200d), (252,0x1fc0f804982040e2041), (266,0x5402400e204d02480e0060029012008002200c), (271,0x1fc0f80780380126081), (272,0x3a01c20df06e832418c0c4), (289,0x3f01f00c804982040e2048), (293,0x7c030417c0bc05c024c10207d038810005c02c), (301,0x1f00e0060024c102071), (303,0x3f01f009304802040e2010), (308,0x3e01820be05d82e012608103e81c408001c)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8310074c18bc01d305330074c005c01d304a30074c127c01d302b5021640166005a005980688016610de005982df801660ff60059842d8016612a60059807c801660b66005982e8801660b7a005982ca801660b76005983e8801660fae005983e68016601d2005984418016611ce0059849280166100a005984c48016610760059841880166106e005981fb8016605c600598299801660a72005982918016600b2018d82db8063604d6018d814180636032e018d8336806360d9e018d8468806360946018d824f806360c6a018d821680636002e02b4802cc00b400b300d1002cc21bc00b305bf002cc216c00b305bb002cc1fec00b305b3002cc1f5c00b300e9002cc239c00b30831002cc14e400b30523002cc14cc00b30599002cc220c00b30805002cc16f400b30925002cc0fdc00b3057b002cc174400b30989002cc0b8c00b30589002cc20dc00b3083b002cc15f400b30953002cc03e400b30981002cc063400b30461002cc119c00b303a3002cc084400b30003002cc0164034301a10109c1b7c042702770366406860f9a01a183e780686130201a181d180686042201a1800180686054a01a182c9806860af601a182ca806860b7601a183ec806860fa201a183ed80686127a01a1823b80686063a01a18109806860af201a1815a80686007601a18022806860b2e01a180d080db60326036d82b780db6082e036d821780db60d7e036d8218822a200b305bd002cc1e6400b305bf002cc018400b300bb002cc016406db0109005c408460c3a0211813b81852031b002d00c6c0344031b086f00c6c16fc031b085b00c6c16ec031b07fb00c6c16cc031b07d700c6c03a4031b08e700c6c20c4031b053900c6c148c031b088300c6c2014031b05bd00c6c2494031b03f700c6c15ec031b053300c6c1744031b098900c6c0b8c031b058900c6c20dc031b083b00c6c15f4031b095300c6c03e4031b098100c6c1e64031b018d0108c084406db093d01b6c11dc06db047101b6c0db4071701e701c5c0e8c0717000701c5c0e2c07ff00bb005740e8e0be203a3813b817a20717036d01c5c084c0717036101c5c001c0075036d835880db604ee06a881b0c068406c3019f03544084e04260361813b80d861332066c8109c198c042700170316408460af6021182ca808461302021182f7808460dbe0211835780846000e0211813b8084603ce021180cf80846015e021183668084601760211822480846093e0211801d808460ada042c80c6c00b4031b00d100c6c21bc031b05bd00c6c16fc031b085b00c6c16ec031b07fb00c6c16cc031b07d700c6c03a4031b08e700c6c20c4031b053900c6c0e24031b052300c6c1744031b088300c6c2624031b058900c6c007c031b095300c6c03e4031b080500c6c2494031b03f700c6c0b8c031b037f00c6c14cc031b083700c6c20ec031b057d00c6c1704031b098100c6c1e64031b082500c6c208c031b01fd00c6c084c031b05ef00c6c1abc031b000700c6c079c031b00af00c6c19ac031b00bb00c6c1b0c031b06af00c6c0634042309810108c17bc042300070108c15ec042305950108c16ec0423021101b0c09dc06c306cd01b0c128c06c3049f01b0c00ec06c3056d02164084e0b0e021382cc8084e100a0213840c8084e0fa2021383e78084e102e0213849e8084e0a9e021382388084e074a021382368084e06b20213846180b02042309810108c1b7c042305f10108c1ac4042306c50108c24f4042309990108c001c0423018d001d407f60b5605028074c00b401d300d10074c21bc01d305bf0074c1fec01d3085b0074c254c01d300f90074c16cc01d305d10074c170401d309810074c16f401d307990074c007c01d308230074c16ec01d300e900fec163403fb080b00fec0e7c03fb039b00fec0b2403fb034500fec246403fb052300fec15fc03fb091700fec14dc03fb053900fec238403fb055d00fec156c03fb05a500fec16ac03fb04ff00fec07f4042306a30108c19ac0423028f0108c03fc042301270108c1e04042306cd0108c02dc042304650108c120c042301570108c186c042306470108c022c029501fd84c0807f6050a01fd80fe808460cb60211834a808460d320211807b808460f02021180c680846042202138109802da068b02c901a2c1a94068b0285036f40b2604f202c9813581a8a01d300d10074c21bc01d305bf0074c1fec01d3085b0074c16cc01d305bb0074c1f7401d307d70074c1fd401d308310074c14e401d305230074c03a4059302790164c09ac059302770164c1a8c0593069b0164c11c4127900e982dd803a60d4a00e98142803a6043a00e98092803a608e2093c8068c172401a3040302e54020610b6008183ee802060fae0081841b80206106a008183fa802060b96008183fd802060b7e086e8016c007c005b05bb0016c1f74005b07d70016c00b4010306b50040c020401a306b90068c216c01a300d10074c1a5c01d302850074c09e401d306bb0074c1af401d3080b0074c14f401d3054f0074c20dc01d308350074c1fd401d305cb0074c1fec01d305bf043740346010200d1835c8034610b600d182dd803460fba00d183eb80346100a00d18400803460fea00d1841d80346106200d1841b803460b9600d18299803460a7200d18437803460b7a00d182df80346110600d18492803460a4600d181fb803460d7a00d181358034604ee00d1835d803460d6600d1824f8225a010309290040c1b9c010306ed0040c1bc4010306f50040c1bec010307d30040c193c010307010040c1c0c010307070040c1c2c0103070f0040c1c4c010307170040c1c6c0103072d0040c2074010306b70040c1db4010308770040c1dac0103091b0040c1d34010309590040c1cdc010307330040c1ca4010308610040c1c8c010305bb0040c1f74010307d70040c1f6c0103028b0040c09c40103027d0040c17140103071f0040c1af4010306bb0040c2014010303b90040c14f40103085d0040c153c010303ab0040c20dc010308f10040c239c0b7d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xe984c0803a60f0200e982d9803a60b7a00e983cc803a60b7600e983ee803a60fae00e980c6803a60b6e00e9807480686124a01a180938068601e601a18137806860daa01a1810e80686123201a18291806860b4a01a18418806860afe01a1829b806860fea01a1805b8068608ca01a184048068602ae01a1830b806860c5e01a1804a8052a01d300d10074c21bc01d305bf0074c1fec01d3069d0074c201401d308830074c0fdc01d3031b0074406360da6018d84058063608e2093c8074c17ac01d300d10074c21bc01d305bf0074c1fec01d3085b0074c254c01d300f90074c199401d305b30074c165401d307d10074c1f5c01d307cd0074c201401d308e70074c0c4c01d300810074c20ec01d3) (ReplayFast.packedGroup 2 0x686033a01a1800380686114a01a180e4800ea031b06c700c6c16ec031b012500c6c0a1c031b06d300c6c202c031b04d900c6c14f40a9d00e98016803a601a200e98437803a60ba200e982e0803a60b7e00e983fd803a610b600e984a9803a601f200e9800f803a600b200e98332803a60f56))))
def a8 : List (Nat × Nat) := [(22,0x1ca0cc05d82a0126081), (44,0x3e41ca0bb054024c102071), (64,0xf90768394178093), (104,0x7141ca0cd), (116,0x3e41ca0e105d82a0126081), (198,0x1e80f0072838019a0bb04982040e0041), (208,0x2400c205e02e0160092030014808002200c), (254,0x1fc0f007783a81cc0ce), (264,0x3f81c009804982040e2018), (356,0x1f80c004982040fe071), (418,0x1fc0fc060024c102071), (432,0x1c00c804981c40a2011)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6770134c1e6404d3002b0134c06f404d300a70134c03bc04d300d70134c098404d300e50134c227404d300b70134c16c404d305a5029c408460b66021182dd80846130202118324808460d2202118367808460d02021180dc808460056021183cc808460346021180538084601de021181008084601ae021180728084603aa0211805b808460b4a021180f3808460a6602118358808460b320211823380846114a0211804680842049708010125c1f74049707d70125c2164049707f50125c16b4049701250125c16cc049705bb0125c1f34049708170125c0cfc049704dd0125c0fc4049708150125c15ec049708e10125c12dc049705b10125c14cc049704670125c0844049707a30125c092c04d306490134c1a4404d306cf0134c1a0404d301b90134c011c04d3002b0134c029c04d300750134c045c0219024b83d18092e04ee024b81058092e0d12024b83208092e0cee024b80238092e0056024b80538092e01de024b80868092e023600d68074c02fc01d308010074c201401d3001f0074c16ec01d307dd0074c1f5c01d307cd0074c1f6c01d307d30074c03a4049705bf0125c0634049703ab0125c0ea4049703b90125c066c049708590125c1fd40497054f0125c15f40497033d018f4066e0d9a019b813b81b7a031b087f00c6c171411e100e9805f803a6100200e98402803a6003e00e982dd803a60fba00e983eb803a60fb600e981d9803a6075600e981d7803a610fe00e982e2803a607f200e98478803a6005a00e98473803a610b200e98366803a604ee00e9836f803a600b200e9848c803a60a460962805fc16b4017f001f005fc16ec017f081d005fc1f74017f07db005fc1f4c017f021f005fc096c017f019b005fc2014017f03b9005fc02fc01d306db0074c1b2c01d3053d0074c0a3c01d303ab0074c0ebc01d305c50074c23c401d305bf0074c1fdc01d303f90074c0fdc01d300590074c162401d302e30074c20a401d303330074c0cd406fd00bf82d6802fe043e00bf812d802fe077200bf8402802fe033600bf800f802fe0b7600bf840e802fe0fba00bf83ed802fe0fa600bf8145802fe051200bf82e2802fe0d9a00bf829e802fe075600bf81d7802fe11e200bf82df802fe0fee00bf81fc802fe07ee00bf82c4802fe05c600bf802c802fe105200bf8199802fe066a037e802cc1f7400b307d9002cc149c00b30393002cc21140ab9002d83e6800b60fa6002d82be800b60676031e800fc16ec003f0981000fc007c005b002d002cc0164017f00e9005fc0634017f0805005fc02fc049701b30125c084c0497021d0125c1b6c0497028903664087610ba021d826c808760a7a054e8109c0a0c0427027d0365402fe005a00bf8068802fe10de00bf800f802fe00b200bf84c0802fe01d200bf80c6802fe110600bf82df802fe0b7a00bf8492802fe0b7600bf83fb802fe100a00bf81fb802fe0af600bf82e8802fe0b8200bf83cc802fe12a600bf8464802fe125a00bf8468802fe05c600bf8462802fe017e021382db8084e04fa021384358084e04d20213812f8084e0c32021383228084e0006021383bd8084e026a021380238084e00c60213802f8084e00da0213803f8084e00d60213803d8084e002e021380128092a017f002d005fc0344017f086f005fc007c017f0059005fc2604017f00e9005fc0634017f0883005fc16fc017f05bd005fc2494017f0805005fc16ec017f07f7005fc2314017f03f7005fc24b4017f02e3005fc2344017f08c9005fc15ec017f05d1005fc1704017f0799005fc1654017f00bf0109c2174042708330109c20e4042705ef0109c186c042706470109c18cc042700030109c1dec042701350109c011c042700630109c1eb40427005f0109c01b40427007f0109c01ac042700690109c255c0427056d0109c166c042706c30109c1124085900bf8016802fe01a200bf8437802fe003e00bf802c802fe130200bf8074802fe031a00bf8441802fe0b7e00bf82de802fe124a00bf8402802fe0b7600bf83fb802fe118a00bf81fb802fe125a00bf8171802fe0b1200bf8468802fe119200bf82bd802fe0ba200bf82e0802fe0f3200bf84a9802fe0fae00bf8473802fe01f200bf82be802fe042600bf82f7802fe0cd600bf836d802fe0c3600bf8323802fe0c6600bf8001802fe0f5600bf800b802fe03da00bf83bd802fe00c600bf8035802fe017e00ae8109c11c41279018d82dd8063602a6018d80c68084e0d420213813e8084e0d46021384058084e10ba0213826c8084e0a7a054e80c6c16ec031b020500c6c07c4031b028500c6c202c031b04d900c6c14f40a9d00e98068803a610de00e982dd803a60da200e9807480636031a021380a98084e0d3a021381028084e03e2021381408084e10160213826c8084e0a7a054e80c6c1744031b05c100c6c16f4031b079900c6c16fc031b080500c6c220c031b092500c6c2324031b092d00c6c1fdc031b03f700c6c2344031b061700c6c0b8c031b08c500c6c15ec031b062f00c6c1dec031b05eb00c6c190c031b07ad00c6c000c031b013500c6c011c031b006300c6c017c031b006d00c6c01fc031b006b00c6c01ec031b001700c6c0094031b066500c6c0d9c0cf100e98368803a60b7600e9810f803a60d8e00e98146803a604fe00e9834e803a60da600e98402803a610ba00e9826c803a60a7a054e802cc00b400b300d1002cc21bc00b305d1002cc170400b30981002cc16f400b30799002cc254c00b305bf002cc007c00b305bb002cc1f5c00b305b3002cc216c00b307fb002cc03e400b300590074c199401d307ab0074c03a4031b06c700c6c06340427069d0109c2014042708830109c239c042703f90109c0fdc042708310109c1624042702e30109c15ec042705330109c14e4042705eb0109c1664042705230109c1b540427026d0109c06fc042706d30109c24f40427059b0109c11dc0427062f0109c005c042701a10109c1aac042704670109c185c042700030109c1dec042700570109c01b400c9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x19b82dd8066e103a019b83ee8066e0fb2019b83eb8066e0fb6019b83e98066e024a019b80cd8092e0b8a024b81fc8092e10b2024b829f8092e0fea024b84148092e005a024b81d68092e11e2024b82df8092e0a4a024b849380e4a042300e90108c16d4042300bf0108c2004042308050108c16cc042305ad0108c007c042305bb0108c26040423081d0108c1f74042307d70108c1f34042307d30108c163c042308830108c0ecc042303b70108c0ee4042303b50108c21bc042301250108c066c042305cb0108c1714042308590108c14fc042308670108c1fd4042308290108c17340423057d0108c0c7c0423024b0108c225c0423059b0108c084404d302770134c082c04d306890134c190404d3) (ReplayFast.packedGroup 2 0x9a6000e02698001809a60d5e026982338186a049706470125c17bc049707d70125c1f6c049700e30125c037c049701d50125c01dc0497003f0125c2294049700630125c15b40497059b0125c0bcc0c65019b81088066e01d2019b805f8066e1002019b84028066e0b66019b82d68066e003e))))
def a9 : List (Nat × Nat) := [(15,0xe505d82a0126081), (22,0x1c80b105582a014a093), (44,0x10007f83e81ce0be05c02dc12607e), (95,0x7c03801760a804982040f8071), (116,0xfa07003041760a804982040f8071), (198,0xdb030417603b), (205,0xfe07003041760a804982040f8071), (264,0xe006082fc1760a804982040f8071), (265,0x1f00e004982040fa071), (270,0x8003fc1fa0e506682f017607c), (293,0x9783f017809e04982400f806102f01600a003e01d80c004000e), (308,0x7e03e41b209303e00a4022009)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2ea8135c161404d703f90135c0e84068d016b842c805ae103a016b83e9805ae0422016b81bb805ae09aa016b84a8805ae1052016b82588146a01d308870074c24ac01d305d104334031610b200c5840580316017e00c5800f803160b7600c584c080316103a00c583ee803160f9e00c583eb803160f9a00c5840b803160fa600c58074803160daa00c5835280316042200c583cf80316105200c582588031602d600c58421803160a4a00c58423803160b7e00c583488031610de00c584788031610ce00c582e580316018a026b82e7809ae11fe026b835e809ae102a026b8434809ae089e026b828e809ae0a2a026b82d4809ae09aa026b82a5809ae0b12026b84a0809ae0cda026b83fa809ae0f02026b83d7809ae1006026b8298809ae082a026b82b5809ae054a026b81b8809ae12ea026b8340809ae0c6a026b8053809ae003a026b805c809ae01a600c68074c216401d3080b0074c02fc01d3001f0074c16ec01d309810074c207401d307dd0074c1f3c01d307d70074c1f3401d308170074c1f4c01d300e90135c1e7c04d701250135c09ec04d702110135c20a404d704b10135c05ac04d708430135c149404d708470135c16fc04d706890135c21bc04d708f10135c219c04d705cb0135c031404d705cf0135c23fc04d708150135c1acc04d705930135c113c04d7051d0135c145404d705a90135c135404d7054b0135c162404d706630135c250404d707810135c1ebc04d707f50135c200c04d705310135c105404d7056b0135c0a9404d703710135c25d404d706770135c18b404d700a70135c007404d700b90135c034c018d02118405808460a7e021182638153a02d705b300b5c206402d707dd00b5c1f3c02d7081700b5c1f6c02d707d300b5c168c02d704b100b5c14e402d7053b00b5c1fec02d7080300b5c166402d705bf00b5c11b402d7086f00b5c23c402d7086700b5c172c02d705cf00b5c102402d7040b00b5c254402d704af00b5c145402d7057f00b5c0c9402d7020f00b5c0d4c075900e9842c803a60b6600e98405803a6103a00e983ee803a60fae00e983e6803a60fa600e9834e803a601d2016b8478805ae0b7e016b83fd805ae0fea016b82be805ae063e016b826a805ae0a9e016b829f805ae1052016b8258805ae0a4a05388074c1a7401d308590074c202c01d309810074c207401d307dd0074c1f3c01d307d70074c1f3401d308170074c1f6c01d307d30074c170401d305d10074c21bc01d308670074c172401d305cb0074c173401d305cf0074c254401d300c50074c14fc01d308290074c168c01d304b10074c23fc01d306970074c205401d308690074c05ac01d3044f0074c101c01d306e10074c147401d305150074c1b8c01d304d50074c244401d3065b0074c250401d307810074c1fd401d300e90108c1fec042304af0108c15fc042303250108c083c0423035301d6403a6100600e982c4803a6096200e983e9803a60c9a00e98380803a60e3e00e9840e803a60d3e00e983b6803a610ee00e983b5803a6123600e983a6803a612b200e9839b803a60e6200e98395803a610c600e98392803a60e3a00e9838c803a60e2a00e98388803a60e1a00e98384803a60e0a00e9837e803a60dee00e98379803a60dde00e98374803a6130200e983e7803a60f9a00e98292803a60d0600e98298803a6082a00e982b5803a6054a00e981b8803a60cde00e98053803a6041200e9809f803a6128a00e9805c803a601ca00d68062c202c018b07dd0062c1f6c018b096501d5402fe003e00bf82dd802fe0b5a00bf805f80316018a00e982e3803a601d2021180cd80846024a0211834d8084604ee06a480cdc21640337080b00cdc2074033707dd00cdc1f340337081700cdc1f6c033707d300cdc14f40337090f00cdc227c0337054f00cdc11dc033701a300cdc21bc033708f100cdc219c033705cb00cdc0ea40337019b0108c173c042308150108c21440423057f0108c20a4042305a30108c1484042304fb0108c12dc0423040702574068e0b7201a382df8068e123201a384ae8068e0ff601a382918068e00b2096280cdc2074033707dd00cdc1f3c033707cd00cdc205c033707db00cdc1f4c033705c100cdc0eac033703a900cdc1744033703c700cdc0f140337085100cdc21bc0337086700cdc0c940337082900cdc172c033705cf00cdc168c0337052100cdc13ec0337081500cdc12dc033704070257403a60d4600e9814781b32018b00bf0062c007c018b05bb0062c2604018b081d0062c1f74018b07db0062c1f4c018b08050062c2004018b00e90062c0844018b019b0062c16e4018b05410062c14f4018b08290062c1b34018b05a30062c1484018b028f0062c068c018b05c50062c0fe4018b03f70062c1624018b02e30062c15ec018b05ef0062c031404d705bf0135c1a3c04d7018d0135c219c04d707990135c0eb404d705cd0135c173c04d704fb0135c155c04d704330135c123404d706470135c009c04d7026b0136c15fc04db00a70136c12bc04db067f0136c169404db04b70136c0d9c04db06af0136c19ac04db00070136c1e0404db003d0136c02ec015d026b84c0809ae0d1e026b83cc809ae0bde026b82c4809ae0b46026b8107809ae095e026b82d2809ae096e026b8357809ae000e026b801e809ae017600b08107c1f3c041f07d30107c0d3c064900c582f7803160a4200c582d1803160b7200c582d9803160b7600c584c0803160fba00c583ec80316072600c581c7803160afe00c5819180316108a00c584208031611de00c583cc803160cfe00c582ab803160a6a00c582e8803160b8200c580998031604d200c580628083e0176020f801e8083e004a020f80148083e0c8e020f824681b0a018b09810062c09a4018b05990062c19fc018b06550062c1b5c018b05730062c02e4018b00b10062c1e14018b07830062c079c018b020f0062c1abc018b04670062c186c018b08850062c035c018b08af0062c2394018b00210062c031404d708730135c07640f7d) (ReplayFast.packedGroup 4 0x4c306d50130c21bc04c305cb0130c063404c307cd0130c202c04c308590130c1f7404c307d70130c200404c307f50130c1f4c04c3057d0130c0c7c04c305b30130c260404c308170130c1f6c04c302610136c137404db033d0136c205404db03ad0136c0ea404db08e10136c12dc04db058f0136c0ecc04db03b70136c0ed404db05b50136c16c404db05330136c1a2c04db06430136c19e404db04670136c1e6404db00a70136c082404db06170136c093404db00470136c098c021902618437809860b96026180c6809860f9a026184058098610b2026183ee809860fae02618400809860fea026183e9809860afa0261818f809860b66026184c08098610360261840b809860a9e0261844b809860b6a026182cd8098604da0261829c809860b6202618292809860d1602618130809be07e2026f8135809be05e2026f8214811ea04c306d50130c1f7404c307db0130c162404c303750130c0cec04c303670130c17ac04c303ad0130c19e404c300290130c163c04c300a70130c082404c300d70130c09840499026d8437809b60b96026d80c6809b60f9a026d83ee809b60fae026d8400809b60fea026d83e9809b60afa026d818f809b60b66026d840c809b60fb2026d840b809b60fb6026d825b809b6107e026d840a809b60a6e026d8214809b60b32026d8236809b60aea026d8135809b606ea026d819d809b6126e026d81d6809b607ae))
def a10 : List (Nat × Nat) := [(95,0x3801760a804982040f8071), (98,0x7001fc0fd07c83801800bb054024c10207c), (116,0x700182041), (181,0x8003f41f20f1072033c1820bb056824c0f8070), (205,0x7002000ff07e83e41c80e005d82a012607c), (209,0x1b708003fc1f40f907202ec150093), (263,0x2d81620ab054029c126026), (264,0x4001fa0f407883ac17607c), (304,0x36c10007f03f41f20f007383901c00c105d82a012607c038017809e040), (309,0x4001f60ec06082f01760b805802b4118040)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5170083c0634020f085501d4402d6103a00b583e9802d6105200b58108802d60fda00b58263802d60a7e00b582e2802d6101600b583ee802d60fb600b5805a8041e050a010781fc8041e031a010784338041e0752010782e78041e089e0282805ac2074016b07d3005ac20a4016b04c7005ac14fc016b080b005ac0dbc016b0509005ac1444016b0917005ac026c016b0883005ac21bc016b0867005ac172c016b028702e74026e0fba009b83ec8026e0fb6009b81d58026e0726009b82df823c20083001f0020c09bc008302610020c17140083021f0020c202c008305bb0020c2604008307dd0020c1f64008307d70020c1f6c008308270020c0a04008305890020c0dbc0083037d0020c02a4008302770020c0104013705bd004dc16fc013705d1004dc220c01370799004dc1fdc013708e7004dc1704013703f7004dc0ebc01370547004dc15240137057b004dc041c01370393004dc20fc0137051d004dc026c016b0923005ac0a94016b00a7005a4041e0ba2010782e08041e1302010782de8041e0f320107810f8041e0b76010782bf8041e10820107828e8041e013601078491802d6016a010782f68041e04e605e8805ac165c016b05bb005ac2604016b00b50083c0ad4020f00070083c0bc4020f02730083c07a4020f06630083c02c4020f07810083c1eac020d02f184c080bc60fae02f183ed80bc60cd202f183c080bc6017202f1805d80bc6007602f182b680bc6002e02f18179818c2016b02a5005ac165c016b0457005ac113c016b00b50178c00a405e302090178c035c05e300df0178c00fc05e301f50178c1acc05e30273035c40ad60d5202b5813981ab2054b06770152c09cc0cf900b5835f802d604e606c0804dc165c0137066d004dc1a04013705f1004dc1eac0137009b005ac2224016b00cf005ac00ec016b003f005ac001c016b0029005ac1ac4016b044f03624026e0fae009b83ed8026e0ada009b800b8026e05e606348020c007c0083021f0020c0984008305c50020c09dc008308270020c16ec0083080b0020c0a040083036f0020c02a40083037d0020c16240083026f0020c2604008307dd0020c1f5c008307db0020c21bc0083018d0020c219c008305cb0020c0eb4008303a90020c1734008305cf0020c163c008303b30020c0edc008303cf0020c0f5c008307f50020c2414008309070020c151c008305490020c0a1c008305a50020c12cc008302890020c026c008306350020c1b3c0083066d0020c1ac4008306810020c17c4008306910020c005c0083018b0020c029c008300070020c00a400830041005ac02ec016b0781005a4026e1302009b81528026e056a009b83658026e0cfa009b82f68026e0d5a009b83468026e0c32009b81048026e014e009b80038026e0052009b804d80bc60f3202f180d480bc6110a00d6815ac2604056b07a5015ac09cc056b06a9015ac1a24056b0641015ac19dc056b05e9015ac1854056b002b015ac0224056b0209015ac029c056b0007015ac06b4056b0885006b40a960c6202a58139818b2051f07d10147c1f34051f056d015a40a260fae028983ed80a260aee02f48143c1f34050f08170143c1474050f08ff0143c113c102902778421809da050305c50140c0a04050f02850143c219c050f05cf0143c2544050f08670143c173c050f05150143c113c04f9028582df80a161106028583fb80fe2050307dd0140c1f640503083d0140c12cc0503083f0140c21040503027d0140c16fc050308830140c1fdc0725027d83e6809f6102e027d8437809f610ce027d82e5809f60b9e027d843e8205204df07cd0137c1f4c04df057d018f409ae04c2026b82e2809ae043e026b8405809ae0b76026b840e809ae1036026b840b809ae0fa6026b826a809ae04fa026b84c3809ae06ee026b8140809ae1052026b80b5809ae04ee026b828b809ae0a36026b8259809ae050a026b83f5809ae0fe6026b8137809ae07e2026b8455809ae04d6028782cd80a1e084a02878178811ea050b03770142c1354050b05850142c202c050b081b0142c205c050b03490142c0d0c050b02830142c0fe4050b03f50142c1fb4050b08ab0142c166c050b04250142c0bc408f50283840580a0e0f9a0283840b80a0e1106028381d080a0e10de028382a680a0e0b960283821082052050304d50140c16140503080b0140c0844050303330140c1fcc0691027d826a809f60b0a027d82e2809f61016027d840e809f60fa6027d8352809f606ee027d813e80a0610520281810880a060666028183f980d2204fb07dd013ec1f6404fb016b013ec09dc04fb0517013ec146c04fb04b3013ec210404fb027d0140c16fc050308830140c1fdc0725027d8437809f610ce027d8028809f6089605ce813bc1f7404ef07d9013bc254404ef0845013bc173c04ef0867013bc16fc04ef0883013bc1fdc072502618130809de04ea0277814681b3a04c306cb0130c09ec0db9016b8421805ae107e051a8062c202c018b00bf0062c007c018b05bb0062c2074018b07dd0062c1f5c018b07d30062c16cc018b08590062c031402d705d300b5c171c02d705c500b5c172c02d7080100b5c049402d7091300b5c1fd402d7021100b5c250402d7082900b5c135402d704b100b5c14e402d70843028d4031610b200c582d980316101600c5800f803160b7600c5840e803160fba00c583ec803160fae00c583e6803160fa600c58062805ae1002016b83fa805ae0afa016b818f805ae01d2016b8136805ae1052016b80b5809860b7e02618441809860a4a026181fc80986124e039280b5c207402d707d300b5c007c02d705bb00b5c216402d707cd00b5c202c02d707dd00b5c1f5c02d700c500b5c200402d707f500b5c15f402d7031f00b5c09b402d7082900b5c03a402d700bf00b5c219c02d705cd00b5c173c02d7016b0130c1b1c04c306d50130c06fc04c1026f8405809be0fba026f83ed809be0a9e026f819e809be0752026f81d7809be110608f08136c202c04db053f0136c13340a9d) (ReplayFast.packedGroup 3 0xb58143802d60cb600b582d2802d60f0200b68020c0314008302610020c0104016b0987035240106003e0041805f80106018a004181358010604c2004182e280106043e00418405801060b760041840e8010610360041840c801060fba004183e8801060fae004183e680106102e004183ed801060fa600418020802d6105200b58432802d60a7e00b58263802d6042200b582a6802d60fda00b582cd802d6016a0107808380a0606de0281848b80a0601360281844180a0607ae0281843780a06031a0281843380a060b96028181d480a060b9e0281842a80a06050e028182d280a06098a0281847580a0608f6028182bb80a0605ee028182b680a0606fa02b08083c1f74020f07db0083c0a14020f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3a9005ac0eac016b05cd005ac173c016b0583005ac163c016b03c7005ac0f14016b03c9005ac19bc016b0683005ac18ec016b00a7005ac06e4016b002b005ac0374016b00e5005ac0754016b00b50062c02a4018b04d50062c0de4018b054d0062c1784018b059b0062c0644018b00910452402d60d3a00b584a8802d6130200b58263802d60666) (ReplayFast.packedGroup 1 0x16b0589005ac1a74016b05c7005ac14f4016b080b005ac2604016b07dd005ac1f6c016b086f005ac23c4016b0867005ac172c016b))))
def a11 : List (Nat × Nat) := [(32,0x7f03f41c00bb054024c10207c), (77,0x1c007d03d817c0bc05d82e014c093), (90,0xdb04001fe0fd07203001760b1054024c0f80700308160080038), (181,0x4001ee0f1076039c160070), (304,0x1fc0f8070024c102041), (310,0x4001fa0f407582ec15a07c), (311,0xe405602a014a093), (315,0x7001e20ef0738390182093), (318,0x70036c10007e83c41dc0e406402c0126070), (322,0x36e10006082f0160040), (323,0x4001fa0f107703b01d00e40678314126070), (324,0xdc05e028013a093), (327,0xac04e024c12008d)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3983c0800e60f5600398029800e6006a00398114800e6045e00398118800e6015e0039801c8033200a7059d0029c166c00a7081b0029c206400a708170029c169400a701e90029c147400a706710029c115c00a7044f0029c11ec00a70305024840086017e0021843f80086031a002182de80086002a002182ce800860b36002184c0800860f32002182dd8008610360021840c80086102e002180298008600420099833e802660cb2009980d7802660f020099801b802660b4a009980f4802660a3a009983388026608ae009982278026608f6009981828124200a7059d0029c166c00a705bb0029c260400a7081b0029c206400a708170029c17b400a705dd0029c06bc00a707810029c00dc00a705a50029c07a400a7051d0029c178c00a704570029c113c00a7047b0029c0c14092100378114800de045e00b68010c0634004305bd0010c04cc004300bf0010c21fc004300150010c16740043057b0010c2604004307990010c0084006f0053001bc06bc006f0035001bc08a4006f022f001bc08cc006f00b1001bc00dc01b9005382dd8014e1302005382b98014e0ca60053814a8014e0cd20053814b8014e0f020053805b8014e0f560012801ac06bc006b0229001ac08e41149002180c6800860b7a00218099800860b3a002182bd800860b7e002183fb8008612d20021843f800860b76002184c0800860b4a0021828e800860b2e0021801a800860042005383be8014e0f0a005383c08014e015a005383338014e0cd2005380d78014e03be005384528014e0f7e005380e48014e03aa005381068014e007a005384588036a006b059d001ac206c006b0819001ac1eac006b07ad001ac19a4006b0621001ac07a4006b0305001ac1974006b044f0248400861302002183cc800860b7600218010800d601720035805d800d602020035808c800d603a20035801e800d60f2e0035808a800d6114a00358012800d6044600358029800d60c8a0035846181862004305bb0010c15ac004300030010c00d4004308a50010c075400430021004cc03740133060b004cc0094013308c3031b400d60fb2003583eb800d60b3200358111800d605ce06188010c074c004301d50010c033400430035006e400561302001583cc800560b76001582b9800560d9600158364800560ca200158149800560cc60015833b800560bd20015814c80056052e001583c0800560f56001580538005602660015800980056016e001580ef8005603c207be8009c034c002700e50009c0334002700dd0009c0054002700130010c008410e5004f80208013e0a7a004f84058013e017e004f800f8013e0b76004f84c08013e103a004f83ee8013e0f9a004f840b8013e0fb6004f83e98013e0b8e004f80628013e0b06004f804d8013e0f3e004f81358013e016a004f80278026609aa00998199802660a9e009982a680266105200998083802660fda009982768026606f200998140802660b7e009984378026611e200998433802660b96009981d5802660b9a009982e780266079200998143802660b4a0099825980266102a00998146802660b1200998344802660506009982c7802660c820099823b802660cee009982f480266014e009983c780266005600998316802660132029b80a580a6e02b600dc8146c0a34053700a5014dc19f4053700eb014dc17b40537068d014dc029c0537012d014dc064405370029014dc0374053700df014dc1ab405370007001e40a060b72028181e280162009f05bb0027c0104009f05c70027c02fc009f009b0027c09ac009f00b50027c0314009f05830027c14f4009f080b0027c02a4009f08270027c2144009f08550027c0844009f05af0027409ae0d8e026b814681b42009f09810027c1e7c009f05c70027c16e4009f001f0027c16ec009f026b0027c1624009f03810027c0b94009f051d0027c1694009f04c50027c0a04009f06630027c19dc009f07810027c1ebc009f02830027c16f4009f05bf0027c1744009f09690027c09f4009f00a70027c04b4009f03c50027c1704009f00b70027c1574009f01010027c0464009f02e10027c16c4009f07970027c0454009f029b0027c013c0c290283833b80a0e1302028383ee80a0e0fb60283847880a0e10ce028381d580a0e0b9a028382c780a0e078a028381e480a0e0d120283832080a0e014e0283801580a0e016e0283807280372050309810140c1e7c050305c70140c1f74050307db0140c0a34050300a50140c19f4050306690140c1e04050307af0140c09f4050308f10140c0eac0503058f0140c0f140503014b0140c1a34050301570140c029c016d027d83cf809f60b7a027d82e8809f6014e027d8096809f6016e027d80ab8223a04d7051b0135c145c04d705a50135c106c0989009b82e38026e0082009b805f8026e003e009b82dd8026e0fa2009b83e78026e0f9a009b834e8026e1122009b834d8026e035e009b804d809ae016a026b8083809ae104e026b8273809ae098e026b828d809ae0a2e026b82d2809ae083604c48083c0314020f05830083c14f4020f05b90083c2074020f07d10083c1f4c020f08290083c0ce4020f04ed0083c1354020f051b0083c05ac020f04b30083c1574020f027d0083c0f140b7d00c5829e80316101600c583ee803160fb600c584868031611e203a8805ac14f4016b080b005ac1f74016b07db005ac25ec016b03c7005ac23c40755009b84c08026e0f9e009b83e88026e0f9a009b84488026e0f4a009b834e8026e1016009b805a8026e0b7a009b82df8026e121a009b817c8026e0cde009b80538026e013600c582638031609aa00a8804dc0f1401370589004dc2604013707cf004dc1f44013707cd004dc2244013707a5004dc1a74013705c7004dc14f4013705b9004dc202c0137081d004dc1f4c0137054f004dc1fb4013705af004dc016401370829004dc245c013704e7004dc0ccc0137009b0062c196c018b03810062c16c4018b07810062c0b94018b051d0062c1694018b02290062c08bc016d) (ReplayFast.packedGroup 3 0x7dd000ac1f6c002b080b000ac0104002b053d000ac00540043019b0010c068c004305c70010c0634004303b901d54005600820015829e800560b720015840580056017e0015800f800560b76001584c080056103a001583ee800560fae001583ed800560fa600158027800560772001581d580056075e0015843f80056031a001582c1800560b7a001582df80056050a001583cc800560fee001582c480056005a001583fa8005607ee00158140800560b5e001582bd8005605c600158414800560b4e001581998005610a20015842a80056066a001581bf800560a9a001582ae800560ab2001582cd800560b62001582ce80056002a00218010800e6014e0039833e800e60cb2003982ef800e6035e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x981001cc15cc0073087f001cc063400730295001cc01c4007303f9001cc16f400730919001cc0a5c007305ef001cc16240073036f001cc0ddc00730799001cc15fc00730269001cc19fc0073066b001cc030c00730133001cc1e04007307ab001cc004c017100218402800860fba002183ed800860346002180c680eaa002b001f000ac16ec002b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x6d3001cc2074007307d3001cc007c007305bb001cc008400730541001cc20a4007304b1001cc2004007305b3001cc148400730535001cc16e400730805001cc19540073) (ReplayFast.packedGroup 0 0x7300bf001cc00540073))))))
def a12 : List (Nat × Nat) := [(9,0x4a42040ae05600f807803001780b40540260120088024011), (10,0x3f41c00bb054024c10207c), (16,0x2000ff07d03e41c80c105f02ec150093), (26,0x7c02040f207603a01a00c205e02e0140070020), (27,0x7c02a00f207603a01a00b003801800a404c024), (28,0x3fc1f20e006082f81760a804982040f803b), (318,0x36e0a8034010407803001780a4048020), (320,0x8003fc1f40e705d82e016e093)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7cf0005c1f4c0017067f0005c026c001700330005c2544001704550005c029c0017012d0005c0314001705bf0005c0c940017086f0005c23c4001708670005c1724001705cd0005c0334001705210005c20a4001705410005c15640017059d0005c1234001500cd84a880336103a00cd83e9803360aba00cd82ab803360a8200cd821980336105200cd82d180336096204ae8062c1a8c018b09810062c19fc018b00eb0062c02d4018b079f0062c171c018b06d30062c1f74018b07d90062c1fec018b05230062c23bc018b03930062c1744018b09170062c2104018b05c10062c240c018b051d0062c19ac018b05a90062c1e04015900b583ee802d60fb200b58347802d60ff600b5829180e3a015b07af0056c04a4015b00c30056c052c015b01590065400ce0d46003384c0800ce0cfe00338075800ce0f3e003382e3800ce0b660033840d800ce1032003382e7800ce0d8600338433800ce0b7a003382df800ce0ba20033848c800ce034600338053800ce025a003383fd800ce0a46003382e0800ce122e00338420800ce073e003381d2800ce0a72003383d4800ce09da003383f9800ce0296003382ab800ce02b6003382ce800ce092200338056800ce018600338457800ce006600dc8056c15e4015b07d90056c1f6c015b066b0056c0de4015b034b0056c240c015b02cb0056c0b4c0605009b83518026e1302009b833f8026e01d6009b80488026e0f3e009b82e38026e0b66009b82f78026e013600ad82e7802b60d8600ad8433802b6032200ad8014802b60b7a00ad82df802b60ba200ad848c802b6025a00ad83fd802b60a4600ad82e0802b6122e00ad8420802b60a6a00ad83d4802b604d200ad80a5802b6029e003c804dc17bc013706a3004dc26040137067f004dc03ac0137079f004dc1b4c01370951004dc02640137004d004dc165c0137044f004dc013c013706af004dc21bc01370007004dc16f4013705bf004dc17440137012d004dc148c013705c1004dc155c013707a9004dc12340137014b004dc191c0137014f004dc00940079009983698026612a2009983518026613020099833f8026601d6009982e380266103a009983ee802660fb6009983e980266097e009982588026610520099848b802660a820099848c8026610de0099847880266009e009980178026607560099826480266100e009981c08145a012309810048c1a8c0123079f0048c171c012305b30048c1b4c0123058f0048c0f1c012303c50048c0f24012303b10048c25740123067f0048c1a3c012306470048c21bc012308f10048c219c012300eb0048c029c012305c90048c1734012305cf0048c06e40123002b0048c25440123000b0048c17bc012301910048c013c0123004d0048c1694012304bf0048c1abc012300070048c00f4012300bb00584013e0896004f8227800ba009b051d0026c1454009b034d01c04002e0cfe000b83238002e0056000b84c08002e014e000b83518002e01d6000b83cf8002e0da6000b83ee8002e0fb6000b82b88002e08aa000b80278002e01ba000b806b8002e0b06000b81038002e0752000b82c68002e100e000b80a58002e0cd6000b80aa8002e02ae000b83c08002e00ea000b805b8002e0172000b80238002e009a000b82d28002e0f82000b82b58002e001e000b83ba8002e0016009180f7807aa009f09810027c1a8c009f079f0027c056c009f00e50027c052c009f078f0027c1ebc009f00b70027c19ac009f05a5048140086002a0021836680086017e0021836980086003e002182dd8008613020021840e800860fa600218402800861002002180108013e0b1e004f84418013e0766004f81db8013e0772004f81da8013e10de004f83478013e0c8e004f84ce8013e0dbe004f833f8013e014e004f80dd8013e0b8a004f84338013e0b9a004f82e78013e0412004f84a88013e009e009181f8802460af6009180488026608aa0099828b802660a2a0099825f8026609620099801780266099208288048c19fc012306470048c00ac012300a70048c1f64012307d70048c17bc012300ed0048c0644012300d70048c038c012300df0048c01d40123003d0048c011c0123056b0048c09a4012302e7030d4013e0cfe004f80158013e1002004f83ec8013e0fae004f82c48013e06fa004f806b8013e0bde004f806f8013e0122004f80c88013e007a004f82b58013e0006004f81348013e05ce061a8010c2004004308050010c0054004306cd0010c02fc004306d30010c007c004305bb0010c2604004307dd0010c1f64004307d70010c0084009f099d0027c1b7c009f00710027c0fdc009f03f90027c06fc009f05ef0027c15ec009f05890027c0dbc009f03770027c19fc009f066b0027c09bc009f07810027c1fd4009f00390027c0634009f01390027c030c009f07ab0027c16f4009f05bf0027c1e64009f00a70027c013c01330053004cc0264013706c3004dc25440137051d004dc16a4013700cb004dc034c013700b9004dc15ac01370003004dc09a4013702e7030d402660cfe009982f7802660322009980148080a00a707dd0029c1f6400a704b10029c14b400a7091701c94013e100a004f81fc8013e06de004f833f8013e0072004f80c68013e0b7a004f80538013e06ee004f83358013e0186004f82c48013e07ee004f82bd8013e00e2004f82f78013e0b2e004f81018013e004a004f80148013e0c8e004f83618013e060a004f84618013e0896004f82278013e0c66004f830d8013e0d76004f83578013e0362004f800e8013e035201a0801cc2014007307dd001cc1f6c007303ab001cc0eb400730857002040086100200218402800860b660021805f80086002a0021836980086003e002182dd80086103a002183ee800860fb6002183e9800860042003982a0800e6105200398290800e609da00398258800e60a6a0039801c8013e0b82004f81d68013e0ba2004f84378013e0b96004f80208013e0a36004f828a8013e0846004f8205800ba0083036f0020c0ddc0151) (ReplayFast.packedGroup 3 0x5cf0010c20a40043004f0010c14540043083f0010c2104004305570010c10dc06b5000b800a8002e0d9a000b805f8002e003e000b82dd8002e0042000b82e38002e0d46000b84ce8002e04f6000b80528002e0122000b800580316013600c582df80316123200c582918031606460962804dc1b4c013704f5004dc16cc0137081d004dc1f74013707db004dc1f4c0137086f004dc23c401370867004dc1734013705cf004dc013c01370033004dc20a401370521004dc12c4013700cd004dc14540137034f004dc0eb4013707e9004dc1fc40a71003383ee800ce0fb6003382a0800ce066a03a68005c1b34001700910005c02d4001706a30005c171c001705b30005c1b4c001709810005c20740017))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3383ee800ce0fb600338437800ce031a00338433800ce0072003381d6800ce0b9e00338054800ce009e0033828b800ce0a2a0033826b800ce0966002e8010c1a8c004306df0010c0ee4004308050010c1714004306d30010c2074004307d30010c161c004304f50010c0dbc004302850010c21bc0043018d0010c219c004300330010c17340043) (ReplayFast.packedGroup 0 0xce104e00338402800ce0da6))))
def a13 : List (Nat × Nat) := [(5,0x3e41c00bb054024c10207c), (16,0x2000fc07202ec15e09303f01f00e0040), (25,0x1c00db04001f80ee073830417c0bb057024c0f8070), (28,0x3c41820be05d82c412603a), (32,0x1e20ea06082c4156093), (38,0x4001e20ee07403401800ae05402400e0030), (39,0x7141f80f1068833c12607c), (41,0x1f20f507883a417c0b805b82b8150093), (76,0x8003fc1f80f9074839019e0c005f02ec15c0a804982400f8070), (77,0x3801b608003fc1f80f907202f81760af04981f80f8070), (86,0x30015806c02080ec07003001780b4048020), (90,0x3fc1f80f905f024c0f8036)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7f50041c15f4010707d30041c0c7c0107000b0041c16ec010700f70041c02fc010701010041c16740107047f0041c120c010705cf0041c191c0107010d0041c16f4010705d10041c1704010701350041c0464010704590041c126c0107045f0041c125c010704990041c1aec010709070041c0a24010705ef0041c186c010706330041c020c023f0047008fc0064023f077b046e404660b760119800580466003e01198048804660fba011983eb8046600f2011983fa804660f9a011982be804660fa60119818f8046601ee0119805f8046602020119823f804660b9e01198086804660ba2011982e0804660b7e01198241804660c8e011982d68046613020119808c8047e0b12011f81bb8047e067e011f81b48047e06f2011f83518047e0a3a011f80818047e0bde011f83d48047e0b4a011f8047809f2023300f7008cc16b40233081d008cc1f74023307d9008cc1f6c023307d3008cc145c02330515008cc0cf4023304cb008cc0ebc02330829008cc154c0233084101c9404360b5a010d83ee804360fb6010d84378043610ce010d802d804360b8e010d82e28043606ee010d843f804360a2e010d819e80eb2020300f70080c16e4020305ad0080c2074020307d30080c155c020305590080c1504020308290080c20fc020305270080c16fc0203086f0080c016c020305150080c0cfc0a3900bf807b802fe0b5a00bf83e6802fe0afa00bf83e9802fe063e00bf83ee802fe0fb600bf81dc802fe078a00bf81d8802fe0b8e00bf82df802fe10de00bf8478802fe00b600bf81d4802fe005a00bf819e8145a00f30981003cc1b6c00f307a5003cc002c00f3059f003cc007c00f305bb003cc207400f30819003cc02fc00f306a3003cc07c400f306eb003cc0a2c00f30275003cc03dc00f30101003cc116c00f300790086c041c021b03c70086c0f14021b03b10086c040c021b03950086c157c021b00eb0086c118c021b05b10086c129c021b05290086c0c5c021b083f00264041e01ee0107840e8041e0fa6010782ab8041e0ab2010782a08041e10520107841f8041e0a4e0107828a8041e0a3a010782df8041e0b52010781a68041e10de010784758138200f3045b003cc03dc00f306a3003cc171c00f3081d003cc1f4c00f3059d003cc11fc00f30483003cc173c00f30647003cc219c00f305bd003cc16fc00f305d1003cc222c00f3012f003cc1fe400f30385003cc170400f3055d003cc186c00f307a9003cc150400f30047003cc022c00f30829003cc12cc00f30515003cc147400f30589003cc16a400f3034d003cc052c00f3066b003cc055400f30159003cc1e0400f300790083c047c01950101800f804060d46010180f8804060dd60101807b804060db60101813a804060516010182e3804061302010183d2804060016010182dd804060a0e010180f480406019a010182de804060b7e010182e8804061116010183fc80406070a010181c1804060b820101830d804060f520101809380406035a01018004804060aba010182ab80406074a01018241804060c8e01018023804060116010184988040602a2010180a5804060b12010180758040606be0102807bc207401ef07d3007bc139c01ef04ed04144033610de00cd8433803360b9600cd802d80336005e00cd82e78033612a200cd823f80336018a00cd8213803360a3a00cd826280336107e00cd82ab803360762055e8062c167c018b08190062c205c018b04ab0062c12a4018b05990062c0bb408d100bf800f802fe012200bf836d802fe001600bf82cf802fe0b7600bf840e802fe103200bf83ee802fe102e00bf83ed802fe0fa600bf83fb802fe0ffe00bf82df802fe0c3600bf8437802fe031a00bf82e5802fe004200bf8433802fe0b8a00bf80f8802fe0dd600bf8145802fe122600bf81f4802fe07aa00bf81d5802fe0a8200bf8414802fe09da00bf802d802fe0a2a00bf828b802fe096600bf8283802fe005e00bf80d6802fe08d208fa802dc116c00b704590017400860b7e002180c68008610de0021830d800860d1e002184c0800860db6002183d28008600160021800f800860b760021840e800861036002183ee800860fb6002183e9800860b9a002182e7800860042005b81d58016e075a005b82da8016e10ae005b84148016e0a8a005b827d8016e0b72005b84a48016e08fe005b83238016e0aae005b80238016e0b62005b84238016e002a005b80f68016e0066005b81988016e0cd6005b807b8016e0f02005b80628016e0486005b80d68016e0012005b805f8016e015e005b83ca8016e017a005a8062c2604018b081b0062c1f44018b044d0062c23ac018b06bb0062c2404018b01870062c110c018b056f0062c0aec018b05ef0062c000c018b00890062c00f4018b00bb0057402fe0f4a00bf80d6802fe001200bf8451802fe045e00ae8019c1a3c0067067f0019c03bc006702010019c029c0067013d0019c00ac006700d70019c046c02190015800a81b4a004305bf0010c06340043068f0010c1e94004307dd0010c1f6c0043058f0010c0edc004303b90010c0ed4004306470010c1b7c0043067f0010c06f40043002b0010c011c0043021b0010c0824004300a70010c0434004302630010c046c0043024d0010c0354004305b50010c160c0751001584a88005608a20015840e800561036001583ee800560fb6001583e9800560756001581d6800560072001582da8005610ae0015828a800561052001582a280056107e001582dc8005608fe05568005c007c001705bb0005c2074001707dd0005c1f6c001707d30005c02fc001700150005c1b4c001706cd0005c002c004306db0010c260c004302730010c1714004306a30010c1b7c004308050010c0ee4004300210019c0244006700a50019c1fdc006705bf0019c0634006708670019c0eac006705cf0019c1504006709510019c00cc105100a583ee802960fae00a583e6802960fa600a581fc802960fea00a581bb802960afa031e8048c2074012308170048c16bc0a3d) (ReplayFast.packedGroup 3 0x7a50010c01e4004307f50010c15f40043031f0010c0084005b06d30016c07c4005b02710016c07b4005b06a30016c1b7c005b09490016c0ee4005b08bf0016c0fe4005b03f70016c191c005b08d10016c186c005b05890016c00b4010703750041c15ec010706330041c0eb4010705ef0041c1dec0107018d0041c000c010705bd0041c02bc010700470041c02f400bd002183e680086003e00218048800860fba002183eb8008600f2002183fa800860afa002183e980086063e00218005800860b7600218041800860dd6002182e2800860d46002180528008606ee00218441800860766002181f88008610ce0021818c80082010707cd0041c007c010700910041c1f74010707d70041c01e40107))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2d8361800b60646002d8420800b60aae002d833f800b60a6a002d8241800b601de002d8099800b60402002d8230800b608ca002d8323800b60d5e002d830d800b60056002d80f3800b60012002d806b800b601ca00b08010c002c0043001f0010c16ec004309810010c1f74004307d70010c1f34004307db0010c1f4c004306db0010c02440043) (ReplayFast.packedGroup 1 0x2d84c0800b6016a002d83cc800b60b72002d82d9800b60b7e002d82e8800b61232002d8291800b60b82002d82bf800b612c2002d84b1800b6108a))))
def a14 : List (Nat × Nat) := [(5,0x1c00bb054024c10207c), (10,0x10007e03901c20cf06082f81780bb04981f00e003a), (16,0x7e03e01780bb054024c10207c), (22,0x36e10007f83f01f20e407082f81760b8054024c0f8071), (25,0x7e02d815c09303e01d80e204f01c00a403e016), (45,0x7141f80f1070834412607c), (72,0xfc07c03d41c8093), (98,0x8003e01c20de06e0340190093), (102,0x1c00db04001fe0fc07c03c41c80e106402ec15009303f01f00e0068), (123,0xff07883bc1c8093), (131,0x10007f83f01e20e406f03401920be05d824c0fc070)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb5006dc02e401b700af006dc15fc01b700a7006dc169401b70393006dc19fc01b70515006dc13ac01b705250414402d60bde00b582e0802d60f5200b580ab802d601a600b58447802d60af600b58045802d6012a00b5816d802d605b200b58323802d60c6600b582b6802d6056e00b58155802d60cfe00b58444819aa00d707fb0035c1b4c00d709810035c207400d707dd0035c1f5c00d707d30035c15f400d707810035c1fd400d7066b0035c01ac016b04b1005ac014c016b0829005ac0cc4016b04cb01a4401ae0ff6006b82d9801ae103a006b83ee801ae0fb2006b83e9801ae11f2006b8289801ae0a2a006b8297801ae0996006b81c9801ae108a08288019c15d4006705d10019c1704006705bd0019c1a8c006701270019c1ea4006705bf0019c1fec006709810019c1e64006706d30019c1f64006707db0019c15c4006700030019c02740067014b0019c053c006701510019c055c006700330035c250c00d706af0035c01ac016b0791005ac017c016b0057005ac0424016b0047005ac02c4016b0647005ac05bc016b08ad005ac15bc0079006b84c0801ae0006006b82b8801ae0aea006b82df801ae0ff6006b82de801ae0f32006b840e801ae0fba006b83ec801ae0fa6006b805c801ae015e006b82bf801ae014e006b8084801ae0726006b833f801ae1262006b8292801ae02de006b8414801ae007a006b819a801ae09d6006b82b780d8a006709810019c16f4006707990019c1744006705c10019c1a8c006701270019c1ea40067009d0019c052c006701570019c05440067014f0019c000c006705710019c15d4006705bf0019c1fec006706d30019c2074006707dd0019c1f64006707db0019c1f4c006700330035c017c00d707910035c02e400d700af0035c15fc00d700a70035c169400d703930035c19fc00d705250035c0d9400d708290035c0cd400d703af0035c0d6400d7084f0035c15bc00d7098f0035c165c0079003384c0800ce0b7a003383cc800ce0ba2003382e0800ce0d4600338093800ce0f520033804e800ce0296003380ab800ce0006003382b8800ce0b7e00338369800ce0fb2003383e8800ce0f9e003383ed800ce021200338023800ce02ba00338058800ce0c8e003383c0800ce0b4a00338456800ce0cd6003382b7800ce069a003381b4800ce057e00338228800ce12a2051c8009c1744002705c10009c0084002705bf0009c1fec002709810009c16f4002707990009c00b4002706d30009c16cc002706550009c002c0027059f0009c16ec002705730009c0294002700e90009c220c002702850009c05840027061b0009c0a44002708c50009c2344002705890009c0ddc0027036f0009c17bc002702970009c191c002706330009c19ac0027067f0009c000c002709330009c1eb4002707810009c030c002700a70009c004c0171002d8010800b60016002d82cf800b60b76002d84c0800b6005a003381a2800ce0dbe00338400800ce04f200338105800ce0b8a00338052800ce0c3600338019801ae0f46006b8462801ae11a2006b81fb801ae07f2006b8323801ae0c66006b82bd801ae0636006b82c4801ae0ef6006b82f7801ae0006006b805a801ae017e006b803c801ae0276006b83d6801ae00c6006b82de801ae008e006b802f801ae00da006b803f801ae00d600db80348036e11b200db84ab8036e003200db82cd8036e0b3a00db83618036e0d7600db8224812aa017f081d005fc206c017f07dd005fc1f6c017f03ab005fc0eb4017f05b5005fc215c0a8900b584c0802d6014a00b5830d802d60bde00b58001802d60f4600b58400802d60b3200b58230802d600ae00b58357802d600c200b5805e802d603ce00b580cf802d6015e00b5801e802d60f0200b58012802d60cd600b58465819fa006700a50019c186c006708010019c16cc006709810019c163c006703b50019c220c006703b30019c0edc0067067f0019c219c0067068f0019c191c006700ef0019c029c006705cd0019c1e640067002b0019c035c006700e50019c046c006700470019c00cc016b0113005ac16c4016b078b005ac02dc016b05a5005ac079c016b0535005ac11840d5d00a5840080296063200a582328241a005b00210016c002c005b09810016c1f74005b07db0016c00b4014b058f0052c0ee4014b03c70052c0f14014b03c90052c0ec4014b095d0052c171c014b06a30052c19fc014b068f0052c191c014b00790052c219c014b079f0052c03fc014b00a70052c0ea4014b05cd0052c160c014b02010052c00ac014b00db0052c056c014b00df0052c046c014b00a5005ac186c016b0803005ac1194016b096f005ac0154016b0907005ac17bc016b056b005ac15ec016b0193001e40296011600a5802380296029600a583c48044a005b00210016c002c005b001f0016c16ec005b081d0016c1f74005b07db0016c1f4c005b002d0052c1fec014b08010052c16fc014b05c70052c01e4014b08670052c0eac014b05cf0052c1504014b08290052c14840105002d8010800b6016a002d8005800b6003e002d82dd800b61302002d840e800b60fba002d83ed800b60fa6002d80168029600f200a581d580296075a00a582a0802960b0600a58414802960a4200a58041802960b9e00a58433802960b8e00a582e280296028600a580a280296028e00a5849c80296014a00bf818c802fe08ca09068052c1484014b00830052c1b0c014b09490052c191c014b00a5005fc02d4017f0799005fc16e4017f05b3005fc186c017f0047005fc02fc01c3067f0070c029c01c300dd0070c0384020300e30080c046c020300750080c044c0203059d0080c1e34020305570080c01740203083d0080c16640a6900bf8041802fe0d8600bf84a4802fe0c8e00bf8052802fe0b7200bf849f802fe09fa00bf82f7802fe0aae00bf8001802fe032600bf82ce802fe007a00bf803e801d2014b002b0052c009c014b067f0052c24fc0bdd008382dc8020e08fe0083827d8155a00f3018d003cc171c11e1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xf80538003e0f02000f83fa8003e00a6000f805a8003e0172000f82b58003e01b6000f8007802da01b705bf006dc1fec01b706d3006dc16cc01b7081d006dc206401b707cf006dc1f3401b70817006dc1f4c01b706af006dc118401b70413006dc14d401b70415006dc21ec01b70525006dc21b401b70811006dc20a401b70951006dc13240a3900b5833f802d60b8200b58351802d60f5200b583ec802d60fb600b580ab802d605c200b58447802d605aa00b58167802d6011600b581818191a00d706d30035c17bc00d7045f0035c15d400d705c10035c049c00d707fb0035c260400d707990035c207400d707dd0035c1f6400d707d30035c250c00d706af0035c247c00d700090035c01ac016b) (ReplayFast.packedGroup 2 0x19c2074006707d30019c144c006705150019c132c006704f104144003e0ba2000f82e08003e0b7a000f83518003e024e000f82df8003e0ff6000f84c08003e0f32000f83698003e0fba000f83eb8003e0066000f82f78003e08be000f80358003e06e2000f81bc8003e0cfe000f83358003e04de))))
def a15 : List (Nat × Nat) := [(7,0xdb84001f80f907203841800be05e02ec15009303e01c0060019), (9,0x3801b707e03041780bb054024c10207c), (22,0x7e02f01760a804982040f8071), (25,0x2000f107403901a00b005782b4126070), (60,0x6d817603b), (65,0x4001fe0f6073838419e0be), (82,0xf90708304132093), (95,0x3f81f80be05e02ec12603a)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1583cf80056101200158319800560b1a001583f480056002a002181cb80086066a0021833f800860702002184ad800860c8e00218042800860262002180a58008602ae0021805b80086014e0021849781a3a002b0827000ac007c002b000f000ac2014002b05c7000ac1704002b05d1000ac219c002b05cf000ac2544002b06a3000ac002c002b05bb000ac2074002b0819000ac1f74002b07db000ac0054004306db0010c1bac004302750010c15040043047f0010c0e9c0043055f0010c0f14004305b10294400560b4e0015800780056100a001582e38005610ce001582e78005610de001582d2800560d46001584c080056100e001583358005601e6001583c0800560f3e00158404800560c66001582c68005600160015825f800560d5e001580178005600260015800480056083a0015804a80056015e0015847a8005602ae0015836f800560282014a8007c002c001f001f0007c16ec001f081d0007c1f74001f07db0007c1f4c001f00210007c00b4001f06d30007c003c002b05d3000ac171c002b05c5000ac016c002b087f000ac0054006700230019c144c006705170019c12c4006708e90019c20a40067085301d44008e10fe002381ec800e2002b0801000ac1b4c002b005b000ac2074002b07d3000ac0264002b0851000ac20a4002b0041000ac12c4002b0943000ac1454002b002f000ac13c4002b04d700544003e005a000f83698003e0042000f80058003e003e000f82dd8003e1302000f80078005610de0015803c8005610ce0015802d800560b9a001582e78005612a200158011800560a2a0015828e80056069a00158335800560f020015800a800ce0d46003383cf800ce013200338428800ce0152003380198026e06a2009b80a08026e013600be804cc20740133081b004cc1f74013307db004cc0eb4013303a9004cc16d4013303b1004cc213c0a89003381a6800ce0cd600338351800ce0f5e003382d4800ce0b120033840e800ce1036003383ee800ce0fb6003381b8800ce0bde00338019802660296009980ac80266019600998063802660b06009984c680266075a009981d4802660992009981e3802660b6a05448019c15ec0067009d0019c186c006708030019c1194120d001582c4800560da6001584c080056002a00338052800ce06fa003381b7800ce0b1e003381dc800ce0766003381db800ce0c36003382f7800ce0cfe0033836f800ce0d1e00338323800ce0f4600338001800ce005600338104800ce014e0033806b800ce01ca00b88011c007c0047002d0011c1b4c0047000f0011c219c004705cf0011c2544004705cd0011c002c0047086f0011c016c004700790011c0084004705bb0011c26040047081d0011c1f4c004705a50011c12fc004704b10011c1abc0047002f0011c20a4004704c90011c145c004705890011c004c004700090011c008c006707a30019c0054006703770019c0dbc0067058f0019c0ee4006703b30019c0edc0067066b0019c19fc006706df0019c1a3c006706470019c1e040067002b0019c0824006700a70019c02bc006700e5006b4008e005a002383698008e00420023825f8008e0d5e002384c08008e0016002380098008e0012002380078008e10de0023802d8008e003e002384338008e0b9e002384a88008e0b760023840e8008e0fa6002382588008e1052002380178008e09920023828b8008e0b12002382d28008e0d46002383cf8008e0066002380118026612b6009981b88026606f200998323802660cfe0099833580266011600998098802660f02009980a58026602ae00ae8011c002c0047000f0011c21bc0047002d0011c1b4c004700210011c12fc0047002f0011c1a8c004700330011c26040047079f0011c1abc004700130011c00240047005b0011c007c004708670011c173c004709510011c16ec0047081d0011c1f4c004704b10011c20a4004704c90011c145c004705890011c169c004705c90011c172c004701630011c0594004705a50011c1734004700790011c1954004706d70011c15cc004705ef0011c02740047018f0011c0264004700230055c052c0157068f0055c053c0157091d0055c00f4015700bf0055c00a4015703c3033f402660d46009980078026610ce009982e78026600f2009980168026600420099800f802660b76009982c78026602820099805f80266013600988019c1f5c006707db0019c1ebc006707b10019c19ac006706330019c0ab40067047301794008e0f3e002380a58008e06aa002380a78008e02ae0023801e8008e0162002383bc8008e004600338055800ce10e6003380ec81efa0027061b0009c200c0027096f0009c24dc00a9000f80168003e0da6000f80108003e0b66000f80058003e003e000f82dd8003e1302000f82de8003e0b7e000f82e88003e0f32000f83fd8003e0b82000f80098003e0d46000f83d48003e024e000f80198003e001e00b58446802d612aa00b581c3802d60cfe00b58323802d6014e00b58029802d60a6a00b582d2802d6097e00b58357802d600d600b5830d802d612e200b5849b8015200d7008b0035c002400d7014b0035c055c0161005383518014e0f32005382cc8014e08c2005382328014e0d5e0053830d8014e0012005380238014e0116005384988014e02a2014a8007c2604001f06a30007c00cc001f05d10007c1704001f05bd0007c049c001f07a90007c16fc001f07fb0007c1e64001f06d30007c16cc001f081d0007c1f4c001f000f0029c186c00a704650029c25bc00a700550029c241c00a705ef0029c24dc00a7057b0029c0c2400a704bf0029c116c00a7014b0029c191c00a705350029c056c00a705250029c20a400a700530035c19fc00d7004d0035c029c00d700250035c16ac01ad005383ee8014e0fb6005384c78014e066a0053842780eba006706d30019c2074006707d30019c1624006700eb0019c03cc006700fd0019c19fc0067066b0019c17bc0067045f0019c00cc00a704b10029c20a400a704eb0029c132c0a2d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4c50016c09d4005b00f70016c116c005b01070016c1574005b059d0016c120c005b03890016c191c005b00850016c018c005b088f0016c09f4005b01550016c040c005b00770016c15bc06b1002182dd8008609620021814081baa002b05a5000ac16b4002b000f000ac2014002b06a3000ac171c002b000b000ac007c002b05bb000ac2074002b07d3000ac1704002b05d1000ac0054004308290010c12c4004304b30010c1b6c004306eb0010c09d4019900158005800560b82001582e88005610de0015802d800560b5a001582dd80056003e0015800780056100a001582e38005610ce001582e78005612a20015828b800560b4a0015835180056130200158403800560cd600158079800560f02) (ReplayFast.packedGroup 2 0x10c003c004307e90010c2014004306a30010c0e7c004300790010c16fc004300210016c16f4005b01270016c1744005b039d0016c0e6c005b05a50016c16b4005b09810016c201c005b066b0016c03cc005b07810016c1e7c005b08090016c18cc005b058d0016c002c005b001f0016c16ec005b06db0016c1bac005b))))
def a16 : List (Nat × Nat) := [(7,0x3f01780bb054024c10207c), (9,0x7e03e41c20c8054024c0f8018), (10,0x1f80f107603a41760a804982040f803a), (16,0x1f80f807883a41760a804982040f803b), (17,0x1e20c105d82c4126041), (41,0xfc07c83841b20c004981f007c03c01b80c005201f), (53,0xc005401a009204101f00f0070030014809803e019), (76,0x3f01da0bc05d82a812603a)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x113833f8044e06f6011384c08044e014e011381be8044e0bde011381bb8044e0cd6011382c48044e025a011380118044e07b2011383498044e012a011380618044e0c8e0113801280372021b08ed0086c21bc021b08670086c1724021b05cb0086c17540b8900c181bd80306130200c181be803060bde00c18001803060f4600c181bb803060cd600c183c08030606de00c1833f803060b1200c182e7803060d8600c1801480306020e00c1805380306020200c1805c803060dbe00c18060804360176010d8072804361292010d832380436027a010d804480436008e010d806b80436007a010d80bb801d2020f05bd0083c1a3c020f08670083c1fdc020f05c50083c0f64125d005b83698016e0a26005b802d8041e10de010782de8041e0b7e01078441824b20203067f0080c2604020300a70080c04fc020303770080c0df40203066b0080c17bc020307810080c03f4020300030080c0394017100fd833f803f6014e00fd8014803f6041200d68079c1fe400a900ef8305803be008e06368075c1eb401d7001d0444402160c7e00858042818aa01c3081d0070c206401c307dd0070c1f6401c308650070c245c072500db84c08036e0f3200db80588036e015e00db80538036e0f0206588045c238c0117008b006dc181c019b008504714032e08a600cb82b88032e0b3e00cb82548032e094a00cb821b8032e081e02da805bc1f5c016f07db005bc15dc016f0313005bc11d405e900b583fb80fda015705b90055c2074015707d30055c15640157055b0055c21540157052704144026e0b72009b840e8026e0fa6009b819a8026e1052009b82938026e09fa055c803fc011c00ff0003003fc009c00ff0089003fc01d400ff007f004dc045c0137005f004dc1e34021d009583ec802560fb60095818680256090208808029c07e400a706d50029c09d40da1003382dd800ce0b12003380a280fe2005b0571016c400860b660021823080086096e0532800ac11d412e9001383d88004e0ef6001380a58004e02a2005e8007c002c001f059f0007c007c001f05bb0007c2604001f081d0007c206c001f08170007c1f4c001f000f0009c1fa4002707f10009c1634002708050009c2024002708070009c171c002706a30009c18cc0027066b0009c1e04002700f30009c0054002706d30009c07c40027028b0009c0d14002702c90009c0084002700130016c1484005b05230016c20a4005b05bf0016c00b40067086f0019c219c0067002f0019c173c006704610019c11340067047f0019c12ac0067059b023c4004e1302001383cf8004e0a6e0013829c8004e11c2001382cc8004e08ca001382d28004e0d5e00138009800ce0ef60033804a800ce00120033802b800ce017a00ae8016c2014005b05c70016c169c005b05410016c068c005b08670016c173c005b04f90016c11fc005b041d0016c1564005b0397047a400860d46002184c0800860cd600218079800860b8e002182cf800860fba002183ed800860b520021826f8008609ca002184138008610a200218427800860346002184378008600f20021843380086123a002182e580086074e002182e7800860d1e0021821180086084e002182c78008607920021823f800860956002180298191a002b000f000ac2014002b06a3000ac2604002b0807000ac19ac002b00f3000ac1e04002b079f000ac2024002b0633000ac1634002b07f1000ac1fa4002b000b000ac007c002b081d000ac1f4c002b00150010c16a4004300210016c00b4006705a50019c12fc006704b10019c1abc006700130019c20a4006700090019c1324006700af0019c1aec006700d30019c0074018d0021800a800860b520021800780086100a0021835180086130200218403800860cd600218079800860f02002183cf80086101200218319800860b1a002183f48008600160021800f800860b760021840e800860fa60021836d800860dd600218010800ce04ea0033807b800ce0b7a003382df800ce0ba2003381e2800ce0b82003381cf800ce024e00338140800ce0ab200338414800ce090600338264800ce0c8e0033835d800ce010a0033800e800ce111e003380ac8031a005b05a90016c1a8c005b09810016c19ac005b00f30016c1e7c005b06330016c16ec005b081d0016c1f4c005b05b30016c14e4005b05330016c1664005b04610016c1194005b09910016c1abc005b00130016c1324005b077b0016c0254005b00090016c20a4005b00570016c1484005b01510016c1b7c005b014100a540086003e0021800780086100a002182e38008610ce002182e78008612a2002180058008610de0021802d80086002a002182d4800860b5a0021835180086100e002182dd80086103a0021840c800860db6002183758008604ea0021823f800860042002d8475800b6020e002d8270800b60732002d81e2800b6104e002d82af800b60b6205288010c1b6c004305ad0010c2604004306af0010c07a40199001582d680056001e00158402800560b8e0015800580056003e001582dd80056002a00218010800b60b82002d82e8800b610de002d8433800b600b6002d82e7800b612a2051c8010c0054004305ad0010c003c004308050010c1a8c004309810010c201c0043066b0010c03cc0043079f0010c2024004306330010c1634004307f10010c1fa40043000b0010c007c004305bb0010c01e4004305bd0010c1744004301270010c0084005b06eb0016c03dc005b051d0016c165c005b045b0016c1164005b045f0016c24dc116d002184c0800860f3e002182d9800860a66002182cc8008608c200218232800860d5e00218009800860ef60021804a8008600120021802b8008602a2088e800ac003c002b0805000ac1a8c002b0981000ac201c002b066b000ac03cc002b0781000ac1e7c002b0809000ac18cc002b058d000ac002c002b05a5000ac0054004300790010c16f4004305d10010c049c004300210016c12fc005b06af0016c004c005b00950016c0024005b088f0016c055c015d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7ff008bc22ec022f08bd008bc0bac022f0647008bc18cc022f03ed008bc0094022f013d008bc005c022f07b3008bc1714022f0867008bc1744022f05c1008bc030c022f0889008bc039c01b9011381b78044e0cfe011381bd8044e1302011380838044e014e011383cc8044e06ee011383358044e0f02011381be8044e0bde011382c48044e0226011780728045e0172011780038045e0006011783578045e0c36011782318045e063209468089c0dbc0227067f0089c0dec022709810089c041c022700a70089c0df4022705ef0089c0ddc0227066b0089c162402270113008bc1714022f0867008bc1744022f0883008bc1704022f0095008bc04cc022f00c3008bc191c022f0025006e4044e06de) (ReplayFast.packedGroup 2 0x8cc1f64023307d7008cc186c023307ff008cc046402370907008dc0bac023702a9049b404660bde011982bd80466061e01198183804660c660119832380466002e0119801280112022f067f008bc029c022f0589008bc1f64022f07d7008bc15ac022f0003008bc186c022f))))
def a17 : List (Nat × Nat) := [(7,0x1f80bb054024c10207c), (9,0x30013004101f00e006002000e806402c008), (10,0x1fa0e105e0274126091), (16,0x4001f20f407383841920b8), (22,0x1a00b00500244118088), (25,0x1820be05e02e0102031), (41,0x1fc0f8078024c102041), (45,0x2000fc07603a01c20c1058024c0f8070), (63,0xb604f02600ec05e02780f8070037014807c032011), (66,0x33813c09c0498138082021), (69,0x13c09c04c024c082021), (74,0x1c20cf06082f813e093), (77,0x2000ff07d039017c0bb05b82bc156093), (85,0x10007f83e81c80de05f02dc156093), (90,0x4001820be05e02dc140040), (91,0x1fa0e106082f013a093), (96,0xfc078838419c0c1058824c0f8019), (101,0x2000e106e033c1920c5058028012204f), (102,0x278138098049810404201d), (109,0x12805702b015009303400dc060008), (112,0xfe07c039817c0b805b82b8150093), (117,0x96013407603001780b405201d), (119,0x2b013c09804980dc058017), (121,0xe105b8264126088), (126,0x9703f015c09303f81f009e03e01b80c0052011), (128,0x1f80f106082c415c0a804981fc0f804f01c00dc060019), (131,0x1ce07e03041620ae054024c0f8036), (134,0xe7033c18204f), (137,0x1ce07e03c41c20cf06082c412607c), (139,0xe703f01820b1057024c0f803701680a4022009), (140,0x8803f01820a804982400f803001780b4030008)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10d006ec0afc01bb00ed006ec009401bb05ad006ec207401bb07d3006ec037401fb06cd007ec15a401fb00fd0080c01140203003d0080c15b4020305970080c06240203018f0080c1aec020306af0080c135c0203005b0080c0d1c020305170080c12ec11d100fd84c0803f6000600fd82ba803f60cfe00fd8053803f60f3200fd8076803f60fb200fd83ed803f600c200fd805d803f601be00fd805c803f60f2200fd802f803f6008e00fd8323803f6129200fd8450803f60dbe00fd82c7803f201bb0981006ec17bc01bb0003006ec15d401bb00a7006ec1e6401bb0029006ec03b401bb0025006ec16b401bb0929006ec1b9c01bb06ed006ec1bc401bb06f5006ec1bec01bb07d3006ec195401bb0701006ec1c0c01bb0707006ec1c2c01bb070f006ec1c4c01bb0717006ec1c6c01bb0721006ec217c01bb0727006ec1cbc01bb0735006ec207401bb06d7006ec1db401bb0773006ec21e401bb0771006ec1dbc01bb0769006ec1d9401bb075f006ec206c01bb0819006ec1f7401bb07d7006ec205c01bb0191006ec00f401bb0061006ec02ec01bb0183006ec02e401bb00b1006ec15f401bb0791006ec1e1401bb05a5006ec017c01bb0057006ec25ac01bb0049006ec166401bb01a5006ec06ac01bb01a9006ec1cf401bb0739006ec1b6c01bb06af006ec1cec01bb0801006ec159c01bb08f9006ec1d0401bb07f5006ec115c01bb085b006ec1aec01bb074f006ec1d5c01bb074b006ec1d1c01bb0743006ec06d401bb0171006ec05f401bb017f006ec081c01bb0591006ec1eec01bb01f300f54034e001e00d383358034e10e200d3833f8034e130200d380538034e0f3200d382f78034e005200d380768034e004a00d3830d8034e023600d383ff8034e063200d381878034e060e00d382bd8034e0d9a00d383198034e0c8e00d380c88034e037200d3809e8034e01a600dd801e8037600fa00dd805d8037601be00dd803b80376017200dd806e8040600c6010182be804060b060101834980406013203488069c1b3401a7061b0069c19ac01a705ef0069c260401a7067f0069c03b401a707d90069c1f5c01a7056b0069c001c01a702e70069c1abc01a705990069c002c01a7003f0069c15b401a700190069c1aec01a704d70069c23ac01a703470069c21bc01a705830069c174401a700dd0069c092c0b81000b83238002e0d9a000b803e8002e0392000b803b8002e112a000b80318002e001606928007c17bc001f067f0007c00a4001f07d10007c1f3c001f010d0007c0afc001f09810007c029c001f00ed0007c1f64001f07d70007c034c001f061b0007c046c001f07ff0007c0c64001f030f0007c0c1c001f057b0007c1b34001f06330007c191c001f00c10007c0644001f00170007c06e4001f013d0007c15ac001f02030007c00fc001f02e70007c030c001f01c90007c1664001f06930007c003c112900d382f78034e130200d383ec8034e0fb600d380018034e018200d3804f8034e013a00d380448034e0d9a00d382e28034e0c8e00d384568219a018309810060c1e04018305ef0060c03b4018307990060c029c018300b90060c02ec018300290060c1f5c018307db0060c044c0183003d0060c15b40183001b0060c005c018301910060c1aec018306330060c1b34018304730060c203c05e5002582c48009606f6002581bb8009606de002581be80096130200258335800960cfe002582f7800960f020025806980096020e00258012803060f3200c1805380306022e00c1836180306017200c1801480306017600c1808c803060182010183668040603220101804f800f201a7037d0069c17bc01a7036f0069c19fc01a703770069c19ac01a7037b0069c260401a705890069c173401a709530069c00a401a7086f0069c172c01a709410069c034c0203011f0080c0404024f068f0093c1fdc024f00e50093c163c024f03b30093c0efc024f06930093c1b7c024f07ab0093c030c024f02090093c2224024f00e7006c4040606f6010184c08040606fa010182f78040606de010181bb804060cd6010182e68040612a601018437804060b96010184a08040601a60101808d8040600060101808f804060cfe01018014804060f02010182c4804060f3201018053804060202012780898049e0dbe0127804f8049e0112012783668049e12920646808dc1f64023707d7008dc186c023707ff008dc241c023702eb008dc0aa4126d00d382e58034e0bde00d3833f8034e005200d384c08034e0f0200d382c48034e103a00d383ee8034e0fb200d383eb8034e102e00d382bd8034e07ae00d381f28034e07c200d383fa8034e0b5e00d3841c8034e0a3e00d380698046e01ca011b83cc8046e014e011b80898046e0ad6011b80018046e04d2011b81738186a022700450089c02ec017100e5849781a3a01a7057b0069c17bc01a707d70069c1f6c01a7056d0069c006c01a700170069c1aec01a706330069c23ac01a702f30069c0c4c01a7030f0069c0c1401a706af0069c166c01a706cd0069c186c01a706470069c062c01a701a90069c002401a701b90069c00f401a701c904524009606f6002584c08009606ee00258335800960f02002581be800960bde002581b7800960cfe002582c480096020e002583cc80096014e00258089800960d9a0025808b8009601720025805e800960176002580698009601ca0025808c800960236002581f6800960b8a00258433800960ba2002582e0800960266002583d5800960186002584448009601ba0025800b80096004a012783198049e060a0646808dc17bc0237009f008dc1f64023707db008dc046c024f06af0093c047c024f003b0093c0114024f01990093c15bc024f00250093c1aec024f06470093c23ac024f03030093c220c10dd011f83eb8047e0fb6011f82b68047e002e011f83198047e101e02f6808dc17bc0237009f008dc15d4023707d7008dc1f6c023701a9008dc067402370057008dc00ec0237077b008dc15b402370633008dc203c05ed) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x9380c48024e031e0093835d8024e11d606ae8044c173c011309530044c21bc0113004f0044c172c011305ef0044c0094011305ad0044c1f64011307d70044c1f6c0113057b0044c046c0113009f0044c022401270093004ec1b34013b0647004ec18cc013b0569004ec1204013b080f004ec0bd4013b0301004ec129c013b0473004ec10e4013b002f004ec10340a29000f82f78003e0cfe000f80148003e0fb2000f83e88003e0f9e000f83ed8003e021a000f815f8003e01a6000f800780276013e009d804e80376011200dd8366803760b8a00dd832380376115a08668007c2604001f05ef0007c034c001f00030007c003c01bb066b006ec21c401bb067f006ec00a401bb07d1006ec1f3c01bb) (ReplayFast.packedGroup 2 0x16e0bde005b84c08016e00b6009d8001802760c36009d818c8046a00b70569002dc260400b700a7002dc1e6400b705ef002dc00a400b700ed002dc009400b705ad002dc030400b7003d002dc19ac00b700bb002dc02c400b705a5002dc016c013b0515004ec134c12a1))))
def a18 : List (Nat × Nat) := [(5,0x2220fc07002a013c09303e01780b005001f008003a00e), (7,0x7381f80f106082b815009304801f009e037), (18,0x1f80f106082c412607c), (45,0x3f01e20e1068033c1820a804982400f805002780dc05e020), (68,0x39e0fc078830415009304801f009e021), (73,0x7141f809303e014409e011), (96,0x7e030415009304801f009e03701780b4040008), (114,0x7e02f81700ae054024c0f8036), (137,0x54024007003001480980480200088038018008), (141,0x7e03041500a004982400f8018), (143,0x7e030414009303e00b402200d)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5ad0033c145400cf05650033c1b7c00cf05690033c1b3400cf01b70033c159c00cf05bb0033c016c00cf07dd0033c1f5c00cf07f50033c003c00cf03fb0033c09bc00cf057b0033c019c01a7061b0069c0c3c01a703070069c0c5401a706330069c191c01a705ef0069c06c401a700270069c018c01a7013b0069c242c01a701cf003b4019e0af6006783668019e030a0067836d8019e0cd6006783d58019e10320067840b8019e0aea006780d58019e112a006782358019e039a006780e98019e00ce00d382f78034e003600d380648034e018600d3833f8034e06be00d381ae8034e064e00d3821a8105200cf07ab0033c0c2c00cf03110033c191c00cf06330033c018c00cf001d0033c06c400cf077b00334031e0fd600c783fe8031a019f07dd0067c1f6c019f080501d74031e004a00c782d68031e0fba00c783ec8031e0fae00c783ed8031e021a00c784768031e10de00c782e48031e0b9600c780278031e02d200c780b38031e0a2a00c7802d8031e0aca00c782b48031e0ace00c783668031e009600c782bd8031e011200c780608031e0fea00c783ff8031e0c3600c780468031e0c8e00c7815c80c0a0183057b0060c1b34018307e90060c203c018309050060c18cc018309070060c025c0c35004b83668012e030a004b836f8012e036e004b836d8012e0b76004b8025803060fd200c184078030607c600c1831980306120a00c1800e80306036200c184838030611ae00c1830d80306039a00c183bd803060b1a00648025c1b7c009701b70025c1954009706d70025c1f74009707d70025c15cc009707db0025c0ebc009707f50025c1a4c009707f70025c1ffc0097068f0025c186c009702190025c04dc009701ab0025c2254009708a70025c0994009709350025c09040097024f0025c012c018307bd0060c0774113500b98264802e6005e00b9835d802e6099600b98335802e610a200b98427802e60d4600b98012802e60b5a00b983ee802e60fb600b9828a802e6098200b9805c803060fd200c183ff8030607ea00c181d7803060c3600c182bd803060d2600c183d580306013a00c1818d80306061600c18188803060d9a00c18323803060c6600c180dc80306026a00c1802380306003a00c183bd82372017304c9005cc1aec017304cb005cc19ac017306a3005cc0094017303f9005cc0fcc0173058d005cc2014017302fb005cc15ec01730693005cc18cc0173001d005cc02740173031b005cc0c540173030b005cc1b340173061b005cc191c017301b9005cc011c0173077b005cc04d411b9009d84c0802760996009d83358027610a2009d8012802760bde009d8005802760126009d807a802760b0e009d81ae802760ade003c8047c2074011f08190047c1594011f05670432400f60bde003d82d4800f60996003d8264800f60cd6003d835d800f60f02003d800d800f6007e003d80678031a005300730014c0344005d000b82f78002e1302000b83ee8002e0fb2000b833f8002e01da000b80148002e0016003d82de800f60d1e003d8437800f60fee003d8497800f60126003d82c7800f60766003d81df800f6077a003d8349800f60dbe003d8323800f60412003d80de800f6013a003d8433800f60b8a003d8047800f607ba003d8069800f60236003d806b800f601b2003d8001800f60afe003d801e802e6071a00b9803e802e604ae00b982d8802e600ee00b9808e82272013b0981004ec17bc013b067f004ec00a4013b000b004ec1a3c013b07f7004ec24bc013b03b3004ec1a4c013b03bf004ec1b7c013b0209004ec02e4013b03bd004ec191c013b01bd004ec1f44013b07cf004ec0b0c013b058f004ec16f4013b086f004ec024c013b05cb004ec03b4013b0025004ec16b4013b081d004ec2064013b07dd004ec1f64013b07d3004ec173c013b0089004ec013c013b009d0060c20bc018309510060c030401bb00d3006ec035c01bb057f006ec0e3401bb083f006ec20a401bb0865006ec132c01bb0567028b4034e0c8e00d382f78034e0fb200d380718034e01be00d3803b8034e007a00d380318034e0ad600d380018034e0c6600d3845e8186a018305bd0060c21bc018305cb0060c20bc0183068f0060c1fdc0183092f0060c0ecc018306930060c163c0183067f0060c26040183081d0060c1f74018307d90060c1f5c018308170060c19ac018309410060c030c018307f50060c080c018305af0060c147c0183057f0060c14b4071900b982c7802e60cfe00b98076802e60b1a00b981e5802e6101a00b98335802e6023e00b98061802e6111200b9807380362013b004f004ec172c013b0025004ec16b4013b0061004ec0f34013b0515004ec144c013b083504a840186004a006182e580186009e0061802d801860b5a0061840e8018610360061840c801860fba006183e8801860fae006183e6801860fa600618007801860fea0061841d80186063e006184a8801860a320061828a8018609ae00618265801860ad2006180178018610520061848080186091e006182038110a00b705af004e4003e0fba000f83eb8003e0afa000f83c98003e013a07f48005c17bc0017067f0005c00a4001709810005c03b4001700250005c1f74001707d70005c1e64001700a70005c003c001705cf0005c254c0017086f0005c172c0017004f0005c0224001700930005c016c001706cd0005c002c00c300c10030c00f400c3066b0030c0184017300bb005cc2034017300b90069c02c401a7057d0069c1e4401a707930069c169401a7009d0069c1fd401a708010069c1ffc01a706db0069c186c01a701ab002b402760b5a009d840e80276102e009d841c8027612a2009d828f802760ace05148005c1b34001705ef0005c024c001700290005c2604001700ed0005c1f64001707d70005c15ac001700070005c000c001706af0005c186c0017011b0005c23ac001707ff0005c0c3c001703070005c0b9c001706bb0005c18cc001706470005c1664001700190005c06e40017013d0005c002c007d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x9050033c06dc00cf01850033c09bc00cf09070033c186c00cf01ab0033c01d400cf009f0033c225400cf01cf0033c074c00cf00670063c0ea40d25007582f7801d6053a0075847b801d6086a04148033c19ac00cf07ab0033c163c00cf001b0033c032400cf00c30033c19fc00cf094d0033c0eec00cf06470033c1a3c00cf00270033c011c00e9004b835d8012e0cd6004b83518012e004a004b82e28012e0b5a004b80678012e0b86004b83498012e0ba2004b84378012e10ce004b82e48012e0b96004b80278012e005e004b84348012e0b9a004b80b48012e02ce004b828a8012e00b6004b82b28012e0ad2004b82b38012e018e004b80338012e0fde004b80608012a00cf06a30033c009400cf) (ReplayFast.packedGroup 2 0x7c1aec001f06a30007c0094001f05c50007c16b4001f07dd0007c1f5c001f07db0007c012c001f08830007c21bc001f08670007c172c001f004f0007c00bc001f08690007c1734001f05150007c016c001f05bb0007c1594001f05690007c159c001f03d30007c0f6c001f03cd0007c1b7c001f06cd0007c1b6c001f07f50007c003c00cf))))
def a19 : List (Nat × Nat) := [(5,0xfc078830415c0a804982400f804f), (7,0x1f80fa07883b81d00e406783301580aa04981f00d8040), (20,0x1c507e039412607c), (30,0xfc07883b41d609304801f00a003c01800a404000e), (45,0x1f80f507883a01a00cf0628304160093), (48,0x7141fc0fc07883a019e0c105e02e015009e04982380f805e), (71,0x2020f70788398182093), (78,0x7141f80f107703b41d60c105f02a012609003e013c078020), (92,0x38a10007e03c41dc0ed075834017c09303e013c080037), (96,0xfc07c038018a0c105e824c0f8021), (103,0x1f40c105f02ec154093)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa783eb8029e0fb600a78179818ca013f081b004fc205c013f059b023e4012e0fba004b83ec8012e0b7a004b82df8012e1106004b84768012e050a004b83fb8012e125a004b82b28012e0a1e004b800e8012e108e004b842580e4a001300050004c135c001306a30004c20340013081d0004c1f4c0013000f0004c006c001308290004c00940013050b0004c12cc001302850004c00bc10dd00058351800160036000584a880016103a000583e980016001e00058414800160b5200058012800160b8a000582d6800160fba000583eb800160cd600058270800160896000580258001610de00058433800160b9600058475800160b9a0005821380016085600058002800260a2a000982d280026096a0009841f800260962000984208002604de0009836d8002601220009804980026014e000983fa80026101e00098319800260012009f82ba8027e013a009f849b8027e0ae2009f81538027e12e2009f816e8027e120a009f821b80312013b0575004ec2064013b07d9004ec1f5c013b0817004ec0b9c013b0055004ec166408dd000984c0800260f4a0009835780026004a0009830d80026123e000980d6800260012009d83bd80276013e009d804e802e6017a00568053c2604014f07a50053c1abc014f00250053c1f5c014f07db0053c1fa4014f07ff0053c186c014f091f0053c06b4014f00090053c0274014f00bd0053c027c014f00570053c1dec014f02f303194027e0b9a009f80128027e0af6009f801680222013b0981004ec1e04013b00b3004ec02bc013b00a7004ec03d4013b067f004ec17bc013b02bb016f4024e0fba009383ec8024e0d1e009383fb80e32000b000f0002c16a4000b06a30002c006c000b04e10002c012c000b086f0002c23ac000b06af0002c172c000b04270002c1714000b08670002c1734000b066b0002c2544000b081d0002c1f4c000b08290002c2064000b08170002c16ec000b05650002c15a4000b05670002c142c000b06df0002c1b34000b06db0002c06dc000b018b0002c069c000b046f0002c00140127068f0049c1fdc012700670049c163c012703db0049c0f34012703bb0049c0ecc012703bd0049c251c012702890049c19fc012706930049c191c0127061b0049c18cc0127002b0049c018c0127008d0049c01dc012701cf044a4019e0fba006783ec8019e071e0067842480e42000b06db0002c069c000b05c50002c219c000b05cd0002c062c000b06df0002c06dc000b06a30002c2074000b08190002c23bc000b02190002c1e74000b052b0002c024c000b06470002c001400cf0067004ec251c013b094d004ec0ae4013b061b004ec19fc013b05ef004ec04fc013b0209004ec027c013b024f004ec09941129009383ec8024e0fae0093803a8024e0c36009383ff8024e05d20093818a8024e05ce009382bd8024e061e009382f78024e0ad60093844a8024e0c660093800b8024e004e009380e48010a00eb0047003ac023400eb0935044a4019e03160067836f8019e036e006782d18019e0fb2006783ed8019e0af2006780028019e1242006781818019e06020067833f8019e0b1e006781db8019e0866006781048019e0d26006782578019e049e006783c38019e0afe0067813180442000b057b0002c0c2c000b03070002c0c14000b08950002c17bc000b061b0002c18cc000b01cb0002c001400cf077b002b4012e001e004b82d48012e0d46004b800d8012e09c2004b82258012e12a2004b840e8012e0fa6004b84148012e004a004b840d8012e1032004b83ee8012e0fb2004b83e78012e0fae004b83e68012e0b7a004b82df8012e0ba2004b84418012e11da004b83fb8012e125a004b82e18012e0d9a004b84028012e07f2004b81fd8012e0b76004b82b28012e0ace004b82858012e0dbe004b836d8012e0122004b84918012e0432004b84738012e04de004b82c08012e1132004b81908012e11a6004b82b58012e003a004b820f8012e0076004b83578012e034e004b801e8012e0876004b82ce8012e091e004b81858012e060e02a2801ec1abc007b056b001ec15ec007b07cf001ec1f34007b056f001ec0b34007b05ef001ec0a8c007b019d001ec0c1c007b0647001ec06ec007b08a7001ec2254007b0915001ec073c00ed003b840c800ee102e003b82c9800ee053e003b820c800ee0b32046a800ec206c003b0819000ec1104003b043f000ec1674003b02c502474006e0fae001b84198006e106e001b80148006e10de001b82df8006e0ba2001b84738170a001f05a90007c1a8c001f00250007c1714001f08250007c132c001f084f0007c1324001f08510007c2134001f066b0007c003c0037050d000dc142c0037001b000ec033c003b05c3000ec1a4c003b05d1000ec1eac003b086f000ec219c003b002f000ec1734003b04c1000ec02e4003b068f000ec1fdc003b03f3000ec0394003b057b000ec161c003b035d000ec0aec0139001b82d48006e104a001b82658006e109e001b82648006e10a2001b84268006e001e001b82858006e0a1a001b82d28006e0d76001b83358006e0d46001b80128006e0b8a001b83ee8006e0fae001b84418006e10de001b84338006e0b96001b80178006e0b9a001b82608006e097e001b82088006e081a001b84c08006e04de001b836d8006e0122001b83d28006e003a001b83fa8006e0ffe001b81e88006e0c36001b801d8006e0ae2001b80448006a0077081b001dc1f44007707cd001dc205c007705ef001dc0b64007702db001dc15b400770437001dc0abc00770975001dc166c0077047d001dc167c094d001b84c08006e0f02001b82b88006e0126001b807a8006e0036003b8001800ee0076003d805d802ba003b0981000ec1734003b0883000ec21bc003b04c9000ec1aec003b04cb000ec19ac003b0025000ec1f44003b07cd000ec1634003b03cb000ec203c003b0633000ec0074007b02af001ec00b4007b05ef001ec0224007b000b001ec024c007b00f5001ec2534007b003d0025c009c0c8d) (ReplayFast.packedGroup 3 0x2190006c14ac001b04af0006c15fc001b000d000cc1ff4003307ff000cc0f9c00330325000cc186c0033094d000cc06ac003300750323400360afe000d826b80036004a000d800d8003612a2000d82d680036009e000d828a800360ad2000d804f800360d9a000d82e6800360aca000d836f80036036e000d82dd800360b96000d802d80036101a000d82d4800360fba000d83e7800360fae000d83e9800360fea000d83f180036067a000d81a080036064a000d82c380036014e000d800680066057600198030800660782035c8006c1aec001b01b10006c2604001b05cd0006c0614001b05ef0006c0224001b00190006c235c001b01c90006c075c001b01730006c05ec001b003f0006c00340085))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8290006c2544001b00050006c2034001b07d10006c206c001b04d70006c2404001b004b0006c219c001b05cd0006c1aec001b00090006c16b4001b086f0006c013c001b05150006c15a4001b06cd0006c0614001b05650006c1b7c001b01b70006c159c001b06db0006c16ec001b002f0006c101c001b05a30006c2064001b07cf0006c23bc001b) (ReplayFast.packedGroup 0 0x6c1714001b06a30006c0094001b081d0006c1f4c001b000f0006c006c001b))))
def a20 : List (Nat × Nat) := [(2,0x7e03c41da0cf056024c0f8040), (4,0x7e03c41da0e9067824c0f8040), (6,0x7e03c41da0cf04981f0080037), (7,0x7e03c41da0eb067824c0f8040), (13,0x1f80ed072830412607c), (14,0xfe07703801a00cf065031812604e), (29,0x1f00e807003401920c606202a4126089), (30,0x6ec1f80c8060828412608f04482000fe07c03b01840b003e), (37,0xdb83c41dc0ed073833c1940c105e02c0126040), (51,0x1ce0be05c02dc126036), (58,0x10007903b01840bc05802800dc03e019), (73,0x3f01ec0c1053024c0f8036), (78,0x1f00c805c0264126088), (79,0xfc0700374198093), (83,0x3f01b80bc04982300f801c)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e9001ec253c007b08d3001ec1f8c007b003d0043c02a400c3058701ad4016e0d9a005b80e18016e0382005b80dd8016e0362005b83238016e060a06328003c15fc000f03210003c2604000f0007002dc07a400b700b3002dc08bc1125005783ee8015e0fb20057841f8015e108203928025c1a8c0097057b0025c0fec009708050025c0304009705c30025c172c009705d10437400fe0d46003f82b3800fe0db6003f82b4800fe0d9a003f82dd800fe000a003f8012800fe0b8a003f82d6800fe103a003f83ec800fe0fb6003f83e9800fe0ffa003f83fb800fe0ffe003f81f3800fe0b7e003f8347800fe0c36003f8437800fe10ce003f810c800fe0356003f8014800fe0b9a003f82e7800fe1052003f80db800fe12a2003f8027800fe0a32003f82d2800fe0966003f8449800fe0d5e003f811c800fe0316003f844a800fe00ea003f8044800fe0c8e003f815c80c0a000706a30001c159c000706db0001c15a4000706cd0001c16ec000706df0001c0014000700250001c1714000705ad0001c2094000708270001c023c00070003001fc170c007f0693001fc1744007f086f001fc219c007f05cb001fc1734007f05cf001fc13a4007f004f001fc1464007f05a5001fc00ac007f07e9001fc162c007f07fd001fc1fdc007f07ff001fc0f9c007f04c5001fc1a3c007f061b001fc23ac007f0219001fc04dc007f01ab001fc027c007f000f001fc0a24007f00970319400ae0b4a002b836d800ae0d9a002b836f800ae0d46002b800c800ae0036002b810c800ae0f3a002b809b800ae001e002b82bd800ae018203fa800dc1f74003707d9000dc0e3c0d1d001980d38006600120019820881aba001f01b70007c224c001f02670007c08e4001f024f0007c05e40385000383518000e104e000380478000e0ace000384128000e01220003836d8000e0ad2000383668000e0b760003836f8000e000a000380128000e0b5a000384948000e0dce000383768000e0de20003837a8000e0df6000383e98000e0caa000383808000e0e06000383838000e0e16000383878000e0e260003838b8000e0e36000383908000e10be000383938000e0e5e0003839a8000e103a0003836b8000e0eda000383b98000e10f2000383b88000e0ede000383b48000e0eca0003840d8000e0fba000383ec8000e0fae0003840b8000e100a0003805f8000e00f2000382de8000e0b7e000384918000e0432000383ce8000e0fee000381c98000e11ce000381fd8000e0af6000380018003e066a000f842a8003e0666000f848b8003e0cd6000f800780066065200198193800660f5600198120800660a3200198004800660e86001982cb800660032001b80db8006e0376001b83618006e0c8e001b822a8006e0896001b81838006e060a001b82f78006e0d76001b830d8006e0c66001b83bd8006e0362093a800cc209c00330825000cc225400330265000cc08e40033024f000cc089c0033022b000cc1f14003307cb000cc1f2400330759000cc1ce40033074f000cc1d840033073b000cc1d540033073f000cc1d240e89000383518000e004a000384028000e017e0003803c8000e0b7e000383fb8000e07f6000382bd8000e0fba000384138000e011e000383ec8000e0726000382bf8000e0fae000382b38000e104a000380488000e11ce0003836d8000e0b7a000383ce8000e0dbe0003810c8000e1246000384b48000e0ad2000383668000e0b76000380028000e019e000382da8000e10a6000380078000e0b0a000383f18000e068e000384c08000e01c2000382c38000e06ba000382b78000e058e000382f78000e0032000381298000e04b20003812e8000e04c60003808a8000e0036000381838000e060a0003830d8000e0c66000380d58000e0ef6000380018015a0037057b000dc191c00370077000dc011c00370063000dc186c0037030f031940066036e001980dd800660d860019815e8191a001f057b0007c1a8c001f05670007c1b6c001f05690007c1b34001f05bb0007c0014001f00250007c16b4001f066b0007c09bc001f07ab0007c0ca4001f03270007c1464001f05970007c0024001f08a70007c06dc001f01bb0007c1b0c001f06470007c1154001f044b0007c0c1c001f03050007c17bc001f06bb0007c186c001f06330007c1dec001f01b1049d400260fb2000983eb800260b32000980d58002605ce061a8002c1a8c000b00250002c1714000b07dd0002c1f5c000b05a90002c006c000b00050004c173c001308670004c16f4001305bf0004c1744001308830004c1fdc0013092d0004c1704001305c30004c2014001302850004c0fec001305bb0004c1594001305670004c142c001305050004c1b6c001300910004c1fd40013057d0004c0024001f066b0007c09bc001f07ab0007c003c0033084f000cc2144019d000f82c08003e0cd6000f83668003e0d86000f836f8003e036e000f82bd8003e0fee000f840e8003e0fa2000f83e78003e0fa6000f84148003e0642000f81968003e001a000f80678003e0b06000f80548003e0b0e000f81ad8003e059a000f82f78003e0582000f80c88003e060e000f81828003e0c36000f83198003e0356000f800b8003e0386000f80e980322001b081d0006c206c001b05b502a240026103a0009840d8002609960009819e80026019e000982da81512000b06a30002c006c000b00250002c1714000b05ad0002c2074000b081b0002c1f74000b07d10002c1f5c000b07d30002c003c000b08290002c2544000b00050004c2034001304d70004c1aec001309010004c0024001b004b0006c21bc001b08670006c172c001b004f0006c1734001b05150006c016c001b05bb0006c1594001b05690006c1b7c001b06cd0006c06dc001b01850006c027c001b000d000cc1a3c003307f7000cc019c003307f5000cc163c003303bb000cc0ecc003303bd000cc0d040033067f000cc1a4c00330647000cc029c0033002b000cc018c00330087000cc06c400330077000cc073c11ad) (ReplayFast.packedGroup 3 0x783908001e10be000783938001e0e5e0007839a8001e103a0007836b8001e0eda000783b98001e10f2000783b88001e0ede000783b48001e10360007840b8001e000e003d8361800f6036e003d844a800f6114e003d811c800f6047e003d8120800f60456003d83b1800f60e86003d83e5800f60f92003d83b3800f60e72003d83a7800f60eb6003d839d800f60eaa003d839f800f60e9207448003c165c000f07d70003c159c000f08230003c0244000f05c30003c239c000f057d0003c1b6c000f05690003c1b34000f05bb0003c0094000f081d0003c1f74000f07d90003c1f4c000f04550003c112c000f044f0003c17bc000f06bb0003c1abc000f0007001ec016c007b0239001ec089c007b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x784948001e0dce000783768001e0de20007837a8001e0df6000783e98001e0caa000783808001e0e06000783838001e0e16000783878001e0e260007838b8001e0e36) (ReplayFast.packedGroup 0 0x782cb8001e0b82000784118001e0ace0007836d8001e0ad2000783668001e0b76))))
def a21 : List (Nat × Nat) := [(1,0x10107f03f01e20eb05f024c0f8040), (2,0x1f80f1076824c0f8040), (3,0x1bb08083f01e20ee075039c1a20c105f02dc1560a104981fc0f807602c00f8070020), (4,0x7e02e012608803e01e40c2059), (6,0xfe07e03ec1d4093), (7,0x1fc0e006782000fe07903b01a00c205802780f8070020), (12,0xfc074831417009303e01e40c2059), (13,0x3f01ec0be05c024c0f8036), (21,0xfe07e03e01ec0e9070033c18a0be05c02c012608003e013c08003b), (31,0x4041f80f107502f817209303f81f0080038), (37,0x1f80f807002f81700b004981f0080021), (43,0x1d20e705f02e016e093), (45,0x16007e03801820a104982000fe07c02c014009a020), (48,0x1dc0be05802bc14c08e)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x25817b8009605e60025817e8027a00370575000dc02bc003700b1000dc1e4400370109002f400660aee001983d8800660ef6001980d880192000305750000c012400030001002f4003e0352000f80c58070a001702530005c060404a9000982d9800260aea000980a48002602a20009811b8002600ba000983ca808aa000f06df0003c16ec000f00030003c206c000f08190003c1f64000f07db0003c03a4000f05690003c159c000f03df0003c0fbc000f03eb0003c174c000f06db0003c002c000f05cb0003c2414000f09470003c186c000f00090003c001c001f06470007c0bfc001f00050007c167409250007810c8001e0d9a000780508001e0356000780748001e0ba6000782e48001e0376000780238001e00ea000780038003e126a000f80b68003e038a000f83578003e02ea000f847581aea001300030004c0fac001303df0004c1a3c0013001b0004c019c011d000780958001e0f42000784928001e0432000783c38001e008e000784498001e046a010e8002c1f64000b07db0002c191c000b02ff0002c0b140605000383518000e000a000382b28000a000b06a30002c0094000b00050003c1744000f02850003c20140b85000580028001e0d46000780128001e0b8a000782d68001e10de000784338001e0052000782e78001e12a2000780278145a000706df0001c0014000706a30001c0094000705c50001c16b4000707dd0001c1f5c000705bb0001c15a4000705670001c1b34000706db0001c000c000f08830003c0f4c000f03db0003c0f34000f086f0003c219c000f05cb0003c00a4000f05cd0003c173c000f09050003c0244000f09510003c013c000f09470003c1fd4000f05190003c186c000f05a50003c0064000f00090003c16c4000f02190003c024c000f08410003400260f4e00098366800260dbe000980db800260b1e00098007800261126000980468002604ce0009832380026049e000981e0800260412067e8003c1a3c000f00930003c0eec000f0329048b4000e0d46000382b38000e0db6000380018001e0b16000783ce8001e0d1e0007800d8001e00ce008e8001c1a8c0007000b0001c000c000f000d0003c159c000f05690003c16ec000f06df0003c0094000f05c50003c2074000f07d30003c00fc000f00090003c2014000f05c30003c1744000f086f0003c219c000f05cb0003c00a4000f05cd0003c173c000f08290003c001c004f083f0015400260d4600098012800260ad2000982b3800260dbe0009800180026007e0009802580026001600098006800260db600098366800260b7600098002800260b5a0009840e800260fba000983ec800260fae000983e98002607f60009804380026000e0009841480026011e00098014800260036000984378002604320009809b800260b7e000982e8800260726000982e180026019e000980048009e004e0031828c800c60b2e00318225800c6089e0031835d800c60d5e003180d3800c600b60031811c800c6045600318113800c60b5e003180f4800c60fea003183f28253a004f05830013c15fc004f081d0013c1f4c004f08290013c00a4004f086f0013c254c004f05d10013c1a8c004f05670013c1b6c004f05690013c1b34004f05bb0013c0014004f00250013c16ac004f04f70013c19fc004f09170013c02a4004f05810013c1f94004f05850013c03e4004f032b0013c23cc004f05af0013c0b44004f05ef0013c009c0063022b0018c06ac006301a70018c186c0063029f03574009e04ce002781198009e01aa002780188231a001306a30004c000c0013000d0004c2074001307d30004c1b7c001300250004c16ec001305690004c159c0013003f0004c021c001300070004c20a4001300290004c21bc001305d10004c170c001300cf0004c1f740013008f0004c1f64001305bf0004c0e4c0013000b0004c006c001301370004c1b6c001302190004c0fec0013004b0004c0014001305ad0004c1b0c001300090013c1464004f05ab0013c0d5c0a01000982b4800260d9a0009836f80026036e000982b3800260db6000982dd80026125200098373800260dda00098378800260dea0009837d800260fa60009832a800260e0200098381800260e0e00098385800260e1e00098389800260e2e0009838d800260e420009842f800260e4e00098397800260e6a0009840e800260dae000983b6800260ee60009843c800260ee2000983b7800260ed20009840d80026102e000982cb8002600120027844a8009e114e002780598009e04ca0027811c8009e047e002781208009e0f96002781278009e044e002783b18009e0e860027839c8009e0f8a002783b38009e0e76002783ac8009e0e7e002783ae8009e0e8a002783a881d22001305670004c1b6c001305690004c1b34001305bb0004c06ac001301a70004c0024004f061b0013c1abc004f02d70013c0c1c004f030f0013c115c004f05ef0013c191c004f06330013c1aec004f0027005cc018c017301b1005cc01dc017301cf0485402ce112a00b3811c808aa011307dd0044c1f5c0113083b0044c20e40fe9000780028001e0d46000780128001e0b8a000782d68001e10460007813b8001e0a32000780038022610de0089843380226009e05ce8003c1a8c000f05670003c1b6c000f05bd0003c0864000d008783518021e0016008782e28021e103a008783e98021e007a008784148021e107e0087802b8021e0b7e008784378021e10ce008782e58021e0b9a008780158173a007b07dd001ec1f5c007b082d001ec20c40fe9000b83498002e100a00be8003c1a8c000f05670003c208c000f00910003c1714000f02770003c0094000f05690003c00fc000f004b0003c1b6c000f06cd0003c0014000f05ad0003c1f5c000f05bf0003c1744000f09230003c170c000f08050003c033c000f08e70003c0fec000f00570003c1464000f00070005c06ac001701a70005c00240017061b0005c1abc001702d70005c113c0017029f0005c1b0c0017026f0005c0cc40015) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x87b03db4012e0b86004b82e08012e00f2004b82de8012e0f36004b82df8012e012e004b83bd8012e0f6a004b82db8012e0aea004b82d98012e0f8e004b813f8012e0356004b80258013e0456004f80858013e00ba004f80368013e048e004f80348013e122a02448025c1ed4009705b70025c08b4009702490025c0914009709150034401260aea004983fc825c2008f05b30023c09fc008f01a70023c07a404490045826a801160ac20516801fc0aec007f036b0030400c60b020031801e800c60fca032e800bc005c006300630018c01140063007d003d400ae0b52002b8411800ae104e04e08013c0944004f024f0013c08ec004f023d0013c085c004f07bf0013c07740f79002583eb800960fb6) (ReplayFast.packedGroup 2 0x31c03c400c700ff02f94017e0ad6005f843a8017e0542005f83ef8017e0fc2005f81b980d2a00bb0123002ec048400bb0969003c4016e1272005b82e38219a008707650021c1d7c008707530021c1d5c0087075b0021c1d3c008707670021c20940ec5001180088010a009f))))
def a22 : List (Nat × Nat) := [(0,0x8c00e006e02000c8050022007), (1,0xfc078824c0f8040), (2,0x3f019e0be050024c0f801e), (3,0x4041fc0fc078830412607c), (4,0x6002000f207602c010407c03c01c0080032016), (5,0xbf03f810007f03d01d809e03e), (7,0x16007002000c205e0278124040019), (8,0x110048014004001d0088038016008), (11,0x9e04800f8076030016808003e01d00b004401c008), (12,0x8e018409a041010007403200c), (13,0x94046016e0a803400e006e0300148080032008), (18,0x3f01980bc04e824c11801c), (19,0x5f81fc08003f81f40f207203701980c805e02a00f8044012), (21,0xfc076839c1980ac), (24,0x3941780b80548298126088), (30,0xe907282f0170093), (31,0x3b819e0be05782a414c091), (33,0x3a01c0c0d4064), (34,0x7f83f41e20ee06802c015a070), (35,0xbc01f40f20740308124070029), (36,0xd805b8264126091), (37,0xdd82700fa079030817003a019), (39,0x6dc28806402a0130090045), (45,0xe706d816e037), (46,0x4e80f403e01e00ec05401a), (47,0x6403041780ad049024011808a044821810802c), (49,0x2b81500900388104062010), (68,0xe506282f0170093), (89,0x3e010007903b01d00c205e02c0140070020)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8782d68021e0802008782258021e10fa008780438023e0a2a008f84028023e107e008f82ab8023e0aba008f82428023e0b6a05428046c172c011b05c90046c0344011b04050046c20a4011b0337043a4021e09de008782d68021e0b72008782b28021e07ea008781fc8021e0a2a008782bd8021e0ffe0087841f8021e0106008782ab8021e1172031c803ec1ffc00fb0319003ec15a407f9007b81a1801ee0692007b82b6801ee0faa02b28036c1ffc11a9006983e1801a603ee006980fd801a60f7e006980ed81ee200cb00650034c01a400db05f70036c17e400db08eb0036c078c0be9006980f2801a603d200698300801a611d605fc8032c181400cb05fb0032c180c00cb01e70032c23ac0bfd) (ReplayFast.packedGroup 2 0x5dc208405dd00b982c3802e6076a00b981b380d72016305630058c14f40ab100af8061802be03fe08ae8050c04bc014300fb00a6401de0af20077803b80286039e0894804bc122c012f0487040f4024e09da00938273820a2011f04850047c1224103d008782b28021e0b72008782778021e104e))
def a23 : List (Nat × Nat) := [(50,0xe283e01e00a804801a4098010), (52,0xfa07203681980a804802280b4044004), (54,0x1b00c104e8264110018), (59,0x10006102f01600a003e010007c03400e), (61,0x1d80cc05e02c015a0a404e024010802c), (62,0x3c41c20c105f02f0160099), (67,0x3fc1e40f1073833c19a0c506082f816009c049024008a040), (70,0x1c5079039819a0af0558288124086), (71,0x1fe0f206f835019e092), (73,0x1fe0f207883bc1c80a2), (75,0x1fe0f206f835013e092), (80,0x280080038810407803801b80b404001f), (87,0x12e038819c07c03b01800bc05a026), (88,0x7f83f41dc0de06082f817607e), (92,0x3b81820bb05782b415408e), (93,0x37c13c09c04d824811401a)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1233 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1233 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1233 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1233 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1233 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1233 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1233 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1233 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1233 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1233 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1233 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1233 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1233 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1233 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1233 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 13, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1233 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<973) : outRef i%2≠0 → outRef i/2<1233 ∧ newAt (outRef i/2)=i := by
  by_cases he0_8 : i<512
  · by_cases he0_4 : i<256
    · by_cases he0_2 : i<128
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
    · by_cases he4_6 : i<384
      · by_cases he4_5 : i<320
        · have h := routePg4 ⟨i-256,by omega⟩
          rw [show 256+(i-256)=i by omega] at h
          exact h
        · have h := routePg5 ⟨i-320,by omega⟩
          rw [show 320+(i-320)=i by omega] at h
          exact h
      · by_cases he6_7 : i<448
        · have h := routePg6 ⟨i-384,by omega⟩
          rw [show 384+(i-384)=i by omega] at h
          exact h
        · have h := routePg7 ⟨i-448,by omega⟩
          rw [show 448+(i-448)=i by omega] at h
          exact h
  · by_cases he8_12 : i<768
    · by_cases he8_10 : i<640
      · by_cases he8_9 : i<576
        · have h := routePg8 ⟨i-512,by omega⟩
          rw [show 512+(i-512)=i by omega] at h
          exact h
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
    · by_cases he12_14 : i<896
      · by_cases he12_13 : i<832
        · have h := routePg12 ⟨i-768,by omega⟩
          rw [show 768+(i-768)=i by omega] at h
          exact h
        · have h := routePg13 ⟨i-832,by omega⟩
          rw [show 832+(i-832)=i by omega] at h
          exact h
      · by_cases he14_15 : i<960
        · have h := routePg14 ⟨i-896,by omega⟩
          rw [show 896+(i-896)=i by omega] at h
          exact h
        · have h := routePg15 ⟨i-960,by omega⟩
          rw [show 960+(i-960)=i by omega] at h
          exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<973 → wantedMask (newAt (0+i.val))=get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<973 → wantedMask (newAt (64+i.val))=get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<973 → wantedMask (newAt (128+i.val))=get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<973 → wantedMask (newAt (192+i.val))=get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<973 → wantedMask (newAt (256+i.val))=get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<973 → wantedMask (newAt (320+i.val))=get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<973 → wantedMask (newAt (384+i.val))=get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<973 → wantedMask (newAt (448+i.val))=get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<973 → wantedMask (newAt (512+i.val))=get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<973 → wantedMask (newAt (576+i.val))=get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<973 → wantedMask (newAt (640+i.val))=get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<973 → wantedMask (newAt (704+i.val))=get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<973 → wantedMask (newAt (768+i.val))=get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<973 → wantedMask (newAt (832+i.val))=get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<973 → wantedMask (newAt (896+i.val))=get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<973 → wantedMask (newAt (960+i.val))=get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<973 → wantedMask (newAt (1024+i.val))=get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<973 → wantedMask (newAt (1088+i.val))=get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<973 → wantedMask (newAt (1152+i.val))=get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 17, newAt (1216+i.val)<973 → wantedMask (newAt (1216+i.val))=get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1233) : newAt i<973 → wantedMask (newAt i)=get4 s24 i := by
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
theorem oldPg0 : ∀ i : Fin 64, outRef (0+i.val)%2=0 → outRef (0+i.val)/2<5832 ∧ wantedMask (0+i.val)=rootMask (outRef (0+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg1 : ∀ i : Fin 64, outRef (64+i.val)%2=0 → outRef (64+i.val)/2<5832 ∧ wantedMask (64+i.val)=rootMask (outRef (64+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg2 : ∀ i : Fin 64, outRef (128+i.val)%2=0 → outRef (128+i.val)/2<5832 ∧ wantedMask (128+i.val)=rootMask (outRef (128+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg3 : ∀ i : Fin 64, outRef (192+i.val)%2=0 → outRef (192+i.val)/2<5832 ∧ wantedMask (192+i.val)=rootMask (outRef (192+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg4 : ∀ i : Fin 64, outRef (256+i.val)%2=0 → outRef (256+i.val)/2<5832 ∧ wantedMask (256+i.val)=rootMask (outRef (256+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg5 : ∀ i : Fin 64, outRef (320+i.val)%2=0 → outRef (320+i.val)/2<5832 ∧ wantedMask (320+i.val)=rootMask (outRef (320+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg6 : ∀ i : Fin 64, outRef (384+i.val)%2=0 → outRef (384+i.val)/2<5832 ∧ wantedMask (384+i.val)=rootMask (outRef (384+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg7 : ∀ i : Fin 64, outRef (448+i.val)%2=0 → outRef (448+i.val)/2<5832 ∧ wantedMask (448+i.val)=rootMask (outRef (448+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg8 : ∀ i : Fin 64, outRef (512+i.val)%2=0 → outRef (512+i.val)/2<5832 ∧ wantedMask (512+i.val)=rootMask (outRef (512+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg9 : ∀ i : Fin 64, outRef (576+i.val)%2=0 → outRef (576+i.val)/2<5832 ∧ wantedMask (576+i.val)=rootMask (outRef (576+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg10 : ∀ i : Fin 64, outRef (640+i.val)%2=0 → outRef (640+i.val)/2<5832 ∧ wantedMask (640+i.val)=rootMask (outRef (640+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg11 : ∀ i : Fin 64, outRef (704+i.val)%2=0 → outRef (704+i.val)/2<5832 ∧ wantedMask (704+i.val)=rootMask (outRef (704+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg12 : ∀ i : Fin 64, outRef (768+i.val)%2=0 → outRef (768+i.val)/2<5832 ∧ wantedMask (768+i.val)=rootMask (outRef (768+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg13 : ∀ i : Fin 64, outRef (832+i.val)%2=0 → outRef (832+i.val)/2<5832 ∧ wantedMask (832+i.val)=rootMask (outRef (832+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg14 : ∀ i : Fin 64, outRef (896+i.val)%2=0 → outRef (896+i.val)/2<5832 ∧ wantedMask (896+i.val)=rootMask (outRef (896+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg15 : ∀ i : Fin 13, outRef (960+i.val)%2=0 → outRef (960+i.val)/2<5832 ∧ wantedMask (960+i.val)=rootMask (outRef (960+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldEq (i : Nat) (hi : i<973) : outRef i%2=0 → outRef i/2<5832 ∧ wantedMask i=rootMask (outRef i/2) := by
  by_cases he0_8 : i<512
  · by_cases he0_4 : i<256
    · by_cases he0_2 : i<128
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
    · by_cases he4_6 : i<384
      · by_cases he4_5 : i<320
        · have h := oldPg4 ⟨i-256,by omega⟩
          rw [show 256+(i-256)=i by omega] at h
          exact h
        · have h := oldPg5 ⟨i-320,by omega⟩
          rw [show 320+(i-320)=i by omega] at h
          exact h
      · by_cases he6_7 : i<448
        · have h := oldPg6 ⟨i-384,by omega⟩
          rw [show 384+(i-384)=i by omega] at h
          exact h
        · have h := oldPg7 ⟨i-448,by omega⟩
          rw [show 448+(i-448)=i by omega] at h
          exact h
  · by_cases he8_12 : i<768
    · by_cases he8_10 : i<640
      · by_cases he8_9 : i<576
        · have h := oldPg8 ⟨i-512,by omega⟩
          rw [show 512+(i-512)=i by omega] at h
          exact h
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
    · by_cases he12_14 : i<896
      · by_cases he12_13 : i<832
        · have h := oldPg12 ⟨i-768,by omega⟩
          rw [show 768+(i-768)=i by omega] at h
          exact h
        · have h := oldPg13 ⟨i-832,by omega⟩
          rw [show 832+(i-832)=i by omega] at h
          exact h
      · by_cases he14_15 : i<960
        · have h := oldPg14 ⟨i-896,by omega⟩
          rw [show 896+(i-896)=i by omega] at h
          exact h
        · have h := oldPg15 ⟨i-960,by omega⟩
          rw [show 960+(i-960)=i by omega] at h
          exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.H2 := by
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
