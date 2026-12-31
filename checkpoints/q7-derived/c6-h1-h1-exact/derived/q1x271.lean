import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2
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
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x5c8813f2824140050ca710450a6a29a0a670fc03f15cf972109302510a5c1e514501ec151c71a070c7165c7c131142413204d4168150858504981dd04b81290580158056c21a0a8010006dc28d0a2428803f41b3086c041087008a02241a906a0162057815d020c07f03e00f503cc0f1 else 0x1b606d13e757e75f4038910744223e5427b3e6417a3c601793c38f3f02acf193c5cc9723e8c9923ec8ff32547242d7071f1c857a55c94564292056a167ca7716617995e097665d617415c9026a09c426d0a982a95e057655d5d7405c8c1fe28442060808b530734b4d0728b4c5d9173f) else (if page < 3 then 0x5e2976f5d24d9b3664d9543250cc602cd2f35f0d7e35ecd7d42d0d7f5fd97b85eb17a15e2576e5d2172c32f4cb632f0cb932dd081420908445b8ca132a0ca43299055464cc0e302914e30300012c80b273e98b233e8914b2c94fa445717fc40448b2412d04d5f487b72088f651b4c6d6 else 0x15f52c250ed2be4af53c40f583d70a042834d993644a192844d653554a053244c8530b4c041504bfd2f249f127a49e527749d52ab4a992a54a9006f47291cb47317af5e91763396ce54608d8205ee97ae5e8d78b5dc174a5cb8e3f38f0e3b38e980c387ce213878e20388981f5eb57a2)) else (if page < 6 then (if page < 5 then 0x3cc529557cd5f23b1ced33b354cf534cdfd3808e2838ace2550ccd563584d5b361cd813300cc333093cd4f4552a2f98bf32facbe82fa55444cf0b0c2c18b092c215024c0d30553f8a5b4b355154b24949252d3ba4efd4584ed87f51ff87f91fdc7f8509d47b4ccc6b11a8c6a5508d2fa else 0x5a1d59e568968656916c447991984635562557d651595116954e553654ed62d54dd53d58c1157450949d526964b526d64d43490c051bd46c51cd6294f6d3df58716604dfd03c40d503640e50383fd4ff63fe4ff857f95fb57e534258d4f843e14f874b4d2d258492cf58216073cb8f34) else (if page < 7 then 0x47491a4465d18545d9163455110843cd0cf4299087403cfc5303cb612ca0a7c28e4a0625b48261ca46da169455114144250af4241060812002c925f49695e857a55ea5b9d2534949251494124f48e523748e15c0570d5bf57095c45a716d248292094819208481d6925b296e5567d5a3 else (if page < 8 then 0x192863d18bc62018445fd1a0c5e8175512213cd11f13c911b13c111613d50191394f6b135ce9d1338d3531944ae2f144a1124c9f213d08c7120c68211883b30ec03ae0edc3ad0e8c38f0e003740d983560d183350ed83200c382e30ed42cc57b0f0c499125948fd21748391f647b11e2 else 0x2f0cbc22f1cbc02ed4b9f2e4cb852ddcb682bb0aeb2ba0aee2b98adc2b1cabd2a58a86448c9f144809f044709ef445c9f340689e73db09d93a7c9d034dcc6626c0bc6268caed26548c623148c323288c022d08a0225488821ec869215884623248331cd06811a0067e1a1067b19bc65d)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x28cccf0029ca310294a2d28ac98d2628543026054111a4455026808703e98866209873447911a44611244455121445111d444d018405d0164054f6a3da4f683d9cf5d3a70e9b3a68ea03a64e8a39dcddd3770dbc34d0d3334c8d113418c64318cc60319cc5e3140c3e30c8c263058bc4 else 0x53b128c50a128a4a2542250293f44fbd3ee4b052aa4a9d2a349ed3fc49f92734291152428d15147a91dc475d1d62d74b6029e515d45289f6457914d4524fc11c9d0d942b854d3c9854e13b90b113b018f01a806b2070c03205ce112068bfe1b3cb1c1b24d6d1b28b191540a381524e4e) else (if page < 12 then 0x7fca45172522848bccb8192d3b44994b2a462567e5af167d5aed6e3564d6e15b816df59015255ae550c53a94fb5b454f95b0d6c053e16ba5add6b35139450513d68059dd3eb5a0d41259e167452654965725498557549756e941b50c150e50a558e4a515074a495034a4550153bd4ed else 0x51506b814212c43e31453100ccb23668e141098d9358681370514d77099d2e153a524d291d3ea04f010550593f6489d24648a96522c2c557206493804d8d781d712044804a121d8c7622fa961f5070e13323c07e19f067d19fcbf723048c44814cba2ba8c621aad24517781e61aa1233)) else (if page < 15 then (if page < 14 then 0x3b54ed420a0827261c98644250d044d113642210ac1ac913f456914645150d342610974258454114d17d45f117e01081943e3520c47511d53b5ce9356dce0b5654d66495d23e621d87c61dd87561d187061b986d61ad86a61a586661958646185860617d858615d85661500dd00ec413 else 0x518c0952dc41dc538541d4b893e53864e1a0918e9e04e1348012090c1a7804505110510cf526c1fcd2bb4c510604a395001b10d3651554a53644d9052a0e2f52a443a007897f25f801c113044a112444b00bc02e00b00202cd4a561480a1f285ca1614bc5261490522322cc8a2fd0b0d) else (if page < 16 then 0x32b426809a426f0610242091c24909802430920a3b20486f2032cb222c44bf029045623b00a8515ec24514700ca4904ae928fc25d28f82761bb43af00692444908250154c6cc02f0ebe35882722e3922e002cbfa13c4d793634c6130840be56e145d0d7c0150ec40170060b290048a10 else (if page < 17 then 0x21cc3ef61e440c32bc517145927210281fc2180a3c40f517a32343ee10a4cae346404d1af8044201c8720fe890a2fb4a0f0d1cb07012c96f3238fa1538c3b4011d13e25b891d2ef827842e8df717c0e0a3afcbfb23c524332ac04a44650461b50bef09ccdd809d0e181580a424920e0d else 0x188a291883a)))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x13402600c68092011c02300450084010001e003b007400e401c0037006c00d401a0033006400c4018002f005c00b4016002b005400a40140027004c0094012002300440084010001f003c007400e001b0032006000b8016002a0050009801200220040007800e001a003000500090010001c002167e000d else 0x26804c8098012e025804a809401260248048808f011802200438085010401f803e807c00f601e803c807800ee01d803a807400e601c8038807000dc01b4036006b00d401a4034006700cc0194032006300c40184030005f00bc017402e005b00b4016402c005700ac015402a005300a40144028004f009c) else (if page < 3 then 0x3e407b80f401e003bc07700ed01d803ac07500e901d0039c07300e501c8038c07100e101c0037c06e00db01b4036406c00d1019c033406600738073032c06500c90190031c06300c50188030c06100c1018002fc05e80bb017402d405a00a7014c029405200a301440284050009f013c027404e00728136 else 0x67c0cf019d0338066c0cd01990330065c0cb0193032406440c8018f030c06140c2018302c605500a40147028c05140a20141027a0122019c13c027604e809c8137026c01c6011c134026004bc096812c025604a809401270246048809081190230045c088010f021a041c08301050208040807f80fb01f4)) else (if page < 6 then (if page < 5 then 0x81c015c2050408080c0ff81fd03f407e40fc01f703ec07d40fa01f303e407c40f801ef03dc07b40f581ea03d207980f2001083c607880f081e003be077802541dc03b607680ec81d803a007240e401c7038a06fc0df01bd037806ec0dc81b6036a06c40d801ae0356069c0d301a50348068c0d101a10340 else 0x35e13a808a806509c8138026e006b09a4134026704cc0994132000584c60988013426104c0097c12f00db84ba097012d025904b0095c12b025501d10950129825201a70940078c101824703b606e424e049609281240044848e0136122801c8488031e00a4025827d090c11302230444085c10682090410) else (if page < 7 then 0x2e6041408587da0fb01f5816487d40fa41f403e707cc0f941f203e307c40f841f003df07bc0f741ee03da07a80f4c1e903c0077e0ed01d903b1016b0e541b7836006be008a1a3833d06560c9c18102ed05d80afc15f029e05380a6c14d029405260a4001d4115850c09e8002427904ee09d806c407e81bb else 0x114c229045108a0113c227044d0898112c22504490890111c22304450888110c2210441088010fc21f043d087810ec21d0439087010dc21b0435086810cc2190431086010bc217042d085810ac05a44290850109c2130424083210582098008880a1010009c40007fe0ff01fc83f8000f0fdc1fb03f307e4))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x150429f053d0a7814e829c85380a6e14d829a85340a6614c829885300a5e14b8296852c0a5614a829485280a4e149829285240a46148829085200a3e147828e851c0a36146828c85180a2a144c28905110a20143c287050d0a18142c28505080a0e141827d84f109dc13b427604b5091411a422b045508a8 else 0x16b82d605a90b50169c2d205a30b4416842d005990b1e16302c385830b0416042bd05790af015dc2bb05750ae815cc2b905710ae015bc2b7056d0ad815ac008c0808ad2158c2b105610ac0157c2af055d0ab8156c2ad05580aae15582aa81248aa815482a8054f0a9c15342a6054b0a9415242a405440a86) else (if page < 11 then 0x1b0836080418d761ae435c06b70d6c1ad435a06b30d641ac035786ae0d5a1ab035586a90d501a9c35306a40d401a7c34f068c005101aa33e867c0cf200ba32b06550c9e192c32486380c52003a306060b0c0e18082ff05f90bee17d42fa05f00bde177803a45d10b94171c2e305c50b7816d82da85b40b66 else 0x1ca039387260e4a1c44388070f0e181c2438407070e0c1c1438207030e041c0438006ff0dfc1bf437e06fb0df41be437c06f60dea1bcc37906ee0dda1bb037586ea0dd21ba037386e60dca1b9037186e20dc21b8036f86de0dba1b7036d86d40d9e1b3836686cc0d961b2801e46c900431b1836286c40d86)) else (if page < 14 then (if page < 13 then 0x23a447408e611bc232046208c2118222f8449087710b82128421083d107620a441408271038206c40d08191030205c40b081410222040407880e101a20284048808100c201440208031004200440007ff0ffa1ff03fd87fa0fe81fcc3f907f10fe01fbc3f407d20f561e783c8078f0f021de83b187620e7a else 0x25444a8094f129c00764a389451286250449f893d127824ec49d0939127024dc49b0935126824cc4990931126024bc497092d125824a84948928124e24984920920123e247848e091b1234246448b89111218242c4850907120c240c48100008005000e47f006391f223e047a08f311e423c047788ed11d6) else (if page < 15 then 0x287c50f0a1d1438286c50d0a191430285c50b0a151428284c5090a10141e28385068a0c141628285040a0713f827d84fa89f4136e266c4c6898c131626284c48988130e26184c28984130626084c0898012fe25f84be897c12f625e84bc897812ee25d84ba897412e625c84b8897012de25b84b1896012a4 else (if page < 16 then 0x2ab054d8a8f151c29ec53d0a7914f029945320a6314c429845300a5e14b2296052b8a5614aa29505298a5214a229405278a4e149a29305258a4a149200e25238a46148a290c5210a41148028fc51f0a3d1476002e51d0a38146e28d851a8a34146628c85188a2d145628a05138a26144a28905118a211440 else 0x2e3c5c70b8c17002df85b88b6016be2d785ae8b5616a82d285a48b48168e2d185a28b3f167c2cf459e0b3b16742ce459c0b37166c2cd459a0b3316642cc45978b2e165a2cb05958b2a16522c8858e8b1c16362c6858c8b16005b2c4400c40f7961e2c385868b0b16142c1c5818aea15ce2b90028cac9155a))))) else (if page < 26 then (if page < 21 then (if page < 19 then (if page < 18 then 0x32b0018cca3193c327464d0c911920323c6470c8d1918322c6450c89190e32146420c6218c2317c62e0c53187630846100c1f066b30146020c03180430046000bff17fc01b25fd0bf7001f2fd85fa8bf417e42fc45f80bef17dc2fb45f60bea02b12f945f20be317c42f5c06d40d9978204c209fcbaa1738 else 0x35b46b58d6a1ad0359c6b30d651ac8358c6b10d601abe35786ae8d5c1ab435546aa0d511aa0350069b0d1f19ea33d06798cf219e033bc6770ced19d833ac6750ce819ce33986728ce419c6338466a8cd4199433246640cc7198c331400dc01a997c32ec65d0cb8196a32d06598cb2196232c0004c001995a) else (if page < 20 then 0x38f471c0e371c6c38d471a0e331c6438c47180e2f1c48388c70d8e1a1c28384c7090e111c1e38347060e0b1c1238207038e051c08380c7008dfc1bf637606dc8db81b6836a46d38da61b4836846d00d9f1b3c36746cd0d981b2e364c6c90d911b20363c6c70d8d01df36306c40d801af235e06bb8d761ae4 else 0x3bb47760eeb1dd43ba47740ee71dc63b8876d0ed91dae3b5876a8ed41da43b447680ecf1d9c3b307658ec61d8a3b107618ec21d823b0075f8ebe1d7a3adc7588ea61d3c3a507498e781cd2399c7330e651cc8398c7310e5a1cb2396072b0e531ca239407270e4b1c94391c7230e451c88390c7210e411c7c)) else (if page < 23 then (if page < 22 then 0x3f487e80fcf1f883f0c7e10fc11f803efc7d80faf1f5c3eb47d60fab1f543ea47d40f9f1f263e3c7c70f8d1f183e287c40f831f0003ea7a88f501e9e3d387a68f4c1e783cec79d0f391e703cb07958f2a1e523ca07930f251e483c8c7880f0b1e143c247840f071e0c3c147818ef31de43bc47780eef1ddc else 0x42b885690ac215642a885390a52148428c85110a12140427884e909b2134426484c1097212c4254849909221224240847908e211a4230845908a2112422083c907820ee41d883a907420da418082f905e20ba4148828904620844104820103f207c40f481d903a006f05ba80a101220203ff47fe0ffb1fda) else (if page < 24 then 0x45488a89150229e45348a6114a229245208a39146228a45108a19141228044fc89f1136226a44d0898912c225644a88949128224e4498892815181614428884910021fe43f887e90f621ea43d087510e921d0439c86f10db21b2435c86b10d521a8434c86810c82186430886090ba217242d885990b12160 else (if page < 25 then 0x475c8eb11d523a8474c8e891d0239e47388e691c9239047188e211bf237c46f48de11bb236e46b48d391a6234a467c8cf119d232246408c7918900eb46208c39186230646088c0117f22fc45f48be117b22f445e08bb802ca2e2028a8b6916c22d645a88b0916022bc45748ad915a22b245608ab115522a6 else 0x49149221243025b49089209240026f48f891e1236246a48d0013d233246448c4918122f245c48b4916122b245448a49141227003d48980b952252448488c91112212440487c90f121d2438486c0af5215241e48309029204005f480c9011201240047f08fb91f323e447b48f511e823ce47948f211e323b8)))) else (if page < 30 then (if page < 28 then (if page < 27 then 0x4a9c95192a225424a8094f929e253a4a7094d929425264a489489290251e4a38946928c25164a289449288250e4a14941017ca4fc49f493d927824e849cc938927024de49b8936926c24d649a8934926824ce4998932926324c44984930005ca4b0495c92a9254249c4934926124b00ed49289249247248c else 0x4d3c9a5007fa69200369a4134126744ce499b933126604cb89959327264a4c8898f131d26364c6898c9318262e4c5898a9314003f4bd897a92eb00334b8c97112e125c04b7896e92dc25b64b6896c92d825ae4b5896a92ce258e4b1896292c425864b0495d92ba25724ae095b12b525644ab895692ac2554) else (if page < 29 then 0x4ff89fe93fc27f64fe89fc93f827ee4fd802f53f527e84fcc9f913f127e04fbc9f713ed27d84fac9f513e927d04f9c9f313e527b04f5c9eb13d3279e039a9e513c927904f0c9df13bc27724edc9da93b427664ec89d893b0275e4eb89d693ac00fb4e089c0137e26fa4df09bd937a26f24de09aa135126a0 else 0x5198a32946428c65188a30945c28ae5154a2a145328a45144a28144f289c50d4a1a1432286250c0a17942e285a50b0a15942a285250a0a12142228425080a0e941c28365068a0c9418282e5058a0a941428265048a089410281e5038a06940c28165028a049408280e5018a02940428065008a00940027fe)) else (if page < 32 then (if page < 31 then 0x540ca80950029fa53f0a7d94fa29f253e0a7b94f629ea53d0a7994f229e253c0a7794ee29da53b0a7594ea29d253a0a7394e629ca5390a7194e229c25380a6514c9297c52eca5d14b4295e52a8a5494a8294e5298a5294a4293c5264a4c1497292c5254a48948e291a5230a45948a28d651a8a34946828ce else 0x5744ae815ce2b925720ae295c12b7656e8adc15b72b6a56bcad695ac2b5656a4ad415a72b4c5694ad095a02b30565caca95942b265648ac8158e2afa55dcaaf155d00695570aab15552aa8554caa915512a960032a9a95342a6654bca9615282a4e5498a9295242a1e5438a86950c2a165428a8495082a0e) else (if page < 33 then 0x5b00b5f96bd2d785aecb5d16b92d6e5ad8b5a16b32d4e5a6cb4c16962d285a20b4296832d045a00b3f967d2cf859ecb3d16782cee59d4b3a16612cac5948b2196422c825900b1f963e2c7a58c8b17161f2c365868b0c96182c2e5858b0a96142c0a5810b0196022c025800aff95ed2bd65780aef95de2ba4 else (if page < 34 then 0x616cc2d005fb0b26160c2b985500af614cc29185130a0613cc27184d3098612cc2518493090611cc2318453088610cc211841308060fcc1f183d307860ecc1d1839307060dcc1b1835306860ccc191831306060bcc17182d305860acc1518293050609cc1316e32dc25b80b6f96d12da05b38b6616c32d84 else 0x6220c4398853108620cc40988030fe61f8c3e187b30f461e4c3b987630ea61d0c39187130e061bcc37186d30d861acc35186930d0619cc33186530c8618cc31186130c0617cc2f185d30b8))))))
  (v >>> (15*(i%64))) &&& 32767
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x22a08a822a02c622a018a02803df16208a805e07dc038817c11f88a8194029f104061104f88a822a02a419c816e05248a8036819b0b108a81b906640dec14d123848d1b8040e22a08a822a014a07288a8097812511602971bec7d30f4c8a812081cd071000005c41860d2c34c120434d else 0x1bf41811c308a822a08a822a08a822a0684188028a0284081036c8a822a08a822a045b22a02a322a08a822a08a822a08a80d248a822a08a821f473622a068d22a08a822a08a821e08a822a08a822a08a810088a822a08a8053c8a822a011e22a00e322a08a822a015122a08a80af48a8) else (if page < 3 then 0x22a08a822a08a822a08a806fc8a822a08a806801d622a08a822a05e022a08a822a08a822a08a822a08a822a08a822a08a822a060f22a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a017d22a08a822a08a806f48a822a01be22a025d else 0x22a08a822a08a822a056322a08a810348a822a08a822a08a805688a813208a8055c8a822a08a822a016022a071f22a08a822a08a822a08a822a08a8060015605a4446111418205fc8a822a08a805708a822a08a822a08a822a08a822a08a822a08a8052c03d22a08a822a08a822a08a8)) else (if page < 6 then (if page < 5 then 0x110814822a08a822a08a822a08a819e08a822a08a822a08a822a044322a08a819f08a822a08a822a08a822a08a822a024d05608a822a08a822a08a822a08a822a08a822a08a822a08a806248a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a805648a8 else 0x22a08a822a06a522a08a822a08a822a08a822a08a822a066222a08a822a058722a08a822a08a822a08a822a08a822a01b922a08a822a08a822a065622a08a822a08a822a044c22a08a822a08a822a08a817848a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a8) else (if page < 7 then 0x22a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a8 else (if page < 8 then 0x22a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a8 else 0x22a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a8)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x22a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a8 else 0x22a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a8) else (if page < 12 then 0x22a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a8 else 0x22a08a822a08a822a08a822a08a822a08a811908a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a8)) else (if page < 15 then (if page < 14 then 0x22a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a8 else 0x22a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a8) else (if page < 16 then 0x22a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a8 else (if page < 17 then 0x22a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a822a08a8 else 0x22a08a822a08a8)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0x129088ca015003801800a404c0240044a015006801c00c00520260124a015006801800a404c0240044a015006801c00c00520240046701b80bc04fb80bc04e007ce037014809f380bc052027dc05e029013c201d00c8046100f80640231f08cc7c2231e04f00f804001f00d005801d1e04f017807c02000f805801d0807c03600f8e027007802000e806802800c8e02700b803c01000740340148e02700b803c010007402800cba02100e8056d80ec03e01bec03e01b005db01d807403719088c60130038010006402c01400446013005801c008003201600a46013005801c006402c01400446013005801c00800320160045900c80540136404201900aee01f00c805e2009002800c002200e00600222009002800c004001100700322009002800c004001100700222009002800c0040011006002288084022009a201100680268804401e009a20110078036780bc03e00fbc03e00f003de01f007802e780bc02200f9e01f008803ef00f804401f7804401e007bc02200f005c201d00880361808c02600b003800d0050012d00e804401b6804401a005e804401a005b402200d005f402200d005c9014804401324032011004d20190088026900c802400b9008802400b24052009003d2019004801e48044012007c8044012007,0xed10ebb0e570df30d8f0d2b0cfd0cd00ca20c740c470c1a0bed0bd70bc10b5d0af90acc0a680a0409a009720944091708e908d3086f080b07a70743071506e706ba065605f2058e052a04fc04ce04a004720444041703ea03bc038e03610334030702da02760249021c01f001c301970169013b010e00e100b50087005a002c0000) else (0x7902c815c033640ae04900cf902c815c093510a5d4428b5006801800a204e0260120021c40a2049008f1028813c023c40a204f024d380dc05e028013c09404600771034814409364092045004e902c812408b44092045004d9024811c08b9c09e049023e2812408a005c5032812408b8a0550248117f80fc06e02ffc06e02f00fff01f80ec05ff80ec05e01ffc07603700ffe03b01b80beec0f603b00ddd81ec07602bbb01d80ac0377603d01d806e6e12f9b84466c07601f00e006e032013005a6c0b603b00f8070037019009a6c0b603b00f8070037019005adc0ee03700bdb81dc06e027b701b809c02f2f096cbc2532f08fcbc23b2f08ccbc2232e05700f806002f015009801d2e05701b807c03001780a801d2e05701b807c030017809801dbc05e027007ef01780ac01f2d094cb423f2d08ecb42332d088cb015803c01800b40540240064b015806c01e00c005a02a0124b015806c01e00c005a02a0064b015806c01e00c005a0240066b01d80bc057d80bc05600bd602f01680aef01680ac017d80bc05a02b94847e52119,0xc730c450c170be90bd30bbd0b590b2b0afd0acf0a6b0a3d0a0f09e109b309850957092808f908ca089c086f0841081407e707ba078b075c072d06fe06e806d2066e060a05a6057705480519050304ed04d704c104ab0495043103cd0369033b030d02f702e102cb02b5029f023b01d70173010f00e100b400860059002c00160000)) else (if page < 3 then (0x5e42537908fde42337807c02000f207603a01a00717807c02000f207603a01600717807c02000f20740340160071e40ea06902cf903b81d40b3770aedd81ec07e03b81c80cc05601b7f03b815c06ffc0ee06701bf903b815c06fe40ee06701bf903b819c0affc0f207701bdc429f7109bdc425f71096dc42537108fdc423371088dc01e008003881b80d80680185c01e007103701b00d00500185c01e008003881b80d80500185c01e008003881b80d00500185c01e008003881b00d00500187103681a40a3c40de069028f103781b40a3c40de06d034f1037813c05ffc0e206f017f1037819c05fc40de06b017f103781ac09f0207d03881b7e81c40da02de206d03280b7e81c40da065e206d03580b7e81c40da06be206902480a7c81c40d2029f20710348127881a40ca029e20690328127c81c40d2065e206903380a7881a40ce049f2071034819ebe151af03780fc06002f81680ac04eaf03780c005f02d015809c01efe05f02b813ff817c0b604fae8516b80dc03001740b40540260073e81740aa01dac03600f006002c81580a8048f20590248067c81640aa019,0xcef0cd90cc30cad0c490be50b810b530b250b0f0aab0a7d0a4f0a2109f309c509970981096b0955093f0929091308fd08e70883081f07bb075706f306c506970669063b060d05df05b105830555052604f804ca049c046e0440041203e403b60388035a032c02fe02d002a2028c022801c401960168015200ee00c0005c002e0000) else (0x35813c09804b824810c016d705b825c10fae0b704c825f5c132097043db826412e087c10588284123a00a004882381180880086802c012208e04602200215c09e048023c1140860076702b813c08f045021801dba0cd04e82373415a09d046e682b411a085cd04e823410b9a0ad04882373413a091046e6824411a085cd04e82341179a091046822fa41920a9044ec8324132089c80540240112086042002324152099044e482a4122089c9054822410b920990448216a4132089042e4824411208599048822410b920a9044821f24122089043d4824411208799048822410f880a404a02301100850024081f40f20718103f81e40e30207f03e81c6fe12fbf84b6fe11dbf03f810007f03d01d80dc03ebf03f810007f03b01b80bc03ebe85e6fa171be84defa12fbe84b6fa129be847efa119be8446f80fc04001f40f407403600f2f80fc04001f40f407402e00f2f80fc04001f40f406c02e00f2f80fc04001f40e806c02e00f2f615dfe07b02d80eff81ec0d603bfa07b02d80efe81ec0d603bfe07d03d80eef2171bc84bef212d,0xc7a0c240bf50bc60b970b680b390ae30a8d0a3709e109b209830954092508f608c708980869083a080b07dc07860757072806f906ca069b066c063d060e05df05b00581052b04fc04cd049e04880472045c03f80394037e03680352033c0326031002fa02e402ce026a020601a2013e012800fa00cc009e00700042002c00160000))) else (if page < 6 then (if page < 5 then (0xcd064831408b9a0c906282179419a0c9062ea83341920c5c105f02f01700b00500102000c105f02f01700b00204001820be05e02e01400408083041620a180830417a0a1be05e02ec1640aa04d00ebe817c0bc05d82c813403afb05d826c077f60bb05580eeec15609b01dfb02f81700b7059029812d7c0b805b82c814c09601b7b02f81700b7059029806dec0be05c02dc16409601b7b82dc14e037b7053825c06fe00b105702b01500900187803001620ae0560240061e00c005882b81500900186082c4152091c105882b4123820b105682a6f01600ad055029011802cec05e02c015a0aa05200b3b01780b005682a811802cec05e02b41540a404600b3b01780b0056829011802ceb05d82b4157760ad055822fa01700b00548298148028e805c02a414c0a404400a3a01700b00548298110028e805c02c01520a404400a3a41620a9052d882a414a089b1054829c113620a905382979815c0a8053828810c026e705b829c10fce0b7054829edc1520a7043f0028413c09c04c0240041c00c00508278130090010608284132091c10508274123820a104e82668413a099048de028013a09a04a0230039b80bc050027413409400e6e02f014009d04d0230039b80bc04e826812808c00e6e02f014009d04a0230039ba0a104e82576c17609d04ddd827413608bd805c028013209604a00636017009904b0250110018d805c028013209404400636414209904ad0826412e089,0x10a41075104610170fe80f920f3b0ee40eb40e840e2e0dd80da90d7a0d4b0cf50c9f0c490bf30bc40b950b3f0ae90a930a640a350a0609b0095a090408ae0858082907fa07a4074e06f806a206730644061505e6059005610532050304ad0457042803f903ca039b034502ef0299024301ed01be018f0160010a00b4005e002f0000) else (0x7f83dc1ce0d7f907b835c16ff20f707382dfe41ee0e706bff83e41ee0b7ff07c83dc1cff80f807a83c81c80d403a7803bc1d40e606702b80ddf80f007683a81c80ac0367e83b419a0aded072833415bfa0ed0728337f41da0eb066fc03c01d20e607203200d1f20e906482a7a41ca0c9054fc83a41ca0a9f90748394193d20e706482a7e41d20e7054fc83a41ce0c9f607703a01ce0c6053019bd01d80e80728310148064fd06e833413bba0d50668277f41ba0d5066ee836c19a09dfd06e836c19bf40de06e036c19409a02d7c03801b20d606a03200b1f20d90648267641aa0c904cfc83641ae099f906c835c193a20cd06482474419e0cd048e8833c19a0c9ff077837c19fdc0de068033c1940c60477703781a00cf065031809dbc0d0067832818c08e02777034019e0ca063023809ddc0de068033c19408e0277703781a00cf063023809db80d0066832818808c02676034019a0ca0620230099d80dc068033419408c0267603701a00cd0620230099da0dd0668317741a20cd062ee83341960c5cf066832c117d60cf066832f601a00c90630310110048e8068032418c0c40440123a01b00d00648310110048e7067831c10fae0cf063821f9c1ae0cf063e7832418e087e7067832418fae0cf064831f3418a085022ea833418a045,0xef30ec40e950e660e370e080dd90d830d2d0cd70ca80c790c4a0c1b0bc50b960b670b380b090ada0aab0a7c0a2609d009a109720943091408e5088f0839080a07db07ac077d074e071f06f006c1066b061505bf0569051304bd0467041103bb03650336030702d802a9027a022401ce01780149011a00eb00bc008d005e002f0000)) else (if page < 7 then (0x3c40e3de06fed036f581afa40d3ce067e5032ef817f740bbb2059d502ae881473409b9604bad016d580aea40534e027a5012d1808e840433a01d9b00dcc80665c02f2a01593009c880463c01f1a00d89004c3801e1400b0107f03f01f00f00700202020fc07c03c01c00c00404041fa0f9060c041fe0f9060c041fe0fd060c041fe0fd07cc001fe0fa07b03b817c07e8003fc1f40f606f02f80fd0007f83e81dc0de05f01fa000ff07b03b81bc0be03f7f83e81ec0ee06f02f80fd0007e83e81d80dc05e01f3f41f40f4076037017807c8003f41e80ec06e02f00f9fe0fb06d82effc1f60eb05dfe83ec1b60bbfd07d83ac177fe0fd07d82effc1fa0fb06dff83f41f60eb8003e41ec0f407402e00f10007c83d81e80d805c01e3e41ec0f407403601700788003e41ec0e806c02e00f10007c83d01d00d805c01e2020f907a8366020f907a83a6020ff07c83dffc1ee0d705bff83dc1ce0b7,0xac20aad0a980a830a6e0a590a440a2f0a1a0a0509f009db09c609b1099c09870972095d09480933091e090908f408df08ca08b508a0088b08760861084c08370822080d07b6075f072f06ff06cf069f064805f1059a054304ed0496044003e903ba038b035c032d02fe02cf02a0024901f2019c014500ee00be008e005e002f0000) else (if page < 8 then (0x1c00c004c0180080018e005d02600c003a00c7002d813006001b00638015c09803000b8031c00ac04c0180058018e005402600c002800c70028c13006000c7002600c002300c70027813006000f0063f81c009303f0183f81c007e030004ff01c009303e0183f01c007c030004fe01c009303c0183e01c0078030004f801260730307983800c0013e0067024c0c004ee0067018009c013e0064024c0c0048e00640180090013e0060024c0c0040e00600180080013e005b024c0c0036e0057024c0c002ee0057018005c013e0056024c0c002ce00560180058013e00540180050013e00498180047c00a3030004f8013c093030007b8013c06000f004f8013009303000638013006000c004ff81c009003f0180021f80e004801f00c0010f807002400f00600087983801200600087002400e60600087003381200600270043801900900300120021c00c00480180080010e005d02400c003a0087002d812006001b00438015c09003000b8021c00ac0480180058010e005402400c002800870028c1200600087002400c002300870027812006000f0043801300900300060021c00930480180021c0090030004c021c506271408901040ff81fff40fbf607bf903cfb81dfd40ebe6073,0xe4d0e040dbb0d720d290ce00c970c5b0c1f0bd60b9a0b5e0b220ae60aaa0a6e0a3f0a1009d40998095c092008e408a8086c083007f407b8077c0740071106e206a6066a062e05f205a90560051704db049f0456040d03c4037b033202e902a00257021b01df0196014d011100d500bf00a90093007e00690054003f002a00150000) else (0x7e038015807c03000b3e01c00ac03c0180059e60e00560180059c00ac0398180059c00ce056018009c02ce006402b00c004801670030015806002000b3801740ac03000e8059c00b6056018006c02ce005702b00c002e0167f038015007e03000a3f01c00a803e0180051f00e005401e00c0028f307002a00c0028e005401cc0c0028e006702a00c004e01470032015006002400a3801800a80300100051c00ae054018005c028e005602a00c002c0147f038014607e0307f03800fc060011fe038014607c0307e03800f8060011fc03801460780307c03800f0060011f0028c0e6060f30700180047c00ce051818009dc00ce0300138047c00c80518180091c00c80300120047c00c00518180081c00c00300100047c00b6051818006dc00ae051818005dc00ae03000b8047c00ac0518180059c00ac03000b0047c00a80518180051c00a803000a0047fc0e004f01f80c001efc07002780f806000f7c038013c078030007bcc1c009e030007b8013c073030007b8019c09e030013803dc00c804f018009001ee006002780c004000f7002e813c06001d007b8016c09e03000d803dc00ae04f018005c01ee005602780c002c00f7002a013c060014007b8014609e030007b8013c060011807b8013c09c0300078039fc0e004c01f80c0018fc07002600f806000c7c03801300780300063cc1c009803000638013007303000638019c0980300138031c00c804c0180090018,0x1093104a10010fc50f890f400ef70eae0e650e1c0dd30d8a0d410cf80cbc0c800c370bee0ba50b5c0b130ad70a9b0a5f0a2309e709ab097c094d091108d50899085d082107e507a9076d073106f506b9067d064105f805af0566052a04ee04a5045c041303ca0381033802ef02a6026a022e01e5019c0153010a00ce009200490000))))) else (if page < 13 then (if page < 11 then (if page < 10 then (0x39012f6037019e50128017280b404b6809400b94052025b40520259c0472808ea806402b900a8017a01900aec0275009c500a80162802400b6007e8072de2c703d30685fe07e03800fc07c0307f03e01c007e03c0183f01f00e003e01e00c1fc0f307001f80c1fc0e003f01cc0c1f80f307001f00c1f80e003e01cc0c1f00f307001e00c1f00e003c01cc0c1fc0e006701f80c004efc07003380f80600277c038019c078030013b8019c073030013bf81c00c803f0180091f80e006401f00c0048f807003200f00600247003200e60600247003381900600270123f81c00c003f0180081f80e006001f00c0040f807003000f00600207983801800600207003000e60600207003381800600270103801900c00300120081f80e005d01f00c003af807002e80f006001d70032017406002400ebf81c00b603f018006df80e005b01f00c0036f807002d80f006001b70032016c06002400db801800b6030010006dfc0e005701f80c002efc07002b80f80600177c038015c07803000bbcc1c00ae03000bb8015c07303000bb8019c0ae030013805dc00c8057018009002ee006002b80c00400177002e815c06001d00bb8016c0ae03000d805dfc0e005601f80c002c,0xe0a0df70dd70db60d950d750d540d340d210d0e0ced0cce0caf0c9d0c8b0c6a0c490c380c200c080bf00ba70b5e0b150ad90a9d0a610a2509e909ad0964091b08d20896084d080407bb077f073606ed06a4065b061f05e3059a0551050804bf0476042d03e4039b0352030902c00277022e01f201b6016d012400db009200490000) else (0x52828f5412a085d504e82567412a0859904a821674132095b3049cd824e5c1272a093a704b821e9c11208797044821e3c112087a504482168c1271608587042fd03a8157e81d40cbe40ea055f2075032fd03c81d7d81cfb81cfa81cf5812c057ec0d602bd2067013f7034819f681a40cbac047ac0cfac0cb9c0cbec0b604bbe05b00dfb02e816ef81640af5408a015ba055022d902a8056d804ed815ea804e940ca02d013809804b0055100c8054026012008a004a203100a804c0240114009f407a01dfa03d016fa02d00efd01e80efd01d8077d01d80b7c80e4033e4072029e4052019f203901bf203700cf2037014f500af5012ca015ea03d,0x7cf07ba0798077607540732071006fb06e606d106bc069a067806560634061205fd05e805d305b205910570054f052e051a050604f204d104b0048f046e044d04390425041103fd03dc03bb039a0379035803370316030202ee02da0283022c01d501b40193017301520132011200f100d000b0008f006f004f003b002700140000)) else (if page < 12 then (0x25803c01800b40540240064b80dc03e01800bc054026e006082c414206001600a003c0188003f41e80dc06682f015a07c8003f41e80ec06e02ec0f97004001c40d806802800c3e41b20c90600180080018a9050026412c094048d102481140860424bc1f80ac04001f40f406c01e00c005a02afc07803a81c80bc05802b41540a40367e83d41abfa0f5072fc83d41abf20f5072fe83e41ebe60b3fb079fb83cfd41e7da0eb065f4839c14fea0ed072f4839414be40ea0730390145e60a3f3075f3828fcc1cfd60e7e5051f98397ac1cbce0e5d7063825f7c1ae097d906b825f7c1b20d7f506c8357c81b40d606a024b6c1afaa093db06aeb8357f417a09dbd0568277f41820bdc105e82770417a0adbd05d82770417a0bbf405e02e01640a404a7a8257d414b4a095bb05b82cf9414a085e50568296b414a085e50548296a414a085ad0548296ac1474e0a3,0xa5a0a0309ac093c08d80881082a07d4078b074f06c406470625060305e105bf059d05880573055e05490527050504e304c104850470045b04460431041c040703f203dd03c803a6038403620340031e02e202cd02b802a3028e026c024a0228020601e401c201a001570142012d011800f600d400b20090006e004c002a00150000) else (0x6e030413a09a04cc7813c05e01f00dc04001f00d00663009802480e004001900b0053cc17c0b805b828013a099043f98320091f80f307002f014009d04d0267cc1c00c804f02000fa07102400f8060020008dc01e008003881b00d004f0185e01f008003c81d80e206501c5f810007f03e81b80bc03e01dde02380f806e02000f807903b01c80c005a02b00f007002000e8068028012bc03e010007903a017c0ae038f807983801b20c88c015409203800c805801128032812407002901300233c16e04f02280de5c06e01f00bc04600eb805802a414c0a40447f83c81de0e4067828bfc1fa0ee06f030417c0bb03f4b80e206701f00ec06002f016809bfc1e40df06a033c1252808c02dc15006801c00dc06002901000640111801c00dc04001900a004400ff80f807a8390127b80bc05002741270007e83d01d60bb05681f2000ff07d039c17c0b805b824c0fd0007f83f41ca0cd05e02ec0f9c50728336a01260288f013c07c02000f806802d7c04001f40e805b01e00ec03b00070030417c0bc05c027813809802000823009802c008003201600467830416e04f01bee02f015009304600a0039f20f607283601920b803c4001fe0f907a038016e09804981e25807103600f007602f0168092020ec06e03041760ad04e823007602c00e7603701780bb05802b413a08c01d80b0039d80c105682a411802ce28334193e80c105d82dc148094bf03f80fe076037016c09e03e01ddc0100071034013c092030017e0804401e009002c0418209803f01e00c00188083fc18209803c01800310107f830413007c0300062e008003f81f40e205001800bc05b0106082780fc078030007a020c104f01f80f806000f4001f20f607a0324170078b802000e206e03401400610106082a00fc07c03000a2020c105701f80f80600176c030417009d04c82200310007f83e81e40ee06a033c17c0b704901fb801b00c005c027813209604802200400188e00f004001d00d0050019820b804e826412c08800c4001fa0fa07a03b017607c,0x173b16ff168e162a15c715a5154214ab144713e3137f128c122811ec1195113e110210b8106f10260fc30f520f090e710e0d0dd10d950d3e0ccd0c690c460c240bcd0b690ade0a870a4b09f5099f092e08ca083f07b5076c07490700068f062b05ef0598054104ea0479042203cb0374031d02c6026f0219018e010400ad00570000))) else (if page < 15 then (if page < 14 then (0x65e31a8300081970c660c00205d22d3828813c02200f5d02d2828813c02200f5d02d38288045738b4a0a201171637583901c006403070436c83801b406002d70436d83800c1c08dda0e00306da35783581a805602a6ea36083580ad698afa09800c72e38183981c806603272c38b83980cdcb8e0a0e403272c38183900c9ba8d820da02d6da35883500a9b60d5e0d402a6c234c83500a95f8aaa09200957c2a98248025d58e5a0ea03574038b83a80d5cbc1d406aaa808a042002800954811400ad0c65b0640123b583e00f1da8e820f203975707901cb8a0ce02071409c040e202eb8803ae202db88036ed60fe03f76b07e01f3ab1cbf751b0f601a67581a27571a1f44197f43197742196f2f18df2e18d72d18cf1b17ef1a17e71917defd174efc1746fb173ed315fed215f6d115eebd154ea9021800d55010c0840030013f010007d03d01d00e206e02800f005a011,0xa830a510a1f09d309870955092308d7088b0859082707db07a90777072b06f906c706950663063105ff05cd059b05690537050504e004a1047c044a042503f303ce03ab03880372035c03460330030b02e602ce02b6029e0286026e0256023e0226020e01f601de01c601ae0196017e0166014e0136011e010600ee00c9008a0000) else (0x3880f906482e01600a904ccb015803c01800b4054011002c041fa0e006082b00de06001780b22009002480c00400110070033c81cc0e406682f01760b00568290145e60bc05c0290129ce0c905c02dc1520a40447903341760b805b82c015a0a90510264125e40cd05f02ec1700b005682a412204001df1417604001ddc02c015c0a90520240100071027812408a03e01800bc0400110077903801900c005f02e817009e0300103c819a0c805d02e015a0a8050027813a0990490240030008d006682a41440a0049024411c08ce086af2aa04781c00d404f02100c005e02a00f807602000f8038009c10d5e0e006a01800be054027807ee016e0a9050027413208700c554088024010805002480c005a02000880380092805401a00600290130023ab1c0c1c8071037819009f7106802b01500a004882380d003c01c00c005a02a01480433c144092048823c109760a004e825012208b00e79836017c0b805b8264128087f305f02f01700b70548264115c406782ec09fb80cd05e0274134085f306282b01500a5bc04601f00b704c02000f206802c00e006e02000cf9838017c0b804f02600c0036f306c03041700b604f0274133fe0f907983801820be04f5e01f008003c81d80e804901c5e01f008003e81e40e205802480e2000ff079838017c09ee2830017603be006f83681ac0ce04f7203501980c805a02b0150044012e406a033019004401200500180095f03901a80cc0640115740e406a0330190045c80b405602a008802400a0030012be07202d01580a8012ac81c80b405602a004aa207202d01580a8012ae81c80b405602a004abe022009002800c004ae808802400a0030012a2022009002800c00486808802400a00300125e0ea03d01b80d806b02500aae20e603b01b80d0067023009b900e806c034019408803c01c00c8048014bc83900e806c03401940880249683900e806c03401940880249483900e806c0340194088024be81d007803801900900292d03a00f007003201200523e07401e00e006402400a4640e803c01c00c8048014c6c5f905700bb1a17dc15c02ebf05cf05600b2fc173c150028,0x1866180f17ab173a16d61659161d15c7153d14b3148313ab132e12701200112510b2104f0fb50f5e0f050e460dfd0da70d440ce10cb10c680c2c0b870b240ac10a6b0a070996094c091c08d3086407f507ab076106f206a8065e061405ca0580053604ec04a2043e03da035002ec0288022401cd0176011f00c80096006400320000)) else (if page < 16 then (0x8003e81e80e807103701b00d003c0185702a00d003e01d80e006002f01680a404c00eae03e81c407c03c01d80c005e02d014809801dd58e060e405702000e206e032013c09203e01d80c005e02900744012007d03901c40da0690330190098030016008804001c00880380152e07e02ec15c0a804001f80fa07403901c40d0066030017c0ac03e01d80e005e02901300880240110077c02dc15c0a804001e40e807203880ec06e02f014808803e017009003a3c0f805b82b815009e04001e40e807203880ec06e02f014808804001f00d004801d1e07c02ec16e0ae04f02000f2074034017807603801b80c005e026010007c01d1f07c02b815008003c81c80e203e01d80dc05e029011004802200e8f82dc15c0a803901c40d006601f00ec07003701780a404402000c804801d5007d03881a007603801780b40520269783f015808003e81d00d803c01800b405402100efe02000fa07a03a01b007c03c01d80a8035c80d40660168094044012005001a020e006403040fc07103481800532c03e81c407803b01780b4053fa0cd06082f015a0aa04880b2f012807c02a010007903b01c4070030014809be010007903b01d00d003e01c00dc06402600b7102000c105f02e0122040e507003341820bc05402440c002c0147101fe0f2072037819e0cd06082f81700a204f024812208e027005a200900278124060029010004401d5007403400f007003201800a404c02400a72035019805202501100480140068003fc1f20f206782f81760b805b828813209203f4001c00cf06682f81780bb05b82a00fc07c03000a3e015008003c81d80ca03801800a404d5c07a01f00f007603001780a804c01a0075402000fa07a038819407803801800a404d2e05701c40d603e01d80c005e00ef406e01f00f007603001780a804c01a80038019e0cd05f02f01760b704801f80f80600084001fe0f2077033c17c0b704901f80fa07b0390158076022009002800c0048003fc1fa0f2077033c19a0be05e02ec16e09203f4001fe0f2072035019e0be05b828812407e9683f017609e04001f40e806c01f00f007602000f805801df00ac04c02000fa07903881b009203c01c00c005a02a010006402d7807c02000fa0790388124070019bc82b010007203881b00c004e02600f006002f01680a8044012008002800d820be05d82e01520a00488103d81ce0be05c02dc1640a901b4b81780b805802b815a0a9046022007c03001780b001dc00cd06002f81760b805482440c004001d80b2000fd07d03e419a0bb03e4001c80e206e03501980c004e02600f006002d015008802401000500180097c09602000fa07a03880f007602f016c041c00c103f01f00c0013bc02000fa07902f815c06ff40f407903b01c40d805801e00e2000e0067833417c0bc05d82dc15c07e03e018005d7807c038015c08003b01d00d006001c00ba580ac03901c40de03c01800bc05a02a011004802200a0034001fe0fd07a03341780bbe204001f20f607903a817c0b805482981440a104cdc02a00f004001c40dc06c03001380980300084b015807203881bc07803001780b4054022009002800c0048003e81f20e006782f816e09003f01800217007802000e4071028012406002f016808802400a0030013901c40da066016808802400a0030013c015808003c81c40d806502800f006002d0154b80e407103200f807603001780b404c022009002800c004f805602000f2076038819407803801800b4054024,0x27842707267025d9250b242522d721f220e51fe51f0c1e191d9c1cf71c6d1bfe1b8d1b291ac61a2e1997194018c317ea177916ef168015db153614b9142f13a5133412b812131120107b0ff00f310e590de80cf50c920c2f0b7d0ae60a8f099d091f08c808710802075d06d2061305bc0517047f03c00335027601fa016300a40000) else (if page < 17 then (0x8083901c00cd064830417c0bb05c02c015c0a104f027012008403f81c40c003000f7c03801760ae054027813808003f81c40c003b01b80c004001e00c0047761abfab1abc1f20e407003601920b805702a010007f03e81c40d006001e00ec06e03001780a4023c80e006682f81760b805802b814209e04e02100fc0710300100061c00cd06482ec1700b0057028413c09104001f40f2071030013c06002d00f0074029c00cd06482ec1700b004f024411c08003e81e40e206001800bc05a02000f00740295481097f05702a010007103701a007c03001780a404c0119782ec10007f03b01b807c03b01800b405402000e80338810107003241700b004f02640fe07d038818007803001780b403dcb0d5e0ff07b03b81c80e006d033c17c0a804001f80fa079038818007803b01b80c0052026ff077036c1a00cf066831809dfe0ee075833c19a0bb05681aa000fa07403881ac0d003c01d80c005fc80e005d827810808003e81e40e206002400ec07003001780b404001e00e80600237804001e40e807203401800b405402400e0030012e4070033417c0bb05c02c015c0a104f02701080710300124080030e5c7030b883e41c80be05c02dc16409603701a00c804f02480daaa021009e02f0078012020c104f01f80e2060027812406002f00f0067ab1c0caa80e40480210100071032013c092030016808003a0110070012020e006082dc15809e04c01c40c004901d80dc06002f010007803bc4080838019a0c105d82e01600a104f0270120071030012406002f00f7102020e006082ec15809e0388180092030017808003c01d008f0033417c0b80570278138060020007fac19a0bc05d82c015a08c0165e02500a804001fc0f2068033812408a03001480938019a0c10518180058010e705c02c01520a404400a2aa04b81ce0e006a030017c0b8057027810806e035818008003e01d00c005e00e00255307e03c81c80e006a01f00e406a03301900c00540115c02020c105402000f8071030013c092030017c041820a803e01c40d2060024f903981c80cd06082ec15a0a905157e2a983801240900300042bf0440124090042013c092030016808002400e00275638183900d40660327803901a80d20660320120050022ec074038019a0c105f02f01700ad054828813c09c049024008002c01055307903901c00d4056028812406a03301900c005401675638185c41c80ae03f81f40e206e032017807c030017803af00f804001e40ec06802c4001fe0e406a033c17c0bc05d827813809203f00eb801820be05e02e0150091030010005802800c4041fe0f2077839019e0be05e02ec0750006082f81780b80488102020ee07003781900c105f02ec15007e03e81e40e206e030013c074030016f002f81780bb05c02b813007d03c81c40c004f02480e806002f016808003ffe0f907903b81c80de06a030417c0a204901fb821abc1fe0ee07003781a80be03f01f40f207103701b00c00540280124078030e807172aa04b815c08403700f806002f01680380090007c03c81c80e006a033c17c0bb03f01e00c1c00c804801c40c0051027de00fa07903881240339a0bc05802b41540a904880b38017c0bc05d82e015c09803e81e40e206e034018009203a01b00c005e02d0075e80fc07b03901a80b403aff07903901a80cf064030417c0bb05c02c015c0a903f01f40f207103701a007c03a01800bc05a00efd07a03c81c80cd05f02f01760b805902b41560a204902100f804001dd401d80d003e01b80c8060029013009002d7f07c02a010007903b01c4070030014809a000ff07d035c17c0b805b82c815c0a8051026412807ebe02000fa07403881ac07803b,0x29c828bb27d627be269525bd24b123a5238d22e82236215d20341fd11f6e1ef11de51d401c681b9a1b4e1ab619ce18f5180f174316c6166315be156815121403134f12b7125311e3118a10e3109710280f430e8f0dce0d770cd20c3b0bbd0b660a73098108ea07e8074106a90653060905a604a704500310022b01a1011600640000) else (0x7f03c01d408003f81f40f407203881b80d604c01f00f007603701800bc05402600e804a000fa07a03881b807c03c01d80c005e02d0137c83801920b8058027812206001b80bc04e01e,0x247012e00970000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1091 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<6282 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank) i else 0x40010400000000000000000000000001a4064800000010005881844020040000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<6283 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<6283 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<6283 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<6283 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<6283 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<6283 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<6283 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<6283 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<6283 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<6283 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<6283 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<6283 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<6283 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<6283 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<6283 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<6283 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<6283 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 3, refAt (1088+i.val)<6283 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1091) : refAt i<6283 ∧ rawSeed i=rootMask (refAt i) := by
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
  · by_cases he9_13 : i<832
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
    · by_cases he13_15 : i<960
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<6283, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1091) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<6283, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1091
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x791820f81e4600b6079180fa81e46044a079181a881e4607360791813881e4608220791820981e46077e079181e081e4610e20791836981e460d160791837c81e460d220791834b81e460d3a0791835181e460d4e0791843d81e460dda079182cd81e46081e0791821381e460eda0791835a81e460d6e079183bc81e46082e079182fd81e46049a0791843e81e46070e079183c481e460856079182f081e460f4a0791832581e460bf20791818e81e460b9e0791816681e4605f6079182d881e46057e031083c4c0e1c0f13041903c4c01b40f13050903c4c145c0f13039b03c4c21ec0f1306ed03c4c109c0f13042503c4c1b040f1306af03c4c10440f1303bf03c4c061c0f13001303c4c1f0c0f13042103c4c0b0c0f13087903c4c0ddc0f13011b03c4c0c340f1302fb037241de60d6e0779835a81de608320779806a81de60a2e0779809d81de6071a077981cd81de606ae077981bf81de6084e0779821281de60d820779820981de606c60779804281de600360779812b81de603b60779821581de60c420779821481de602c20779843681de60bfa0779803a81de60cd60779804881de60c4a077980d981de6023a077980d781de6031a08348335c04bc0cd7012b041a4189606c6062581bf818960122062580ac8053a0c4306b70310c1e940c43031b0310c173c0c4302290310c0bec0f2101db80428076e06c601db806a8076e027601db81c68076e030e01db80988076e110601db80488076e017201db80d9806ba002f0357000bc2134002f041f000bc016c002f01f5000bc0894002f0271000bc166c002f040f000bc0f04002f042d000bc005c03b706b900edc0e4403b7039300edc1afc03b7028104144005e085a0017820f8005e03ea001781cd8005e04e2001782cd8005e06ae0017820c8005e084e001781e08005e0826001783b68005e0d6a0017835b8005e019e001782c88005e002e01db82158076e063201db83c98076e0b2e01db82f48076e0f6e01db82118076e027a01db80788076e005201db801c8076e082e01db81268076e05da01db84018076e064e01db8164816c200730085001cc006c007300a7001cc02ac00790017820c8005e019e0017828b8005e085a001781a88005e03ea001781cd8005e04e2001782088005e0826001781df8005e0782001784388005e0da6001783458005e0df2001783488005e0d2e0017834e8005e0d46001783538005e06ae001782128005e084e001780ed8005e082e001782fd8005e049a001780368005e0026001782108005e002e003981c3800e60f960039817b800e6058600398211800e6061a0039809e800e601e200398014800e606ee00398308800e602b600a4800bc1064002f006d000bc1424002f00cf000bc10b4002f087b000bc1bb4002f0427000bc1094002f06c1000bc104c002f0429000bc154c002f0125000bc218c002f0017001cc008c007305fd001cc0294007300cb001cc00a4007307c3001cc108c007306df001cc196c0073086503684008e024a002382848008e06fe002380ad8008e0166002380c18008e029e002383ed8008e025a002380b2820d2002f0429000bc0494002f0553000bc218c002f006d000bc1424002f042d000bc21ec002f06ed000bc109c002f0425000bc1b04002f03c1000bc104c002f037d000bc04f4002f0139000bc108c002f0835000bc1edc002f0865000bc1f1c002f05ab000bc1b44002f038504344004e06fe001380798004e024e001380088004e0eb60013803f8004e02ae0013801c8004e0076001380a38004e02920013800b8004e00260023801181886025206218096818860272073280edc145c03b7035100edc0e6c03b7037f00edc106403b7042500edc104403b703bf00edc0d8c03b7008500edc006c03b7013100edc095c03b7009100edc025c03b7015900edc008403b7042100edc06b403b7042900edc0bdc03b702c300edc0b8c061901ad8286821820043037f0010c03cc004307790010c00e40043002100d6c008c035b062103c44016e109a005b82088016e0826005b81df8016e0782005b84388016e0da6005b83458016e0df2005b83488016e0d2e005b834e8016e0d46005b83538016e10f6005b83768016e083e005b82cd8016e06ae005b820c8016e081e005b82138016e04ea005b81c78016e10ba005b82108016e0c52005b835a8016e0d6e005b835c8016e0b22005b843b8016e10fe005b81108016e07de005b82748016e0a16005b84428016e0856005b819c8016e00b601ad820b806b60fba01ad80f1806b605da01ad8404806b60b2a0242802dc18a400b706b5002dc10a400b70161002dc106400b7013b002dc1ae400b700cf002dc104400b70413002dc0efc00b703c1002dc21c400b706d3002dc1a2c00b706f9002dc1a4400b70697002dc1a7400b706a3002dc1a9c00b7087b002dc1bb400b70427002dc109400b706c1002dc1abc00b7040f002dc021400b7005b00d6c06b403b7041500edc01b403b704f300edc049403b705fd00edc02cc00f501ad815d806b6069201ad80e8806b603b601f0802dc10a400b7038d002dc103c00b70517002dc106400b70425002dc0f0400b70413002dc0efc00b70347002dc1d5400b700a7002dc108c00b700af002dc06d400b70183002dc189400b701af002dc06b400b700cd002dc043c00b7005b0335c0dbc0cd501db80e88076e06be01db83148076e0d7201db80428076e06c601db835a8076e02c201db809d8076e019e01db828b8076e0d6e01db81a28076e03b6088784368221e0bde088782fe8221e044e0887803a8221e04720887832e8221e05b6088781ad8221e0f0206e48442c04ec110b038d0442c18a4110b06b50442c1ae4110b00cf0442c145c110b041f0442c166c110b02750442c0e3c110b037f0442c109c110b04250442c1b04110b03bf0442c0d9c110b038b0442c061c110b033d0442c2204110b08830442c105c110b076f0442c078c110b04150442c1f0c110b084b0442c1b7c110b06d10442c02341109) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xa6800bc0d5c002f084d000bc107c002f005b000bc07d4002f0225000bc0d44002f039b000bc1044002f0413000bc0efc002f03c1000bc21c4002f06d3000bc1a2c002f06f9000bc1a44002f0697000bc1a74002f06a3000bc1a9c002f087b000bc1bb4002f0427000bc1094002f06c1000bc1abc002f0419000bc103c002f001703c8c04ec0f23079103eec1ae40fbb039103eec0e4c0fbb06bd03eec18a40fbb028103eec03c40fbb002903eec10840fbb00db03eec03740fbb00df03eec1b840fbb06ef03eec1b6c0fbb06a903eec1a940fbb069f03eec1a640fbb069303eec1bec0fbb068d03eec1b540fbb085503eec17ec0fbb07d103eec049c0fbb0151030841e46002e079181ab81e46109a) (ReplayFast.packedGroup 2 0x791821381e4607820791820981e46085a079183c8820260cb6080983dc810aa0fbb013d03eec03c40fbb0029001c41e46085a079181b181e4608320791821381e4607820791820981e4603760791809981e4608520791804881e460f960791805a81e4608460791809e81e460052))))
def a0 : List (Nat × Nat) := [(9,0x54024010007d03901c409203001780a404c0220100074024011), (11,0x72038019a0be05d82e015c0a104f02701080800388180080030), (16,0xb8044018209004001c80e204901800bc05a022010004802200c), (17,0x3ab1c0c25e0f807202a010007d03c81c40dc06a01b80c0052026), (28,0xae04801b80a003e01d80c005e02d010007402200e), (45,0x72038019a0be05d82e01600ae05082781380840388180080030), (214,0xe407002ec13c08404001f40f2071030012007603701800bc05a02000f0074030011), (237,0x5b82000fe07d03880f007603701800bc05a00c), (784,0x7102000fd07c83c81c80cd05f02ec1700a9051028413207c), (786,0x10007103701b00d003c01800b405400c), (821,0x1d58e060e403881b40cc02d), (956,0x38187102000e4070033417c0bb05c02c415c0a104f026412008003f81c40c003b01800b403c01d), (964,0x35784001f20e407002e016e0ae054027813209004001fc0fa07103000ec06e030014808003c01d), (968,0x100072038019e0cd05f02f01760b805b82b813c09904081f80e206001f00f006002d015007802200c), (1006,0x5702400e204f01f00ec06002f016808003a011), (1090,0x703072038019a0c905f02ec1700b004f02440fe07d038818008003801800bc03c01d)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2c90075c1b4c01d7068b0075c1be401d706910075c1a5c01d7069d0075c1a8c01d706a70075c21ec01d706ed0075c107c01d7059b0075c0d5c01d7037f0075c103c01d704270075c09d401d701cd0075c088401d701df0075c0fbc01d7050b0075c063c01d704170075c1dbc01d7058b0075c105401d702430075c092c01d7006d0075c0dec01d702ed0075c0d8401d705fd0075c10ac01d7015b0075c221401d7014f0075c052c01d700eb02104063e0eda018f835a8063e07de018f82858063e03be018f81a48063e083e018f82cd8063e04ea018f820c8063e0276018f81c68063e019e018f835b8063e0822018f82098063e077e018f81e08063e0592018f83698063e0d16018f837c8063e0d22018f834b8063e0d3a018f83518063e0d4e018f843d8063e0dda018f82af8063e0aba018f81bf8063e084a018f81b38063e06c6018f80428063e10a6018f82108063e0392018f815d8063e110a018f80f88063e0856018f81a38063e0672018f80f68063e014e018f82148063e0e9a018f80568063e036a018f80ad8063e0306018f80b08063e00b6018f80d78063e0292018f83a38063e031e01e7807a8079e020201e7807f81c9a039b035700e6c1064039b022500e6c0e6c039b085100e6c1084039b01cd00f3c105c03cf01e7013ec162c05f101cd80e6809f606a2027d820c809f60276027d835a809f6019e027d8207809f60a2e027d8042809f60036027d8435809f60856027d819c809f60852027d843e809f602c2027d82c3809f610da027d832e809f606ba05fc8099c21340267041f0099c166c026703570099c103c0267038f0099c09d402670133031e4081e0eda0207835a8081e09fa020784268081e081e0207828b8081e0822020782098081e077e020781e08081e002e020781648081e0da6020783458081e0df2020783488081e0d2e0207834e8081e0d46020783538081e10f6020783768081e083e020782cd8081e084e020782128081e0d820207820c8081e040e027d83eb809f60442027d80fa809f60c2e027d830a809f604fa04df81f78137e0a1a04df82a98137e082e04df82748137e0ede04df82c58137e082a04df83bb8137e00da04df80928137e06ea04df83e78137e10c604df827a820d20593055f0164c1574059306850164c137c0d91027d8110809f607de027d8274809f60c2a027d830b809f603be027d80fa809f6085a027d820c809f60d6a027d8067809f60d6e027d828b809f606ae027d8213809f60782027d8209809f606c6027d8429809f60842027d80e4809f604fa02c9843980b2610ea02c981a380b26084602c98164815f6082a057d803681fea0593065b0164c1adc059306b50164c0cfc059305870164c1dcc0593065d0164c06f4059305cf0164c096c0593057d0164c0c7c0593065501944081e109a020782168081e0eda0207835b8081e0b220207835a8081e002e0207820f8081e0b36020781ab8081e0832020782078081e084a020782138081e0782020782088081e0826020781df8081e044a020781cd8081e06a2020782bb8081e029a020781388081e040e02c9820b80b260bf602c9812680b2603ce02c982c580b2600da02c9831380b2605f202c9821080b26002602c9821580b26063202c9817680b260bd202c9840180b26064e02c98164816c205f30577017cc0cfc05f3027d017cc07340379020782bb8081e06a2020781cd8081e085a0207820c8081e019e0207828b8081e0b36020781bf8081e084a020782138081e0782020782088081e0826020781df8081e06c6020780428081e0036020783ee8081e04ae020782118081e06be020782c38081e0396020783e58081e0cb6020783db8081e0c4e020782148081e0f72020781b58081e0706020782d98081e0a1a020782158081e040e02f9809880be604b202f9804880be6047602f9804b80be602b202f980c080be6034602f981bb80be6004202f9831f8217a029b035700a6c0894029b057700a6c0d44029b039b00a6c10b4029b076d00a6c1ad4029b033f00a6c107c029b059b00a6c103c029b042500a6c0efc029b027500a6c2144029b061700a6c1854029b033500a6c1084029b050d00a6c09f4029b01cd00a6c016c029b010700a6c105c029b01e700a6c162c0379010782a98041e0a2e010781b18041e010a0107800d8041e0262010780488041e0302010780d18041e03260107831f8041e020e085e802dc0ddc00b70125002dc105400b70587011b4005e109a0017820f8005e0b36001781ab8005e081e001782138005e0782001782098005e00b6001780fa8005e04e2001781128005e002e014d8099805360d72014d81c8805360726014d835f805360502014d80a680be6037202f980db80be6085202f9821580be60bc202f983d280be6063602f9818e80be60b9e02f982d880be6057e02f9817c80c42029b03c100a6c20a40859013381a8804ce083e01338138804ce03ea013382cd804ce06ae0133820c804ce084e013381e0804ce0826013383b6804ce0d6a0133835b804ce019e01338310804ce082e013382fd804ce049a01338036804ce0266014d80dc80536036e014d8214805360856014d82f0805360f4a014d8325805360bf2014d818e805360b9e014d8166805360b62014d817d80536057e03108099c1644026704270099c0f04026704130099c10b40267013300a6c10ac029b031900a6c1e4c029b02ed00a6c165c029b05e900a6c0c9c029b080300a6c0b240b6101338216804ce0736013381bf804ce083201338213804ce078201338209804ce037601338099805360852014d83e58053605ee014d821180536027a014d8078805360052014d8052805360156014d80ad805360fa2014d80a681e460842079181bb81e460586030c8310c10640c4306b50310c033c0c4306b70310c145c0c43039b0310c0d5c0c43037f0310c109c0c4304130310c0d8c0c4300850310c006c0c4302570310c1f740c4304230310c1e440c4301b90310c06dc0c4304290310c18840855) (ReplayFast.packedGroup 3 0xeb820a803ae03a600eb82c4808da002f00170075c03ac026706b90099c0e440267028301c9403ae109a00eb8208803ae082600eb81df803ae078200eb800b803ae059200eb8369803ae0d1600eb837c803ae0d2200eb834b803ae0d3a00eb8351803ae0d4e00eb843d803ae0dda00eb81ab803ae081e00eb820f803ae0eda00eb835a803ae0d6e00eb8099803ae040e00eb80758063e03ea018f81388063e044a018f81cd8063e06a2018f82bb8063e0ef2018f820b8063e0bf6018f81268063e0b16018f843e8063e0c4e018f83c48063e0bc2042a8075c213401d704190075c04cc01d702070075c04ec01d7076d0075c1ad401d700cf0075c104401d704130075c0efc01d703c10075c005c01d7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5170075c033c01d705bf0075c16f401d7059b0075c0d5c01d704270075c109401d706c10075c0efc01d702250075c0e6c01d708510075c0d4401d704210075c03ac026708630099c041c026706d10099c105c026706e30099c0bac0267058d0099c04e4026701650099c01d4026702490099c05e4026703610099c060c0bf900eb81bb803ae024a) (ReplayFast.packedGroup 0 0x1d705530075c191401d706b50075c143401d7040f0075c1ae401d7))))
def a1 : List (Nat × Nat) := [(11,0x1c80e006682f81760b8057028413c09c0388180080030), (45,0x3801700b004f022010a07903881a40c001e), (117,0x1c5c2020fc07c03941c00cd06082ec1700b0050827813809004001f40f207103000c005e01e), (131,0x1f808003e81e40e4071034018009003b01c00c005e02d00e8060024011), (166,0x70033417c0bb05c02c014209e04e024010a08003f01c40c004001d80c005e01e), (356,0xaa4085), (380,0x19a0c90520264118085)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1782108005e083e001782138005e0782001782098005e085a0017840e8005e0852001780918005e0c46001780a88005e01de0017809e8005e081e0017828b8005e06ae001781bf8005e084a001783608005e04de0017830a8005e10ae0017840d8005e0aa6001784318005e07de001781bd8005e0262001783688005e04420017820b8005e0b8a001781cd8005e0fa2001781728005e106204148009c0d5c0027084d0009c107c0027059b0009c005c002706450009c1ad4002706b70009c1ae4002700af0009c004c0043058f0010c008400b30149002cc07d400b30271002cc089400b3039b002cc016400b70351002dc15dc00b70417002dc189c00b7024d002dc178c10f9002184268008608220021820980086077e002181e080086002e0021805780086002600218164800860da600218345800860df200218348800860d2e0021834e800860d46002183538008610f6002183768008609b6002182c780086081e00218322800860d720021828b800860d6e0021835a800860b7e002182de80086083e002182cd8008606ae0021821380086084a00218360800860832002182168008600b6002183eb8008604ea0021831e80086020e002181cd8008606a2002182bb80086004200eb8313803ae082e00eb82fd803ae0bc600eb8126803ae02660428802dc163c00b700af002dc191400b706b9002dc1adc00b706b5002dc107c00b7059b002dc0d5c00b7040f002dc09c400b70617002dc185400b7014d002dc088400b701df002dc016c01d704170075c0bac0485005b82868016e06c6005b84298016e0842005b80e48016e039a005b802d803ae082a00eb803681fa2015f06450057c1adc015f041f0057c166c015f03570057c109c015f03c10057c0e3c015f063d0057c02bc01d7042d0075c06e401d701b70075c10a401d7042b0075c178c01d702e90075c1e9401d703230075c0c7401d702cd0075c16c401d702bf0075c0bf4062100af81c7802be0c8a00af835b802be0b3600af8083802be037600af8214802be05ee00af82f1802be062200af8189802be040600af82e88189a002700170009c1914002706b70009c16440027084d0009c1064002706b90009c1ad4002700cf0009c107c0027059b0009c0d5c0027040f0009c1094002704110009c0efc002700eb0009c0e340027013b0009c0524002701f50009c09c4002702250009c0e6c002703510009c0164002704170009c17ec0027024d0009c0bac0027058d0009c01b40027087d0009c0e1c002705e30009c1664002702030009c0c2c002703110009c0ddc002702dd0009c0e140027086f0009c1084002701af0009c004c015f03890057c18040855005981cd8016608320059809d80166071a00598207801660c8a0059835c801660a2e0059835b801660b220059835a80166019e005981bf8016606c6005980428016600360059812b8016603b6005982c480166085600598174801660bce00598300801660bee005982cc801660712005981b780166069a0059802c802be015e018f80d88063e0bfa018f805c806ba0293001700a4c1914029306b900a4c1adc029306b500a4c21340293041f00a4c166c0293035700a4c10640293040f00a4c09d40293014900c7c0884031f018f00e8c105c03a301e300e8c0bac03a3058d01214063e07de018f82858063e0276018f828b8063e019e018f81b18063e010a018f84298063e0842018f80c780746085601d1819c80746085201d180e680746082a01d182798074600da01d180928074600f601d18059817f2039b035f00e6c0744039b058900e6c0b84046d018f809d8063e071a018f80678063e06fe018f81c58063e030e018f819e8063e1102088280a4c0e340293040f00a4c1914029306b900a4c145c0293037300a4c0d5c0293037f00a4c10640293022500a4c0e6c0293085100a4c0d440293042100a4c09ec0293014900c7c0cf4031f042b00c7c178c031f02dd00c7c21ac031f041700c7c0bac031f058d01694052604f601498322805260d720149835a8052606e60149819c8052605d2014982f38052610fa014982c48052605c202d28075c213401d704110075c104c01d703bf0075c0f0401d708710075c1b4c01d7068b0075c1be401d706910075c1a5c01d7069d0075c1a8c01d706a70075c21ec01d706ed0075c136c01d7040f0075c005c01d706450075c1ae401d705170075c1adc01d706b50075c16fc01d705bd0075c107c01d7059b0075c0d5c01d704270075c109401d706c10075c106401d7042d0075c03ac029301f500a4c09c40293022500a4c0e6c0293035100a4c041c0293002100a4c105c029305fb00a4c09340293006d00a4c004c0293042100a4c04cc0293042900a4c0bdc029302c3031a404ce00da01338284804ce019e013381bf804ce070e013382a9804ce024a01338431804ce0da201338371804ce0272013380b2804ce02f2013380c2804ce02fe013380c1804ce0292013383ad804ce006600a48010c0d440043039b0010c10b4004304190010c033c004304270010c1094004306c10010c0f04004304110010c104c004303bf0010c1f74004304230010c1f2c004304290010c1434004101078323810aa0043001b0010c0214004303630010c145c0043038b0010c04c4004305530010c0244004300970010c0564004301a30010c0084020f08010083c041c026706d10099c045c0dc500eb8426803ae085a00eb8208803ae082600eb81df803ae078200eb8438803ae0da600eb8345803ae0df200eb8348803ae0d2e00eb834e803ae0d4600eb8353803ae10f600eb8376803ae09b600eb800b803ae0c8a00eb835c803ae0d6e00eb835a803ae083e00eb82cd803ae083200eb8207803ae04ea00eb830b803ae0c2a00eb819a803ae066e00eb8075804ce0266018f820b8063e03c6018f81758063e0b1a02428099c0884026703ef0099c13a4026703570099c1064026703c10099c104c026703630099c214c026704210099c21d4026708730099c1d540845) (ReplayFast.packedGroup 3 0x283000bc1af4002f0629000bc1084002f00df000bc0efc002f03c1000bc1044002f0413000bc0a04002f00db000bc1914002f0427000bc1094002f06c1000bc1abc002f00dd000bc1b84002f06ef000bc1b6c002f06a9000bc1a94002f069f000bc1a64002f0693000bc1bec002f068d000bc1b54002f0859000bc21c4002f06d3000bc1a2c002f06f9000bc1a44002f0697000bc1a74002f06a3000bc1a9c002f087b000bc1bb4002f06df000bc1afc002f041d000bc107c002f042d000bc196c002f0655000bc2074002f0429000bc048c002f0623000bc056c002f015d000bc005c004307b70010c0cac0043041b0010c0e14004304fd0010c033c0043050d0010c02fc004307c10010c01d41069))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2180108016e03c6005b84088016e0c56005b81b08016e06f6005b80538016e02b6014a802cc03bc00b3013d002cc0dfc00b30085002cc029c00b3015b002cc188c00b3014b002cc04640cd5002180778008608320021809e8008607360021801c800860ed6002182c28105a002f084d000bc1064002f0013000bc1aec002f0391000bc0e4c002f) (ReplayFast.packedGroup 0 0x21820b8008601de0021820c80086027a002181ab8008606fe002181378008604e2))))
def a2 : List (Nat × Nat) := [(9,0xe006682f81760b8057028413c09c0388180080030), (11,0x1c00cd05f02e015c0a104f027010007e0388180080030), (16,0x2020e006683041700ae054828413c080038818009e04902280f8076030016007803a00e), (44,0xeac70307202b8100071027812407c03b01800bc05a00e), (153,0x75638b83a81cc0ae05402000fa07903880f007603701800bc052011), (230,0x1ca0c905c02c0152091)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x298140800a6027a00298210800a610e200298077800a602460029806d800a601ba00298369800a60c2200298431800a60dc200298345800a6030a002980d4800a60dde0029837c800a60c7e00298348800a60d2e0029834e800a60d4600298353800a610f60029836c800a60dda00298378800a6106a002982d7800a60dd60029807d800a602c6082a800bc2134002f040f000bc107c002f0615000bc147c002f0617000bc10b4002f0427000bc1094002f06c1000bc1abc002f0419000bc0f04002f0411000bc104c002f03bf000bc166c002f00170014c1ae4005303910014c0e4c005306bd0014c1afc005306290014c0a0c005302810014c04f4005308250014c1084005308710014c1954005300ef0014c036c005300dd0014c1b4c005306e10014c1a2c005306f90014c1a44005306970014c1a74005306a30014c1a9c0053087b0014c206c005306ed0014c04c4005301290014c1b7c005304170014c21940da1001784268005e083e001780098005e0b360017813b8005e0c2e0017830a8005e0aa6001782078005e0a3e001782168005e066e0017819a8005e06fe001782138005e084a001783608005e0832001781e08005e0822001782098005e077e001783b68005e0d6a001782868005e002e00298164800a60da600298345800a60df200298348800a60d2e0029834e800a60d4600298353800a610f600298376800a600ba0029820b800a6049a00298127800a6082a002981cd800a6024a00298036800a60052005784318015e02720057802b8026e106a009b82108026e025a009b80798026e0022009b83318026e02ae0146802ec1db400bb06b7002ec164400bb06b5002ec107c00bb059b002ec154c00bb040f002ec147c00bb0427002ec0d8c00bb0085002ec04c400bb005b002ec1eb400bb0587002ec0e6c00bb001b002ec024400bb009b002ec068c00bb0199002ec033400bb005d0057c01ac015f03ef0057c15dc015f01cb0057c1664015f02050057c16cc05e5005d82c3801760d6e005d82c8801760b36005d820780176084e005d84278017600ba00af8210802be069a00af8274802be039e00af82cc802be07de00af8102802be058202f2800bc107c002f0617000bc1db4002f06b5000bc1434002f059b000bc09dc002f0615000bc154c002f051f000bc10b4002f0337000bc0cd4002f037f000bc109c002f0425000bc1b04002f0419000bc0f04002f0411000bc104c002f03bf000bc21c4002f06d3000bc1a2c002f06f9000bc1a44002f0697000bc1a74002f06a3000bc1a9c002f087b000bc1bb4002f00170057c105c015f024d0057c093c015f04150057c0e6c015f01250057c01b4015f08630057c00a4015f01390057c015c015f08350057c1084015f012d0057c03cc015f00110057c198c015f015700a3400a60832002982a9800a6082a00298092800a610c600298036800a60a1a00298067800a6084e00298212800a60d8200298209800a6004600298052800a60bfa00298014802be019600af8211802be0f8600af832d802be10ca00af836881b7a00af0553002bc105400af0125002bc218c00af006d002bc21ec00af06ed002bc143400af042d002bc109c00af0425002bc1b0400af0413002bc0df400af013d002bc04e400af0423002bc20d400af0865002bc0adc00af07c7002bc173c00af06d1002bc0e1400af0287002bc219c10d1001782088005e0826001781df8005e0782001784388005e0da6001783458005e0df2001783488005e0d2e0017834e8005e0d46001783538005e10f6001783768005e0eda0017835a8005e0a1a001780678005e09fa001782a98005e0a3e001782138005e084a001783608005e083e001781b18005e010a001780988005e00b6001783d68005e07360017800d8005e002e005780488015e0fce005780d18015e0326005784008015e00ae00af8386802be09f200af841a802be00ea0656802dc143400b70415002dc13cc00b707df002dc049400b7006d002dc027c00f5001780988005e010a001781b18005e0d6a001782a98005e0a3e001784278005e0036001780d68005e0122001782748005e0136001780d18005e0c0a00178066806620027084d0009c109c002704250009c1b04002706af0009c10640027040f0009c0f04002704110009c104c002703bf0009c107c002703570009c004c002f06bb000bc1074002f0391000bc0e4c002f06bd000bc1afc002f0645000bc18a4002f0283000bc0a04002f013d000bc1084002f0871000bc03bc002f00df000bc036c002f00dd000bc1b4c002f06e1000bc1a2c002f06ef000bc1be4002f06db000bc1a44002f06a9000bc1a5c002f06a5000bc1a74002f069f000bc1a8c002f0699000bc1a9c002f0693000bc21ec002f06fb000bc1bb4002f068d000bc1b54002f0859000bc005c00b7038f002dc008400b701b7002dc035400b7042b002dc168c00b70275002dc18f400b70823002dc0d4400b7039b002dc00e400b70417002dc17ec00b7024d002dc049c00b70011002dc1f4400b7007f002dc02ac00b7075b002dc1f0400b7006f041a40086071e002182138008607820021820980086085a0021832d800860caa0021840e80086065600218196800860852002180dd8008608560021818a80086062e002182e78008605fe05b0800bc2134002f0419000bc004c002f06bb000bc0e44002f0393000bc0a0c002f06bd000bc18a4002f0421000bc037c002f03bf000bc0f04002f0411000bc104c002f0281000bc036c002f0645000bc109c002f0425000bc1b04002f06af000bc0374002f06e1000bc1bbc002f06db000bc1aa4002f06a5000bc1a7c002f0699000bc1a4c002f06fb000bc1a34002f06d5000bc2164002f0871000bc1b4c002f068b000bc1be4002f0691000bc1a5c002f069d000bc1a8c002f06a7000bc21ec002f06ed000bc04f4002f041d000bc103c002f041f000bc005c004300d50010c1fe4004304150010c0164004304170010c008400b7059f002dc093404e9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x37f000bc2134002f0419000bc109c002f03c1000bc104c002f041f000bc10b4002f00170014c09cc0053059b0014c168c0053059f0014c1aec0053042b0014c105c005303910014c0e4c005306bd0014c1afc005306290014c04c4005302810014c04f40053065b0014c1edc005304210014c19540053041b0014c03bc0053081d0014c0cac0053014b0014c10a4005303850014c0614005305530014c14340e7d001784268005e085a001782138005e084a001783608005e0d5e0017820c8005e081e001781e08005e0822001782098005e077e0017820f8005e0c2e0017830a8005e066e0017828f8005e0aa60017800b800a60d760029820e800a60722002981c9800a60d7a00298314800a60506) (ReplayFast.packedGroup 2 0x2bc0d8c00af038d002bc19ac00af0091002bc189400af01b3002bc047400af01af002bc06341069002983b6800a60d6e0029835a800a601aa0029828b800a602760029820f800a6030e002980ed800a611060029800d800a600da002981cd800a60f5a0414800bc004c002f))))
def a3 : List (Nat × Nat) := [(9,0x70033417c0b8057028413c09c0388180080030), (11,0x1c80e006682f81700ae04f027010007e0388180080030), (16,0x7203801a80cf06082f813c08103f01c40c001e), (20,0x1c00be05d82e014009e04001fc0fa071030010007603001780b403c01d), (43,0x756381839010007f03c81d80e206e03300f807803b01800b405400c), (45,0x1c00a804f01f40f207103000f007603701800bc05a01e)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f83468007e0daa001f842c8007e0ff2001f802c8007e082a001f820b8007e0b3e001f8126809da000700170001c2134000704270001c1094000706c10001c1abc000704190001c103c000703c10001c1044000704130001c0efc0007041f0001c004c0007059b0001c09dc000700210001c1ae4000703910001c0e4c000706bd0001c18a4000702830001c0a04000704210001c036c000700dd0001c037c000700ef0001c1b84000706ef0001c1b6c000706a90001c1a940007069f0001c1a64000706930001c1bec0007068d0001c1b54000708590001c000c003f0417000fc0934003f024f000fc1054003f039b000fc0044003f0127000fc188c003f0151000fc1f44003f001f001f4000e015e000384268000e0832000380098000e081e0003800b8000e00420003835c8000e0722000381c98000e05060003835e8000e0c52000382108000e01be000381df8000e0782000382088000e0826000381408000e01b6000382138000e084a000383608000e0d5e0003806e8000e0dc2000383778000e0db6000383548000e0d4a0003834f8000e0d32000383498000e0df6000383468000e0daa0003842c8000e01de0003835f8000e083e000382cd8000e04ee0003809d8000e0da6000383458000e0df2000383488000e0d2e0003834e8000e0d46000383538000e10f6000383768000e06c60003828d8000e00a20003820d8000e0b220003806c8000e02a2000380ab8000e02b200038001801760692005d83d6801760572005d83aa80176082a005d827980176024e005d802e801ae0852006b819c801ae0856006b8098801ae011e006b8049801ae068a006b8044801ae03e6006b841a801ae0686006b8037801e200bb04f3002ec0d2400bb0185002ec055c00bb0363002ec144400bb0849002ec1d5c00bb0089041a4000e015e0003820d8000e06c60003820c8000e10b2000380778000e0822000382098000e0782000381df8000e0da6000383458000e0df2000383488000e0d2e0003834e8000e0d46000383538000e10f6000383768000e084e000382128000e0d82000381bf8000e07360003812b8000e10aa0003800d8000e00d60003801f8000e07de000380018017600ba0682806cc0dfc01b30611006cc052c01b30119033540176044e005d80fb8098200a300210028c1ae400a303930028c0e4400a300df0028c037400a300db0028c1af400a304190028c04ec00a3041f0028c036400a30051002ec1eb400bb0415002ec13cc00bb0509002ec01b400bb0127002ec01ec00bb00b3005240146015e0051820c8014601b20051828d8014606c60051807780146027600518208801460826005181e080146077e00518369801460d160051837c801460d220051834b801460d3a00518351801460d4e0051843d801460dda0051821380146084a005183608014607360051800d8014600a2005d8214801760672005d8215801760262005d830c8017602a2005d80ac80176105a005d801f801760122005d808680176021e005d800180176010e072c8028c03bc00a303870028c058400a301230028c188c00a301510028c061400a3003f0028c03a410550021805780086083e002182cd8008604ee0021820c800860276002181c680086082200218209800860782002181df800860da600218345800860df200218348800860d2e0021834e800860d46002183538008610f60021837680086084e00218212800860d820021828b800860eda0021806a800860d6a0021801080146082e0051812680146049e0051820a801460736005182848014600da0051802d8014608520051819c801460856005180c3801460f860051802880176011a005d841a801760236005d80b48017610de01ae8028c061c00a300d50028c145c00a3013b0028c0e3400a3037f0028c17f400a307bf0028c06d400a3015b0028c069400a30051002ec19b400bb01af002ec0dc400bb016b002ec05a400bb0835002ec04a400bb0801002ec052c00bb055b002ec03c400bb072b00884016e00da005b82848016e01aa005b809d8016e071a005b81c38016e02c2005b84028016e035e005b80658016e0bfa005b80598016e030607da8010c02bc0043076d0010c1ad4004300d50010c145c0043013b0010c1044004304130010c0f04004303bf0010c1b4c0043068b0010c1be4004306910010c1a5c0043069d0010c1a8c004306a70010c21ec004306ed0010c109c004304250010c1b040043041f0010c0214004300290010c10ac004303390010c10a40043005d0010c026c0043001b0010c1eb40735001780578005e109a001782088005e0826001781e08005e077e001783698005e0d160017837c8005e0d220017834b8005e0d3a001783518005e0d4e0017843d8005e0dda0017826d8005e084e001782128005e0d820017820c8005e081e0017820f8005e00260017800b800860b7a002182df800860c8a0021835a800860d720021835d800860a2e002182cd8008604ee0021813980086071e0021830b800860c2a002180108016e082e005b81268016e049e005b820a8016e0266039a8010c02bc004305530010c107c0043059b0010c09cc0043038f0010c145c004300cf0010c1044004304130010c0f04004303bf0010c1b4c0043068b0010c1be4004306910010c1a5c0043069d0010c1a8c004306a70010c21ec004306ed0010c136c004304270010c1094004306c10010c0d8c004300850010c016c004301310010c1eb40043039b0010c006c004300910010c02d4004301a30010c2004004306d10010c1b8c00430075032b4005e109a0017820f8005e00260017800b80086071e00218139800860b360021835d800860722002181c9800860d7e0021814080082017f0689005fc1a1c015f02c904384026e0a1a009b820a8026e09e6009b80928026e00da009b803d8026e016605fc802ec143400bb0161002ec021400bb00d5002ec04ec00bb0057002ec045c00bb0075002ec17f400bb00b5002ec060c00bb05ff002ec141402f1) (ReplayFast.packedGroup 3 0x6110010c0564004301850010c025400430505039f4007e083e001f81c78007e036e001f81398007e0b46042a8001c21340007041f0001c004c0007001f0001c166c0007000301394007e015e001f84268007e0832001f800b8007e0276001f82088007e0826001f81e08007e077e001f83698007e0d16001f837c8007e0d22001f834b8007e0d3a001f83518007e0d4e001f843d8007e0dda001f82138007e084a001f83608007e0d5e001f820f8007e0026001f835d8007e083a001f81c88007e0726001f835e8007e0c52001f806a8007e0506001f81408007e0842001f806d8007e01ba001f806f8007e0dc2001f83778007e0db6001f83548007e0d4a001f834f8007e0d32001f83498007e0df6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1b835d8006e0b36001b81398006e0d72001b828b8006e0d6a001b80678006e06e6001b800f8006e0276001b80428006e0052001b82158006e0672001b81748006e0bce001b82148006e02c2001b82868006e0136001b83d68006e0b12001b81cd8006e0036003f8010800fe0842003f813d800fe05c202d28010c0d8c004301230010c03cc0043) (ReplayFast.packedGroup 0 0x1b820f8006e0c8a))))
def a4 : List (Nat × Nat) := [(1,0xe4070033417c0b805702781380800388180080030), (11,0x70033417c0b8057027813807e0388180080030), (13,0x72838019a0be05c028013c07f038818008003001780b403c01d), (15,0x38017c0b8050027810207f038818008001e), (16,0x1f008003c81d80e206e02480f007003001680a802200c), (45,0x2ec15008003f81e40e203b01b80c005e029), (87,0x552), (95,0x5a2), (108,0x1d58e0617007202000e206e028012406002d)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x79f00a6c04f4029b003f00a6c04e4029b013700a6c0094029b008500a6c1454029b00d100a6c132c029b045100a6c12ec029b013b00a6c0ddc029b013f00a6c0494029b011d00a6c183c029b009b00a6c0d6c029b063100a6c0274029b009700a6c018c029b003d00a6c00ec029b005300a6c0064029b00010399404ee08a2013b8265804ee0a1a013b8012804ee0292013b8086804ee025e013a80a4c01040293050d00a4c0e1c029300d100a4c02640293009d00a4c025c0293018100a4c018c0293003d00a4c00ec0293074700a4c01540293005300a4c00640293000100a4c0404029300ff0396404ee015e013b8228804ee0996013b809c804ee026e013b8398804ee027a013b8261804ee056e013b8266804ee0082013b8286804ee004a013b8042804ee0a2a013b81b1804ee06ce013b83be804ee021a013b81bd804ee0222013b8282804ee0aae013b82ff804ee1082013b81a2804ee059e013b813c80a820223050d0088c0e1c022301390088c04f4022300850088c03440223010f0088c01cc022300b90088c1e1c022301790088c014c0223017d00314043e0a1a010f81c38043e09fa010f80688043e0152010f83ec8043e0162010f80b38043e00c6010f80308043e00aa010f81b88044a021b01390086c04dc021b00850086c1454021b03630086c0dfc021b01470086c0244021b06310086c054c021b00150086c140c021b065103f14041e01aa010780208041e0f3e010782868041e070e0107809c8041e026e010780128041e010a010780688041e02860107807b8041e066a0107822a8041e099e010780758041e01320107804e8041e016a010780c08041e00c6010780548041e0e8e0107802a8041e0172010780808041e01fe0107833781cd201ef0143007bc010401ef050d007bc0e1c01ef0139007bc04dc01ef0025007bc021401ef00d1007bc132c01ef0451007bc03ac01ef0099007bc027401ef00b5007bc060401ef0063007bc02a401ef0747007bc015401ef00b9007bc040401ef00ff007bc19bc0e6900eb80a0803ae027200eb809b803ae010a00eb828a803ae06c600eb8048803ae0c6200eb800a803ae006a00eb8281803ae0fc600eb8026803ae00e600eb8056802a201ab061b02064033e0a1a00cf809c8033e026e00cf80128033e010a00cf828a8033e01a200cf81b18033e071600cf82a98033e026200cf803c8033e00ba00cf80208033e00b200cf80358033e0f6a00cf81bb8033e0efa00cf80488033e0c6200cf800a8033e06b600cf82818033e09de00cf804d8033e024a00cf82318033e078e00cf83c68033e0ca200cf80008033e009e003a804dc0d7c0137023d004dc08dc0137035d004dc0d0c013700a9004dc02ac007500798098801e60aa6007981c5801e60a1a007981c3801e6010a0079828a801e601a2007981b1801e609f2007983c0801e60c620079805d81ed200d701310035c0e2c00d700250035c145400d700d10035c0dfc00d700410035c016400d707b50035c051c00d701550035c06a400d700630035c03340f41005d820280176080e005d8028801760d82005d834880176106a005d834b801760dda005d834e8017610f6005d835381a8a00b30131002cc0e2c00b30025002cc021400b30515002cc034400b30363002cc010400b307b5002cc024400b30631002cc00d400b30503002cc013400b30067002cc067400b30063002cc03340f41005180578014607e2005181dd80146077a005181f9801460dee0051837381b4a007f0025001fc0214007f0515001fc0344007f0363001fc03cc007f001b001fc187c007f000f001fc0104007f050b001fc00ec007f004f001fc0194007f0097001fc02ac007f0047001fc0134007f0063001fc0184007f077d001fc02a4007f00fd001fc1394007f0055001fc014c007f0371001fc13c4007f0073001fc1c8c0225001b80798006e004a001b800d800fe0052003f830d810320053050d0014c003c005300410014c040c0053003b0014c013c008d001b80918006e0a1a001b81c38006e06fe001b82a98006e0262001b80a38006e02b6001b80c28006e0152001b805c81cfa002700af0009c1ae4002700850009c1454002706b50009c0344002706b70009c0d8c002703b90009c0e7c002703970009c20e4002703990009c0ecc002703b10009c0e74002703350009c0cdc0027068d0009c01040027050b0009c1b04002703b70009c0ed4002706f70009c154c002701310009c1a44002707b30009c1a5c0027069d0009c1a8c002706a70009c21ec002706ed0009c004c0037001f000dc005c0037001b0014c04940741001f828a8007e06fe001f827c8007e023a001f83188007e02b2014e800dc0d7c00370131000dc154c003706af000dc021400370515000dc005c00370377000dc045c00370835000dc1b9400370801000dc08a4003701a3000dc08f40037035b03184005e06fe001780a78005e10c6001780ad8005e106a0017803a817f2002700af0009c0e740027039f0009c0e5c002708390009c1a34002706f70009c1a44002706970009c1a74002706a30009c1a9c0027087b0009c1bb4002703ad0009c0ed4002703b30009c0ec4002706c10009c1ad4002703990009c142c002706b90009c0214002705150009c13f4002706b70009c0d8c0027037f0009c0d9c0027013d0009c04dc002701390009c0ebc002708350009c0adc002704f90009c0474002707850009c18c4002700f50009c0264002701810009c1c34002707130009c03dc002707470009c14b4002704eb0009c09fc0a41000384268000e00260003820f8000e081e0003820c8000e002e0003809d8000e003e000380018006e06e6001b83228006e0d6a001b835c8006e0d76001b82cd8006e04ee001b800d800a6082e00298175800a60b1a00298126800a6049e0029820a800a607360029802d800a600da00298214800a60bc600298008800a608420029813d800a605ba02d28008c03cc002300110014c049c0053075b0014c055c0c21) (ReplayFast.packedGroup 3 0x33500b0c115402c304c500b0c0fb402c3045700b0c133c02c304bd00b0c0adc02c3012f00b0c0ddc02c3013f00b0c049402c3046b00b0c026c02c3059300b0c0d6c02c3063100b0c027402c3009700b0c018c02c3003d00b0c0d4c02c303450109404be05a2012f8020804be0a1a012f809c804be026e012f8012804be010a012f828a804be06c6012f81b3804be0292012f83be804be021a012f81bd804be025e0161839880586022201618282805860706016182ff80586064a016181a280586002a01618134805860546016183ca805860e960161814c80586068205ee80a6c0d5c029b021d00a6c1ad4029b06b700a6c1ae4029b021f00a6c09c4029b001300a6c041c029b00d500a6c0104029b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x10580258041600c6010580308041606da0105829980416020a014d82738053600aa07288067c0d5c019f021d0067c087c019f06b50067c1adc019f06b90067c09c4019f00130067c04f4019f003f0067c0094019f00850067c1454019f00d10067c1684019f03550067c033c029b079f00a6c0354029b004100a6c041c029b014d00b0c0b4402c3) (ReplayFast.packedGroup 1 0x41602620105828a804160a0e01058282804160a9a010582ad804160c620105804c80416013a))))
def a5 : List (Nat × Nat) := [(1,0x38019a0be05c02b813c09c0388180080030), (8,0xa804001c40dc04901800a404c011), (9,0xe204041c80e006683041700b004c024010007e038818006002f016808003e010), (11,0xeac70307202000fa07403881b80d806803200f807803b01b80c005e02a), (13,0x2020e006082dc15c09804802000fc079038818009203e01b80c005e02d015008003e011), (15,0x10007903881b80d806501d80c005e02d), (20,0x4c02400f205002480dc06002000f806402200e), (31,0x2020e006082dc15c09e04c024010007e038818009c04901d80dc06002f016808003e011), (40,0x5d007002600c0018), (44,0x17609e04c02000fa074038814407603801b80c005e02d010007c032011), (46,0x72038013006a03301900c0018), (53,0x17609e04c02000fa07403881a007603801b80c005e02d010007c032011), (60,0x5d82dc13c08003e81e40e206501d80dc06002f016808003e00e), (77,0x3a01700b005702a414809002800f806002f015008002200e), (103,0x388101072038019a0c105d82e015c0a104f027410007e03c81c40de06001800bc05a01f), (106,0x80838018209803f01f00c0018), (117,0x12c05702600e4071037814407c03b01c00dc06002f016808804001900b004802200e), (123,0x3f01c00b7057027813008003e01e40e206f030014407603701800bc05a02000f8064024011), (130,0x13c09803e81e00ea071030012007c03b01c00bc05a02000f806402c00e), (131,0x4041c00c105b82b813c09804001f80f807903881bc0c005101d80dc06002f016808003e011), (134,0x4b010007203881bc0d806802800ec07003701800bc05a0220100064024011), (135,0xaf02b813c08003f01e40e8068030013807603701800bc054026010007c02c00e), (136,0x2bc0b7057027810007e03c81d00e407103781b40d006001d80dc06002f016808804001f00b004801c004), (151,0x3f41a00cf06682f01760b7057028813c09d04c024812008003f01f00f207203881bc0d006002800ec06e03001780b404402000f8064024011), (157,0x1f80e407003341920b7057027813a09804802000fc07c03c81c40de068030014007603701800bc05a02000f8064024011), (164,0x12d05b827813009004001e40e406802800ec06e030016808804001f00c804802200e)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b3837a81a2a035b055300d6c034c035b01b100d6c0fdc035b03f300d6c101c035b01e900d6c212c035b05cf00d6c0dd4035b030100d6c06b400b901b1828c806c6100201b180d281f02035b059100d6c1434035b051900d6c034c035b055300d6c0e2c035b038700d6c04b4035b01ad00d8c06bc0363006300d8c0324036300cd00d8c0664036301a500d8c06ac036300a900d8c02e40cdd01af8096806be0a1a01af828c806be0aa601af81c5806be070e01af8058806be02fa01af80cf806be0cde01af80cc806be017201af8065802a2035b050d00d6c0e1c035b034f00d6c02dc035b00bb00d6c098c035b022900d6c1f1c07e90115813880456043e0115810e8045606ae011582d08045606ce011581dc80456073e011581d1804560732011581d980456066a011580f480456076e01158425804560b9e0115808a806b60d7201ad835e806b60c5201ad81d6806b6102601ad8091806b6030a0622808ac02bc022b039f008ac0e74022b0397008ac20e4022b068d008ac1bdc022b0691008ac1a5c022b069d008ac1a8c022b06a7008ac21ec022b06ed008ac0dd4022b03b7008ac154c022b03b3008ac0ec4022b06c1008ac0e64022b0513008ac0e54022b03b9008ac0e1c022b037f008ac034c022b076d008ac1464022b06b5008ac1adc022b0041008ac0c04022b011500d6c06bc035b086300d6c06b40363083500d8c04b40363014f00d8c1ffc0363015500d8c0614036300cd00d8c062c0363017500d8c05a40cf901af81bb806be024a01af81d0806be0b0a01af8114808f2035b051900d6c034c035b037f00d6c218c035b083500d6c04b4035b014f00d6c1ffc035b015500d6c03340c8100cf828c8033e0aa600cf80918033e019e01ad8431820d2022b00af008ac0edc022b0519008ac034c022b039f008ac0e74022b0397008ac20e4022b068d008ac1bdc022b0691008ac1a5c022b069d008ac1a8c022b06a7008ac21ec022b06ed008ac0dd4022b0553008ac0ecc022b03b1008ac1b04022b0399008ac144c022b0395008ac0e1c022b037f008ac04f4022b0137008ac20d4022b012d008ac0474022b011500d6c051c035b015500d6c0614035b01a900d6c05d4035b019900d6c0334035b018b00d6c05a40cf9011580578045607320115828980456076e011582a9804560a320115827e804560082011581ba804560766011581d8804560d82011581cf80456073a011581cb80456107201158346804560dee01158348804560d2e0115834e804560d46011583538045610f60115837680456026e0115841a80456025a0115808e8045601ca0115809e80456075e011581be8045601a6011581ca8045606d20115806780456075a0115807a80456050e0115808a806b6031a01ad80d6806be021e01af8064806be019601af8031806be033e019880d6c0dd4035b035d00d6c01b4035b02d500d6c0b6c0741018d801580636005a071e8072c13ac01cb04fb0072c1c5c01cb07090072c1384009900cf808e8033e025a00cf82a98033e0a2600cf84098033e020600cf80bd8033e009600cf80238033e0a0600cf807281c52002700030009c087c0027021d0009c0d5c0027037f0009c004c019f03910067c0e4c019f06bd0067c1afc019f06290067c1db4019f02810067c00bc019f013d0067c2054019f00cf00c6c187c031b016100c6c04c4031b014b00c6c0544031b016b00c6c00ec031b000f00c6c12f4031b0337025c405ae0772016b819b80ed2019f021f0067c2054019f013d0067c00bc019f02710067c0874019f03570067c1684019f00cf00b5c05ac031b074500c6c0634035b00d500d6c063c035b04bd00d6c0cd40975018f80918063e001e018f83088063e02a2003a80c6c0e1c031b013d00c6c0dfc031b038b00c6c1474031b055300c6c207c031b033d00c6c1a04031b03d900c6c110c031b049900c6c196c031b065500c6c0e24031b059100c6c0ca4031b026b00c6c0c0c031b020d02d8405ae019e016b840a805ae005e016b806b805ae02d6018d806a806360052018d825e80636066a04ba80b5c033c02d7038700b5c205402d7013d00b5c00bc02d7037f00b5c0e2c02d7013100b5c207c02d7033d00b5c052c02d7067700b5c0f6402d7044300b5c196c02d7065500b5c054402d7015b00b5c208402d7003b00b5c029402d7035f00b5c202c02d7034300b5c0d7402d70377011c4033e077200cf81d68033e066a00cf840f80eda002702710009c087c0027021d0009c0d5c002706b50009c1adc002706b90009c0344002705150009c0214002700130067c0094019f00cf00b5c029c02d700ad00b5c02c402d700ab00b5c056c02d700b500b5c060c02d701a500b5c058c02d7061f00b5c058402d7004100b5c1e8402d700cd00314058e06c6016380428058e0a2a016383be8058e004a016380688058e06fe016380b1805ae0f3e016b806a805ae0082016b8031805ae00c2016b802a805ae00a6016b80c3805ae066a016b822a805ae099e016b80b5806360076018d8308806360296018d800080636022e078680c3c0dfc030f04cb00c3c1144030f016b00c3c00ec030f061100c3c052c030f000100c3c045c0f0d016b8286805ae070e016b81b1805ae01e2016b80b4805ae008e016b83a3805ae0096016b801a805ae028a016b82818023a02d3037100b4c040402d300ff00b4c1cac0225016382868058e004a0163828a8058e06fe016382a98058e02620163803c8058e1002016380a58058e029e0163802c8058e022e005c8067c0d5c019f021d0067c087c019f02710067c004c019f06b90067c1adc019f06b50067c04f4019f01370067c04e4019f003f0067c033c02c7061f00b1c053402c3016100b1c0cd402c70339026a4058609ae0161819b8134a029b050b00a6c0104029b002500a6c0214029b051500a6c0344029b038b00a6c04c4029b010500a6c0164029b006b00a6c1ed4029b037700a6c1f7c029b063100a6c0d6c029b04ef00a6c13e4029b009b00a6c118c1065) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1bb80da806ee109601bb81bd806ee0b9e01bb82c18091a0373051900dcc034c0373055300dcc0e2c0373037f00dcc04b40373011d00dcc06bc0373014700dcc018c037301a900dcc0334033101b78360806de0d5e01b7809c806de027a01b78020806de0a1a01b7828c806de01a601b782a9806de071601b781c3806de06fe01b780a0806de028601b780da806de079201b780d9806de0d2e01b7834e806de0d4601b78353806de10f601b78376806de0dca01b780d7806de00c601b78030806de019a01b7802a806de033201b780b4806de033a01b780d581d1a036b01e900dac212c036b05cf00dac15fc036b058302f5406ce015e01b38219806ce079601b3821a806ce079201b38381806ce0da6) (ReplayFast.packedGroup 2 0xddc14340377051900ddc154c0377038b00ddc0e1c037700b100ddc05f40377019f00ddc05e40377019900ddc02e4037700cb0054406de0d8201b7809c806de008201b782a9806de01a601b780d8806de071601b781bf806de036e01bb80dc806ee106a01bb8376806ee10f601bb8353806ee0d4601bb834e806ee0d2e01bb80d9806ee03d2))))
def a6 : List (Nat × Nat) := [(9,0x8083901c00cd06082f81760b8057028413c08003f01c40c004001800bc05a01f), (103,0x756381839013008003e81e40e206602881240760300178080032016), (114,0xe404c01d00d806803280f0070032010006402c005), (138,0x2020e407003341820bb05c02b814209e04e82000fc079038818008003001780b003e010), (166,0xe005d82e01600ae04f026012008003e81e00e206a033018009003b01b80c005e02d010007c032011), (176,0x4041c00c103f01f00f0060), (177,0x2f81780b804b023c11808804041c80e006082ec16e09e04c024010007e03c81c40dc06001d80dc06002f016808003e011), (180,0xfc07903901800be05a02c8138032012), (181,0x80838018209003f01e00c0010), (195,0x5e02e012c08c04401f80e005b826012008003f01f00f207103701800be05a01e00dc06002d010006402c0120088038014004), (198,0x54405e02200f804801e004), (199,0x4802000f20710370140092030010006402200e), (214,0x7f83901c00cd05f02f01760b805b82c015c09e04e826010007d03c81c40c003b01b80c005e02c010007c03000e), (215,0x47c1760b705702000fa079038819407c03b01b80c005e00e), (216,0x2b810007d03a01c40d603e01d80c005e00e), (217,0x5f807002b00c002c), (218,0xfc07903c01cc0e406682f01760b005682740d802c), (219,0x1e40e6072038019a0bc05d82dc1600ae04f027413008003f01f40f207203881bc0c003b01b80c005e02c010007c03200e), (220,0x1760b7057027810007d03c81c40ca05001d80dc06002f010007c02c00e), (221,0x47c1760b705702000fa07903601a007c03b01b80c005e00e)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x37f0101c0da4040701410101c050c040700f300f7407de06aa01f78168807de0ef601f780f4807de05da062e80f7c02bc03df06b900f7c13f403df06b700f7c087403df00d500f7c010403df00d700f7c144c03df079f00f7c0e1c03df027100f7c087c03df035700f7c168403df04d700f7c132c03df045100f7c0fa403df04cd00f7c114c03df047f00f7c1ac403df04bb00f7c130c03df086500f7c1b4c03df01e900f7c06d403df06c300f7c1a2c03df028700f7c1b3c03df06f500f7c219c03df04db00f7c1a3c03df06ed00f7c1a5403df087b00f7c1a6c03df06a700f7c1a8403df06a300f7c136403df069d00f7c1aac03df069700f7c1a4403df06f700f7c1a3403df06d500f7c031c03df008300f7c02c403df017d00f7c05e403df00b900f7c02a403df036100f7c092c03df035b00f7c161403df007b03074031e00c600c780308031e018e01ef802a807be00a601ef81b8807be0dba01ef8158807be055201ef8379807be053201ef80f7807de01ca01f782ae81b2a034f000300d3c004c034f011500d3c0094034f038700d3c09c4034f021f00d3c0874034f035700d3c1684034f037f00d3c0e2c034f055300d3c0cf4034f01a700fbc1ae403ef039100fbc0e4c03ef06bd00fbc18a403ef028300fbc04f403ef00f100fbc07dc040707450101c080c040f018f0103c0f64040f04430103c11d4040f04990103c07a4040f05910103c212c040f05cf0103c0c04040f025f0103c08ac040f05ef0103c082c040f023f01364080e07ee020381f98080e07f6020382008080e03d2020382c88080e035a020384258080e0a22020382e78080e07ea0203818081eaa03ef00af00fbc03c403ef013d00fbc154c03ef002500fbc0dfc03ef00d700fbc143403ef01ad00fbc100403ef03d900fbc110c03ef03d700fbc110403ef047500fbc12dc03ef067300fbc1b4c03ef01e900fbc1b0403ef068b00fbc212c03ef06f500fbc173c03ef068f00fbc0dd403ef069500fbc1a6c03ef06c700fbc1a9c03ef087b00fbc1bb403ef01f500fbc184403ef014b00fbc047403ef0129041a407d608ea01f580a8807d602b601f5801d807d6068601f58006807d60f52045e80d6c03c4035b038700d6c048c035b062300d6c0544035b018500d6c00ec035b00e900ba4069e0aa601a780128069e000601a7810f8069e043a01a781ab8069e0b4201a781b38069e0eda01a7835a8069e0d6e01a780d68069e008201a780d3807d603c601f580f3807d603da01f581bb807d6024a01f5808b807d6011601f58231807d6070201f58225807d608f201f5841d807d60b0a01f58114808f2011700250045c078c0117012d0045c034c011703550045c07d4011700630045c0194011700b10045c029c0117065f0045c022c0fed01f58096807d606f601f5828c807d601a601f581c5807d6004a01f581aa807d6019201f58066807d600a601f58053807d6015601f580d2807d6007a01f583fb807d6032e01f581a2807d6086601f581b7818b203db00d300f6c07b403eb061100fac018c03eb015b00fac0324014d01e780208079e0a1a01e780698079e004a01e781c38079e01e201e780a28079e03da01e780318079e03ce01f58064807d60a9e01f58053807d60306017880f6c143403db038700f6c02c403db017d00f6c029403db00b900bc4079e01a601e781c38079e00c601e780308079e09ce01e780648079e00aa01e780b48079e014e01e780c1805d203c7051900f1c034c03c7038b00f1c06dc03c7006300f1c02c403c7019f00f1c029c03c700cb00cc406de0a3201b781c5806de019201b78066806de014e01b780d280662034f05a100d3c0d5c034f021d00d3c0094034f01ad00d3c0104034f00d300d3c087c034f037d00d3c069c036f038100dbc176c036f05dd00dbc11ec036f01d100dbc0ca4036f01e900dbc0dc4036f006100dbc0194036f00b100dbc00ec036f034300dbc0034036f07a902324069e027a01a781be8069e0b4201a781ab8069e043a01a780128069e035a01a780208069e0aa601a780698069e036201a782868069e09fa01a7828c8069e070e01a7810f8069e036e01a782a78069e0aa201a782258069e097e01a7823c8069e10ca01a780f48069e0b9e01a781808069e03be01a780148069e096e01a781438069e034e01e381bd8078e027e01e383158078e0fb201e380368118a034f013900d3c0df4034f050d00d3c13f4034f051900d3c034c034f055300d3c0e2c034f01db00d3c0664034f037700d3c069c03c702d500f1c0d74018101df82a88077e0a9e01df82a98077e071601df81c38077e028201df80a18077e033201df80d5805e2036f013900dbc04f4036f037d00dbc0094036f01ad00dbc0104036f055300dbc034c036f01b100dbc1434036f04fd00dbc1464036f038700dbc0d54036f06c100dbc06dc03bf05c900efc0c0403bf01d100efc06e403bf083500efc1bb403bf087b00efc1a9c03bf06a300efc1a7403bf069700efc06cc03bf01e900efc077c03c7037b00f1c04fc03c7024300f1c091c03c7035b00f1c099c03c7032900f1c0dc403c7006100f1c019403c7017d00f1c1c2c03c7003b00f1c011402e901df80208077e0a1a01df828c8077e01a601df82a98077e071601df80128077e03b601df80928077e03be01e380318078e00c201e382738078e019201e380668078e00aa01e380b48078e033201e383cd8078e034a01e3805c802a203bf00af00efc06cc03bf038b00efc019403bf00b100efc067c03bf003b00efc064c03bf034300efc0dbc03bf07a900efc18dc03bf042f00efc0f1c03bf070100efc1b4c03bf06f503454076e0a3201db80698076e0aa601db81c58076e06fe01db80a38076e037601db80d48076e00c601db80668066203a3013d00e8c010403a3050d00e8c146403a300d300e8c154c03a3038b00e8c0e1c03a3014100e8c050c03a301bb00e8c018c03a3006100e8c139c03a300cd00e8c015403a3019900e8c05a403a3019d00e8c06ac0e8d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6f500f7c1a3c03df069500f7c1a6c03df06a100f7c136403df06ab00f7c088403df037b00f7c07bc040705550101c155c040706f30101c2104040705a90101c16ac040706e90101c14a40db901ef835c807be03ee01ef826b807be0d6e01ef8266807be08a601ef809e807be098601ef809b807be06fa01ef823f807be10ca01ef82e7807be060201ef809c807be043a01ef806a807be004a01ef810f807be06ae01ef81bf807be040601ef8014807be097601ef815b807be050e01ef8103807ba044301e90110c0d540443062d0110c091c044302cf0110c099c0443065501944081e06ee020780928081e05aa020781148183a040706b90101c07dc040701370101c04f40407037d0101c00940407) (ReplayFast.packedGroup 2 0xf7c02bc03df06b900f7c1adc03df079f00f7c09c403df05a100f7c0df403df013d00f7c04dc03df013900f7c07dc03df04d700f7c132c03df045100f7c0fa403df04cd00f7c114c03df047f00f7c1ac403df04c300f7c219403df06d300f7c1b0c03df05cf00f7c1a2c03df06cf00f7c0c0403df))))
def a7 : List (Nat × Nat) := [(69,0x3801780bb05802b813c09d04802000fa07403901c40dc06903301800a004c01d80c005e02c010007c02c011), (99,0x1c58d8255408f03b81c80e006d034019e0cd06302ec15c09e04c02400e806c034018009c03e01d80e006402000f806402c00e), (211,0x101072038019a0c105f02ec1700ae050827810007e03e81e40e206002000c005e01f), (214,0x12008003c81d00e204f0248114070030017808002200e), (219,0xbb05702000fa07403701b007c03b01800bc03600e), (232,0x1760b7057027813008003f01f40f207203881bc0c005101d80dc06002f010007c03200e), (237,0x2ec16e0ae04f02000fa07903881b00d005001d80dc06002f010007c02c00e), (239,0x8003e81e40e60710378144078038), (241,0x2ec15c09e04001f40e806e03600ec06002f010007c02c00e), (243,0xbb05b82b813c08003f01e40e807103701b40c005101d80dc06002f010007c032011), (246,0x2ec16e0ae04f02000f207403881b80d005001d80dc06002f010007c02c00e), (247,0x1c408083901c00cd06082f81760ae050827813a08003f01f00f2071037818006e03001780b003e011), (250,0xb883801900bc05c02c015c09004601800a004801f00c005e02c010006402200e), (272,0xff07b03c81dc0ec067833417c0bc05d82c015a09d04901f807602c)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x611007ec1eac01fb07e102334022e0006008b810f8022e022a008b80b58022e004a008b810e8022e0c3e008b80098022e06ae008b82858022e0082008b8045803f6072200fd835e803f60c5200fd809e803f601e200fd8073803f6097200fd819b812f201cf000f0073c00ec01cf004f0073c054401cf00470073c039c0c21008b810e8022e0c3e008b80208022e0a16008b806b8022e043e008b80b58022e004a008b80b08022e0716008b81388022e06ae008b82d08022e06fe008b81b38022e0d6e008b835c8022e01fa008b81018022e044a008b82688022e08ae008b82678022e067a008b82408022e03d2008b84258022e0b9e008b81ba8022e05f6008b81158022e06ee008b81238022e0492008b80f18022e028a008a8124c141c049303830124c012c0493036d01874091e00ce024780568091e00c6024780648029a045704810115c07a4045703ed0115c1344045703550115c0dfc0457014f0115c18440457037b0115c03cc0457062d0115c090c045704bd0115c0b2c045702cf0115c1654045702d70115c16c4045702bd018740896015e022581ab80896043e022580b580896004a0225806b80896043a0225830f808960082022581018089602c202258138808960b42022581aa8089606fe022581b380896066e022581f280896089e0225826480896089a022582638089608fa022581f1808960d8a022583698089603d202258361808960d1602258425808960dea022582e7808960d1e022581ba8089606020225834a808960d36022583508089609b202258112808ae0456024780a58091e0116024781bd8091e0252024780968091e0ab6024783168091e0d9e024781678091e0de60247835681b5a045703770115c0c04045703750115c13240457044f0115c01040457050b0115c035c045700250115c03c4045700f30115c0514045704c10115c12e4045701e30115c196c045702870115c1414045702d50115c0d74045702290115c0294045704670115c02cc0457000d003e4089608fa0225826480896089e022581f28089606fe022580a7808960c22022581bd8089601e202258260808960cb60220807ec02bc01fb06b7007ec087401fb061f007ec010401fb050b007ec087c01fb016b007ec009401fb0161007ec0e2c01fb0271007ec0d5c01fb05a1007ec0dfc01fb037d007ec04f401fb0137007ec04e401fb0225007ec115401fb04d1007ec0fb401fb0457007ec0fac01fb04cf007ec1acc01fb033d007ec120401fb04c5007ec1b4c01fb06c3007ec07a401fb068b007ec212c01fb06f5007ec173c01fb06cf007ec136c01fb06ed007ec21ec01fb06a7007ec1a8c01fb069d007ec1a5c01fb00fd0115c0ddc045701430115c07bc0457035f0115c01b40457000d0115c00ec0457004f0115c01fc0457004d0115c140c00f900fd8351803f60d3a00fd834b803f60d1e00fd834a803f60d3600fd835c803f6008200fd8285803f601ae00fd8012803f606fe00fd8115803f60d8e00fd8079803f6001e00fd801d803f6009e00fd8032803f602a200fd8023803f60cca00fd8031803f6028e00fd807e8091e00aa0247809681cd2045706b70115c0bec045706b90115c01040457050b0115c035c045700250115c0a1c045702d70115c0b54045701ef0115c0d74045702290115c0034045707eb0115c1d6c045700630115c02cc045700c9005440896015e0225809b80896027a022581be808960d720225835b80896043a0225830f8089600820225806b80896043e022580b580896004a022580b08089604e2022581ab808960b420225819b8089607ca022582278089609920225822680896098e0225823e8089607c60225836280896098202258369808960d8602258432808960d1602258367808960b9e0225837a808960602022583478089604420225834a8089606f60225834d808960d420225826c808960d5602258112808ae018e022b82ac808ae0ab6022b8379808ae0d5a022b836b808ae0b52022b82d5808ae0dd2022b829481b72044b04db0112c1bb4044b087b0112c1a9c044b06a30112c1a74044b06970112c1a3c044b06950112c1a6c044b06a10112c1364044b06ab0112c0df4044b06b90112c1adc044b03770112c050c044b01ef0112c1f84044b000d0112c0484044b02b70112c0a1c044b003b0112c1bcc044b08670112c0194044b06dd0112c015400c501ef8380807be0b0a01ef8114808f2018f00250063c035c018f00410063c069c018f037f0063c031c028d01a7828c8069e071601a780aa8069e035201a780318069e019a01988063c02bc018f03e30063c0f94018f044f0063c1134018f04db0063c1bb4018f087b0063c1a9c018f06a30063c1a74018f06970063c1a44018f06f70063c1a34018f06d50063c1b4c018f068b0063c1bd4018f068f0063c1a54018f069b0063c1a84018f04d90063c1aac018f013d0063c1304018f01390063c0df4018f04fd0063c1464018f00410063c142c018f00d70063c0094018f038b0063c0da4018f00f30063c12e4018f02870063c219c018f00c700d3c02c4034f019f00d3c0664034f00cb00d3c02a4034f035d00d3c01b4034f02d500d3c0b6c0e01011580098045600060115810f80456043a011581ab80456022a01a780128069e034e01ef806a807be040e01ef80f781ad2040f06bd0103c18a4040f013d0103c03c4040f018f0103c12ec040f0335025e407be043a01ef806a807be008201ef806b807be004a01ef8138807be06ae01ef82d0807be0d6e01ef835c807be03de020780fb8081e09ae020782668081e08a60207823f8081e03d2020784258081e0b9e020781808081e0406020781038089606ee02258092808960c1e022582c2808960452023c8103c11fc040f04530103c1334040f03e90103c135c040f037f0103c1844040f014f0103c03c4040f037b0103c130c040f065b01104080e02aa020380ad8080e00c6020380648029a03ef035500fbc0b4403ef033500fbc120403ef01e900fbc0bb40c5d) (ReplayFast.packedGroup 3 0x3b70045c184401170185039e4004e04e2001380018004e043e0013810e8004e06ae001382d08004e06fe001380098022e022a008b830f8022e02c2008b80b58022e0716008b80128022e011600fd835a803f60e8a00fd835e803f60c5200fd809e803f601e200fd807e8089608ae0225819e80896093e0225824080896097a022582c88089603d2022580078089610960225801d808960b9e022580a88089605f602258308808960f56022583f0811aa01fb06b5007ec18a401fb021f007ec05ac01fb021d007ec187c01fb0271007ec0d5c01fb05a1007ec0cdc01fb044f007ec11f401fb04b9007ec126c01fb01e9007ec003c01fb0591007ec212c01fb003b007ec173c01fb0151007ec0c0401fb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3fd007ec035401fb0401007ec03f4044b00d30112c0454044b05110112c0fdc044b03f50112c16140ed5008b81cc8022e0a26008a808ac0dfc022b0085008ac04c4022b00a7008ac056c029500fd809e803f6102a00fd8045803f601aa00fd8200803f60aa601ac8045c0e1c011703b90045c0e64011703ad0045c0cd4011701230045c040c0117) (ReplayFast.packedGroup 0 0x1fb013d007ec205401fb008b007ec00bc01fb06bb007ec0e4401fb))))
def a8 : List (Nat × Nat) := [(9,0x4041c80e0066830417c0bb05c02b814209e04001f80e206002000c005e01f), (69,0x4041c00c8060826012008003f01e40e206e0300140060010), (99,0xe2c0ff07c03d81ce0e407003341760ae04f026012008003e81e00e807103781b00d006001d80dc06002f010007c032011), (115,0x26012008003881b80a004902280e006002000c805802200e), (126,0x10107003201820ba05c02c015c09804802000fc079038818009e030017808003e018), (138,0x5702000fa071037014007c03b01800bc05a00e), (211,0x17105d827810007d03a01b007c03b010007c02c00e), (247,0x5f82e783a01ce0b805b82c015a028), (251,0x4041fa0e0066830417609d03f018007602c), (257,0x17105d82b813c06e01f00ec06002f010007c02c00e), (259,0x7142020e0066830412008003f01f00f2071030010006002f010006402200e), (291,0x11905d82b813c06e01f00ec06002f010007c02c00e), (292,0x8c03e41ec0e805c02600f007501c0080032016)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x26f832d8130a012b0363004ac0214012b00950137c02d4014d026d8020809b6004a026d82a9809b603ce01e28130c1ad404c3050d0130c035c04c306bb0130c1ae404c306b70130c0e1c04c3040d0130c101404c303bd0130c0fcc04c304070130c014404c304030130c1b0404c306910130c196c04c306970130c1ee404c3069d0130c102c04c306a30130c154c04c306a70130c06c404c3087b0130c1bb404c302610136c02dc04db00bb0136c029404db01830136c05e404db066f0136c045c00b900eb8078803ae004a00eb82d0803ae06fa00eb809b803ae027200eb80a0803ae028600eb803c803ae008200eb80e8803ae01d6026d8125809b609ae026d8240809b605a2026d80f4809b605da026d82fc809b6064e026d82ca809b604ce02448125c00940497050d0125c035c049703870125c1684049703550125c1cec0497017d0125c132c049704510125c0fa4049704530125c0f9c0497047f0125c130c049707b70125c07a40497024d0125c0b3c0497057b0125c084c049707c90125c1fb4049703530031403ae004a00eb80e8803ae008200eb80a1803ae06fa00eb8078803ae0a1a00eb806b803ae070e00eb8125803ae02fa00eb822a803ae07d600eb8267803ae01d6026d804c809b6013a026d80c0809b600c6026d8030809b60e8e026d802a805a202fb038700bec1e4c02fb031900bec196402fb038300bec0cc402fb037100bec0e1402fb006100bec05f402f1024b81f3803da03a3050d00e8c146403a301df00e8401e601ae007981c3801e60b42007981aa801e6081a00798202801e607e2007981dd801e6077a007981f9801e6080e00798201801e600ba007983db801e60f72007982aa801e6059e007982bd801e60816007980dd801e600f2024b81fb8092e03d2024b81268092e0426024b81fa8092e06a607f0807ec02bc01fb06b5007ec035c01fb06bb007ec1ae401fb06b7007ec168401fb037f007ec0e7c01fb0397007ec20e401fb0399007ec0ecc01fb03b1007ec0e7401fb068d007ec010401fb06c1007ec1bdc01fb0691007ec1a5c01fb069d007ec1a8c01fb06a7007ec21ec01fb06ed007ec03f40497024b0136c09b404df03af0137c00bc04df02030137c052c04df06110137c049404df01170137c0e8404df066b0137c09340745026d8057809b6073e026d81ce809b6072e026d841c809b60d1a026d837b809b60d22026d834b809b60d3a026d8351809b60d4e026d843d809b60dda026d81d9809b60762026d8360809b60772026d827e809b60a1a026d81c3809b60b42026d81aa809b60f6e026d83de809b60cb6026d8167809b60af6026d82a9809b604d6026d81d1809b603d2026d8126809b60426026d81d0809b604d2026d8036809b6024a026d8198809b6070a07d88135c146404d705530135c0dfc04d700850135c04c404d7001f0135c052c04d700170135c06a404d701170135c20041069024b80578092e0b42024b807e8092e073e024b81ce8092e072e024b841c8092e0d1a024b837b8092e0d22024b834b8092e0d3a024b83518092e0d4e024b843d8092e0dda024b81d98092e0762024b83608092e0d6a024b81cc8092e0082024b81dc8092e0d76024b835b8092e0b22024b81bf8092e0496026b8130809ae076e026b83de809ae05a2026b83c9809ae0632026b81d7809ae0b2a026b8193809ae102a026b8176809ae05ce026b812b809ae0b9e026b8180809ae0452026b83b9809ae065e026b8131809ae038a026b82dc807fa04c306b50130c1ae404c304fd0130c143404c300d70130c1aec04c303870130c154c04c301e30130c06c404c3012d0130c051404c308350130c01d404c3016503ec4092e0d6a024b81cc8092e0082024b81ca8092e073a024b81d98092e072e024b81cf8092e0772024b835c8092e09fa024b82868092e01ae024b835d8092e0d6e024b81c38092e0b42024b81aa8092e06ce024b80178092e075e024b83db8092e0f7a024b832d8092e059e024b82bd8092e0aa6024b81158092e0746024b80f48092e049a024b81098092e0742024b81348092e00da024b80928092e0662024b81c281f62045706b90115c1464045705530115c00bc045703690115c1ad4045700410115c13f40457050d0115c0e1c045703630115c0214045701310115c1ecc045700f50115c0634045704eb0115c13dc0457070d0318403f6015e00fd81cf803f6073a00fd81cb803f6107200fd8346803f60dee00fd8348803f60d2e00fd834e803f60d4600fd8353803f610f600fd8376803f6076600fd81d8803f60d8200fd835a803f6073200fd8020803f6072a00fd81dc803f60d7200fd827e803f60a1a00fd806b803f60d7600fd835b803f6070e00fd81bf803f606ce00fd81be803f6027a00fd809b803f6027200fd81d7803f6106a00fd83de803f60f7200fd82ac803f6025a00fd808e803f60a3200fd8072803f6019e00fd80dc803f6028e00fd8015803f6005a00fd8051803f6035200fd83ec803f6033200fd80b381eea019f06b50067c1434019f01370067c04e4019f08350067c1564019f06b90067c13f4019f012d0067c0474019f00410067c1464019f00e50067c04f4019f06bb0067c1adc019f03690067c033c01fb01d1007ec063401e9001380018004e043e0013810e8004e06ae001381bf8004e002600fd835d803f60d7a00fd8314803f6005e00fd809e803f6102a00fd807e808ae0c3e022b80b0808ae02d6022b80fa808ae001e022b801d808ae02a2022b80a5808ae0c22022b81bd808ae0262022b83f0808ae044a022b819b808ae0902022b8235808ae03d2062a8112c11f4044b04670112c07a40c5501f5825c807d6066e04bc807ec087c01fb06bb007ec1af401fb0629007ec205401fb013d007ec00bc01fb0271007ec087401fb0357007ec168401fb037f007ec022c01fb00fd00fac081c03eb018f00fac128403eb00d300fac045403eb047500fac07a403eb01f50112c052c044b06110112c0dec044b01250112c18ac08bd) (ReplayFast.packedGroup 3 0xf10075c03ac04c302610137c010404df02470137c09b404df026f0158c0494056301450158c09f4056302a30158c0934056304810158c11ec04fd02a3835d80a8e0d6e02a383e48118204ff06bb013fc1adc04ff0477013fc0f2c04ff0435013fc11fc04ff065b03dc409f606c6027d828a809f6010a027d8053809f6016a027d8318809f60122027d8281809f6006a004c8137c03ac04df026d0137c009404df00d70137c010404df02470137c080c04df00f10137c143404df05a10137c0dfc04df014f0137c079c04df05010137c141c04df05050137c0e0c04df004d0137c00d404df00950137c09bc04fb04d7013ec120404fb02d102fc409be0b42026f839d809be0496026f83c9809be08a6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4790130c06cc04c306c10130c1a5c04c308350130c1a7404c306ed0130c1a8c04c3087b0353401e602720079809b801e6027a007981be801e60b4200798206801e6077a00798203801e608060079802e801e60f720079808e801e6081600798096801e201d700250075c1ad401d7050d0075c035c01d706bb0075c1ae401d706b70075c168401d7) (ReplayFast.packedGroup 0 0x4c3))))
def a9 : List (Nat × Nat) := [(9,0x2020e407003341820be05c02b814209e04001f80e206002000c005e01f), (60,0x4001c80e0066830417c0bb05b82c415c09e04e826010007e03c81c40de06001d80dc06002f010007c03000e), (74,0x2b80dc03e01e00ec06002f016809001c00c), (103,0x75638187101c80ae04f026010007e03e81e40e407103781800a204c01800bc04402000f8064024010), (117,0x7102000e407003341820be05882b813c09d04c02000fc07903881800a2030017808003e011), (126,0xe204001c80e0066830417c0b805882b813c09d04c024010007e03c81c40c0030017808003e010), (190,0x8003fc1fa0ee066830417c0bc05d827810007e03c81a007c038010007c02c00e), (232,0xbb05b82b813c09804001f80fa07903881bc0c005101d80dc06002f010007c03200e), (250,0x8083801900c103f01e00c0048), (274,0x1f00ec070033418209d03c0180058028), (277,0x71013008003e81e40e2060028813006002f016808804001f00c804802000f), (293,0x2000ff07703901c00cd06082f81760b705882b813c09d04001f80f807903881a00c004e01d80dc05e02c010007c02c011), (304,0xf2072038015806a03301900c002c), (309,0x1d58e060e404001f40f2071037014007c03b01b80c005e02d), (310,0x5d82dc15c09e04001f80fa07903881b80c005101d80dc06002f010007c032011), (318,0x2300ae04c01c40dc06c02880f807603801800bc05a02000c805802200e), (319,0x7102000ff07903901c00cd05f02f015807e03e018009c02c), (337,0xe204001c00cd05f02f015007e03e018009c028)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xeb81c2803ae00da00eb809281f6200f30123003cc204c00f301850308400760546001d82d08007606aa001d81bf8007606ce001d835a800760d6e001d835c800760d76001d806b8007601fa001d80128007601d6001d803c8007602e6001d8020800760406001d80a5800760c22001d81bd80076024a001d808b80076023a001d815d800760586001d8125800760a82001d83e0800760162001d80558007600c6001d801e800760076001d82738007600a6001d81a2800760012001d8000800760e3a001c8161c0dfc058700250161c035c058700410161c080c0587014b0161c0dec058702470161c0d54058703630161c1454058700850161c029c058700b10161c02ac058700b50161c060c058700630161c01840587003d0161c1df4058703530161c139c058700550161c014c058703450161c061c058702d10161c17dc05870597010940aee06f602bb808a80aee0252024a8151c1cec09a1024b80578092e0b42024b81308092e03d2024b81268092e0562024b82318092e085e024b81e38092e0c86024b83608092e0da6024b841a8092e0d16024b83768092e0dea024b843d8092e0e02024b83538092e0d2e024b835181a7202e705a100b9c0dfc02e7040d00b9c043c02e7040b00b9c0b4402e7031900b9c0c9c02e7037b00b9c0bb402e7014b00b9c0fdc02e7015b00b9c0214014d010f80288043e0d22010f834b8043e0d3a010f83518043e0d4e010f843d8043e0dda010f82038043e080a010f83608043e070e010f82a98043e04d6010f80d88043e07ee010f81268043e07ea010f80368043e004600a4803cc03f400f30025003cc1aec00f306b9003cc1adc00f306b5003cc168400f3037d003cc04f400f300790087c0104021f010f00b9c05cc0497024b0151c135c054704810151c0b44054702ed0151c07a4054705f90151c0c9c054705950151c099c0489024b835d8092e0d72024b835b8092e0d6a024b82d08092e0e76024b812580a8e04fe02a3809280a8e049a02a280b9c043c02e700fd00b9c009402e706b500b9c03ac02e706b700b9c1ae402e706bb00b9c01e402e7002900b9c010402e7013900b9c04dc02e7013d00b9c143402e700d700b9c168402e70173015dc1154057703ed015dc115c057703eb015dc133c057704d7015dc12f4057704c5015dc0adc0577012f015dc04fc0577011d015dc05f40577009d015dc025c05770063015dc00f40577003b015dc014c05770019015dc00040e65017d8042805f60a2a017d81b1805f60c62017d8048805f60efa017d8281805f6002a017d816181cca02e7010f00b9c1ad402e706b700b9c1ae402e706bb00b9c03f402e7002500b9c01e402e7013d00b9c0df402e700eb00b9c168402e7073b00b9c05f402e70173015dc0b4405770319015dc0af405770327015dc0cc405770447015dc0b9c0577030102e7405ce027e017381bb805ce06fe017381b1805ce04ae017381af805ce0d720173828a805ce0d6a01738020805ce0a1a017381c3805ce04b60173815d805ce013201738283805ce02e6004a815ec1aec057b06b7015ec0b44057b0319015ec1ee4057b0327015ec1924057b0561015ec0b9c0b9d02bb808e80aee027e02bb81bb80aee06fe02bb81b180aee04ae02bb81af80aee0d7202bb828a80aee0d6a02bb802080aee027202bb809b80aee027a02bb801280aee0a1a02bb806b80aee070e02bb826580aee08a202bb812d80aee0e6202bb804e80aee030202bb803180aee00c202bb802a80aee06e202bb83348044a02fb002500bec00a402fb004100bec0df402fb050d00bec035c02fb05a100bec05f4057703e7015dc04ec0975010f835a8043e0d6e010f835c8043e0d76010f807e8043e004a010f803c8043e0082010f809c8043e026e010f809e8043e06fa010f80758043e0a1a010f806b8043e070e010f82d08043e0716010f82a98043e0a32010f80dc8043e021e02bb81bb80aee027e02bb809280aee0f6a02bb812d80aee057602bd824080af6049a046a815dc1aec057705a1015dc1cec05770261015dc07a40577024d015dc10c405770461015dc190c0577086501374096e06fa025b80128096e0d76025b835b8096e0b22025b835a8096e01ae025b835c8096e06fe025b81b18096e010a025b83188096e04ae025b80488096e06b6025b82818096e09de025b81a28096e002a025b815d8096e057a025b81618096e0592025b812d80b3607d602cd826781e5204b7073b012d40b2606c602c9809e80b26097e02c981ed81e52058706510161c00040587004f001d40af606c602bd82c080af6078602bd822580af6047602bd83ca80af6068602bd832880af6009e003a815dc15b40577064f02cc4096e0d6a025b80208096e0d76025b835b8096e06aa025b83db8096e04de025b81678096e0af6025b818f8096e0426025b81988096e06a6025b812d80aee00c602bb811d80aee00ce02bb81a180132021f06bb0087c03ac021f00250087c1ad4021f06b70087c1ae4021f00790087c0104021f01b90087c154c021f01390087c04dc021f013d0087c0df4021f050d0087c035c021f03870087c076c021f006b0087c0dec021f02bb0087c1154021f03eb0087c133c021f04810087c1cc4021f024d0087c11ac021f006d0087c1fac021f07f10087c0324021d02bb835a80aee008202bb828680aee01ae02bb835d80aee0d7202bb835b80aee070e02bb82d080aee0e7602bb813080aee03d202bb812680aee056202bb815d80af6088a02bd825f80af607b602bd823080af60e6202bd803680af60fd602bd83f880af60192010e815dc07a40577073b015dc1ad40577050d015dc035c057706bb015dc1ae4057706b7015dc0e1c05770865015dc173c0577026f015dc0c040577034b015dc0f84057703c5015dc190c0577032b015dc01b4057707eb015dc0dc40fdd02b182bf80ac60b0602448137c1aec04df06b90137c1adc04df03550137c1edc04df05cf0137c0b3c04df057b0137c0c0404df02130137c09a40661) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2c9819680b26062a02c9818b80b260b9e02c9817f816c202bb050d00aec0e7c02bb039700aec0eb402bb065b00aec195402bb012300aec0cac02bb061100aec0e1402bb015d005e40b0e081a02c381de80b0e07e602c3820580b0e0caa02c3832d80b0e065602c3819680b0e062a02c3818b80b0e0b9e02c3817f816c201d700eb0161c05cc058700790161c1264058704bd0161c0f640587044303db405ce081a017381de805ce07e6017383db80fea01fb03b9007ec0e7c01fb0397007ec1edc074d00eb8069803ae022a00eb82a9803ae070e00eb8286803ae09fa00eb8087803ae008200eb803c803ae097a00eb81ec803ae088600eb823a803ae0caa00eb832d803ae049a00eb8195803ae08be) (ReplayFast.packedGroup 2 0x3ae102a00eb809e803ae005e00eb8069803ae01d600fd8161803f602ba00fd807e80b26031e02c9824c80b26097a02c981ec80b26088607b680aec0b0c02bb081500aec198402bb04fd00aec0574059303b90164c00a40979015d8161805760082015d80ae80b26005202c981ec80b26088602c9825d80b260caa02c9832d80b260656))))
def a10 : List (Nat × Nat) := [(14,0x7102000e407003341820be05c02c415c09e04e826012008003f01e40e206001800bc04001f), (60,0x8003e81e40e206e0280124060019), (117,0x10007903901c00d406783201820be05882b813009004001f80f2071030013c08a03b01800bc04001f), (135,0x7203801820b1057026010007d03c81c40dc06002800f807603701800bc03000e), (185,0x8003c81c80e006a033c17c09803f018006c018), (190,0x12c04801c80e206c03501980c805001d80e006e03001780b404402000c804802200e), (293,0x1e40ec072038019a0c105882740d40660320180058028), (301,0x38812c08003f01f00e8072038019a0be05e02e01620ae04f027413009003f01c40de06c030014007803801800bc05a028010007c032011), (311,0xe204001fe0f207703a81c80cf06682f81780a204e824811807e), (337,0x4001e60e005f02780fc060), (344,0x1d80bc056828c11802c), (349,0x3c81c80e006683041620ae04e82000fa07103701b40cc064030014007c03b01800bc05000e), (350,0x7102000ff07e83c81dc0e4067833417c0bc05c02740fc07c), (353,0x8003c81c80e006a033c17c09803f01f00c0018)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6d00c7c0034031f00a500c7c0134031f00b300c7c140c00f90145835a805160b42014581518051601fa0145802080516035a0145806b805160d760145835c805160d6e014581bf8051604b6014580128051601e2014580798051602e6014580c780516059a0145832d8051609820145825a8051608ee0145817b80516049a014583098051608c2014581c18051600da014580068051603c60145805280516028a02dd805981d6a059b06bb0166c1ae4059b06b70166c110c059b044f0166c10d4059b02f70166c07a4059b06130166c0ac4059b03830166c0dec03c5018f835d8063e0d72018f835b8063e031e02cd826080b36096a02cd823b80b3605ee02cd830980b3603d202cd819880b360b2a02cd81c180b3604ce02cd80f180b3606f6024480c7c1aec031f06b700c7c1644031f06b500c7c035c031f02a300c7c063c059b08170166c0bdc059b032b0166c0dc4059b06550166c0184059b056f0166c02c4059b02630166c0d740149018f82d68063e02ba018f80c780b36089e02cd823e80b3606f202cd80f4809ba04b700af012dc1ad404b700d7012dc1aec04b706b9012dc1adc04b702a3012dc0dfc04b7039f012dc0e5c04b70839012dc0ec404b7039d012dc0ed404b700eb012dc1a3404b706c1012dc0bdc04b7002f012dc205404b706f7012dc184c04b70691012dc165404b70383012dc1a5c04b701b1012dc078c04b7069d012dc0dec04b7012d012dc04c404b706a3012dc0e8c04b706a7012dc07a404b7087b012dc091404b706ed012dc090404b706d1036f403f606fe00fd8206803f6073200fd81f9803f601e200fd807e8096e0cb6040280d6c1ad4035b02a300d6c1684035b037f00d6c0df4035b013d00d6c04dc035b013900d6c03ac035b002500d6c03f4035b050b00d6c0104035b01ad012dc096c059b04550166c0fac059b04cf0166c0b24059b04810166c0934059b046b0166c01b4059b000d0166c00ec059b004f0166c01fc059b004d0166c140c00f902c9835a80b26008202c9828580b26004a02c9835c80b260a3202c981c580b2601ae02c9835d80b26026202c9808280b260a0a02c9827c80b260f6a017c8082c1ad4020b00410082c142c020b00250082c1ae4020b05190082c0e2c020b00d70082c1aec020b01310082c18c4020b00970082c1ed4020b003b0082c003c0209025b809e8096e06fa025b835d8096e0d6e025b82c88096e0546025b81bf8096e04b602c9822380b2607ba02c9826080b2605ee02c980ae80b26066202c9819580b26063e02c9819080b260b9e02c982d880b260b7202c982da80b2604c602c982ea80c3204b706b5012dc0dfc04b702a3012dc0df404b7013d012dc03f404b70041012dc03ac04b70025012dc1aec04b706b7012dc164404b700d7012dc096c059308170164c0bdc059303310164c0cac0593031f0164c0dc4059306550164c0184059305610164c15bc059300650164c173c059302630164c00ec059302290164c00340c85025b835a8096e06fe025b81518096e06fa025b809e8096e01fa025b80208096e0a16025b80758096e004a025b809b8096e0d72025b828c8096e0716025b806b8096e0d76025b80ae8096e031e025b82268096e098e025b81f18096e06c6025b80988096e04ae025b81af8096e021a025b81bb8096e04b602c9804b80b260f6a02c9801d80b26001e01048086c1ad4021b050b0086c1ae4021b037f0086c051c021b01590086406b60d6a01ad81bf806b60b4201ad8151806b606fa01ad809e806b601fa01ad8020806b60a1601ad8075806b6004a01ad809c806b601ae01ad835d806b60d7201ad835b806b6028601ad80b9806b6035a02c9824080b2608aa02c981f580b26099e02c9812680b2608d602c9803680b26001a02c983f580b260eb602c9803180b26016602c98064802a2035b037f00d6c1684035b02a300d6c04f4035b00eb00d6c0df4035b00fd00d6c05cc035b014300d6c0504035b06b500d6c0104035b050b00d6c0094035b013900d6c04dc035b00d700d6c1ae4035b06b700d6c06b4059304450164c12fc059303db0164c1304059304770164c0bdc0593024d0164c0cac059304610164c0dc4059307eb0030406b60d7201ad828c806b6071601ad835d806b60d6e01ad8151806b6031e01ad840b806b605ee01ad8198806b6065601ad81c4806b606e201ad832a806b600c201ad8319806b6033e01ad81c180662031f06bb00c7c16b4031f015d00c7c113c031f047d00c7c07a4031f08650137405ce01e60173835a805ce008201738285805ce004a0173806b805ce0d760173835c805ce020a005880aec15ec02bb02cf00aec1aec02bb06b700aec164402bb06b900aec0d5402bb02f700aec179402bb033100aec0c4c02bb059900aec09a402bb023500aec084c02bb01e9012b403f60d7600fd835b803f60b2200fd835c803f606aa00fd8206803f6077a00fd81f9803f6081200fd8201803f60f6e00fd817b803f6059e00fd82f2803f60af600fd8198803f6062600fd82cc803f604d200fd811a803f6042600fd80f48095a01d706bb0075c1ae401d706b70075c0d5401d703b90075c0e7c01d703970075c0ed401d703af0075c1edc01d702f70075c1e2c01d702cf0075c179401d7057b0075c09a401d7031f0075c0c4c01d702130075c173c01d702d90075c07a404ad001d8009800760546001d8001800760b42001d813a80076043e001d810e8007606ae001d81c380076003a00eb81c8803ae072600eb835e803ae0d7e00eb8314803ae050200eb8017803ae027a00eb840a803ae01d600fd80ae803f6024600fd8308803f6030a00fd807e805ce058601738289805ce0206017380c7805ce02ea017381dc805ce0752017381db805ce07060792807ec205401fb013d007ec154c01fb0079007ec05cc01fb050d007e405760942015d825e8057607b2015d8221805760caa015d832d805760656015d819680576063e015d8190805760b9e015d817f816c201fb0399007ec06b40801) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x11500c7c080c031f069100c7c0e8c031f014b00c7c1844031f069700c7c0934031f012900c7c04b4031f069d00c7c0e84031f06a300c7c046c031f06a700c7c20d4031f06ed043d405160d6a0145806b805160d72014581bf80516080a014581cc8051600a20145836080516004a0145834880516022a0145834b8051607ee0145834e80516049a014583518051607ea014583538051600da0145843d80516014a014583768051602b6014580a5805160c220145809480516025a0145808d820d201fb01ad007ec1ad401fb00d7007ec1aec01fb06b9007ec0a8c01fb05a1007ec03f4028b050b00a2c0104028b014500c7c0ee4031f002500c7c05cc031f024700c7c1204031f024d00c7c11ac031f) (ReplayFast.packedGroup 2 0xc7c01b4031f000d00c7c0294031f00ab001d404660232018f80938092a01d700af0075c1ad401d700d70075c1aec01d706b90075c0a8c01d705a10075c0dfc01d7039f0075c0e5c01d708390075c0ec401d7039d0075c03ac031f068d00c7c1b04031f002f00c7c1bdc031f))))
def a11 : List (Nat × Nat) := [(14,0x1c80e0066830417c0b8057028413c08003f01e40e206002000c005e01f), (117,0x7102000e407003341820be05c02c415c09e04e824010007e03e81e00e206e030014006002f010007c02c010), (126,0x1c408003901c00cd06082f81700b1057027813a09804802000fc07d03c01c40c005101800bc04001f), (130,0x38809e04c024010007d03c01c40c005001800bc05a024010007c032011), (134,0xe202000e407103781b00d005001800bc05a0220100064024011), (140,0x3c81d80e407003341820b104e81c40d4069032018009202c), (162,0x7101e40e407003041620ae04c024010007d03881b80c005001800bc03e018), (174,0x38810007f83e41e00ee06a833417c0bc05c02c415c09d04801f80f0030), (185,0xe2027813008003e81e00e206002880c005e02d010007c032011), (199,0xae04801b80a003e01b80c005e029010006402200e), (214,0x1c408003901c00cd06082f81700b1057027813a09804802000fc07d03c01c40de06001800bc04001f), (356,0x38809e04c024010007d03c01c80e206a03301800a003001780b404402000f8064024011)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1a900a740516022e0145808e820d201ff0347007fc063401ff02a9007fc0aac01ff033f007fc0a2401ff029902f7403f6015e00fd81cf803f6073a00fd81cb803f6107200fd8346803f60dee00fd8348803f60d2e00fd834e803f60d4600fd8353803f610f600fd8376803f60d7200fd828c803f60aa600fd835a803f60a1a00fd81c3803f60d7600fd81bf803f6024600fd83d8803f610c600fd80c2803f6029e00fd8096803f6026200fd836f803f6074600fd843281b42019f00af0067c0e7c019f065b0067c0e5c019f06550067c0e74019f08390067c1a34019f06f70067c1a44019f06970067c1a74019f06a30067c1a9c019f087b0067c1bb4019f03b10067c1b04019f03950067c0e64019f06b90067c1464019f05530067c1ad4019f050d0067c0e1c019f04fd0067c1aec019f06b70067c0d9c019f01370067c04e4019f01410067c050c019f00cf007ec20d401fb00eb007ec06ac01fb0813007ec05e401fb0175007ec0eb401fb0385007ec010c01fb0329007ec1c3c01fb031f007ec0c8401fb04f5007ec173c01fb05b1007ec0e8401fb0229007ec0b6c01fb028b016a403ae0cb600eb832a803ae0d7200eb828c803ae071600eb835d803ae0d6e00eb80cc803ae032600eb81c4803ae031600eb81b7803ae065200eb8180803ae060600eb82e7803ae0b6200eb814b803ae041a02c68073c0e5401cf03b10073c146401cf05530073c0e2c01cf050d0073c0e1c01cf03550073c0d9c01cf036b0073c0b3c01cf057b0073c084401cf02170073c0d1401cf01e90073c0d4c01cf03a30073c04c401cf00850073c024401cf07e50073c060401cf01a30073c062c01cf01930073c042401cf07250073c059c01cf00ff00bb400760d72001d828c800760aa6001d81c5800760d6a001d828680076070e001d835d800760d6e001d82c88007601ae001d82d08007606aa001d81bf800760aea001d805e800760186001d8108800760026001d81a28007603d2001d82bf80076073e001d821a800760b32001d8012800760262001d8042800760122001d8179800760302001d805a800760152001d800e8039e0172073e8061c1684018705750061c02f4018703510061c1aec018706b70061c1644018702cb0061c0b3c018705b10061c0bcc018703030061c07ec018705990061c180c018702090061c098c018703430061c08cc018705690061c158c018701d700ea402f606aa00bd82b8802f60c9a00bd80f580862003b0575000ec0d44003b05a1000ec0d54003b05ad000ec0b3c003b0211000ec004c003b01e9000ec110c003b0257000ec074c003b02c103054004e0aea001381a88004e0d760013835b8004e0b42001381aa8004e0cfe001381088004e0416001380f28004e03d2001382f78004e0ebe02568007c000c001f05a10007c0dfc001f03570007c0874001f021f0007c004c001f02750007c0a8c001f001d0007c03ac001f03910007c0e4c001f06bd0007c1afc001f06290007c0a04001f002f0007c04f4001f08150007c03f4001f02c30007c02f4001f03b90007c135c001f04d50007c12f4001f02d10007c1784001f000f0061c0c8c0187003b0061c0dec0187015100a5402f6058600bd840a802f6027a00bd8017802f60b4200bd81bf802f6017a00c380a28030e01ce00c3832d8030e088600c382298030e001e00c381688030e0bc200c3801d8030e064600c380a88030e06f6014a805ec0f94017b044f005ec0ed4017b0817005ec12e4017b0655005ec196c017b07b7005ec128c017b000f005ec0cac017b049b005ec034c017b003b005ec0e14017b050b005ec0104017b04fd005ec030c017900fd840a803f6025600fd807e806b6081a01ad81dc806b6097a01ad806e806b6001e01ad808c806b602a2003a807ec205401fb0281007ec051401fb00e7007ec196c01fb0443007ec0fcc01fb00dd007ec003c01fb0119007ec0544007500e780a28039e102a00e7807e8039e035a00e7812e8039e04b600e782218039e087600e782858039e008200e6812ec0f4404bb03d9012ec142c04bb004100734096e0caa081c80d6c18e4035b02f700d6c0cac035b065500d6c15bc035b0573012e40516073e014581cb805160cb60145832a82072025703b50095c1024025704b90095c003c025700dd0095c00ec02570151008cc0dfc0233014b008cc18440233037b008cc04a402330131008c403f6077a00fd81f9803f60caa081c8075c02bc01d702a30075c168401d7037f0075c1ad401d706b70075c1ae401d706bb0075c035c01d704fd0075c03ac01fb0145007ec06b401fb025b007ec009401fb00fd0095c03c4025702cd0095c142c025700410095c063c025702030095c091c0257014b0095c18440257037b0095c0ddc025705430095c0b94025704cb0095c1144025704d30095c11a4025702f70095c0934025703130095c0c340257047f0095c0db4025700850095c04ac05fb05e5017ec012c05fb00a7017ec13b405fb00c5017ec210405fb0547017ec1514018102fb819880bee065602fb819080bee0b6a07368172c0b4405cb0319019340b36081202cd820580b360bc20792807ec1adc01fb06bb007ec051401fb00fd0166c0b3405cb02dd0172c17840f2502dd822980b760cb604c28166c113c059b065b02604096e076a025b81db8096e0bc2079280d6c0dfc035b06b700d6c1aec035b014500d6c0df4035b013d007e4051608ae0145826b8051609aa01458168805160bc2014583d2805160bf20145818d8051604ae014582e78051605f60145816c80c4a01fb06bb007ec1adc01fb00fd00a2c0bdc028b015d00a2c0cc4028b031900a2c0fa4028b045300a2c1edc098500fd81f2803f6098200fd83dc8134a01d706b90075c1ad401d704fd0075c035c01d706bb0075c0a8c01d7037f0075c06b401d700fd0075c051401d7050b0075c010401d700eb012dc009404b70203012dc052c04b70611012dc04b404b7018f012dc0aec04b70547012dc151404b700a5012dc03140181) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xff81d1803fe049a00ff81d0803fe00da00ff8092803fe0fb200ff8431803fe02ee00ff80b2803fe025a0834807ec154c01fb037f007ec04dc01fb0139007ec051401fb0835007ec04b401fb00eb007ec06a4028d00cf80578033e073e00cf81d78033e0cb600cf81cb8033e0caa00cf81ce8033e107200cf83468033e0dee00cf83488033e0d2e00cf834e8033e0d4600cf83538033e10f600cf83768033e076200cf83608033e072a00cf81cc8033e0aa600cf835a8033e01ae00cf835d8033e0d7200cf81b38033e06d200cf8067803f601fa00ff81d6803fe01ea00ff807f806b6036201ad80a2806b602ee01ad8096806b6026201ad836f806b6074601ad843281b4202ef037f00bbc03ac02ef) (ReplayFast.packedGroup 2 0xcf80578033e073e00cf81ce8033e072e00cf841c8033e0d1a00cf837b8033e0d2200cf834b8033e0d3a00cf83518033e0d4e00cf843d8033e0dda00cf81d88033e0d8200cf835a8033e073200cf80208033e0d7200cf828c8033e0aa600cf82868033e070e00cf827e8033e01ae00cf81d78033e019e00fd807e803fe04d6))))
def a12 : List (Nat × Nat) := [(7,0xe407003341820be05c02b814209e04001f80e206002000c005e01f), (9,0x7101e00dc06683041700b1057028814009d04c8248120030), (14,0x7101fe0f2072038019a0c105f02e01620ae050027413209004001f40f207103000c005e01f), (94,0x19a0bc0500274128093), (97,0x1c407f83f01f00f2072037419a0c105f02e01620a004e8264120074), (103,0x3880ff07903901c00d4066830417c0b1057027813a09804802000fc07d03c81c40c004e01800bc03e010), (115,0x3801aa0cd05e028013a09004001f40f207103000f807603701800bc032010), (117,0x1c40be03fc1e40e406a033c19a0be051027412408003f01f40e806c), (140,0x17007903901c00cd06082c413a08003e81c40dc0640300140092030), (149,0x3e01e40e407003341900c506082c413a09804802000fa07803881b80c005002280c004000e), (162,0x1d58e060e403c81c40d4069), (187,0xe203fc1e40e406a033c19a0be051027412408003f01f40e807103701b00d0030), (301,0x7f83e41e40ee072035019e0c105f028812407e), (366,0xff07e03c81de0e407001f00c004e), (370,0x10007f83f41d80cd05e02ec13a07c), (381,0x4001fe0f607703801b20ce05f02ec13c07e)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x378126800de10ca00378233800de0b9e00378367800de00da00378006800de060200378063800de0eb600378283800de0102004c801ac0cd4006b06b5001ac035c006b06bb001ac1ae4006b06b7001ac1684006b0037001ac0354006b03b7001ac01a4006b0041001ac0094006b00cf001ac012c006b0203001ac091c006b00350073c063c01cf060f0073c093401cf047f0073c021401cf00a70073c02c401cf00ab0073c02d401cf01830073c069402c500358012800d60d720035835d800d60d6a0035806b800d601aa00358020800d600d200358123800d6040600358286800d60d6e00358073800d603ce00358280800d60a0e00358282800d6009a00358006800d6006a00ff8307803fe012a00ff8126811fa01cf00d50073c0dfc01cf014f0073c09f401cf01250073c11fc01cf024d03074012e076e004b80128012e01aa004b80348012e0f3e004b835c8012e0d6e004b835a8012e01ce004b80148012e0976004b8025803fe027e00ff809d803fe08fe00ff8126803fe0c1e00ff8036803fe001a00ff83ad803fe00fe003a8025c02bc009703b70025c039c009701390025c04dc009700250025c1ad4009700d50025c0104009700690025c1144009704cb0025c1e7c0097050d0025c1ae4009700ff0025c04940097011d0025c183c009708410025c0934009704ed0025c04040097047f0025c012c021f009900be403fe076e00ff806a803fe00d200ff8012803fe0d6a00ff8073803fe005200ff825d803fe0f3e00ff835c803fe0d6e00ff81bf803fe027600ff80a3803fe08fe00ff80a8803fe049a00ff801d803fe001a060e8073c04e401cf00250073c1ad401cf00d50073c010401cf00690073c114401cf04cb0073c1e7c01cf050d0073c035c01cf06bb0073c1ae401cf06b70073c050c01cf00f70073c11fc01cf024d0073c183c01cf006d0073c003401cf07eb0073c1d6c01cf00630073c02cc01cf00c900544033e076e00cf80128033e0d6a00cf806b8033e0d7200cf81aa8033e059e00cf82bd8033e042e00cf81088033e06a600cf81a28033e03d200cf80318033e08fe00cf80328033e013a00cf80588033e0a2a00cf80428033e007a00cf80488033e028200a6801bc1ad4006f00d7001bc1aec006f06b9001bc1adc006f05a1001bc02f4006f00cf001bc154c006f0025001bc039c006f0037007fc01a401ff0041007fc03fc021f026d0087c078c021f018f0087c07b4021f01b90087c045c057500ff835a803fe006e00ff8020803fe00d200ff806b803fe0d7200ff8012803fe0aa600ff80d8803fe0a3200ff8286803fe0d7600ff835b803fe027a00ff809c803fe03a200ff80dc803fe021e00ff83da803fe03b600ff807f805de024a017781ac805de078601778225805de0862017780be805de049a04348087c04e4021f037b0087c04fc021f01310087c092c021f035f0087c01b4021f000d0087c1d6c021f007f001d403fe0d6a00ff8020803fe00d200ff8012803fe0d7600ff835b803fe0d7200ff80dc803fe01ae00ff82a9803fe036200ff828c803fe0a1a00ff83da803fe03b600ff807f8043e024a0112801bc1ad4006f00d7001bc1ae4006f0025001bc154c006f01b1001bc1aec006f0405001bc0fcc006f0051001bc00dc021f06c10087c1a44021f010f00bbc1a5c02ef00f100bbc1a7402ef040300bbc1a8c02ef065b00bbc1a9c02ef087b00bbc1bb402ef014500bbc05dc035b012d00d6c04c4035b06df00d6c0fdc035b08650368400760b42001d805e8007606fe001d8061800760026001d822980076003a044e8061c15d4018703510061c1aec018706b70061c1644018705a10061c02f4018702cb0061c0b3c018700c300d6c16c4035b038300d6c0c0c035b01fb00d6c1664035b060300d6c0824035b026300d6c0d0c035b023300d6c15a4035b056300d6c075c03a900bd82b6802f2022706b90089c1ad4022704450089c12fc022703db0089c11840227017d0089c093408ed00ff835a803fe008200ff8034803fe004a00ff82a9803fe01ae00ff835d803fe0d7200ff832a803fe01d600ff80cf803fe033600ff80d2803fe035600ff8031803fe00c200ff801d803fe09ce00ff8064803fe00aa00ff8029803fe0f3a00ff8004803fe000200ff8054803fe022600ff827881c8a006f0139001bc04f4006f06b5001bc035c006f06b9001bc154c006f0025001bc06c4006f050d001bc0e1c006f06bb001bc1adc006f03bd001bc0fcc006f0403001bc0174006f011d001bc04b4006f01af001bc03ac006f01a9001bc0684006f01a5001bc06ac006f05f5001bc05e4006f00b9001bc02ec006f00a9001bc0324006f0085001bc018c006f03f7001bc00dc01ff024d007fc1d6c07e900e780128039e0aa600e7835a8039e01ae00e7835d8039e0d7200e7835b8039e0b4200e781aa8039e06fe00e781678039e0af600e781088039e042e00e781a28039e03d200e781a98039e04ae00e781af8039e01fe00e78073806b600d201ad8020806b604da01ad80f1806b6037201ad80f6806b6022e02ba8073c146401cf03f70073c039c035b013100d6c0214035b01170312403fe004a00ff835a803fe01ae00ff835d803fe0d7200ff835b803fe027200ff8073803fe00d200ff8020803fe03a200ff8031803fe00ca003c8073c154c01cf01b10073c146401cf050d0073c0e1c01cf03f70073c017401cf01310073c021401cf00910073c13e401cf00b50073c1e0401cf00b900544033e015e00cf82a98033e0d6a00cf82868033e070e00cf835c8033e09fa00cf806b8033e0d7600cf82d08033e073e00cf81cb8033e107200cf81cc8033e076200cf81ce8033e0d1a00cf80208033e0d8200cf837b8033e0d2200cf834b8033e0d3a00cf83518033e0d4e00cf843d8033e0dda00cf80738033e019e00ff8017803fe027a00ff80d8803fe028a00ff807e803fe025a00ff841a803fe00ea00ff80b281f6201fb0519007ec0dfc01fb014f007ec1ffc01fb015b007ec032c014d) (ReplayFast.packedGroup 4 0x1bc0ee4006f040d001bc01a4006f06b9001bc1aec006f037f001bc0e1c006f033d001bc07dc006f0085001bc1ad4006f06b7001bc035c006f001b001bc12f4006f02d1001bc0e2c006f0041001bc142c006f0025001bc133c006f03eb001bc115c006f0455001bc1684006f00bd001bc0d54006f013d001bc04dc006f0139001bc041c006f04c5001bc0adc006f012f001bc04fc006f011d001bc05f4006f009d001bc025c006f0063001bc00f4006f0353001bc0d1404290035835b800d60b420035805e800d606a2003582ba800d6002600358165800d605a200358167800d6067a003582d8800d6057e003580fd80822003b06b5000ec035c003b06bb000ec1ae4003b0335000ec0cdc003b001d001ac00d4006f061f001bc0584006f016b001bc01a4006f0041001bc0094006f00370063c091c018f004b0063c0934018f047d0063c05cc0229004b82858012e08ce004b80368012e001a004b80528012e009a004b80598012e0a06007c801bc0094006f06b5001bc0104006f050b001bc01a4006f03e3001bc131c006f044d001bc04dc006f0139001bc00dc009702c90025c11f40097024d0025c119c0097006d0025c00340097003b0025c013c0097007f0025c013400970503003e400de027a00378260800de026e003781be800de098e00378362800de0d860037835a800de008200378285800de00d200378227800de0d760037835c800de0d6e003780b9800de0282003780a1800de08fa))
def a13 : List (Nat × Nat) := [(14,0x7102020ff07903901c00cd06082f81700b1057028013c09d04802000fc07103000c005e01f), (26,0x38810107f03c81e00e006683041700b1057028814009d04c8240100030), (27,0x1c408083f81c00cd06082b814009e04e826012008003f01e40e206f03000c005e01f), (37,0x2300f807002b815009803c01b80c003e01b80c005e02000c805802200e), (94,0xcd05e028013a093), (97,0xe203fc1f80f807903901ba0cd06082f81700b10500274132090), (126,0x1760ae04001f40e807103701b00d003e01d80c005e00e), (137,0x7102580e0067030416209003881b00d406603201800a004e01c00c005e028010006402200e)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10781c38041e024a0107819e8041e0fd20107803d8041e05a20107804f8041e042a010781088041e0c62010781348041e0b2e010781bd80c92017300ff005cc02f401730355005cc0d4401730575005cc0844017302cb005cc0b44017305b1005cc0cf4017302bf005cc07ec0411004382d08010e03c20043807f8010e0d6a0043806b8010e0d760043835c8010e0d6e0043805e8010e066e0043800a8010e003a004382858010e008600b980b0802e6089a00b98263802e607c600b98233802e608fa00b9828c802e609e600b98036802e60fbe00b983f4802e60ff600b9804f802e6016a00b98090802e6005600b98016802e600fa00b9800581e0a008706b50021c1ae40087001d0021c01040087050b0021c0cdc008703350021c035c00870043005cc114c0173060f005cc11fc0173006d005cc0494017307fd005cc0d1c0173002f005cc130c0173065503e94010e0d6a004380208010e0a16004381a48010e0d720043827e8010e01ae0043835d8010e0d6e004381b38010e0aa600438021802e6020e00b980d8802e60172010f822c8043e00da010f80928043e0fb2010f807e8043e02ca010f80968098201730553005cc06c401730131005cc02e4021f0117007e4041e06920107835c8041e0d6a010781a38041e005e010780838043e00da010f80928043e0fd2010f84238043e08ee010f832a81f4a020f04310083c1184020f065503e9403fe06aa00ff8167803fe0af602108021c1ae4008705190021c1ad40087050b0021c035c008706bb0021c1adc008701370021c04e400870043007fc02e401ff0261007fc116401ff011d007fc13d401ff006d007fc01ec01ff07c3007fc02cc01ff00cb0054402e60a3200b98098802e600ca00b98051802e600da00b9809281fa2014700af0051c10c4014704630051c10bc014703c70051c1b04014706d30051c20d40147068b0051c1bb4014706f50051c21ec014707010051c1a9c014706970051c1a8c0d39006580428019609f2006583c0801960c620065805c80196016a00a88021c04e4008701370021c154c008706b90021c1464008706b50021c142c008704fd0021c035c0087002b0021c00b4008700a10021c028c008700650021c017c008700ff0021c0984008704590021c0474008704f50021c01ec008707cf0021c05fc0087004300ba403fe0aa600ff828c803fe026200ff83f2803fe0aa200ff807f8041e024a0107808e8039a01ff0131007fc04e401ff0137007fc04f401ff0553007fc146401ff07e9007fc10bc01ff03c7007fc1ebc01ff07e3007fc05d401ff0631007fc010c0e190065805180196005a006580158019602720065809b801960aa60065835c801960a320065835a801960082006582858019609fa00658032803fe04c200ff822c803fe086600ff823c803fe079200ff808e803fe025a00ff8072803fe0f8e00ff827a803fe0f8600ff80b3803fe0f9e00ff80c5803fe09da072c8032c028c00cb00a10032c00b400cb002b0032c154c00cb06b90032c146400cb06b50032c142c00cb04fd0032c0dfc00cb01310032c019401ff0785007fc039c01ff012503f44039e027200e7809b8039e08c600e782178039e078e00e783998039e0fc600e782758039e0e1a06308032c028c00cb06b50032c142c00cb06b90032c050c00cb07e90032c10bc00cb03c70115400760c3a001d806a8007607ea001d81fb800760a1a001d803680076024a07e8800ac0784002b0591000ac1684002b00bd000ac0d54002b0351000ac15d4002b0753000ac0844002b02cb000ac0b3c002b05b1000ac0c0c002b01fb000ac180c002b0263000ac071c002b01bf000ac16040bdd00098057800260d6a0009806b800260d760009835c800260d6e000982d080026017a000981bf80026003a000982e68002607be0009822480026076600098268800260e820009836980026004a0009819a8002609920009834580026099a0009837a80026006e000982038002600d2000980048005604da0015808a80056031e0015823d80056049a04648004c1ad4001304070004c0104001303b30004c01a4001305cb0004c035c001306b90004c0094001304d10004c1d04001304c90004c154c001301b10004c1b34001304490004c0f7c001305dd0004c176c001303810004c171c001306bb0004c1adc0013037d0004c04e4001301d10004c0ca4001301b90004c0dc4001306e50004c0184001306ed0004c01940013087b0004c00f40013003b0004c1a9c00130009000ac0034002b0001000ac1a8c002b0733000ac1194002b069d000ac005401cf024d0073c1a5c0e05003782e6800de0d760037835b800de0aea0037833c800de0cea003783ba800de0416003783a7800de0bde003782c58095a003b06b5000ec035c003b06bb000ec1ae4003b037f000ec0074006f0457001bc0ee4006f0025001bc00d4006f040d001bc01a4006f0041001bc00dc01cf01610073c031c01cf02470073c033c01cf024d0073c120401cf0173008a4033e081a00cf82858033e08d600cf80368033e001a00cf80528033e009a00cf80598033e0a06007c8063c1ad4018f040d0063c0104018f050b0063c0ee4018f00690063c0094018f04cf0063c0fac018f04550063c04dc018f01390063c031c019f02c90067c1204019f024d0067c11ac019f006d0067c0034019f003b0067c013c019f007f0067c0134019f0503003e4031e027200c7835a8031e081a00c780208031e0a1600c780348031e004a00c782678031e07d600c7822a8031e01ae00c7835d8031e0d7200c7835b8031e02e600c780a18031e090200c781268031e08d600c780368031e001a00c783f58031e0eb600c780318031e016600c78064802a2006f06b5001bc1034006f0041001bc0ee4006f0069001bc0094006f00d7001bc1aec006f06b9001bc1adc006f037f001bc0e1c006f033d001bc07dc006f0085001bc00dc018f02030063c091c018f00a70063c02c4018f00ab0063c02d4018f01830063c069402c5) (ReplayFast.packedGroup 3 0x5350021c14bc008705510021c2034008701910084400260006000982d080026001e000981398002604ee0009835a800260d720009835d800260012004383d68010e049e004380218043e09a2010f83a08043e08ca010f823d8043e066a010f82648043e0a12010f80368043e099a010f809281fa2008701e10021c1ad4008700d70021c1aec008706b90021c1adc008705a10021c0dfc008700430087c1154021f03eb0087c133c021f046b0087c1204021f04f30087c1424021f006d0087c1454021f00b90087c1034021f01070087c0584021f07df0087c1fa4021f07fb0087c027c021f00b50087c0484021f002b0087c00b4021f007d0087c002c0f050107828a8041e09e6010781aa8041e06fe))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xe380918038e0c4600e3806d8038e01ba00e383578038e0d3a00e380ad8038e02be00e380c28038e0dc200e383518038e014e00e380528038e0e7a00e383538038e00ea00e380718043e0ec2010f81308043e0a9600ec8021c0dfc0087051d0021c04c40087014b0021c056c008701a90021c029c008701930021c0664008700890021c0dbc0087) (ReplayFast.packedGroup 1 0x38e0a1a00e3806b8038e027a00e380178038e0aa600e380218038e08f200e380d98038e08ea00e383608038e0d2e))))
def a14 : List (Nat × Nat) := [(4,0x1c4072038019a0c105f02e015c09e04001f80e206002000c005e01f), (10,0x7f83c819a0c105f02ec1700b70500274132091), (14,0x2020ff07003041580a804c01f80e206001d80dc05e018), (27,0xe203f01e60f007002f81780b805882b814009d04c8248120030), (33,0x3f015c08003f01f40e807103701800a004c02280f807403001780b403800e), (50,0x1f00b705702b010007903881b00ca03e01e00ec07003701800bc05a00e), (81,0x1e40e407002a012406a03301900c0028), (92,0x2020fe07903c01c00cd05e02e016e0a004e8264118080), (99,0x7101fc0e006082c415c09e04c024010007e03e81e00e206f03000c005e01f), (103,0x11807f038015c0a804c01f80dc06001f00dc06002f010005802200e), (113,0x1f80f807903901c00d4064031415c0ac04001f80fa07903881800a004f026011407403701800bc03e01c), (115,0x1c00a803a01c40de06c032018007803b01c00c805e02d0140064014006), (127,0x1aa0cd05e028013a08c), (131,0x8083f81c00cd05e02ec1500a004e823010007903880ec07003001780b4052026)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x690095c127c025700b90206403b6099e00ed8359803b60d8600ed81dc803b608ae00ed805e803b604ae00ed8240803b60eba00ed840c803b600d200ed806b803b6081a00ed824f803b60ebe00ed805c803b603ba05ee8045c0e4c011703910045c18a4011704bd0045c037c011704570045c1af4011708150045c04f40117002f0045c0a0c011705a10045c02f4011703550045c0dfc011703870045c048c0117033d0045c18440117038b0045c0b440117015b0045c03b4011703510045c15d4011702110045c0774011701e90045c17bc011702570045c12040117075f0045c2064011700d7024f401ce001200738314801ce0d7a0073840a801ce027a00738017801ce0726007381c8801ce0006007382d0801ce001e00738139801ce04ee0073819b801ce00e6008b80878022e0116012b830f804ae02c2012b80b5804ae00d2012a8045c000c0117000f0045c0024011700730045c043c011705a10045c09cc0117008b00764043e0b42010f813b8043e049a010f81c88043e0726010f81408043e0506010f83148043e0d7e010f81398043e01f6010f83b6804ba011700030045c16840117000f0045c09dc011700090045c01cc0117024d0045c18a4011706bd0045c20540117013d0045c00bc011703910045c0e4c011702810045c0a0c011706bf0045c09cc0117010f0045c04bc0117008b009dc04ec0283006900a0c01e40283045f00a0c0034028307e100a0c00ec028301510308404ee07e6013b81fa804ee0802013b81fe804ee0216013b8008804ee06f2013b81ae804ee00da013b82e7804ee07f6013b8180804ee0b22025e8097c07a4025f03630097c1684025f00bd0097c1954025f03550097c0d44025f05750097c03ec025f02110097c0864025f08250097c0b2c025f029f0097c0a6c025f029d0097c082c025f05b10097c0ac4025f05ef0097c07e4025f028d0097c180c025f056501594043e0aa6010f83148043e0d7a010f840a8043e027a010f80178043e0722010f81c98043e0502010f80698043e0eda010f80d88043e01f6010f80458043e0216010f80348043e00f2010f822f8043e001a010f83f08043e0076010f80a881842021703f50085c1004021700110085c03740217006f002e403ee03d200fb82d0803ee017a00fb81aa803ee06a200fb82ba803ee0ece00fb8108803ee068600fb8165803ee0c1600fb8301803ee0b6e05b08039c168400e702730039c0cdc00e706290039c1af400e708150039c04f400e7002f0039c0e4400e703930039c0a0400e700bd0039c09dc00e703550039c0dfc00e703670039c095c00e700430039c01cc01f700fb0085c187c021701610085c05ac021700690095403ee066e00fb819a803ee0c5200fb835e803ee102a00fb809e803ee005e00fb81c8803ee06ce00fb8045803ee01da00fb8071803ee01f6010b81fb8042e00f20474807dc154c01f7037f007dc147401f70131007dc1a0401f7014b007dc154401f70159007dc061401f701a9007dc064c01f7036f007dc14d401f7052f007dc042401f7010b007dc05bc01f70191007dc203401f7053d007dc14fc01f70549007dc024c01f7077d007dc13fc01f70523007dc1cf401f7073f007dc03ec021f038500b64038e01a600e28076c18a401db06bd0076c04f401db08150076c022c01db002f0076c035401db006901034038e022a00e381fb8038e00f204748039c0d9c00e703550039c168400e700bd0039c0a0400e700430039c0cdc00e703350039c04f400e7002f0039c0a0c00e703510039c15d400e700730071c058401c7044f0071c11f401c7049b0071c1d7c01c705ef0071c077401c702190071c082c01c704a30071c034c0229007382ba801ce06a20073809e801ce050200738141801ce0b420073805e801ce06aa007381b3801ce00e600e38071803b608a600ed8252803b6093a00ed83af803b60bde00ed8105803b603ba02188071c15d401c703510071c168401c705530071c0bcc01c700e10071c11c401c7046f0071c189c01c705910071c08bc01c702330071c097c01c7060b0071c0c0c01c7036d01624038606aa00e181bf803860a3a00e1809880386029600e180ac80386035200e180c980386033200e181b7803860a6a00e1829780386021200e182a880386042200e180c880386068a00e18406803860a9200908039c04f400e7002f0039c034c00e700730070c11fc01c304bb0070c021401c301230070c029c01c3015b0308401ce015e00738069801ce0aea007381a8801ce027a00738017801ce050200738141801ce017a007381aa801ce0a32007382a9801ce022a007380d8801ce086a0073823c801ce03660073823a801ce08de00738360801ce0d2e00738091801ce01b60073806e801ce0ebe00738357801ce0d3a00738308801ce0dc200738417801ce0bde00738351801ce02be007380d4801ce01c2007380ee801ce0d4e00738108801ce0ec20073836c801ce06de00738165801ce01da007380cb801ce0a7206f08021c0cdc008703350021c04f40087002f0021c035c008700430039c01cc01c701610071c045408f90073809e801ce00e600e3823f8038e097600e380428038e024600e380538038e02b606108039c02bc00e7013d0039c154c00e701150039c06c400e704350039c11d400e701230039c036c00e700dd0039c184400e7082f0039c0dd400e700750039c059400e700e1038c4010e01ae0043819b8010e066a0043809e8010e005e004381bf8010e01c6004380b08010e089a004382638010e07c60043823e8010e03ea0043828e8010e026200438021801ce01ba0073806f801ce029600738282801ce02b2007380ad801ce012600738052801ce011200738043801ce00ea0073803981cca01c700d70071c0cdc01c703350071c04f401c7002f0071c038c021f079f0087c132c021f04510087c11fc021f04bb0087c048c021f06230087c0374021f00df0087c056c021f00a70087c0294021f00890087c021c021f00750087c01cc0e65) (ReplayFast.packedGroup 3 0x90039c18a400e706bd0039c205400e7013d0039c00bc00e703910039c0e4c00e702810039c0a0c00e700030039c168400e7000f0039c02f400e702730039c09dc00e7037f0039c01cc011704550045c115c011703eb0045c133c011706b30045c0ee4011704bd0045c1b4c011706c30045c036c011700dd0045c037c0117068b0045c1374011706f50045c1b7c0117068f0045c1bb4011706950045c21ec0117069b0045c1a9c011706a10045c1a8c011704d90045c1a74011706d70045c1a5c011706ad0045c1a44011706f30045c1bdc0117068d0045c1b540117008b0076c058401db01190076c054401db015b0076c03b4025701e90095c09340257046b0095c0044025707d10095c01b40257))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x73835f801ce0006007382d0801ce001e00738139801ce04ee0073840a801ce00e6008b82e68022e0b8e008b82ed8022e0bbe008b82688022e0e82008b833b8022e0cce008b819a8022e0992008b82668022e00f2008b82038022e0aea008b83a18022e040a008b83ba8022e0c72008b812f8022e0ea2008b81198022e06ba022c8039c02bc00e7) (ReplayFast.packedGroup 0 0x738004801ce0d7a0073809e801ce0c52))))
def a15 : List (Nat × Nat) := [(33,0x10107f83c81c80e006a032018a0c105702b012408003f01c40c0050027813008a03701800bc03e01c), (57,0xe407003341820be05c02b813c09004001f80e206002000c005e01f), (112,0x3f01780ac050027412808003f01f40e807103701800a004c02280e806002d), (113,0xe006402b815809804001f40f207103701800a003b01800bc03e00e), (125,0x1e40d406683201820ba05c02b41500a004f0274132090), (133,0x7203801900c5054026010007103701a80c004501800bc030011), (135,0x7141fe0f207203341820be05c02b414009e04e8264120040)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x37b008cc020c02330147008cc0d1c034d00ed824a803b60d6e00ed8247803b6087200ed835d803b606c600ed80f4803b6109600ed82e7803b6060200ed835a803b607f200ed8020803b6092200ed82a9803b60d7200ed828c803b601a200ed8246803b6079e00ed81e6803b606d200ed8078803b6091600ed832d803b6044200ed8143803b606f600ed8041803b6068e00ed8044803b600c600ed806680662010706b50041c1ae4010700d10041c0d540107006f0041c0aa4010703710041c19540107067d0041c15ec0107035301094019e0d6e0067835a8019e00ce008380418194a01c707b10071c040c01c7017b031d4022e06c6008b82488022e06be008b83158022e0b0a008b81148022e06f6008b84228022e047a008b80078022e03b204888039c0fe400e706b50039c124400e7050d0039c154c00e706b90039c146400e706bb0039c11b400e701310039c01cc0117045b0045c13cc011701250045c0034011700770045c027c011701a10045c024c011700cb00cc401ce015e00738248801ce0d6a00738286801ce07f200738236801ce026200738007801ce091200738020801ce0aa60073835b801ce086e0073821c801ce079e007381e6801ce0da600738345801ce0dea00738347801ce0e0a0073834e801ce0d4600738353801ce10f600738376801ce091e00738246801ce0d8200738357801ce092a00738045801ce01a600738245801ce00e600e3832d8038e04f200e380758038e035200e382fa8038e06ee00e3808b8038e023a00e383728038e060200e381148038e050e02d48069c154c01a706b50069c1ae401a700d10069c1aec01a7037f0069c009c01a701a70069c19c401a7014b0069c04740eb100738057801ce08da00738098801ce07f200738248801ce0d6e0073821b801ce0872007381e7801ce079a00738369801ce0d160073837a801ce0d1e00738382801ce0d3a00738351801ce0d4e0073843d801ce0dda00738247801ce091a00738360801ce0d5e0073824a801ce06fe00738245801ce0cb60073815b801ce00e600d381bb8034e022e00d3808e8034e0dca00d381808034e045200d3814380b52011700af0045c1244011706b50045c1434011703f90045c11b4011701310045c003c011704890045c1adc011704370045c10e4011703cf0045c0f34011706d30045c1a2c011706f50045c1a3c011707050045c1a74011706a30045c1a9c0117087b0045c1bb40117048f0045c1234011706c10045c1abc011704950045c0dfc011700f10045c122c0117065b0045c022c01a703770069c045c01a7011d0069c1b9401a703010069c08a401a70287016a4022e06d2008b835a8022e0082008b82868022e0aa6008b835c8022e0a32008b80398022e04f2008b80758022e033a008b80d18022e0112008b80188022e0066008b80478022e0a06004c8039c1ad400e700410039c154c00e706b90039c146400e700d10039c1aec00e706b70039c01cc011703470045c1ed4011700890045c03ac011701990045c0b3c011700cb0045c010c011703450048402260d6a00898020802260a1a0089835c8022601a20089835b80226033a008980cf802260356008980308022600c6008983a3802260a6e01688039c196c00e7035f0039c01bc00e700430039c079400e701dd0039c17bc00e702270039c071400e702890039c08e400e702ad0039c0b6c00e7029702e7401be0596006f8167801be0b62006f832a801be050a02a88021c0d9c008702a10021c0a9c008705d701774003e06fe000f80798003e0246000f83d88003e030a01468004c000c001305a10004c0dfc0013000f0004c09dc001302730004c02f4001300090021c0e44008703930021c1af4008706bf0021c18a4008702830021c04f4008700730021c0d24008701e10021c09440087024f0021c0ae4008700430037c134400df04570037c12f400df046b0037c120400df07550037c03bc00df04f30037c1f8400df01f30037c184400df03430037c055c00df075b0037c01dc00df006d0037c143c00df049f0037c02e408190043815c8010e0b420043813b8010e049e004381288010e03c20043809e8010e05060043805e8010e04e60043819a8010e066e004380378010e0086008982ec802260bbe0089833b802260e9200898264802260b32008980778022600f2008982ba8101a00df03490037c058400df04530037c12ec00df083d0037c20fc00df060f0037c11fc00df07550037c055c00df04f30037c144400df01f30037c0d0c00ed004382d08010e04e60043819b8010e05720043813b8010e049e004381288010e03c2004381a48010e027a004381408010e05060043805e8010e06aa004381b38010e0116004382278010e03ea004382338010e08fa004383aa8010e01de0043806e8010e0232004382798010e0fc20043828e8010e0262004380f98010e0086006f80ab801be02b2006f81a1801be0936006f83ef801be0126006f83ad801be00ee006f8251801be0112006f80378034e0a1e00d3800a80172011702b90045c1684011702770045c093c011702510045c07840117013d0045c00bc011702810045c0a0c011700bd0045c09cc011703550045c0d9c011705530045c022c01a700d30071c03bc01c701230071c01e401c700430071c038c01db03f70076c203c07f900d381a48034e06fe00d382008034e08ea00d3822f8034e088600d382898034e026200d382798034e0fc200d383aa8034e029e00d380f98034e02ae00d381a1801da011705a10045c09cc011703350045c09dc0117024f0045c0944011701e10045c04f40117002f0045c0a04011700bd0045c0d54011703670045c0d44011705750045c08440117036f0045c022c01a700ef0069c037401a701190069c010c01a7015b0069c034c01db00e10076c11bc01db001502384034e01a600ed80d8803b6022a00ed8052803b604c200ed80378209a0117037f0045c11d40117045f0045c1474011701310045c1f84011701930045c06a4029d) (ReplayFast.packedGroup 4 0x63048b0018c11b4006303f90018c1ad4006304910018c1434006305530018c1ae4006305190018c1aec006304950018c1234006303cf0018c123c006304390018c0f34006303550018c0d9c006300310019c0664006701930019c03ac006705350019c032c0067036f0019c0dac006700ff0019c0424006703450019c1c94006700910019c059c0067018103cb400c60d6a00318020800c600d200318286800c6033a003180d1800c6011200318018800ce006600c380478030e0a06004c8045c030c002500738057801ce0d6a0073824a801ce066e00738248801ce0a1a00738306801ce0aa60073819a801ce0d760073835b801ce086e0073821c801ce079e007381e6801ce0da600738345801ce0dea00738347801ce0e0a0073834e801ce0d4600738353801ce10f600738376801ce091e00738246801ce0d82007382d0801ce06ae0073810e801ce04e2007381fc801ce0082007380398022e06c6008b80f48022e1096008b82e78022e06ea008b8045803b608b600ed8092803b6001a00ed8071803b6091200ed8033803b601da0119808c804ae01a6012b8094804ae025a0834808cc1254023306b7008cc123c02330439008cc1aec02330363008cc07a40233084b008cc173c02330301008cc1ad402330041008cc1ae4023300d1008cc0f3c0233037f008cc122c0233065b008cc0adc02330221008cc0a1c0233))
def a16 : List (Nat × Nat) := [(4,0x72038019a0c105f02e015c09e04001f80e206002000c005e01f), (7,0x3e010007d03c81c40d804901c00c0032011), (24,0x3880fc07c03901c00cd05f02f015c0ac050027813a09804001f80fa06c03401800a204e01800b803e011), (33,0x1f80f007203701a00cd06202b011806c), (51,0x38811f05401a00700300148080032008), (55,0x7f83c81dc0dd068033c19a0c904e824811c04e), (57,0xe204041c80e0066830417c0b8057028413c09d04001f80e206001800b803e011), (65,0xe204781fe0f2077034019e0cd064831817809e04e824811c08c027008003e019), (68,0x1c40be83e013c09804001f80f2072034018009c02000f806402400e), (69,0xe203fc1f80f807903c01c80cd06082f81700b1057028814009d04c8248120030), (105,0x75638187101c809e04001f40f2071036014009e030010007c02c011), (113,0x7c026010007d03c81c4092038010006402c008)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x70f0021c01dc0087004500ba400c6015e00318004800c6086e0031821c800c6079e003181e6800c60da600318345800c60dea00318347800c60e0a0031834e800c60d4600318353800c610f600318376800c6091e00318246800c60d8200318357800c6092a00318001800c60b42003181d2800c60062004381c88010e07260043835e8010e0d7e004383148010e0506004381408010e004e004380788010e0cb60043832a8010e09120043812d8010e01b60043806e8010e01be004382488010e0dc2004383ac8010e0246004383778010e0ec2004383088010e0db6004380aa8010e0d52004383528010e0d3e004383838010e0d220043837b8010e0d1a0043836a8010e0086004782498011e0c1a0047832c8011e04e6004783db8011e090a004781ab8011e09060047806881d8a008700af0021c123c0087048d0021c1b04008706bd0021c10dc008704390021c0f3c008703cd0021c1b4c0087068b0021c1bd40087068f0021c1c140087069d0021c1a8c008706a70021c21ec008706ed0021c0e44008703930021c18a4008704890021c0374008707590021c1abc008706e10021c1afc008702810021c12540087065b0021c096c008704910021c036c008706550021c0e94008700f10021c000c008700790021c0fe40087021d0021c043c0087046d0021c147400870131040d400c60012003181d2800c6092a003181e7800c6091e0031821c800c60006003182d0800c606fe0031835a800c60d6e0031835d800c60b22003180188010e04e60043813a8010e06ae0043810e8010e07f2004380208010e0086004782498011e0f32004783c98011e05ca0047818c8011e0916004782ca8011e0bc2004781768011e05ce004780138011e01e2004782488011e04ae004782e78011e0052004781808011e0452004782448011e065e004781318011e0ee6004782dc8011e0ace01fe8021c1ad4008703f90021c01040087050b0021c1ae4008700d10021c1aec008706b70021c0e94008704950021c0f3c0087048f0021c10e4008705a10021c0dfc008700730021c1244008702f70021c034c0087048b0021c009c008700430023c03c4008f024d0023c116c008f000d0023c00ec008f004f0023c01fc008f00470076c194c01db036d0076c0ddc0619004381d28010e0916004380138010e092a004382488010e05ee004381c58010e06fe004382368010e04ae004380988010e008600ed8064803b60ce200ed80a5803b606ee00ed81be803b605f6030c8064c1464019301550064c0564019301a70064c1904019305050064c0324012500d3835b8034e0f6e00d3832d80572008700f30021401ce0d720073828c801ce0d6a007381fc801ce0a160073835b801ce074a0073824a801ce079e00738247801ce0872007382d0801ce0aa6007380398034e049a00d3822d8034e024a00d380068034e012200d384008034e011600d382458034e004e00d380788034e007600d380278034e00fe06528045c07a4011706bb0045c196c011708650137401ce015e007381c3801ce07160073835a801ce07f200738020801ce0a160073835d801ce0d6e007381d2801ce086e0073821c801ce079e007381e6801ce0da600738345801ce0dea00738347801ce0e0a0073834e801ce0d4600738353801ce10f600738376801ce091e00738246801ce0d8200738357801ce092a007381aa801ce06fe007381b3801ce08da0073812b801ce026200738007801ce091200738021801ce01a600738019801ce0916007381bb801ce022e0073808e801ce0cb600738372801ce060200738114801ce050e02d48021c1224008704950021c0f3c0087048f0021c10e40087037f0021c0da4008700f10021c122c008707b70021c0b3c0087057b0021c09e4008700430039c079400e701dd0039c17bc00e701c50039c0a2400e702930039c0a5400e702350039c16cc0c4d00318057800c60d6e0031835a800c60012003181d2800c6086e0031821c800c6079e003181e6800c60da600318345800c60dea00318347800c60e0a0031834e800c60d4600318353800c610f600318376800c6091e00318246800c60d820031824a800c60006003182d0800c606fe00318306800c6066a0031819b800c60922003182a9800c60a1a00318039800c604ee00318045800c607f200318034800c6006200ed80f4803b6049a00ed807f803b608b600ed8092803b6001a00ed8048803b6018600ed8245803b6004e00ed8078803b6007600ed8027803b600fe06528061c1ae4018705190061c2004018706bb0061c196c018700eb0061c21940187012d0061c1b440dbd0091835b802460d6a009180ce80246034206528018c02bc006306b50018c0fe4006300410018c0e94006300690018c12440063050d0018c1adc006304370018c10e4006303cf0018c0f34006306d30018c1a2c006306f50018c1a3c006307050018c1a74006306a30018c1a9c0063087b0018c1bb40063048f0018c1234006306c10018c1abc006304950018c0d540063037f0018c0d9c0063046d0018c095c006301310018c003c006304890018c00c4012300d30048c122c0123065b0048c00cc012303770048c045c0123011d0048c1b94012303010048c08a401230287016a400ce07f20033835a800ce092200338286800ce0aa60033835c800ce0a320033835b800ce091a003381e6800ce06fe003380a3800ce02a6003380c2800ce0352003383cb800ce0e8e003380cc800ce0326003380b3800ce02020033829a800ce06de0033839280422006300af0018c1244006306b50018c14340063046d0018c04c4006303f90018c003c006304890018c1adc006304370018c10e4006303cf0018c0f34006306d30018c1a2c006306f50018c1a3c006307050018c1a74006306a30018c1a9c0063087b0018c1bb40063048f0018c1234006306c10018c1abc006304950018c03c40063048b0018c196c006300310019c0ddc006701170019c0474006706e50019c0c04006702290019c0a1c05a9) (ReplayFast.packedGroup 3 0x37f0004c0024006304950018c00c4008b08230022c087c008b060d0022c0cd4008b03370022c09dc008b04910022c0944008b024f0022c116c008b046d0022c13cc008b01250022c1444008b01310022c0114008f03910023c1af4008f06290023c19c4008f04890023c055c008f01850023c1cf4008f00e9003b4011608da00458098801160a3a004582488011608b6004580928011609e6004582a9801160b420045810f8011603c20045807f80116092a004581e780116091e0045821c8011606fe0045835a801160d6e0045835c801160d760045827e80116002a004581fc801160086004580cc8011601d600458065801160916004580498011602b206708021c1444008701a10021c06ac0087))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x31835a800c601a20031835b800c60b86003181b3800c60732003181de800c607ee00318201800c6004a0031801f800c6010a00318098800c608020031813d800c6056e00318170800c6046e0031811e800c6039e003180e2800c606ba003182f7800c60152003180ee800c60532003180d2800c6054e003181b78064a001300030004c16840013) (ReplayFast.packedGroup 1 0xc60b12003181af800c604e20031810e800c606ae00318322800c60d720031828c800c60716))))
def a17 : List (Nat × Nat) := [(4,0x3901c00cd06082f81700ae04f02000fc071030010006001f), (24,0x8083941c00cd06082e015c0ac054828413c09d04802000fc07d03a01c40c004e01800bc03e018), (25,0x3880fc07c038015c09804001f40e206c03401800a004c01800b804001c), (33,0x17d07c02a010007903a01a007803201800a4048019), (69,0x7102000ff079039019e0cd05f02f015a0a204e82480fc06a), (72,0x38817d05401a00700300148080032008), (97,0x3ab1c0c38817c07f83c81c80d4067833417c0ad051027412408003f01f40e8071), (100,0xb882ec15809e04001f40d804f01f00ec06002d010007c02c00e)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4f002fc1a3400bf06c1002fc021400bf0131002fc1bdc00bf0691002fc1a5c00bf069d002fc1a8c00bf06a7002fc21ec00bf06ed002fc136c00bf0047002fc045c00bf06e3002fc1b4400bf01b1002fc062400bf005f03f2401ce073200738012801ca002705a10009c02f4002706bb0009c1adc002703550009c0d44002705750009c004c00eb075f003ac0b2c00eb01eb003ac0b3c00eb0219003ac16c400eb020b003ac07ec00eb05ef003ac072c0c0500318057800c60aa600318004800c60c8a0031835a800c60d7200318068800c609fa0031835d800c60b82003182df800c60b7a003182e1800c60006003182d0800c606fe003181ab800c6043a00318018801d604ea0075803a8043e06c6010f80f48043e05d6010f82c68043e049a010f81228043e04ce010f80748043e0082010f80768043e070a010f80808043e0742010f82318043e085e010f81e38043e0c86010f80128043e0d82010f83698043e0362010f83458043e0da2010f837a8043e0e02010f834b8043e0d3a010f83518043e0d4e010f843d8043e0dda010f826d8043e0dc6010f808b8011a0203050d0080c0e1c020301250080c01b40fb100ed82df803b60b7a00ed8198803b6065e00ed81be803b6056a02f08074c1ad401d3050d0074c0e1c01d306b90074c034401d304fd0074c1adc01d304050074c0fc401d303990074c0eec01d303f50074c009401d301250074c01b401d307ed0074c1fcc01d307d90074c018401d303850074c0dc4065d00758322801d60d6a00758286801d60aa60075835c801d601a20075835d801d60b82007582df801d60b7a007582e1801d606ce00758027801d6004a007580d8801d600e600758020801d601a60075802c801d600ea00e9809e8045201a704790069c06cc01a706c10069c1a5c01a706d10069c1a7401a706a30069c1a9c01a7087b0069c1bb401a704db0069c1b8c01a701170023401d60c8a0075835a801d60b7a007582df801d60b820075835c801d60d7600758068801d606ce007582e1801d6009e00758012801d600e600758020801d60aa6007580d8801d606fe0075812b801d606be00758286801d60a32007581c5801d606e60075802c801d6026200758035801d600520075808a801d60f6a007581bb801d6022e007581be801d6022600758318801d60a0600758277801d600fe007580be801d606960074803fc191400ff06b5003fc143400ff0553003fc1ae400ff0519003fc0e2c00ff054f003fc154400ff04b7003fc1e6c00ff0199003fc09ec00ff02b7003fc0db400ff019d003fc0a4400ff03430026401d6026200758322801d60d720075828c801d60d6a00758068801d600820075835d801d60aa600758012801d60716007583da801d60c6200758277801d6010a00758286801d60d6e007581b9801d60b82007581aa801d606ce007580be801d60e5e00758293801d609ce00758295801d60fca00758031801d60712007580cf801d60c12007580c9801d6059e01088039c154c00e701b10039c101400e700510039c0fdc00e706c10039c1a4400e701310039c1b4400e706970039c1a7400e706a30039c1a9c00e7087b0039c1bb400e704db0039c1b8c00e701390039c045c01f9004f80578013e0aa6004f835c8013e0a32004f835a8013e01a2004f81bf8013e072e004f841c8013e0762004f81ce8013e072a004f81d18013e0732004f83468013e0d82004f80988013e0082004f837b8013e0d22004f834b8013e0d3a004f83518013e0d4e004f843d8013e0dda004f826d8013e008e004f808b8013e0dc6004f83688013e026e004f80d88013e1002004f81158013e0352014a8023c1434008f05530023c0e1c008f05190023c13f4008f08630023c1b44008f06e30023c01d4008f016503ec400c60b4200318138800c60062004781b18011e03d2004781758011e0b1a02428018c09c40063021d0018c0d5c006305530018c1914006306b50018c1ae4006300d10018c0dcc006305c10018c16fc006305bd0018c013c006305890018c00c4008f002f0023c04f4008f00730023c011c00ff00f1003fc045407ed0073835d801ce0d720073835a801ce0746007381cc801ce0262007380208078a009f06b50027c1434009f05530027c1ae4009f05190027c0e2c009f00d10027c1aec009f001d0027c0104009f00450027c0094009f01b10027c013c00e701250039c045c00e704630039c10bc00e703c70039c116400e700590039c04c400e707b500be4013e004a004f835a8013e0082004f82868013e0aa6004f81c38013e0716004f835c8013e01a2004f827e8013e0d76004f80358013e08b2004f82198013e08f2004f81e48013e00da004f80068013e0fda004f83ad8013e0fb2004f80308013e0166004f80b38013e02ca07f48022c1ad4008b050d0022c1ae4008b03a30022c0e84008b01250022c01b40fd100318138800c6043a003181ab800c60aa600318322800c60d6a003182e0800c60b7e003182de800c60b12003180188011600820045802380116072e00448023c1ad4008f00410023c154c008f06b90023c0344008f06bb0023c1adc008f00250023c06c4008f00470027c04c4009f04790027c06cc009f06c10027c1a5c009f06d10027c1a74009f06a30027c1a9c009f087b0027c1bb4009f04db0027c1b8c009f01390027c045c009f026d00f64011e004a0047835a8011e0082004781af8011e0aa60047835c8011e0a32004781c58011e01a20047835d8011e0d6e004780f18011e03a2004780ed8011e06ee0047811b8011e0136004781a18011e01960047801d8011e033601988022c1624008b035f0022c0874008b03570022c1914008b06b50022c1434008b03870022c1ae4008b05190022c1aec008b06b70022c170c008b03670022c0e8c008b03af0022c0214008b01310022c1ecc008b03ad0022c09ec008b02b70022c0b84008b02370022c073c008b01c50022c17bc008b01dd0022c0a64008b02a50022c0a9c008b05d30022c083c0c4d) (ReplayFast.packedGroup 3 0x4f82a98013e070e004f835c8013e0a32004f81c58013e01a2004f835d8013e06e6004f82e08013e0b7e004f82de8013e0b86004f81aa8013e06fe004f81b38013e04ae004f81af8013e0026004f80398013e0082004f80278017e004a005f80348017e0362005f80698017e00b2005f80428017e0262005f80358017e0f66005f808a8017e0f6a005f81bb8017e022e005f809e8017e0226005f83188017e0a06005f82778017e00fe005f80be8017e0e5e005f82938017e09ce005f82958017e00c6005f80cf8017e0326005f81b780422009f00af0027c1ad4009f06b90027c1aec009f00d10027c01cc009f00410027c154c009f05190027c0e2c009f08390027c0ec4009f039d0027c0e8c009f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x738346801ce0d8200738092801ce0dee00738023801ce0d220073826d801ce0d2e00738376801ce0d3a0073843d801ce0d4e06a2802fc146400bf0405002fc0e6400bf0051002fc0fd400bf06c1002fc1a4400bf0133002fc1a5c00bf04db002fc1a7400bf06ed002fc1a8c00bf087b03534013e0b42004f805e8013e0c8a004f835a8013e0a1a) (ReplayFast.packedGroup 0 0x1ce015e0073841c801ce0762007381ce801ce0742))))
def a18 : List (Nat × Nat) := [(9,0x7101e40f006683041700b105702a41440a004e8264120030), (24,0x7f838019a0c105f02e015c0a104f024010007e03e81e40e206002000c005e01f), (34,0x7101c00ac05402400fa079038818005e010), (35,0x1d58e2e0ea07302000fa07903881a007c03b01b80c005e016), (39,0x72838019a0c105c02c415c0ac050027813a09004001f40f207103000c005e01f), (47,0x1e40ea073038015c0a804c024010007d03c81c40c003b01b80c005e018), (57,0x7903a81cc0e0054028812409004001f40f207103000f807603701800bc02c010), (105,0x1e40ea073038015808003e81e40e206a03000f807603701800bc058016), (116,0x1c408003fc1f40e005f02b815009e04c024010007e03c81d00e2060017808003e018), (118,0x10007f83e81ec0f007282f815c07e), (128,0x2000f207603a01c407c03701900bc052016)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3b68000c0dfc000300030000c0024000305c30000c1704000306450000c004c000306b50000c1434000300310000c1ae4000300d10000c1adc000305a10000c0004003702d1000dc0ba4003705e7000dc013c00370323000dc0ee400370481000dc009400370085000dc006c007704bd001dc09ec00770019001dc183c00770125001dc01b40ff9001981b9800660b120019817080b4a000300090000c1914000306b50000c000c000305a10000c00c40003037f0000c170c000305c10000c004c0003003f0000c01040003050d0000c1ae4000300d10000c1adc000303730000c0edc000304cb0000c1144000303e70000c11fc000300250000c0164000302570000c16240003006b0000c04dc000301390000c03dc000300290000c12ec0003027b0000c0b84000300730000c04fc0003017d0000c0274000300970000c018c0003003d0000c00ec000300530000c0064000300010399401ce026e007381b9801ce027200738398801ce0d720073828a801ce010a00738012801ce0d6a00738020801ce0d6e00738086801ce0292007381bd801ce0efa00738088801ce070602d28035c1ae400d7047f0035c145400d700850035c0edc00d700250035c0f9c00d706b50035c010400d700d10035c1aec00d706b70035c029c00d702030035c091c00d700b10035c02ac00d700b50035c060c00d700630035c018400d7077d0035c015400d7005300c340166001200598322801660d7200598042801660062005981db80166004a00598001801660b420059801f801660d6a005982868016601a20059835b8016604ea0059800d8016609760059802c801ae0c1e006b8092801ae00da07fc802cc09ec00b30645002cc1ae400b30085002cc0edc00b30025002cc0f9c00b303e9002cc1ad400b30041002cc143400b300d1002cc1aec00b306b7002cc170c00b30367002cc0d7c00b30589002cc0b8400b30237002cc026c00b301cf002cc071400b30369002cc03c400b300f7002cc17bc00b304c3002cc091c00b301dd002cc0a6400b3027d002cc0dec0549004f83228013e0d76004f819a8191a007f0645001fc1aec007f040d001fc0354007f064702054004e0b420013810e8004e04ee001380098095a006300090018c1914006306b50018c1ae4006300d10018c1aec006306b70018c000c006305a10018c00c4007f03b9001fc0094007f003f0027c1354009f05e30027c013c00b30481002cc07a400b302eb002cc163400b3062b002cc090c00b30245002cc189c00b3046b002cc0d8400b30575002cc01b400b3040d002cc031c00b300a9002cc010400b30069002cc02b4019d004f801f8013e0062004f81dc8013e004a004f80048013e0c8a004f835a8013e0d72004f80688013e0b82004f82e18013e0006004f82d08013e06fe004f80278016604ee0059813980166006a0059806380166081a0059808a8016600d201728027c0ee4009f00250027c133c009f03eb0027c1154009f06b50027c1ae4009f00d10027c0d5c009f021d0027c1034009f01730027c0454009f01370027c04e40591003f8018800fe0772003f8012800fe099e003f81f5800fe08aa003f81c5800fe0012003f8322800fe0d6a003f835c800fe01a2003f835d800fe06e6003f8001800fe0b42003f81bf800fe070e003f82a9800fe067a003f80d8800fe04e6003f813a800fe06ae003f810e800fe081a003f801f8013e0902004f80f48013e05d6004f82c68013e049a004f81228013e08d6004f81b08013e024a004f80368013e001a004f83ad8013e016600a8801fc0104007f050d001fc154c007f0025001fc1464007f038b001fc0344007f0131001fc01ac007f0059001fc1ed4007f011700be400c6001200318322800c60d6a0031835c800c601a20031835d800c60006003182d0800c606aa003181bf800c60062003f801f8013e06c6004f80f48013e05d6004f82c68013e0486004f81228013e06c2004f81338013e04ca004f8027801ce04e60073810c801ce066e007380b5801ce069a007382ba801ce081200738112801ce004a00738034801ce0a1600738020801ce00da00738006801ce01520073805680132009f06450027c1ad4009f06b90027c0344009f04fd0027c1adc009f021d0027c09c4009f00ed0027c0e14009f02f70027c0ed4009f04090027c0894009f00250027c142c009f00410027c01b4009f00a90027c03140181003f8018800fe0012003f8322800fe0d6a003f835c800fe01a2003f82e0800fe0b86003f8001800fe0b42003f81bf800fe007e004f813b8013e04e6004f812b8013e066e004f80b58013e0026004f82268013e098e004f81f18013e08fa004f82048013e004a004f80348013e02e6004f808a8013e026e004f809c80b22007f06b5001fc1ae4007f00d1001fc1adc007f05a1001fc0dfc007f0357001fc0874007f004f001fc00fc00e702710039c095c00e7005f0039c0ed400e7044d0039c131c00e703e30039c11f400e700250039c05cc00e701150039c04dc00e7013901644017e0bc6005f817b8017e05be0312801fc1ad4007f06b9001fc0344007f06bb001fc1adc007f0275001fc0cdc007f016b001fc11f4007f0025001fc05cc007f0115001fc04f4007f0137001fc04e4007f003f00a64013e0c3a004f82048013e04ea004f82f18013e05ee004f812b8013e05be03128018c0024006306450018c1ae4006305190018c0e2c006306b70018c1aec006305910018c1ad4006300d10018c1704006305bf0018c16f4006305c30018c000c006305a10018c0d54006305530018c00c4009f02770027c09cc009f00bd0027c013c00bf0363002fc07a400bf02eb002fc163400bf024d002fc03fc00bf062f002fc091400bf036f002fc0b2c00bf0361002fc099400bf023f002fc16c400bf0219002fc0c0c00bf0575002fc15e400bf05ef002fc07f400bf0263002fc0d7400bf005f0039c010400e70073003ac009400eb0069003ac02a400eb00b1003ac069400eb0063003ac0334032d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x58d002cc099c0489003d8168800f605d2003d82f380c8a00770645001dc1adc0077004f001dc017c09a500018001800060b42000180048000600620001801d80006004a00018322800060d6a0001835c8000601a20001835d800060002003d81b1800f603d2003d8175800f60b1a003d8315800f6048a003d81b0800f604ca003d800d800f6007e003d801e8016608d600598027811a2007b0125001ec01b4007b000d001ec1d6c007b00b30054400ee0772003b802780eda003705a1000dc0d540037021d000dc15d404310001801880006001200018322800060b82000182e1800060006000182d08000606fe0001800980006007e000180008006e06ae001b80348006e04e6001b81dc8006e066a) (ReplayFast.packedGroup 2 0xc60d720031835a800c6024a0031803681fa2000300090000c1914000306bb0000c1ae4000306b70000c000c000305a10000c0dfc000300310000c000400770161001dc09d40077003d001dc135c007704d3001dc00ec00b302f7002cc095c00b300ed002cc0d8c00b301e9002cc0bac00b3))))
def a19 : List (Nat × Nat) := [(0,0x7003341820be05c02b813c09004001f80e206002000c005e01f), (9,0x7101e40f0066830417c0b805702b014409d04c8240080030), (12,0x1e80ec07283241880a9), (13,0xc104e826813208c), (24,0x1c405401f40f207101c00bc05a029), (30,0x4001fa0e506682f013a07c), (31,0x1ca0e0066830417809803f01f00c0018), (39,0x3fc1fa0e5066830417807c), (47,0x8003fc1f20e505c02dc152078)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9821e80026087e000981ea8002607a600098369800260d160009837a800260d1e0009834a800260dfa00098351800260d4e0009843d800260dda000982568002609560009836080026096600098239800260a3a00098004800560722001581c9800560d7a0015835f8005605020015809e8005601e20015832d800560caa00158340800560712032c8004c04c40013051d0004c154c001303870004c1ad4001306b70004c1ae4001300d70004c1434001301b10004c0214001300650004c20d4001301450004c04e4002d000180018000606aa000182d0800060012000182e0800060c8a0001835a800060d6e0001835c800060d760001827e8000600020015824a800560092001581c5800560a320015801d8005603c20015841180056043e001583d680056066e0015813b80056002a004d822d801360922004d81278013607f2004d8284801360aa6004d80928013608da004d80988013609e6004d8021801360326004d80cc8013606de004d8065801360422004d804980136069a070c8024c013c0925003b8057800ee0002003b81d2800ee086e003b8004800ee0b86003b81e7800ee079a003b8369800ee0d16003b837a800ee0d1e003b8382800ee0d3a003b8351800ee0d4e003b843d800ee0dda003b826d800ee0b82003b8246800ee0d82003b824a800ee0c8a003b835a800ee0d72003b8068800ee0d76003b835b800ee0b7e003b82de800ee0006003b82d0800ee06fe003b801d8012606c6004980f48012605d6004982c6801260c56004981228012608b6004981338012604ca0049800d8012607f2004980208012600d20049800680126008e0049824880126066e0049817b803b2008f06b50023c1424008f06b90023c1464008f04fd0023c0e1c008f05530023c0494008f00910023c2004008f06d10023c1b8c008f01650023c01c40fb1003b81d2800ee0c8a003b835b800ee0b82003b82e1800ee0006003b82d0800ee06fe003b8009800ee004e003b8248800ee066e003b802f800ee04ae02748013c02bc004f03f90013c01a4004f06450013c1ad4004f00410013c142c004f046d0013c04c4004f06b90013c1464004f038b0013c10dc004f05c30013c0f3c004f03cd0013c1b4c004f068b0013c1bd4004f068f0013c1c14004f069d0013c1a8c004f06a70013c21ec004f06ed0013c136c004f05c10013c1234004f06c10013c1aec004f05bf0013c16f4004f03550013c0d9c004f03870013c154c004f000f0013c1224004f0027001dc122c0077003b0023c116c008f01250023c0034008f04f30023c0244008f00770023c0664008f009f0023c032c0125003b815b800ee04f6003b8322800ee0d6a003b8285800ee0d72003b828c800ee0716003b835d800ee0d6e003b82e0800ee0b86003b82d0800ee06aa003b82c4800ee05c2003b801f800ee03ba003b8105800ee00760047810c8011e042a0047807f8011e069a004781b78011e0596004780c98011e0b62004780ce8011e050a004780268011e06860292801fc0d7c007f0033001fc08ec007f0227001fc17bc007f033f001fc15e4007f01e500de400ce039e003380e2817ba004f03870013c0fe4004f00690013c1ad4004f00410013c11b4004f01310013c0e2c004f06b90013c0344004f06bb0013c0dfc004f00270019c03c4006700c90019c00cc007f014b001fc045c007f0135001fc1b440dc5003b80ee800ee04f6003b8322800ee0d76003b835b800ee06ce003b815b800ee0532003b8152800ee054e003b82e9800ee041e06268000c0024000306450000c1aec000306b90000c1ad4000300030000c168400030001001dc078400770823001dc087c007707ad001dc09dc0077024f001dc00ec007f079f001fc0584007f060f001fc1434007f006d001fc00fc008f01070240400fe0c8a003f835a800fe00da003f8092800fe0a1a003f810f800fe0d72003f8068800fe09fa003f835d800fe0d6e003f81b9800fe0b82003f82d0800fe009e003f800a800fe0996003f8228800fe08fe003f801f8011e0a2a004782798011e0ffa004780208011e00f6004784038011e0056004780168011e0102004780598011e0f06004782758011e0016004783e78011e02e20048801dc087c007701e1001dc1914007706b5001dc1ae4007700d1001dc1adc00770373001dc1704007705a1001dc0dfc00770519001dc00ec008f04550023c0fac008f04cf0023c1204008f046b0023c02e4008f04f30023c01b4008f05090023c1f7c008f040d0023c1fec008f009f0023c02d4008f002b0023c00b4008f007d0023c002c0f05003b8322800ee0d72003b828c800ee043e003b835a800ee01a2003b835d800ee0d6e003b81b9800ee0b82003b819b800ee002a003b800e800ee0a16003b801d8011e089a004782638011e07c60047823e8011e08ce004782798011e00da004783ef8011e0ff60047804f8011e016a004780158011e005a0047803e8011e00160782801dc1914007706b5001dc0104007706b9001dc1464007705a1001dc07840077021f001dc03fc007700bd001dc0344007705c1001dc16fc007705bd001dc154c0077003b0023c034c008f07d50023c049410c5003b8057800ee0aa6003b8322800ee0d6a003b8020800ee0a16003b835c800ee01a2003b82e0800ee0b7e003b82de800ee0b86003b8018800ee08c6003b8217800ee078e003b8360800ee0da6003b8345800ee0dea003b8380800ee0d2e003b834e800ee0d46003b8353800ee00760047843d8011e0362004783768011e0da20047826d8011e008e0059808b81b8a00770645001dc1ad40077050b001dc00c4007703c7001dc10bc00770463001dc04c4007706b9001dc021400770519001dc078400770349001dc1704007705c3001dc0d9c00770347001dc00bc0077002b001dc00b400770461001dc1ebc007702b9001dc195400770813001dc07cc0077045f001dc0724007701c3001dc09ec007705ef001dc0a64007702a7001dc0abc007702cb001dc0a140b61) (ReplayFast.packedGroup 4 0x1300af0004c121c001300250004c0e2c0013043d0004c10fc001303d50004c0f4c001306d30004c1a2c001306f50004c1a3c001306950004c1bf4001306a30004c1a9c0013087b0004c1bb4001304ad0004c12ac001306c10004c12cc0013037f0004c0e1c001305530004c0cec00130009000ac1694002b003b000ac1ad4002b06b9000ac0054004700d70011c06c4004705850011c022c0047045d0011c12a40047006d0011c04f4004700230052400ee070e003b8259800ee07aa003b8256800ee087e003b81c8800ee0726003b835e800ee0d7e003b8314800ee0502003b809e800ee01e2003b832d800ee0caa003b8253800ee0f6e003b8195800ee0246003b824b800ee070a003b8308800ee0a1a003b80c2805e2002b00af000ac0024002b05a5000ac07a4002b0363000ac0e2c002b037f000ac0e1c002b033b000ac154c002b0487000ac0094002b043d000ac10fc002b03d5000ac0f4c002b06d3000ac1a2c002b06f5000ac1a3c002b0695000ac1bf4002b06a3000ac1a9c002b087b000ac1bb4002b04ad000ac12ac002b06c1000ac12cc002b06b5000ac1ae4002b06bb000ac035c002b01b1000ac022c002b0145000ac12a4002b013d000ac03c4002b00fd000ac1844002b037b000ac056c002b0245000ac0d84014d00098057800260716000981bf80026070e0009819d800260aa60009824380026004a))
def a20 : List (Nat × Nat) := [(0,0x1c00cd06082f81700ae04f02000fc071030010006001f), (4,0xe407003341800be057027410007e03e81e40e206002000c003e011), (19,0x3941c00cd06082e015c0ac04f027413008003e81e40e206001800b803e011), (25,0x1920a90510248114089), (31,0x7403341920c405c02dc1520a4051027412408a), (35,0x75638b87101d40e605402000fa07903880f8060029010006402c008)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1582ac800560c62001580d1800560e1a001580c9800560332001582768005609d6001581b7800560a6a0015839080422001b06b90006c0214001b01310006c0d8c001b05190006c1ad4001b00d70006c0dfc001b022b0006c1e14001b006301354002600020009825980026090e0009825680026087e000980018002606fe000981d5800260012000d825780036002a000d80f4800360b4a000d80118003608ba000d812980036001a0071835e801c60d7e00718314801c6027a0071832d801c6094e007183b4801c600d200718008801c60b9e007181ae801c600da0071817a801c6092e007182c88097a001b00af0006c1174001b03630006c12bc001b04870006c0094001b043d0006c10fc001b03d50006c0f4c001b06d30006c1a2c001b06f50006c1a3c001b06950006c1bf4001b06a30006c1a9c001b087b0006c1bb4001b04ad0006c12ac001b06c10006c1ad4001b06b70006c1ae4001b06bb0006c035c001b006d0006c1424001b02f70006c212c001b05cf0006c0dd4001b006b0006c018c001b08350006c0044001b00a50006c06c4001b04a70006c02cc001b05050006c0e0c001b02d70006c01f4001b030f0006c00340be5006b828c801ae0242006b827a801ae0f86006b803d801ae0196006b8059802a2004700af0011c0054004700010011c000c004703ab0011c0024004704af0011c121c004700250011c10f40047043f0011c0f54004703d30011c1b4c0047068b0011c1bd40047068f0011c1a54004706fd0011c1a8c004706a70011c21ec004706ed0011c12b4004704ab0011c1b04004706af0011c12cc004700230035c0e4400d703930035c1af400d706bf0035c18a400d702830035c0a0400d7013d0035c03c400d7065b0035c129c00d707690035c036c00d700dd0035c037c00d707390035c1b8400d706df0035c1bbc00d706db0035c1aa400d706a50035c1bfc00d706970035c1a4400d706f70035c1a3400d706d50035c01a400d705cf0035c012400d702f50035c035c00d704970035c16440f55006981bc82192009304ad0024c12ac009306c10024c121c0093043f0024c0dfc009305cf0024c1b44009301290024c210c0093015b00a54008e015e002380018008e002a002382d28008e03d2002380008008e0756002380048008e095e002382438008e004a0023821e8008e087e002381ea8008e07a6002383698008e0d160023837a8008e0d1e0023834a8008e0dfa002383518008e0d4e0023843d8008e0dda002382568008e0956002383608008e09660023835a8008e0d6e0023835c8008e0d760023806b8008e05ee002380248008e07fe002382858008e0082002380348008e04460023807f8008e0046006b8283801ae0ab2006b8031801ae048e006b8124801ae0cf6006b81718129a00c701370031c04e41069002380578008e09660023817b8008e0b0a0023821e8008e087e002381ea8008e07a6002383698008e0d160023837a8008e0d1e0023834a8008e0dfa002383518008e0d4e0023843d8008e0dda002382568008e0956002383608008e090e002380d88008e00b2002380f18008e06fa0023809e8008e0046006382548018e05b2006384328173a009300af0024c1464009305910024c12cc009302f70024c1614009300030024c1694009301e90024c0eac0093038b0024c10f40093043f0024c0f54009303d30024c1b4c0093068b0024c1bd40093068f0024c1a54009306fd0024c1a8c009306a70024c21ec009306ed0024c12b4009304ab0024c1b04009304870024c0dfc009305750024c1dc4009305990024c0e0c009301b10024c012400c707cb0031c12a400c7013d0031c03c400c700590031c052c00c7015b0031c06a400c700a70031c032c0331005981b18016606f60059809680166048a0059836f80166048206d08026c1ad4009b00d70026c1aec009b06b90026c1adc009b037f0026c078c009b014b0026c02dc009b015b0052401260b22004982ba801260b32004981a88012606aa0049818380126061200498024801360ebe004d810c80136040a004d810580136039605ee8024c0d7c009303570024c00ec009302590024c08040475003b81a8800ee0c0e003b81188098a004704b30011c0f54004704ad0011c10fc0047037d0011c04f4004701390011c12a4004706550011c2194004703290011c173c004703210011c08a4004702d50011c0a2c0b6100158001800560002001581d58005600120015824380056004a00158239800560a3a00158011800560d6a0015835c80056002a003b806b800ee08ba003b803681fea004700af0011c11cc004701310011c1474004703ab0011c00940047038b0011c10f40047043f0011c0f54004703d30011c1b4c0047068b0011c1bd40047068f0011c1a54004706fd0011c1a8c004706a70011c21ec004706ed0011c12b4004704ab0011c1b04004706af0011c0d54004703670011c0e44004703930011c1af4004706290011c0a0c004702810011c04f4004700f10011c129c004707690011c0364004700db0011c0374004700df0011c1ce40047059d0011c0544004701590011c1b84004706ef0011c1b6c004706a90011c1a94004706ff0011c1a5c004706910011c1bdc0047068d0011c1b54004708370011c0d5c004700690011c0ffc004705750011c0384004705050011c024c0047008f0011c021c004703450011c1b2c0047020b010c40056015e001581bf8005604aa0015823980056095e001582438005607560015801280056087a0015821f8005607aa001581e9800560da600158345800560dea00158347800560d2a0015837e800560d46001583538005610f60015837680056095a00158255800560d820015835a800560d720015806b80056010a0015800a8008e094e002383bf8008e05c6002381ff8008e00d2002380b98008e020a002381ad8026a002b0131000ac1474002b037f000ac03cc002b0115000ac04dc002b0139000ac20d4002b011f000ac13e4002b0147000ac05640c61) (ReplayFast.packedGroup 3 0xd8016800360952000d832d800360572000d83b28003606ae000d810d8003607fe000d8285800360082000d800680056095e0015817b80056002a0017800b801c60a0a00718318801c60132007180ac801c60492007181bb8053a002f050b000bc0214002f0131000bc1464002f04fd000bc005c00e3053b0038c14f400e304f90038c1e8c00e306310038c13ac0e19001780428005e02620017828c8005e0d5e0017800b801c606ee00718011801c60dca00718114801c604c60071816a801c60b7600718147807fa004704fd0011c151c004706570011c1514004700c50060400560d6a001582858005602620015835c800560a320015827e8005607160015809b80056027200158031800560fc6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd83d3800360262000d828c800360d6e000d82c8800360d6a000d806b8003603c2000d81a480036087a000d821f8003607aa000d81e9800360da6000d8345800360dea000d8347800360d2a000d837e800360d46000d83538003610f6000d837680036095a000d8255800360d82000d81aa8003606fe000d81b380036068e000d8017800360056) (ReplayFast.packedGroup 0 0x36015e000d835c800360d76))))
def a21 : List (Nat × Nat) := [(4,0x72038019a0be05c02b813c09004001f80fa071030010006001f), (6,0x1c407f83901c00cd06002f81700a904f027412208003e81c40c004001800bc03e00f), (17,0x1c40d206701f00ec07003701800bc05a016), (29,0x3d81c00d806002f81700b705902c415209e04c8258120020), (36,0x39695501d40e407003501800be05c02b813c08404001f40e206e030014008003e01d00c001c004), (38,0x71015c09e04001f40e807103701b00a0030017808003e00e), (44,0x3ab1c0c1c80bc05d82b414808c03e81c40da06a), (49,0x1d58e060e403881bc0c802f), (52,0x3fc1dc0eb06783341760ad), (53,0x2ec15c0a804001f40e206501f00ec07003001780a404c00e)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7a70003c1d94000f03630003c1454000f066b0003c13e4000f03570003c086c000f07af0003c1e14000f07810003c0ffc000f01750003c02ec000f00e50003c040c000f018d007a40016015e0005800080016087a0005821f8001607aa000581e9800160da600058345800160dea00058347800160d2a0005837e800160d46000583538001610f60005837680016095a00058255800160d8200058357800160966000582438001606fe000581c580016000a000781c88001e07260007835e8001e0d7e000783148001e0506000781408001e005e0007809e8001e094e000783b48001e01b60007806e8001e01be000783708001e0dde0007836d8001e0d52000783528001e0dfe0007834b8001e0d220007837b8001e0d1a0007836a8001e00120007822e8001e024e000783118001e02ae000780ad8001e00160007824b8001e0b22000783db8001e0676000781828001e10b60007812f8001e06ba000782b58001e0eb60007800381a0a001700d70005c01b4014900098002800260d7a00098000800260c52000982538002601de000981ea80026087e0009835f800260012000b81c88002e0726000b81418002e0eaa000b82568002e0ed2000b82598002e0502000b832a8002e0572000b832d8002e090e000b809e8002e0006000b80f08002e0eca000b810d8002e07fe000b803c8002e095e000b800580036092e000d82c88003605ee000d83d5800360652000d818f8173a001700af0005c0004001700090005c000c0017021b0005c0ffc001703570005c0f4c001703d50005c10fc0017043d0005c0014001703910005c0e4c001702810005c18a4001704a70005c036c001704ad0005c12ac001706c10005c1abc001700dd0005c1b84001706ef0005c1b6c001706a90005c1a94001706ff0005c1a5c001706910005c1bdc0017068d0005c1b54001706d30005c1a2c001706f50005c1a3c001706950005c1bf4001706a30005c1a9c001706bd0005c1d840017087b0005c1bb4001706df0005c1da4001707390005c037c001700ef0005c12cc001706bf0005c196c001704870005c04f40017002f0005c0a0c001700d70005c0104001700490005c0184001703790005c2194001701550005c036408e500058057800160006000580048001603c2000581a48001600020005821e80016087e000581ea8001607a600058369800160d160005837a800160d1e0005834a800160dfa00058351800160d4e0005843d800160dda0005825680016095600058360800160966000582438001606aa000581b3800160d6a0005835b800160d720005835d8001601ae000582ce80016001a0005822e8001600da0005828480016002a0005800b8001608e60005803a8001600d600058052800160166000580028002e0252000b802c8002e106a000b81ad8002e0236007a8002c02bc000b04870002c0294000b01a50002c02cc000b015b0002c1174000b05190002c0e2c000b043d0002c10fc000b03d50002c0f4c000b06d30002c1a2c000b06f50002c1a3c000b06950002c1bf4000b06a30002c1a9c000b087b0002c1bb4000b04ad0002c12ac000b06c10002c0dfc000b014f0002c0ddc000b01250002c049c000b011b0002c12bc000b04a70002c20d4000b02f70002c0234000b01b10002c0624000b05050002c0e0c000b055b0002c1f14000b01950002c01f4000b030f0002c0154000b00530002c0dbc000b05f30002c0424000b00050005c002c0e4100758057801d608ba0075800b801d608e60075821e801d6087e007581ea801d607a600758369801d60d160075837a801d60d1e0075834a801d60dfa00758351801d60d4e0075843d801d60dda00758256801d6095600758360801d606ce00758017801d6005600758016801d609520075832d801d600d2007582e7801d606ea0075803a801de025200778096820d200eb0519003ac0dfc00eb0073003ac023400eb0189003ac17f400eb07bf003ac056c00eb071b003ac015400eb078f003ac0d9400eb00f90292401ce06fe0073841a801ce0f9a00738090801ce029e007380ab801ea00e305190038c023400e308010038c06940bf90017828c8005e010a001783ef8005e016a05fc800ac02bc002b06b5000ac1174002b0509000ac121c002b006d000ac1ae4002b0519000ac035c002b04fd000ac1aec002b038b000ac10f4002b043f000ac0f54002b03d3000ac1b4c002b068b000ac1bd4002b068f000ac1a54002b06fd000ac1a8c002b06a7000ac21ec002b06ed000ac12b4002b04ab000ac1b04002b04b3000ac0d54002b0367000ac04f4002b0063000ac12a4002b012d000ac1564002b0121000ac13d4002b07c3000ac01ac002b07e9000ac01ec002b07cf000ac062c002b002b000ac00b4002b0473000ac0684002b0711000ac030c002b0193000ac14c4002b04e3000ac0b3c002b0721008440036015e000d835c800360a32000d800080036090e000d835a8003601ae000d835d800360006000d80048003603c2000d81c580036087a000d821f8003607aa000d81e9800360da6000d8345800360dea000d8347800360d2a000d837e800360d46000d83538003610f6000d837680036095a000d8255800360d82000d82598003606fe000d83d38003606c6000d809880036010a000d800680056002a001780538005e02b60017805a8005e0bda001780a78005e0c62001780c48005e09fe0017827c8005e106a001780118005e069e001780208005e07fe001782ba8005e043605f0800ac02bc002b06b9000ac121c002b0085000ac04c4002b06bb000ac1674002b0519000ac1ad4002b00d7000ac1adc002b038b000ac10f4002b043f000ac0f54002b03d3000ac1b4c002b068b000ac1bd4002b068f000ac1a54002b06fd000ac1a8c002b06a7000ac21ec002b06ed000ac12b4002b04ab000ac1b04002b04b3000ac04f4002b0063000ac12a4002b0559000ac13e4002b0631000ac02d4002b01a3000ac02a4002b00eb000ac02dc002b00ff000ac0d5c0f69) (ReplayFast.packedGroup 3 0x9821f8002607aa000981e9800260da600098345800260dea00098347800260d2a0009837e800260d46000983538002610f60009837680026095a00098255800260d82000982438002608e60009828a800260cd600648003c02bc000f04ad0003c12ac000f06c10003c10f4000f043f0003c0f54000f03d30003c1b4c000f068b0003c1bd4000f068f0003c1a54000f06fd0003c1a8c000f06a70003c21ec000f06ed0003c018c000f04af0003c1554000f01370003c0514000f013d0003c1af4000f06b50003c1434000f06b90003c13f4000f06bb0003c1adc000f04a90003c04e4000f037f0003c0d9c000f03470003c00ac000f00250003c00b4000f00a10003c0eac000f01e10003c0ae4000f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6c10003c12cc000f04870003c0d54000f037d0003c04f4000f01390003c018c000f06bd0003c12a4000f06b50003c1adc000f06b90003c1aec000f07b90003c035c000f03190003c0ccc000f00070006c0024001b03630006c07a4001b02ed0006c1614001b02450006c0c94001b02650006c165c04250009805780026095e0009828680026087a) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x43d0003c10fc000f03d50003c0f4c000f06d30003c1a2c000f06f50003c1a3c000f06950003c1bf4000f06a30003c1a9c000f087b0003c1bb4000f04ad0003c12ac000f) (ReplayFast.packedGroup 0 0xf00af0003c12c4000f02d10003c169c000f))))))
def a22 : List (Nat × Nat) := [(2,0x3901c00cd05f02e015c09e04001f80fa071030010006001f), (3,0x1c80e0066830017c0b805702a413a08003f01f00e206f030010006001f), (4,0x1f00e4070030016e0ae05602000e2066032818008003e01d80dc06000e), (5,0x12e05701b806e03001780a403e00e), (11,0xfa07103700f807603001780b4052026), (56,0x2000fa07403881b80d603e01d80c005e026), (57,0x1d58e060e405402000e407103701b00d406601c00c00520260110048014006), (58,0x1fe0e407003341800bb05402000fa071037018008003e01d80e006002f013007c02000f)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := ReplayFast.packedGroup 0 0x1b01ff0006c1664001b01c10006c0a3c001b01f10006c08d405a9
def a23 : List (Nat × Nat) := [(6,0x3d81e80ee07383581a00cf05e02e01640a9053027813009704a024812208e046019802c010)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1092 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1092 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1092 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1092 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1092 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1092 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1092 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1092 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1092 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1092 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1092 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1092 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1092 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1092 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1092 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1092 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1092 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1092 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1092 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1092 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1092 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1092 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1092 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1092 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1092 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1092 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1092 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1092 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1092 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1092 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1092 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1092 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1092 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1092 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 40, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1092 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<2216) : outRef i%2≠0 → outRef i/2<1092 ∧ newAt (outRef i/2)=i := by
  by_cases he0_17 : i<1088
  · by_cases he0_8 : i<512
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
          · by_cases he15_16 : i<1024
            · have h := routePg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
            · have h := routePg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
  · by_cases he17_26 : i<1664
    · by_cases he17_21 : i<1344
      · by_cases he17_19 : i<1216
        · by_cases he17_18 : i<1152
          · have h := routePg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
          · have h := routePg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
        · by_cases he19_20 : i<1280
          · have h := routePg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
          · have h := routePg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
      · by_cases he21_23 : i<1472
        · by_cases he21_22 : i<1408
          · have h := routePg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := routePg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
        · by_cases he23_24 : i<1536
          · have h := routePg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · by_cases he24_25 : i<1600
            · have h := routePg24 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
            · have h := routePg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
    · by_cases he26_30 : i<1920
      · by_cases he26_28 : i<1792
        · by_cases he26_27 : i<1728
          · have h := routePg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · have h := routePg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
        · by_cases he28_29 : i<1856
          · have h := routePg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · have h := routePg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
      · by_cases he30_32 : i<2048
        · by_cases he30_31 : i<1984
          · have h := routePg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · have h := routePg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
        · by_cases he32_33 : i<2112
          · have h := routePg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
          · by_cases he33_34 : i<2176
            · have h := routePg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
            · have h := routePg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<2216 → wantedMask (newAt (0+i.val))=get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<2216 → wantedMask (newAt (64+i.val))=get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<2216 → wantedMask (newAt (128+i.val))=get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<2216 → wantedMask (newAt (192+i.val))=get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<2216 → wantedMask (newAt (256+i.val))=get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<2216 → wantedMask (newAt (320+i.val))=get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<2216 → wantedMask (newAt (384+i.val))=get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<2216 → wantedMask (newAt (448+i.val))=get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<2216 → wantedMask (newAt (512+i.val))=get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<2216 → wantedMask (newAt (576+i.val))=get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<2216 → wantedMask (newAt (640+i.val))=get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<2216 → wantedMask (newAt (704+i.val))=get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<2216 → wantedMask (newAt (768+i.val))=get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<2216 → wantedMask (newAt (832+i.val))=get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<2216 → wantedMask (newAt (896+i.val))=get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<2216 → wantedMask (newAt (960+i.val))=get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<2216 → wantedMask (newAt (1024+i.val))=get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 4, newAt (1088+i.val)<2216 → wantedMask (newAt (1088+i.val))=get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1092) : newAt i<2216 → wantedMask (newAt i)=get4 s24 i := by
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
  · by_cases he9_13 : i<832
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
    · by_cases he13_15 : i<960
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg0 : ∀ i : Fin 64, outRef (0+i.val)%2=0 → outRef (0+i.val)/2<6283 ∧ wantedMask (0+i.val)=rootMask (outRef (0+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg1 : ∀ i : Fin 64, outRef (64+i.val)%2=0 → outRef (64+i.val)/2<6283 ∧ wantedMask (64+i.val)=rootMask (outRef (64+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg2 : ∀ i : Fin 64, outRef (128+i.val)%2=0 → outRef (128+i.val)/2<6283 ∧ wantedMask (128+i.val)=rootMask (outRef (128+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg3 : ∀ i : Fin 64, outRef (192+i.val)%2=0 → outRef (192+i.val)/2<6283 ∧ wantedMask (192+i.val)=rootMask (outRef (192+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg4 : ∀ i : Fin 64, outRef (256+i.val)%2=0 → outRef (256+i.val)/2<6283 ∧ wantedMask (256+i.val)=rootMask (outRef (256+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg5 : ∀ i : Fin 64, outRef (320+i.val)%2=0 → outRef (320+i.val)/2<6283 ∧ wantedMask (320+i.val)=rootMask (outRef (320+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg6 : ∀ i : Fin 64, outRef (384+i.val)%2=0 → outRef (384+i.val)/2<6283 ∧ wantedMask (384+i.val)=rootMask (outRef (384+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg7 : ∀ i : Fin 64, outRef (448+i.val)%2=0 → outRef (448+i.val)/2<6283 ∧ wantedMask (448+i.val)=rootMask (outRef (448+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg8 : ∀ i : Fin 64, outRef (512+i.val)%2=0 → outRef (512+i.val)/2<6283 ∧ wantedMask (512+i.val)=rootMask (outRef (512+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg9 : ∀ i : Fin 64, outRef (576+i.val)%2=0 → outRef (576+i.val)/2<6283 ∧ wantedMask (576+i.val)=rootMask (outRef (576+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg10 : ∀ i : Fin 64, outRef (640+i.val)%2=0 → outRef (640+i.val)/2<6283 ∧ wantedMask (640+i.val)=rootMask (outRef (640+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg11 : ∀ i : Fin 64, outRef (704+i.val)%2=0 → outRef (704+i.val)/2<6283 ∧ wantedMask (704+i.val)=rootMask (outRef (704+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg12 : ∀ i : Fin 64, outRef (768+i.val)%2=0 → outRef (768+i.val)/2<6283 ∧ wantedMask (768+i.val)=rootMask (outRef (768+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg13 : ∀ i : Fin 64, outRef (832+i.val)%2=0 → outRef (832+i.val)/2<6283 ∧ wantedMask (832+i.val)=rootMask (outRef (832+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg14 : ∀ i : Fin 64, outRef (896+i.val)%2=0 → outRef (896+i.val)/2<6283 ∧ wantedMask (896+i.val)=rootMask (outRef (896+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg15 : ∀ i : Fin 64, outRef (960+i.val)%2=0 → outRef (960+i.val)/2<6283 ∧ wantedMask (960+i.val)=rootMask (outRef (960+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg16 : ∀ i : Fin 64, outRef (1024+i.val)%2=0 → outRef (1024+i.val)/2<6283 ∧ wantedMask (1024+i.val)=rootMask (outRef (1024+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg17 : ∀ i : Fin 64, outRef (1088+i.val)%2=0 → outRef (1088+i.val)/2<6283 ∧ wantedMask (1088+i.val)=rootMask (outRef (1088+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg18 : ∀ i : Fin 64, outRef (1152+i.val)%2=0 → outRef (1152+i.val)/2<6283 ∧ wantedMask (1152+i.val)=rootMask (outRef (1152+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg19 : ∀ i : Fin 64, outRef (1216+i.val)%2=0 → outRef (1216+i.val)/2<6283 ∧ wantedMask (1216+i.val)=rootMask (outRef (1216+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg20 : ∀ i : Fin 64, outRef (1280+i.val)%2=0 → outRef (1280+i.val)/2<6283 ∧ wantedMask (1280+i.val)=rootMask (outRef (1280+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg21 : ∀ i : Fin 64, outRef (1344+i.val)%2=0 → outRef (1344+i.val)/2<6283 ∧ wantedMask (1344+i.val)=rootMask (outRef (1344+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg22 : ∀ i : Fin 64, outRef (1408+i.val)%2=0 → outRef (1408+i.val)/2<6283 ∧ wantedMask (1408+i.val)=rootMask (outRef (1408+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg23 : ∀ i : Fin 64, outRef (1472+i.val)%2=0 → outRef (1472+i.val)/2<6283 ∧ wantedMask (1472+i.val)=rootMask (outRef (1472+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg24 : ∀ i : Fin 64, outRef (1536+i.val)%2=0 → outRef (1536+i.val)/2<6283 ∧ wantedMask (1536+i.val)=rootMask (outRef (1536+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg25 : ∀ i : Fin 64, outRef (1600+i.val)%2=0 → outRef (1600+i.val)/2<6283 ∧ wantedMask (1600+i.val)=rootMask (outRef (1600+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg26 : ∀ i : Fin 64, outRef (1664+i.val)%2=0 → outRef (1664+i.val)/2<6283 ∧ wantedMask (1664+i.val)=rootMask (outRef (1664+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg27 : ∀ i : Fin 64, outRef (1728+i.val)%2=0 → outRef (1728+i.val)/2<6283 ∧ wantedMask (1728+i.val)=rootMask (outRef (1728+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg28 : ∀ i : Fin 64, outRef (1792+i.val)%2=0 → outRef (1792+i.val)/2<6283 ∧ wantedMask (1792+i.val)=rootMask (outRef (1792+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg29 : ∀ i : Fin 64, outRef (1856+i.val)%2=0 → outRef (1856+i.val)/2<6283 ∧ wantedMask (1856+i.val)=rootMask (outRef (1856+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg30 : ∀ i : Fin 64, outRef (1920+i.val)%2=0 → outRef (1920+i.val)/2<6283 ∧ wantedMask (1920+i.val)=rootMask (outRef (1920+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg31 : ∀ i : Fin 64, outRef (1984+i.val)%2=0 → outRef (1984+i.val)/2<6283 ∧ wantedMask (1984+i.val)=rootMask (outRef (1984+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg32 : ∀ i : Fin 64, outRef (2048+i.val)%2=0 → outRef (2048+i.val)/2<6283 ∧ wantedMask (2048+i.val)=rootMask (outRef (2048+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg33 : ∀ i : Fin 64, outRef (2112+i.val)%2=0 → outRef (2112+i.val)/2<6283 ∧ wantedMask (2112+i.val)=rootMask (outRef (2112+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg34 : ∀ i : Fin 40, outRef (2176+i.val)%2=0 → outRef (2176+i.val)/2<6283 ∧ wantedMask (2176+i.val)=rootMask (outRef (2176+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldEq (i : Nat) (hi : i<2216) : outRef i%2=0 → outRef i/2<6283 ∧ wantedMask i=rootMask (outRef i/2) := by
  by_cases he0_17 : i<1088
  · by_cases he0_8 : i<512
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
          · by_cases he15_16 : i<1024
            · have h := oldPg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
            · have h := oldPg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
  · by_cases he17_26 : i<1664
    · by_cases he17_21 : i<1344
      · by_cases he17_19 : i<1216
        · by_cases he17_18 : i<1152
          · have h := oldPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
          · have h := oldPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
        · by_cases he19_20 : i<1280
          · have h := oldPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
          · have h := oldPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
      · by_cases he21_23 : i<1472
        · by_cases he21_22 : i<1408
          · have h := oldPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := oldPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
        · by_cases he23_24 : i<1536
          · have h := oldPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · by_cases he24_25 : i<1600
            · have h := oldPg24 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
            · have h := oldPg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
    · by_cases he26_30 : i<1920
      · by_cases he26_28 : i<1792
        · by_cases he26_27 : i<1728
          · have h := oldPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · have h := oldPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
        · by_cases he28_29 : i<1856
          · have h := oldPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · have h := oldPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
      · by_cases he30_32 : i<2048
        · by_cases he30_31 : i<1984
          · have h := oldPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · have h := oldPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
        · by_cases he32_33 : i<2112
          · have h := oldPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
          · by_cases he33_34 : i<2176
            · have h := oldPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
            · have h := oldPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.H2 := by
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
