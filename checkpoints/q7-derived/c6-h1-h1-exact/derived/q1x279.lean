import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2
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
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x78c224089c53d089853c088871d089472206ec71e06e471b04904fd049412a0498169059810016340fd16100fb1600116045c11807501200a200b70a540f503cc0f206c42860a080ef03b80ed06b0228023421c0860217069c1a4001416a057c15b0568085020c0e703980e4038c0e2 else (if page < 2 then 0x613183e07e4a2c08041fc07f422c292c22f292822a2ddc1c32dd01c22dcd84b60f58262ce4139289013b04f01730420a8b04181042a049770fe06c70f943e420783ef0fb86b71ad83e024003f30fc86ba1ae4814204c3ea1acd83c60958080928551095424f0931824076c50907dc1de else 0x2acf893e1d8a3626d88e620d86c614184260ad80e24cc93433c893f24dc97a3488ed43b48dbe242ccd2245ce782448cd536f5882613c6f71cb0b831c9ce7a60a455a166459234784080ff8b381004c381000b330fecb321010ccf2cd4c300ffcc2f2cbd8806134262297c26a099d868)) else (if page < 4 then 0x2d14b442d290162d1d013472d1df62c1887611982e604895c256895643b913c600491f2490926249c91e430112a42f10be639882c20b883141e082d445483020bd1503f506d61b786d540386da44486dc40346db449d00c0df04171041008104c41542e040f400c41202c00ae3e48f90 else (if page < 5 then 0x3af990964198fa62cd8a9628588a61c985761258313a90ea13a80e9d3a79165459d21b459916a4870e7f3a0ce8564158b262a18a0622587161218306050df637ccdef4504dd1374cdd63748dd5375d8b1622187061558474384d05340cd0143d4ce0339d0ca3114c47312cc4a3124fdc else 0xf483cd4e3138a514944650c027b51113584f4d3d050dd43350c93504f3541e501420d083820f50094004f113ad4e8d38f05293a14e553914e413144d1cf4c3d34f503d38f5146d8f5646e12533d3cf5246dcf574950f5846e92554a6d90b642990762d18aa625988b61618323b14ec0))) else (if page < 9 then (if page < 7 then 0x3318cc03310cc151355df5130c123094c172da53e24f813df5830b1f2ca0b222c94b244e993a95788a754db136a5758a3d258896051b1471544d475545d51651a1550553d58023ac8f523cc8ee50f47fb1ff87fc1ff53d71a506a51a586984e7939c4e645784d814f453c03c90f283cb else (if page < 8 then 0x42a50a843450d043610ce43790dd5ca906541a54225b754245c5d6d95c4970a3fd53b14ebd6e55bc4fa33e713363d14f673dc0eca3b255795901572590966d55dd63e55d157858fcea50000e5e3a38e893a30e8f59bd4eb3684dac3698da23764ddd342548352295f952016275910cbf else 0x5e716355cd17b1581560458296085c391d956391b146ad1ae46b51ac56815a2566d76f568d59f5dc174a5e0574c5e25174561558a56117415cfd782557555c5cbd14a5dc513844dd13454b153154ad709438949a524d72952456fd5bf1499526173b5c014955c997255d0942e42b50aa)) else (if page < 10 then 0x3adcd2e33b8c4c2e20b4b2a58a54261492920c87311b8059f10642b308f017f04480b24bcd2f24bc52ef5e456c55b0d7935e557c15e592e84b912e14b392cb4b2169f4a8529f4a5d2964a4d67059dd676492124a5d517505ea97a94879648591d64e5d2164a5ee121058c963158dd736 else (if page < 11 then 0x1170666191060a16ec3c40f043bd0ec43a80dec36e0d983520d0832f0f0c3c00ef031b0e5038a0de836d0c283090bdc2e10f083bf0eec2c80e9439c0e243790db03080bd02df37016cb3df12f94bb52d14a9529c49f926b496d22b48751fb47991bb460116b456114743ed07f4060edf else 0x1a3c68c1a2067d19d4668191861b17f05e617545bd4a184f713d44f213b519d46504e8428d09c416d04940f0fef3c9cf233c704c83c20efb3bc8ee93844c073010bff2facbe02f28bbd2ec08e823908e011f48ce22b88a221a07f11fb87e911b47d71f347c41eb479f1dd07421a3468a)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x4a08a202878a1b285919f4668a0c418d04a3fc0fee3facfdb3ca0f2527bcf093bcceea3944e4d38a0e1f38489ce3020c053000bcb2ec48ea239c8e223608d1229089721ec86a23a48e6238484523408b822bc8a322588691fcc7f01fac7e11f687cf1ebc7871dd87641d507c51ee4744 else (if page < 14 then 0x38407b11f81c0040996665412a84a21284490923e48e91a0467119646310a5428909e425108b419105d412cf293c98f203c4cf0a3bf4ef43954e523938e4538f4e133678d96360cd5c32f4cba32acca331d8c093018bf62f88bbf2eccb1c2c68b172c3cb082bd4ade2ae4aa74a9d287 else 0x2a50a9347811de47311ca283872e453c59d44ac59c44a11263e60f963e5511113851294451110208ceb0209cc3e39d082630e8e7237fcb3d36e46cd2ce8db71518a5314fce051504a4e34f8d3c29300a50290a4626cc9a5269053e026053914dc45d112844906d01a903d00f003a00e5)) else (if page < 16 then 0x532575f5d6d7574c3cf7855655565a795585a3d55758ad68e549d66b54915fe53494e153915cf573968157356614ccd5c84cc95c656d15b356c14da53054aa52954a44f953dd4f6d3d24f253c64d4d34b4d213444c993244c8531b4c594b34f793d54da134f4cc531c4c4511b474d273 else (if page < 17 then 0x5bf930404d94d34c1ce754ee81e54a481e007681e41548d02256c69707701fa0784a6037c88ef2564ec13400f1b33142000f654ea39f12474a395bb518d2fb56dc94140096665f157c45f0d61e5ec16f857496e25e615ae56fd5be5ed55bd5e9d7a45e796df52854cf532d77f532976b else 0x397542b4d0948428b96a95be412e373938229848fb095133e1bf547e04756231fe40f71b192ae3c9142c368139842ac59325ec127395ce584ff4f5b075d73852ed33c592411a4bb082424e0939254c0f8143454f20946eb24681b6204881a37803db25246e23734dcf15514a75750a2d))) else (if page < 21 then (if page < 19 then 0x3d256b63bf90ac5a2ce6859a0db24bad2d06549951653994c652d94965219476515944650d941650193f64f193a64e4034096cdc33ae8807534450b4bf4e031abcd9c13ecffa4ee148d5d0c3d30fc03c759f480133e95761a916994dec59a39dd50c4b800bb37b12e74b700b4335cda5 else (if page < 20 then 0x206151855a493c559c1413e4d67f3a48c4155a93c14f0176210bc99a265801510fc4330060710148c524146c525145c51f3320cc72cacf473d1883426849a0267d14846c91b443f112244950b042c86a81a9d1be47751c5453914d442910941b106b0ad044847f1202480c040030129a else 0x30b14ac467854b3328f3e242850f39c0a561be80be2cc0a5c1bd00043cc041b1b940ec374018007bcde707a01ee028809d07c81d353501f1205ce7b4fb054d012495d04fccc34c153674d7156c4edd5683d910d51ab134e0f616a724a89451b086b036a06ae1870db537ace0237a8a22)) else (if page < 22 then 0x2454ce63958e934a3093d248880b14304fc14397c829795f04ba92cf30ad7c64c3157c00fd69b3790cb5350ce8230d0cef4ba4e6f34311815d58202142062b3a7c09b0c2cdc82d4000c1558b4d02780f100205651ac403e02e8b214b4904109746e442083eb0ad46f22d3c56304f4e63 else (if page < 23 then 0x549450133c40bf00c500151cd33f103156b36fc6be545558f57bc8fa39b967551a8dba3c7cf2a5194a11243455515283aa4af08191ba85074708a0d0118048443d0c72ca511d248081506186df5f1c25252409793ad89784fe16a5096413558e064804c930623dc8a54a60eb33474d21 else 0x19673caccbe0cccc0f3470b1d4940c373cd96210fb11f736f0dd439ad93b64e0c24204493e0f40c23091c2561b8cb4155988f65cdd6a8)))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 5 then (if page < 2 then (if page < 1 then 0x9241238246048a0908120823e0408080c101006b83d807a80f481e703cc077c05140cd81b106040a7814d028404f809e802d827004dc099012f0250048c00fc106818e030405f80ba0172001a088c09e01360220112405b00b40120023004500e10108083c03f007a00f001b01dd81c900c40060008005f else 0x15542a7054a012b03fe082c5260a2614380db450c0a100122009c50109f8003e01ac42d083e10302058409080e10181fa005c80c10fb01f5800787be0f7002ec18287a00f3c1e703c607580ea81d3039f06de0d2c15a8298052609cc138026804cc09941300081804b097412e025900a509601290024849a) else (if page < 3 then 0x6a078c81b02bb2058033481101992040005480b101020144020803031f1f603eb07a00eee015238106ff0dec1bc837506e402731b7c36e86d70d961b1436206c10d801afc35f06bd0d701ad4359004b8d621aac35500028081033a353069e0d2019203158127843b162c01345650ac815882b085600aac else (if page < 4 then 0x2cfc59d8b37166c2cc4015cb2e16522c8458e80c195fc2aa8552801c94bc296852c8a5800c528ac512806e939e00a24d1898a1312261c026c02292f200324a70946128824f849e893a126024bc02c40ea9244248048b090d121824144820903120423f047d08f711ec016e0b740d68075208402cc03c8071 else 0x350c6908d1d00d134306820cf819ee33cc6788cf019de33b46760ce619ca338c6708cd919a032d464c000080033100013c00384ab30d861a011c986630c80164c2d185801926158c2a184c30900c8cc221842307460c0c10181e30386068c0317d42f8c5e08ba416f02dd45b88b57002b2d405a78b4d01fd))) else (if page < 7 then (if page < 6 then 0x19e7aa002180953cd87978f2d1e58042e072c0949e423c7c78e8ed51d883ae075b0eb31d64015e7518e9f00093a4c0694e821d0201467378e6e1cda39b0031ce6b1cd239907318e560037381c7008df51bca3790014cdcc1b90371c6e30dc51b8837046df8dbb019f010e07ec02e9b6836b40194d8b1ab6 else 0x59e96a12cf0077007a95f00b3a5784ad00ff40eba5304a40946128a2506494000cd2432468489c90c91da23b047408e111c1237a01c6086d1a62344466c8cb9186230446040f7d11d000b4460887110d02ab435086390c5218642ec00ec14482d1423084190822100410c8209017202040148008f940023) else (if page < 8 then 0x535402b40508047526ca48021e810f51dca39947228da0062a3280efa896005a01bc00b80855054a0793f8029f011e9f993f227e24fc09f793ee27da081a0d9c030a7764ed8046d38e26f4090e99f8020a65c00aa993931026184c2c9851308260c4c0897f92fe0013032200852fa00674bb897492df25ba else (if page < 9 then 0x5c8cb5f81c7ad7a5af0b5d16b92d705adc0edd6ab2d500036b4d817b84b7010603ad6752c9e00f6b1c9638038506e2b1296222c42017a00755f32be257c0af795ee2bb4005e02d408b80895704026558f2ad65598068554d2a98552caa50008802954a0a92951d01a95454a8a0200aa22542c00954ec00cb else 0xc9d99382f905f1c0d8d7c62eda5d58b9b81b7ae48))))
  (v >>> (15*(i%64))) &&& 32767
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x92c24b08ac0c106f00c4092c0c007b824b01b824b0710142092c1dd0000145009411e03e81d305480e70498086012004107f00e105f41d500781bb06380f105600bf06b81f3086c1ef041020c01c820206001c601bc22208cc0df07b40b6072020d01840170660168049409104a0129 else (if page < 2 then 0x92c24b092c24b092c24b092c24b092c24b08b824b092c24b068c00c092c0e9092c24b00d424b092c13c05fc0ba080011b05780ec092c064092c2230178065031c21a03080d605ac1fe092c0ab092c044058c1fd092c24b0388216025417c092c073079c24b092c218051c1ec08bc090 else 0x92c24b092c24b092c24b092c24b092c24b092c24b06e424b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c02e092c24b092c24b092c24b092c24b092c24b092c24b01f0175092c24b092c24b092c24b076824b086424b092c24b07e024b092c24b092c24b012424b)) else (if page < 4 then 0x1ec100051824b092c24b092c24b092c24b092c24b092c24b02f824b07c424b092c24b06d40d5092c24b092c24b05d8004092c24b092c24b092c24b092c24b092c24b092c02c092c0c5092c208092c166092c212052008f00b40b8092c24b092c1c7092c24b092c24b092c24b03d424b else (if page < 5 then 0x92c24b092c24b092c24b029024b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b022424b092c24b092c24b092c24b092c24b092c121092c24b092c24b092c24b092c24b092c24b005824b092c24b068824b05dc24b092c24b002801d01e824b092c24b092c24b else 0x92c24b092c24b08c424b092c24b092c24b092c24b092c24b092c24b092c0c6092c24b092c24b092c18c06fc24b092c24b092c24b092c24b092c24b02f024b092c24b092c24b092c24b065024b092c24b092c24b07a024b092c24b092c24b092c24b092c24b092c18d092c24b092c24b))) else (if page < 9 then (if page < 7 then 0x92c24b092c24b092c24b092c2270904076092c24b077824b091824b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b045824b02c024b092c24b092c24b092c24b092c24b092c24b092c05d092c24b else (if page < 8 then 0x92c1b6092c24b092c24b092c24b092c24b092c24b092c24b092c24b066824b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b001424b08d824b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b08f424b092c24b092c228092c24b else 0x92c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c012092c24b092c24b092c1f9022024b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c1df092c24b092c24b092c205)) else (if page < 10 then 0x92c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b08c024b092c24b092c24b049024b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b075c24b092c24b else (if page < 11 then 0x92c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b else 0x92c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x92c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b else (if page < 14 then 0x92c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b else 0x92c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b)) else (if page < 16 then 0x92c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b else (if page < 17 then 0x92c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b else 0x92c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b))) else (if page < 21 then (if page < 19 then 0x92c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b else (if page < 20 then 0x92c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b else 0x92c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b)) else (if page < 22 then 0x92c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b else (if page < 23 then 0x92c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b else 0x24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b092c24b)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then (0x11c04e017007802000e80500197403a015006dd010807401b7404201d00add00e806c01b7403a01b00af4036015006dd01080740370807403600db603b00f806fb00f806c0176c07601d00df601d00d802fb00f80740371804c00e004001900b00500111804c016007002000c80580291804c016007001900b00500111804c016007002000c80580111804c016007002000c805001164042019004c201900b8026b80dc02e007ae03700f805f700f805c00f5c06e01900bee01900b801f700f806402f1004800c0040011007003001110048014004001100700300111004801400600110070030011100480140060020008803801910048014006002000880380114409e011007c3811c04e017004001e00a0034f017807c01f3c05e00f003cf00f803c00f7807c01e0079e01f007802e780bc02200f9e01f008803e7804401e007bc02200f003fc02200f003fc02200f005cd016807401b6807401a0059a02d00880366807402200db403a011006da01d006802ed0088034017080440120050010004801800924052019004c9014804401324032011004d20190088026480a401200592019004801648064012007a4032009003c9008802400f48044012007c8044012007,0xe250dc10d930d650d370d090cdb0caf0c810c540c260bf90bcb0b9e0b710b0d0aa90a4509e1097d094f092208f408c60899086b083e081107ad074906e50681061d05ef058b055d052f050104d404a60478044a041c03ef03c303970369033c030e02e002b30286025901f501c70199016b013e011000e200b400870059002c0000) else (if page < 2 then (0x4b423f2d08ecb015803c01800b40540240064b015806c01e00c005a02a0124b015806c01e00c005a02a0064b015806c01e00b40540240064b015806c01e00c005a0240066d016809401bb406202d012ed01680ac01bb405a02b012da02b0128037580ec05a02bec05a02b005eb01780b4057780b405600bec05e02d015ca423f2908eca4233c40d2031014ca015003801800a404c0240044a015006801c00c00520260124a015006801c00a404c0240044a015006801c00c00520240046901880a40139c06e027003e701b80bc04fb80bc04e007dc052027003ee02f014809e040c2041010e102080840238408202100ce1010806402304042019008e1020808403b8404201d008c101080740238404201d00cc1010807403308074032011c2041010807f0808403e0118202100f80470808403e0198202100f80670808403e01d8202100f8076100f80740230807c03a0198f84763e1198f84463c09e01f008003e01a00b003a3c09e02f00f804001f00d005a3c09e02f00f804001f00d003a3c09e02f00f804001f00b003a3c09e02f00f803e01a00b003a3a1198e027007802000e806802800c8e02700b803c01000740340148e02700b803c010007403400c8e02700b803c00e806802800c,0xe6b0e550e3f0ddb0d770d130caf0c4b0c1d0bef0bc10b930b660b380b0b0add0ab00a830a6d0a570a410a1309af094b08e708830855082707f907cc079f07720743071506e706b9068b065d062f060105d305a50578054a051c04ee04c0049204640436040903dc03c603b0039a033602d2026e020a01a60190012c00c800640000) else (0x62812408a005c5032812408b8a05502481168213ba084de8212fa084b682129a0847e8211da0846682111a0020008203e01e00e0060020a0030008203e01e00e0060020a0030010004101f00f0070030a0030010004101f00f0070020a0030010004101f00f0060020c104081040438208102080c70410204101fc081fc08203ffe03f01d80dff01d80dc03ff80ec06e02ffe04101f807ff810407e03b8203f01d807e080fc07602f8203f01d80de7612d9d847e740ba01f00f0076032015006aec0f603b00ddd81ec07602bbb01d80ac0377607b01f80ee6e1199b01d807c03801b80c804c016b703b80dc02f6e037013805e040e2041018f102080c4023c4062029008f102080c4053c406202d008f102080c405b0406202d008f101880b4053880b40520118203101680a7880c405e011e204101880bf880c405e029e203101780b7101780b40230406202f016e202f01680a65e12d97847e5c0ae01f00c005e02a013003a5c0ae03700f806002f015009a5c0ae03700f806002f015003a5c0ae03700f806002f013003a5a129,0xc730c440c150be60bd00bba0ba40b8e0b780b620b4c0b360b200abc0a5809f40990092c08fd08ce089f08700842081507e807ba078c075e0730070206ec06d606720643061405e505b605a0053c050d04de04af04810453042503f703c9039b036d0340031202e402b60288025a022d01ff01d201bc01a6014200de007a00160000))) else (if page < 4 then (0x3c81a4092029e206902480a7c81c40d2029f20710348127c81a40ca029f20690328127c81c40d2065f2071034819ec2141b084b6c211db08466c2111b0038010006102f01700b0020b0038010006102f01700a0020b0038010006102e01600a0020c205d02c81470817c0ba059af843ff817c09e01ffe05f02b807ff817c0b601ffe06102f807f0817c09e01ffe06102f813ff81840be057c205f02b813f0817c0b604fae8567e817409a01dfa05d02a8077e81840ba01dfa06102e8137081740aa01dfa06102e8157e81740b601dc205d02d8077e81840ba05bac03600f006002c81580a8048f20590248067c81840b2019c20590248067c81840b2049f205902a8067c81840b2055f205902b8067c81640ae049c205902b8067c81840b2057c205902b8126a00d0030014409c04c0240043881840a2011c20510248047881840a2049c205102680470814409e011e2061028813e8813c092011c205102781268813c09a011c502a811400b8a04d0228017140ca04d022e2815409a045,0xbea0bbc0b8e0b600b320b040ad60aa80a7a0a640a4e0a380a220a0c09a8094408e008b20884086e0840081207e407b60788075a072c06fe06d006ba068c065e0630060205d405a60578054a051c04b8048a045c042e040003d203a403760348031a02ec02be025a022c01fe01d001a201740146011800ea00bc008d005e002f0000) else (if page < 5 then (0xbf03f810007f03d01b80bc03ebe85e6fa171be8586fa141be84eefa137be84b6fa129be847efa11dbe8466f80fc04001f40f407403600f2f80fc04001f40f407402e00f2f80fc04001f40f406c02e00f2f80fc03e81e80e806c02e00f2f80fc04001f40e806c02e00f3e81d40da05d8103e81b40bb0207d03a81b7e81ec0da05d8103e81ec0bb0207d03d81b7e81ec0b603bfa07b03580eff81f40f603bbc85c6f2141bc84eef2137bc84b6f2129bc8476f2119bc8446f00f804001e40ec07403400e2f00f804001e40ec07402c00e2f00f804001e40e806802c00e3c81d40d2059ee06702b80dff81dc0ae037fe07703380dfc81dc0ae037f207703380dff81e40ee037b88506e212db884a6e211fb88476e00f004001c40dc06c0340142e00f004001c40dc06c03400c2e00f004001c40dc06c02800c2e00f004001c40dc06802800c3881b40d2051fe06f02780bf881bc0ce02fe206f035813fe81b409a02dfa06d03280b7e81c40da02dfa06d03580b7881b40d602db403a00f007003481980c8048,0xc200bbc0ba60b900b7a0b640b4e0b380b220b0c0af60ae00aca0a660a02099e093a08d608a80879084a081c07ed07be079007620734071e070806f206dc06c606b0069a0684066e060a05a60542051404e604b8048a045c042e040003ea03d403be03a80392032e02ca0266020201d401a60178014a011c00ee00c0009200640000) else (0x3401600a00488238118010d0058028012208e04400434412208f044d0824411e089ef06782bc11fbe0cf04f823e8413e091047e702b812008f045021801d9e0af04f823f3c15e08f043e782bc11e08baf04f823c1179e0af048823f3c13e091047d7827c12208f9f048823c10f5e091047822fb419a0ad046d882b412208dcc04e024011a08a042003330158090046822810800ccc056027011a08a04200333413a091046d6827412208dad0488234117d20c9054822764192099044d08264122089c804c0240112086042002324152099044e482a4122089c904c8244113520990488226a4122089042e48244112087810388184083020790308106040f2071020c081f40c20418103e81c40830207d0388186040fa079020c081f40f20618103e81e40e30207f0308106040fe071020c081fc0e20618103f81e40830207f03c81c6040fe07d020c081fc0fa0618103f81f40e30207f03e81e6fe17dbf85e6fe171bf8506fe13bbf84befe12dbf847efe119bf03f810007f03d01d80dc03ebf03f810007f03d01d80bc03e,0xc5a0c040bae0b7f0b500b210af20ac30a6d0a3e0a0f09e009b109820953092408f508c608970868081207bc07660737070806d906aa067b064c05f605c705980569053a050b04dc04ad047e044f042003f103c2039303640335030602d702a80279024a021b01ec01bd018e01780162014c01360120010a00f400de00c800640000)))) else (if page < 9 then (if page < 7 then (0x7702f81600af055029805ddc0b005782a814c08e0177702f81600af055023805ddc0be05782a814c08e0175f82bc15608fef05782ac14f620af055823ef01600ad055029011802cec05e02c015a0aa05200b3b01780b005682a811802cea05d02b01560a204500aaec15e0ab045dd82b415608baf05682ac117760af05682aee01600a90530290110028e805c02c01520a605200a3a01700a90530290110028e805c02c01520a604400a3a01700b00548290110028e90548294113d20a90538226fc16e0af053f302b81500a7051021804d6e0af053821edc1520a7043db82bc1520a7e405602a014a0a20420093801800a104f0270120020e00600284138098048008384142099048f0828413a091e10508274133c20a104f82478414209f04ce0828413e099a104f8264123c20a104f82770414209f04eff837c17e09fbe050027c134096047007b7817c0a004f826812c01ede05f028013e09a047007b7817c09f04d025811c01edf04f825c11fb80a004e826812808c00e6e02f014009d04d0230039b80bc04e826812808c00e6e02f014009d04a02300397609d04d822ee014009904b0250110018d805c028013209604a00636017009904b0250110018d805c0280132094044006364132097044d0826412e0899904b8254113ac09e04c025c12408600b5b827c12e087d705b826412f6e09f04c825ec01400910470230110010d0050024411c08c0440043401600910470230110010,0x10c71071101b0fc50f6f0f400f110ee20e8c0e360de00d8a0d5b0d2c0cfd0cce0c780c220bcc0b760b200af10ac20a930a3d0a0e09df09b0095a090408ae087f0850082107f207c3079407650736070706d80682062c05d60580055104fb04a5044f03f903ca0374031e02c802720243021401e5018f01600131010200ac00560000) else (if page < 8 then (0x7703781a00cf063023809ddc0de067832818c08e02777833c11e04fdf067823c09fbe0cf063813f3c19608f027f7834419e04fdf068833c09fe20ed0688337701a00cd065031011804cec06e034019a0ca0460133b419a0c5046f6837419a0c5ed066832c11bda0dd066832fb419a0cb062e8833c19a0cbf90748364193d00d8068032418808802474832418a089d10648314113a20cf064831f9c1ae0cf063ea833418a045c9062821408b9a0c90628216000c105f02f01700b00206082f4142041c105f82f4083fc0c005f82e816c09e01f7f030017e0ba057027807dfe0bf05b827ffc17e0b7057df82dc15e09fff05f82ec15ffe0bf05d82defc1760b704fdf82ec16e0afc105f82bc13f820bf05b827f0417e0b7057fe030017a0ba0560270079f40be05e02ec1640aa04d7d02f81780bb0590268075f60bb05580eef417609b01dde82ec15603bbf05e82ec077fe0f705f82dfd817c0b805b82c814c096be05c02dc1640a604b00dbd817c0b805b82c814c036f605f02e016e0b204b00dbd81700b7059029812c036b7053825c06f720b705380dfc01800b105602a0120030f105882a4123e20b10578247c41620af054d882bc152091f105882bc15bfe0ef05f82bef81600af055029811c02e,0xe7f0e290dd30da40d750d460d170ce80cb90c8a0c340bde0baf0b800b510b220af30ac40a950a3f0a1009e109b209830954092508f6089f0870084107eb079507660737070806d906aa067b064c061d05ee05bf0569051304bd048e045f0430040103d2037c032602d0027a022401f501c601700141011200e300b4008500560000) else (0x3f41e20ed072f883b41d60adf107683ac19bfa0f107683afe41d20c9054f883a41920a9f907883a4153e20e907382a7c41d20e7064fb03b81d00e706302980cd0007083781b80d80680282000e106f03701b00d00307083781b80d806802800c10007083781b80d00500182000e106f03601a00a00304001c20dc06c03401400608083841b20a18083841ba0a1e106e83441430107083741b301070837c143c20df06c8286020e106f8367841be0d9068c041c20df06ef0837c1ba0d18083fc1c20dffe070037c1b40d6067017bfc1be0cf04fff83841be09fe106f833c13ffe0e106f833f841be0db067c041fa0e106efe837419a09de106e833413bfa0e106e8337e81bc0dc06d832813405a8083e41c20d9f807003641ac0d40640163e01c00d906b0350130058f806c83581a80c804c0163e41b20c904cfc83841b2099e106c8324133f20e106c8327801a20ce0660320120050f10708344123c20d10648247c41c20d1066e88334192091f10688334193c20d10668327c41a20cf048f0834419e091f1070834419fe20d106783274419e0cd048f8834419e0cde1068833c19bfe0ef06f833fb81bc0d0067832818c08eee06f034019e0ca063013bb81bc0d0067832811c04e,0xe3e0e0f0de00db10d820d530d240cf50cc60c970c410bea0b930b3d0ae60a8f0a380a0809d809a909790949091a08ea08bb088b085c082c07d607a707780749071a06eb06bb068c065d062e05d805a8055204fc04a604770448041903ea039403650336030702d802a9027a024b021c01ed01be018f01600131010200ac00560000))) else (if page < 10 then (0x2f407b62031af017d680b6ac05752029a7013d28096840433e01f9d00ecd806e640332e01791008c7803e3401b1200987003c28016020fe07e03e01e00c00404041fc0fc07c03801800808083f81f80f007003001010107e03e01e00e00600202020f90788386020fd0788306020ff0708306020ff0788386020ff07c8386020ff07c83c6020ff07e8386000ff07d03d81dc0de03f4001fe0fa07b037817c07eff07d03d81dc0de05f01fa000fd07d03d01d80dc03e4001fa0fa07a037017807cfd07d03d01d80dc05e01f3f41da0dd05eff03f01f60f207502e80f5fc0fb07903a81b40ba03d4001f20f607a03a01700788003e41ec0f406c02e00f1f20f607a03a01b00b803c7b839c1ae0b7ff07b839c16ff20f707382dfc41dc0ec07403401600708003c41dc0e806802c00e10107883b41a3e20ed0748346020f107683a7c41de0ed074f803bc1d40e606702b80ddfe0ef06782bfc41de0cf057ff83c41de0afff07883bc19fe20ef07382be020fd07883b7f01da0ea072033015806cfd076833415be20ed06682b7f41e20ed056fe83c41da0cd,0xcb20c9d0c880c730c5e0c490c340c1f0c0a0bf50be00bcb0bb60ba10b8c0b770b620b4d0b380b230b0e0ab70a600a0909b209820952092208f208c208920862080b07b4075e070706b0065a062b05d5057f052804d1047b044c041d03ee03980341031102e202b20283022d01fe01cf01a001710142011200bc008d005e002f0000) else (if page < 11 then (0x1e609800c004f381300930270063001300930200062b013009301600627013009300e0063f81e609003f0043f01e609003e0043e01e609003c0043cc1e00900380043cc1c00900300043cc1800900200043cc17409001d00438017409003000e8021e60ae04800b8021e60ac04800b0021e60a804800a0021fc0a304801f8021f80a304801f0021f00a304801e0021e60900118043301460900260043201460900240043001460900200042e814609001d0043cc13c09000f00428c13c09000f0043cc13809000e0043cc13009000c0043f812609003f0043f012609003e0043e012609003c0043cc12001300870024c12006000867024c12004e00864024c12004800860024c1200400085d024c12003a0084f024c12001e0084e024c12001c0084c024c1200180086282ec16e04501d80df8a0c4e2811202081ff03ffe81f7ec0f7f2079f703bf981cfc40e3de06fed036f481a79c0cfc2061df02fee81776c0b7b2059d1028e68137240937e03f,0xb750b460b0a0ace0a920a560a1a09de09a20966092a08ee08b20869082d07f107b50779073d070106d20696065a061e05e205a6056a052e04f204b6047a043e040f03d30397035b031f02e302a7026b022f01e601d001ba01a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (0x7f03cc13007e00c7e03cc13007c00c7c03cc13007800c7983c013007000c79838013006000c79833813004e00c79830013004000c7982b813002e00c7982a013002800c798260046018f304f026003c018f304e0260038018fe07c024c0fc078fe07981f8027f80f303e004fe01e6078009f983c00e0013fe070024c0fc060f8070024c0f0060f30700180027fc0ce04981f809df00ce04981e009df00cc04981e0099c00cc04981800999c0cc0498138099fc0c804981f8091fc0c004981f8081f80c004981f0081f00c004981e0081e60c0020004f8018009303001033818009302701033018009302601032018009302401030017409302000ebf815809303f00b3f015809303e00b3e015809303c00b38015809303000b33815809302700b32015809302400b30015809302000b2e815809301d00b3f813c09303f007bf013c09303e007be013c09303c007bcc13c01e009f0027812606000f64027812604800f60027812604000f56027812602c00f7f027012607e00e7e027012607c00e7c027012607800e798270038013e004e024c0c001cce04e024c09c01ccc04e024c09801cc004e024c08001cba04e024c07401cac04e024c05801c9e04e024c03c01cfe04c024c0fc018fc04c024c0f8018,0xe8b0e4f0e130dd70d9b0d5f0d230ce70cab0c6f0c400c040bc80b8c0b5d0b2e0aff0ad00a940a580a2909ed09b10975093908fd08c108850849080d07de07a20766072a06ee06b20676063a05fe05c20586054a050e04d20496045a041e03ef03b30377033b02ff02c30287024b021c01e001a40168012c00f000b40078003c0000))))) else (if page < 18 then (if page < 15 then (if page < 13 then (0x7e03e014607c03c7f03cc0fc023fc07981f0047f00f303c008fcc1e0070011ff038014607e0307e038014607c0307983800c0023fe066028c0fc04ce0066028c0c004cfe064028c0fc048fc064028c0f8048f8064028c0f0048e0064028c0c0048fe060028c0fc040fc060028c0f8040f30600100047c00c00518180081980c00518130081900c00518120081f80ba05181f0075f00ba05181e0075980ba0518130075900ba0518120075800ba0518100075e60ae017008ff81580a303f00b3f01580a303e00b3e01580a303c00b3201580a302400b2e81580a301d00b3f81e609e03f007bf01e609e03e007be01e609e03c007bcc1e009e038007bcc1c009e030007bcc18009e020007bcc17409e01d007bcc15c09e017007bcc15809e016007bf814609e03f007bf014609e03e007be014609e03c007bcc13c02300f70028c13c06000f66028c13c04c00f64028c13c04800f60028c13c04000f5d028c13c03a00f56028c13c02c00f7f03cc13807e00e7e03cc13807c00e7c03cc13807800e7983c013807000e79838013806000e79833813804e00e79830013804000e7982b813802e00e7982b013802c00e7982a013802800e79827004601ccc051827009801cc8051827009001cf304f027003c01c,0xe8b0e4f0e200df10dc20d930d570d1b0cec0cb00c740c380bfc0bc00b840b480b0c0add0aa10a650a2909ed09b10975093908fd08ce08920856081a07de07a20766072a06ee06b20676063a05fe05c20586054a050e04d204a30467042b03ef03b30377033b02ff02c30287024b020f01d30197015b011f00e300b40078003c0000) else (if page < 14 then (0x1e009003e802400b1804e3005c6007ed4757d30685fe07e03cc0fc07cfe07c03cc0fc078fc07c03cc0f8078fe07983c00fc070fc07983c00f8070f807983c00f0070fe07983800fc060fc07983800f8060f807983800f0060f307803800e0060fe07983380fc04efc07983380f804ef807983380f004ef307803380e004ef307003380c004efe07983300fc04cf807983300f004cf307003300c004cfe07983000fc040fc07983000f8040f807983000f0040f307803000e0040f307003000c0040f3067030009c040f30660300098040fe07982e80fc03afc07982e80f803af807982e80f003af307802e80e003af307002e80c003af306002e808003afe07982d80fc036f807982d80f0036f307002d80c0036f306002d8080036fe07982b80fc02efc07982b80f802ef307802b80e002ef307002b80c002ef306002b808002efe07982b00fc02cfc07982b00f802cf307802b00e002cf306702b009c02cf306002b008002cf305d02b007402cfe07982a00fc028fc07982a00f8028f807982a00f0028f307802a00e0028f307002a00c0028f306602a0098028f306002a0080028f305702a005c028f305602a0058028fe07e028c0fc07cfe07c028c0fc078,0xe010de30dc50db20d9f0d8c0d740d5c0d200ce40ca80c6c0c300bf40bb80b7c0b400b040ac80a8c0a500a1409d8099c0960092408e808ac0870083407f807bc07800744070806cc06900654061805dc05a00564052804ec04b00474043803fc03c003840348030c02d002940258021c01e001a40168012c00f000b40078003c0000) else (0x1bc0ce027d2067013f7034819f781a40cfd40d2065da069032e5011dd02d806ef81740b77c0ae017ee05f02bd902b805fb81640af7c0b2057ea055022dd02a8116c815408b740b2055ae013b6057b6055ae055f405a01dfa04101ec101e8076080f405bf407a03bf407601df407602d8203d01df902080e6080e4053e4072037e406e019e406e0298203901bf500af5012ca015ea039e402bc80979019f6037019e50168096d012801690128016d0148096b011ce023940475403a015e805400b54032015e806402bb009dc0275009cb007802eb006802e7007801ee00f003ce009003dc012007,0x735071406f306d206b10690066f065b063a061905f805d705b60595057405530532051104f004dc04c804b404a00480045f043e041d03fc03dc03bc039b037a03590338031802f802d702c302af029c028802750262024f022f020e01ee01ce01ae019b0188017501540135011400f500e300d100bf009e007e005e003f001f0000))) else (if page < 16 then (0x1aa093f306aed83575c1abc80d4066032018a084e406a032018a0840227e82f413b7a0ad04efe830417b820bd04efe82f41777a0bb04ede82ec15b820bd05dfc82e4133f20b905bdc82dc133720b7054fa02f01700b205202529412b7a095bd052dc8296f4173660a5bb05b82ceb414a085e50548296a414a085ad0548296cc147560a3a5051ce826412b660939b049cb824e54127960ab045e5826c1175609b045d5823c1175608d045cd82341172e08f043d3822410f2e089043c7822410f8a08d042d2823410b2a08d042e2822410b2a089042d1824e8c1172608ba3043c5821e8c10b1608587042fd03a8157e81d40cbf40f2075,0x7ad07980783076e0759071006c706a506830661063f061d05fb05d905b7059505730551052f04e604d104bc04a70492047d046804460424040203e003be03a90394037f035d03480333031e030902e702c502a30281025f023d021b01f901d701b501930171014f012d010b00f600e100cc00b700a2008d00780063004200210000) else (if page < 17 then (0x1c50668326bc144092048823c109f00c004c02000f206802c010407c03c01c0080032008f406082ec16e0a404a6782bc1440920478212fc0fe03f81f40ec05e02080f8077d40ba05602ac14408a8e01f40c203c010007402800c8003e41ec0f406482e00f17603f01d80c005a024010007402800cbc03e01d808003e01d00b00500191c04e01f40c203c010007402800c8f017807c02000f806802d7004001c40dc06802800c2c008003081780b80500107082e013209604a02200311c01e008003a01a00a00325803c01800b40540240064001840b805802800f004001d00a00325c06e01f00c005e02a0135e00f207603a01c40b0038e105f027c134096047007ac008003081780b00500105f810007f03d01d80bc03eb802000e206c0340140061f00c0045021810807802078833c1600af051824405d2c01e00ec06002f01680a4019da0cd06282c014009104700437817c0a004f826812d820bb02080ee000fd07883b819e0cd05801c38a0f806a828c0f1f80f807a8350147520a004c8258128091a2049022810c084d506282f01700a3f807002000f207403401840bc05802800e0041c50268127cc167f60f3f7079fa83cfb41d60abef07683afdc1ce0c7ed0728297b41ca0c5ed0748397c81d40e6072028bcc147d60a3f3075f3828fcc1cfd60e7f3072ee835418be40da06b0350125e6093db049f9836f5c127e60d7,0x10090fe60f9d0eec0ea30e5a0de90da00d3c0ce50c680bf90b880b310ada0a830a2d09d6097f090208ab085407fe07a7075006f906a3064d05e90586053d050e04aa046d043103e803ac037002d902b602a1028c027702620240021e01fc01da01b80196015a01450130011b010600f100dc00c700a500690054003f002a00150000) else (0xf305e02ec15e09a01d7702ec1600af053023b981ac0c8063821bc419e0be05782a81234105d82000fa07403600f00760300168092000ff07983b817df00f307003641911804c016008203800e80640119e0b7027811406f700b005482981480889701c40ce03e01d80c005e02d01350010007102080f0070037016808003f0006102f01600a003e010007c03400ee283c81cc0cd05782ac1440920434e80f403e01e00ec05401aee06782f815e0a905302467812003e01d80c005a02000f807402c0110070023f01da0e706602b3f01980bc04e824c11801c8c00e006e02000c8050022007b0038010006102f013c09202000cc041fc0fc078830412607cfc078824c0f8040ee05f02c015e0a60477382f81700b704980dbe01d00e0068032418c0c4054824c113fc0ee070034019e0ca063024c09d5809e04c024c06e02c00bcf027013009302080870013004101f00e006002000e806402c008fc07682f01760aa04980ebf81f80be05e02ec12603aac04e024c12008dfe07c0380126081020c801840bc05c02c01240600290100044019fc0f007783a81cc0ceea05702b0156093ce04f024011e08a0434001e20ec074034015f80090028010407c03c01c00c00400110060023e01c00c004982040ff3a05d01fc0b603e01e00ec06401de006002000c205e02e014008203e0180082800c0040010407c0300105801c008003081700ae0500104b808203e01b80bc054011003c7013807d02d80f007602000e80523c04f01f008003e01a00b5f010007d03a016c07803b00ec780b205701f008003e01ab002000fa061027813408201f8e02700b803c010007402800bfe04001fc0fa076030817007602000f8077f81f40ec06102080ec03e01de106082f816e0b001bc0010407c03c01c00b404001d00d0050023f80e004001f40f407403081700b005001e0082c20fc04e02000fa07a02e00f004001d00d6082dc082037cf06082dc09e0378f01780b603e01d808003e016d805c0280132093f507402c01520a69601c40d803c01d80bc05a024,0x1778172f16e616aa166115d61599155d14f914bd14741403138513081297124011ea1146110a10b410500fdf0f880f4c0f030eba0e3d0dcd0d770d2e0ca40c4e0bf80bbc0b730ae90aa00a640a1b09d1093a08f1088007f6079f073b06d70666060f05ab055404f0048c040203a0035702cd023601ab017c014000dc00a000640000)))) else (if page < 21 then (if page < 19 then (0x38a0ce02071419c0c0e28138081c5060013b880bae200eb880b6e200dbb583f80fddac1f807cd60689d5c687d1065fd0c65dd0865bcbc637cb8635cb4633c6c5fbc685f9c645f7bf45d3bf05d1bec5cfb9c5a7b50581b4c57faa808604200180096e0ae04f017808203701800bc04001f0075f810007f03e81b80bc03b01bdf810007f03d01d809e03ef306e02f01700ab054027413409900e7983a41b00bc05c02a414009904a47013805c01e00ec04001f00e8053cc17c0bb05802bc14c0910458213e01e60b602080e63c09e02f00f806e02000f8068033fc0f305f02e012c07e01b46013004901c008003201600a798320091e609e04e026c1150007883b01a00cf0578246000ff07983c41c20cff3068033c18a0b0050024411801096010407802d015009003a011d0062828012208e0428043e41e60e806c02e38419a0bc050027413409100e5c01e008003881b00d004f0187f83cc19e0af04ffc83cc1c20c8050026412809100c7e83cc1d80dc05e5c02dc15e0a905202441117807c02000f207402b80e002f7e04001fc0fa06e02f00f8077e60e006c83201310007f83cc19e0be03f7202d015804401d00a8048014006bc03e010007903b01740aa0388003fc1e60f1070833c0fd0007f83cc1e20c105781fa3807d03901580780220100074034012006002800d7e03f81f40f407102f00f805fe60b805b82bc12c036,0x100a0fe70fc40fa10f7e0f680f520f3c0f260f010edc0ec40eac0e940e7c0e640e4c0e340e1c0e040dec0dd40dbc0da40d8c0d740d5c0d440d050c7b0c170bc00b430ad30a6209f209b6094508ef088b0869082d07d6078c071c06b80662062605c3055f052304b30477042103bd0359031d02d30264020001a9015200ad00490000) else (if page < 20 then (0x13a03f81f407c03c01d80bc05a01f00ef982f81700b705782a413e0998003fc1e60e005f027a800c004001fc08203c01b8083fc1f20f3078838017c09e9403cc1e00a8038010405a02600479833c17c0b805b827c13204f022fc83cc1e20d805c7141800bb01ddc01e008003e81c40d005002080b7801be0da06b033813dd40da067032c115d40da066032c115fc0f807b83981adc80d406603201680ac054011004ad207203501980c8022a881c80d4066032008b901680ac05401100480140060025640e405a02b01500250f03901680ac05400942404401200500180097d06d01e80bc05c02d81280357903a00f00700320120052fa07401e00e006402400a4b40e803c01c00c8048014bf81d007803801900900291903a00f007003201200528207401e00e006402400a6362fc82b805d8d0bee0ae0175fa2e882a0051978c6a0c002065c3198300081748b4e0a204f008803d748b520a20115d02d38288045738b4a0a201170436c83801b406002d70436d83800c1c08dda0e00306da35783581a805602a6da35883580adb60d860d602b6b0343833809dab8d320ce0275a82bf8260031698afa09800c72e38183981c806603272c38b83980cdc58dda0e403270436d83680b5c08db20da02d6d835783500a9b08d320d402a6b03438330099ab8d0a0cc0265802aa824812001200857e2aa8248025cb41e00ea03801abab1cb41d406ae5e0ea0355540450210014004aa808a043002800ddac1f0078,0x10f5107710140fca0f660f100e9f0e2f0df30dc30d520d090ccd0c910c550be60b9c0b520ae30a990a4f0a0509a1094a08f3089c084507ee079707650733070106cf069d0651061f05ed05bb056f053d050b04bf048d045b042903f703c503930347031502e302b1027f024d021b01e901b7016b013900fa00c800a3006400250000) else (0x1c404001fc0fa07101f00c005e02dcd05e028013a0938003cc1c00be04f01f80c11807c83d81d00b804c01e00ea038010006402d0007d03a01c40d606801e00ec06002ff106082f81780b805001038019a0be05c02b813c09c030010005e01f9c04001f40e805b01d808003a014be02000fa07403881ac07803ba803e81c40d003b01c00bc05a0290137e02000fa07a03a01b007c03c01d80a8035c80d40660168094044012005001a5807d03880f007602f01680a6f012807c02a010007903b01c4070030014809bd01b807c03c01d80c005e02a013006a1004800c00400120060026082f81760b80548280122040cf05d02b813c09c03901c40c004f026011407603001780b404001f00e80500255c09e03f813c07c03001780a804001f00d57027807c03701800bc05402000f806801c007bc02000fa07902f815c06f1c03e81c8078037011008003e01d00d005c02400c0055601e807c03b01800b405402000e8068019f40f407903b01c40d805801e00e2b00d805e01f00ec06002d010007c03a01600656027007803901800b405402000e80680192c05600f006002d015007400b5803c01800b405402000e806800b2c08e02b007803001680a804001d00d00322009002480c00400110070033cc1780b805202523e0ac04e00f006002d015008003a01a0067c01fc0fa07902480f807603701780b403e01de282ec08003bd006682a41440a0049024411c08cba03d013c07c03c01d80a804001f00d005aaa021009e01f0078013801a00c0058027813809104702300412805401a00600290130023b817c0af05502a411c02ecf051024812208f0427982f81700b7054827c10fe60d805f02e016e09904a021ff81e60e006f827bcc17c0bc05c02dc1520990457f83f41f20f307002f813de60c105f02e016e09f04c8107880cf05d813e3809c02e010404001d00d0067cc1e20cf05d82ac1520a5047022810fe60f106803341520a00488238021fe0f3078837817d800ac036010407603801780b4048020a0030017608002080ec0417808c03e016e09804001e40d005801c00dc0400198f013c082037010007c034019f305f02e016e09f04c80da7813008003081780b004902280f806e02000f8068033e60f005d82ac1300410188062f00f804001fc0fa07902480e006f7807c02000f207603a0124071f00f304c01040737807c02000fa07903881600920389402a009203801800a404c024,0x1bbd1b4c1b101ab91a2119a4194e18c4185417f0177316e9167a1616157e150214ab1448134912bf122811d1111f109510260f8f0f050ea10e310da60d420d060c7b0be40bb40b440aba0a6e09f1099a094408fb08a50842080607a3074d06ea06ba065605d90569052d04b0045903b4035002fa024901e60175011100d500640000))) else (if page < 22 then (0x7030bf03cc10007f03e81900bc04f01d807f8183cc0fe06f03200bfcc1780bb046822c075c506082ec0770007c83cc1c00b804c01e3e01c008003c81d00c205e02e015c06e020d5e0f3030817c0a801fba057d07982700391c04e01840aa03b010007c03a014f804c02000f207603a016007002000c8058029c00bb04e02000fe07603081780b805801f00ec04001d00a705079cb815c04f01f00c005e02a0134001f20f307802e01517381fc0f303f5ce07e03cc0f90007903881b80ca03b01800bc05bc08d5e0f3f3068833c18a0910427f83cc1e20cf05d827f901a80c8037017809c0440120050012000fd07983b0179c506082dc06ff00da06b035015c0780177100677c04001fc0fa07103280eef812c04001f40e206f03580f006002da0030010004101f00ec06e030e203fc1f40f907703780fd7c04001f40f206c03580f0077e00e806002e015c0ac0548298148030f307001a80cc0640306ec34c83681ac0d49601b007803001680a80191c04e013407802000e8068029780ac03e010007903b01d00c005602a00e00317c04001f40e806c02e00f2a013003801800a404c02000c805800bc40be05c025c12c05702000fc07d038818009c04c02080f006002f016807c0217e04001fc0f407103380f806f7c09602000fa07a03880f006002d0155e02380f804e02000f207603901680ac03c01c008804001d00d00480140060024d80fc07203781a80c804e01f00e006e032017008802d2c038819407803001680aa3803c016808003a01a002f1026c11e07f83e81dc07e01c008003e01a007801e700b8044012008003c0140060024d80de06701f00e006e03200b71023c05e020807c034019e204d823c09c04001f40e406f03601a80c805a02a00f0070022010007c03a0120078028009c80b4056011006402a012005001be41920b805482981480880147f83f01f40f007703801bc0c005f02000fd5c03e01800ba05a02a01338814105701ec06002f010007c01dc409b04780ae038013008003e01aaf01f80c005f02e815809dc4057027006002f016807c03a011afc0920480048021e80d803e01d80c005a02a012006afe08003e81e80d803c01800b40550007f03d01c40dc06c03380f807003701900c002d2805400dc06002d0148098011e60be05e02ec15403a,0x1a4f19c21976192d18fd18a6181c17d017911720168915cb15b3154f150514d314a11431140c13c3137a12fe12c11291123b122511ce115010ec109510310fb40f6b0f2c0ed50e710dd90d820d050c050ba10b230a230971091a08c3081e07af074b06f405cd055e04fb0471041a03a9033802e10270023101c2015100ad00490000) else (if page < 23 then (0x10007c83cc1c20b704cd0417608003e81b009a04101d8074032014f006002000e206e036014008203e01e00e006155010a00a003554042002800c004f30628134093e60e805f02dc15e0a904f0247cc13c09804b821a800c005d820008203e01d80e0023fc0f3067027bf81f007f03e81e40bc04902080ec06f8008003c81d80b004101f00f006e01f00cf101e60e106e0274133e20e106f03701b00a0f907983601900b70545f823c0fe05d82dc10007f02780ec06e027010007ef807f03e81e40b803c01dc001f20f306c02de000e106f0324140099048c001fc0fa07902e013c07803b01bc001e60f106002e01520780207983c01800b805402040fe040cd05e0274134099048f9836016e078038008efc0fe04001fc0f405701f00dc03f1e03f816c07c03b010007c02d7c08c026010007d03d0154078038010006402de60e105c02641200780380042000fd079833417607cfe04001fc0fa07603a016c07c03b00f8076000fe07a02b80f806e02000f806b8183cc0fe07d03881700760370100074034014e060f303f81c40de064e060f3032008eaa021009e0110078012e903cc120084027807c01e004d620f302a70307981fc0de064027df807982a0051c507f03cc0fc055e046c3079817c09e01ffe07981f804201f00eed808c03f81e60b804c02100fc038010005802800adb069907981e40b2019eac703079c7813c05e02080dc04001f00c803bcc182091f304f02700c2041010fe03cc15809c01ef982701300610208086f01600ad0550290119fe0f307703841820be8f02780bc03e01d808003e01d0075041e60a804e02600d005802080c00400190047983c01de0ce0577f03f01e609804081040314105402600d005801c00c005202000c8023cc13e0910478212e803cc13c01ebc03e01e60f004f02000fa058024810403d0007c83cc1920c103c7982e815804101ef983c015c0ac0380104063e60ae05601c4082031,0x162915df155414bd148b144c141d13ba137e130d12de126111d7118d114410fb10560fff0fc20f6b0efb0e970e340deb0da20d310ccd0c350bd20b880afe0a8e09f409a80976092a08c4089f0853082107e40798074f06a8065c063705c605a4055b051f04d6048d044403d3033b02ff02a9021e01e201b0012500db009f00490000) else (0x1c407d02f01760b205782a8135e60c005e02b415208d0428103cc19e0cc06002ec1600af05682a413c08a04200bbcc1800bb05482780e204001880b0021760b0056829012208b0167983c01820bb04f0100063e60be05c02dc1600a9052021c051c0c1e60f00387983c017609e02000c405be60ce04f0102000ff07e83cc1e00bb05671015c09c01780b403e01d008f2e38183cc0f2071034eaf0b883f01f00f304001f40f207103600f0076037db46af0bc03e01e608003c81d00d005d01bdf01f808003e81b00c205b01e00eed257cf306702f817609e0164700fa05501e00ec04001f00ed0018007102080f807803801079834017c0bc05d82c01400910458043cc19c0be05d82b413c02c9702b80dc04101f00bc054011007600278100061027810407c03c01b807c03400ef307803001700a804f025812808003701b00d006102f014008003e01b80a404c024010007c0357007802000e206e036018409e041014f983b819c0be04f79833813c01eff07983b81bc0ceff07983b81c20be,0xbfd0b990b360a920a1509bf096908f908c70871084207eb0787073b069406070596058b0580053704d3046f03f2039c032b0294016100e300a70078003c0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1503 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<6503 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6MidBank) i else 0x100000000000000000000000000000000000000000000000000400000000000000180484000400000000000000000000000000000000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<6504 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<6504 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<6504 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<6504 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<6504 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<6504 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<6504 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<6504 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<6504 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<6504 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<6504 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<6504 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<6504 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<6504 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<6504 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<6504 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<6504 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<6504 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<6504 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<6504 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<6504 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<6504 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<6504 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 31, refAt (1472+i.val)<6504 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1503) : refAt i<6504 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<6504, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1503) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<6504, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1503
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2a3829480a8e09d602a3815180aee12ea02bb84b880aee02a202bb84bb80aee01a202bb83a480aee102e02bb840d80aee170202bb826180aee099602bb826380aee0a3202bb815d80b760cbe02dd834c80b760d9202dd810380b76136e02dd83c080b7612a202dd853580b7612ae02dd812780b76137e02dd84c380b7612ca02dd84b480b7615ba02dd85d180b76174a02188168c200405a308130168c0ff405a304010168c0f5411f502cf848780b3e162608f4815dc18fc0577069f015dc1b2c05770a8d015dc2c8c0ae502a384bb80a8e01a202a3836380a8e0c7602a3834e80a8e164602a38546815ba053f04eb019140a2607fa028981ef80ffa028b00a900a2c0664008500fd85ce803f612ea00fd84b8803f601a200fd85d5803f6102e00fd8409803f6101e00fd840d803f60fa200fd827f803f60fca00fd83f3803f60fd200fd81d0803f60fd600fd831b803f60d3200fd832f803f60d8e00fd8351803f60c1e00fd8365803f602a600fd84db803f601be00fd8032803f6040e00fd84a8803f6157a00fd84ab803f6021a00fd80a2803f604e200fd84df803f613fe00fd8471803f612ca00fd8366803f6049e00fd84b4803f6121e00fd84c3803f615ba00fd8294803f6019200fd84d0803f60f0600fd812f803f6038a00fd80e0803f60d8200fd8539803f6170200fd8263803f60a3200fd856f81b22019309750064c25c4019300c904754009e0c6e0027804e8009e0b8a0027832f8009e09f6002785d58009e0a3a0027807e8009e01fe002780498009e09c20027801380a2600520289851880a26120a0289824a80a2603ae06cc813fc045c04ff0699013fc1b1c04ff06cb013fc081c04ff0975013fc019404ff0971013fc054c04ff05c5013fc197c04ff04fb013fc2b3c04ff0973013fc147404ff0689013fc0e3c04ff0721013fc1cec04ff02e7013fc03cc04ff0379013fc0a2404ff0145013fc09c404ff0519013fc125404ff06cd013fc085c04ff024d013fc09fc053f0acd014fc238c053f0a85014fc2d3c053f0263014fc0754053f00e7014fc070c13c50221834c80886040e022184ba808860c1e022180328088612e6022184b88088609e6022181a5808860d1202218390808860e76022180798088601fa022180808088601a6022180fe808860d8a022180508088603820082808dc25cc02370809008dc206c0237034f008dc046c0443079b041c4086e0a52021b81518086e121e096e80fec20b403fb082b00fec145403fb01fb00fec07f4043706c9010dc24c4043707e1010dc10940955021783638085e053e021785aa8085e0fc206c88095c0a8c025700a50095c074c0257027f0095c04fc0121011b84b98046e12e2011b84048046e1036011b81a78046e0722011b841c8046e0f3a0a42808bc13ec022f0381008bc0bdc06fd00d780798035e044602168068c20c401a3082f0068c2eb401a30bb30068c1a6401a306c70068c1f9c01a3011b0068c1a2401a3012b0068c045c01a3056b0068c1a8c01a303630068c034401af00d7010dc0b440437092f010dc23fc043703ab010dc28f4043703b504b94035e01a200d785d68035e176600d7834c8035e0d8e00d7808d8035e0d1200d7808b8035e0d4600d781b18035e175600d780958035e0ad600d781738035e0fce00d7827e8035e101200d7840d8035e06e200d783e58035e107200d7806b8086e12e6021b81da8086e069e0380806bc2e7401af0809006bc034401af081b006bc2eb401af0bb3006bc1a6401af04fd006bc1f9c01af06c7006bc046c01af0689006bc045c01af06a3006bc0d8c01af0371006bc1f2c01af0839006bc1f4c01af0bab006bc04ac01af056b006bc0b9c01af065f006bc26dc01af0951006bc255c01af09bf006bc259401af0969006bc2b7401af0b27006bc1bd401af0637006bc14ac01af052d006bc27bc01af0979006bc2b6c01af08ff006bc2a0401af0929006bc0c0401af04e9006bc24bc01af0501006bc0eec01af03b5006bc13bc01af0341006bc0b2401af02bb006bc25bc01af06ad006bc1b1401af05f3006bc24c401af0b55006bc076401af01ad050640346173a00d185d680346176600d1834c803460d8e00d1808d803460d1200d1808b803460d4600d181b180346175600d18095803460ad600d1817380346103600d1832f80346136e00d184a88034612ae00d184df8034612ca00d184b48034615ba00d18593803460dea00d183f3803460c6e00d1827e803460f1200d181678034601a200d782968035e13de00d784bc8035e15b600d7847f8035e150200d784948035e060200d782748035e063a00d782808035e077600d781da8035e09de00d781648035e09ba00d783078035e12de00d783568035e0be600d780ec8035e0e7600d780258035e0e2600d7849b8035e012e00628068c2e7401a30bad0068c2ecc01a306990068c13f401a306c70068c046c01a306890068c045c01a306a30068c0d8c01a307e70068c04ac01a3056b0068c0b3c01a3036d0068c145c01a30bb50068c13c401a307d90068c1f4c01a30bab0068c0b9c01a300d70068c206c01a3065f0068c26dc01a309510068c255c01a309bf0068c259401a309690068c2b7401a30b270068c1bd401a306370068c20c401a3082f0068c25c401a309730068c25d401a301530068c1cec01a303b50068c0dec01a303ab0068c0e0401a305190068c125401a304e90068c0c7401a304f30068c0e4c01a3096f0068c183c01a30b550068c0b7401a304dd0068c0344043700d9010dc08840437021b0182c141c060b0b930182c13bc060b02c90182c17cc060b07130182c012c00c502dd85aa80b760ad602dd834480b760c6e02dd85d580b76060a02dd818080b7609de02dd828380b76082602dd836280b7603a60b8a808dc1a64023707e7008dc13f402370bab008dc20c40237082f008dc1f1402370bb7008dc046c05bb06a3016ec0d8c05bb036f016ec2c6c05bb02dd03d4c2eec0f530bb903d4c2bec0f5307a905dec28f41779) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x42b01eac27c407ab092301eac11dc0d1d03bb837f80eee16f20b3a81c8c1d4c0723097501c8c25dc0723086d01c8c04ec07230b9501c8c05cc10b9038f83f78246206e3081701b8c203c06e30517024440dbe0a1e044881b6c13ac06db007f01b6c226406db002304c240d9e10620367841780d9e0fce036781b380eaa01bb0051006ec1bfc01bb0703006ec024c01bb00dd006940d8e15d20363840280d8e10020363859b80d8e0eaa036383ab80d8e133609ac8191c25dc064709730191c2e44064703b905b640c160826030581a180bfa05ef0ad5017bc10f4123102dd857480b76100a02dd840080b760ffa02dd80e180b76037202dd84cd826ba057700a1015dc13ac05770719057740a8e173a) (ReplayFast.packedGroup 2 0xa7c0274029f075300a7c1d0c029f012300a7c0a84029f014f00b3c059c07fb016d01fec05cc07fb007f01fec1ccc01e501d785838260203ab0ae900eac201403ab080100eac1ff403ab01d700eac075407fb099b04d740f7e0a5a03df829580f7e06c603df80bd80f7e030203df849880f7e10fe099281eac1f8c07ab))))
def a0 : List (Nat × Nat) := [(19,0x25a0f306002f815e0aa05482780fa05f02000f807801d00d005802200c), (100,0xe204b80e206701f00c005e02d), (104,0x1e60f005d8278080031), (107,0x7802b010007103701b00a003c01800b404800c), (110,0x15009e03400f807003701800a404802000f8068012007), (126,0x1c407983c017a0bb057027808000c), (139,0x19e0be05802bc1540a6), (141,0x7101e60bc057829c11a08a), (149,0x2fc11e07f02ec13c07f03881b80c203e01d807c032016), (162,0x11004801c40c203000f804401c00c), (167,0x5602700fe079036017008202d00f807402200c), (234,0xd5e0f303f817c0a801f), (235,0xed61000798324182078), (254,0x7983841800b703881a4080029), (267,0x7983c01800b705402040fe040), (269,0x1dac1e60cf05f02040e2061), (272,0x3880f306002bc1580a704e01f40e204001e00c003e00c), (319,0x7101f80f3078033c1800be05782b01540a8053010007803000f807402c00c), (324,0x3b81bc0cf066831811c04e), (335,0x1b80bc050027413408c), (337,0x7102020ff07983c01c20be05702b013c04001780a803a01a), (349,0x23806102a80ec03e01d), (359,0x4001fe0f307802f815c07e), (360,0x7983b81bc0cf065023810c04e), (366,0xd5e0f303e81740ac01d), (379,0xfd07983b01c20bc), (386,0x70833c1600990488238118010), (401,0x3880f306702b413c02c), (433,0xd620f3), (435,0x1e60be05d82b413408b), (438,0xaa811c04502100b803c016808003a014), (439,0x1fc0e006f83681ac0ce), (440,0xfc07983b41980ac), (455,0xfd07983b01b80c1), (456,0x1c406001c408203801800b404802000e806c02800c), (477,0x155009e0110078028012004), (490,0x1f20f306482640e0028), (495,0x34387141e6055)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6d7006ec25cc01bb05df006ec202401bb081b006ec19dc01bb0baf006ec2b7401bb0969006ec259401bb095f006ec256401bb0953006ec26e401bb094b006ec263401bb0831006ec20bc01bb05f9006ec0ee401bb00dd00c5c13a40317006500c5c0eac03170af100c5c0da403170a2704a040376173600dd83f58037612ea00dd85d580376108600dd850a8037602de00dd80b68037612e200dd80a3803760e8a00dd839c80376076e00dd85cc80376170a00dd84b980376106200dd841780376105a00dd845080376171a00dd82728037600a200dd809880376026600dd801980376073a00dd85bc8037616ee00dd81ba80376069e00dd855380376075600dd84c180376063a0af08036c2e7400db0b9b0036c1b7c00db03b70036c2db400db09fb0036c2eac00db0b850036c1a2c00db09750036c210c00db0a150036c07bc00db016f0036c05b400db0b990036c13e400db0b870036c2c4c00db09710036c051c00db07450036c1b5c00db09730036c177c00db08090036c206c00db06770036c2ebc00db0add0036c25a400db09650036c257c00db09590036c254c00db09b90036c252c00db098d0036c26dc00db09510036c255c00db095d0036c258c00db08310036c20b400db080f0036c1ba400db04d10036c037400db089b0036c1f8400db05170036c264400db018b0036c17e400db006d00c8c228403230b8d00c8c13940323005100c8c00cc0323039d00c8c2de403230b7700c8c0d2c0323072500c8c2a9c0323034900c8c2bc4032307e90200401b61736006d836f801b603a2006d85d7801b615ba006d84b4801b612ca006d84af801b612b2006d84a9801b6100a006d8274801b600ca006d80368064615e2019184cc806460fd2019180ce8064616a6019180c8815ba03170b9b00c5c2e14031701d100c5c25d403170bab00c5c210c03170a1500c5c07bc0317016f00c5c0edc0317097100c5c20c40317082f00c5c205c0317080500c5c202403170a1100c5c235c03170b2500c5c13a40317006500c5c24c40317002f00c5c2bc403170a8b00c5c1fa4031702d300c5c106c031703ab00c5c0fac0317036904f440376173600dd84b98037612ea00dd85d580376108600dd81db8037616da00dd84fd8037609a200dd83f0803760dd200dd85c2803760dae00dd836f8037603a200dd834580376142a00dd813b8037603de00dd80b78037602d600dd84b880376028e00dd83a2803760e7200dd85cc803760bbe00dd840480376103600dd833b80376175e00dd856e8037612d200dd84b28037612be00dd84ac8037612a600dd84dc80376129600dd84c680376100a00dd85cf80376133200dd80ce80376031600dd84988037601ba01df84d18077e009601df85088077e027e01df81338077e04c601df839b8077e03be0060806ec25cc01bb07e1006ec05cc01bb0171006ec13e401bb0971006ec25d401bb0147006ec1d1401bb0739006ec10ac01bb03d5006ec248c01bb04f5006ec047401bb0721006ec145401bb00f3006ec03e401bb00cf006ec1bf401bb0709006ec04ec01bb00dd00f1c2de416ed019d85ce806761736019d836f806761036019d833b80676136e019d84a88067612ae019d84ae8067612c6019d837980676175e019d856e8067612d2019d84b28067612be019d84ac8067612a6019d841880676105e019d8400806760ffa019d84298067603c6019d8284806760eba019d80e0806761246019d84ca8067615e2019d84d5806760fd2019d80ce81a760342069d844e81a761262069d82fc81a7609d2069d823b81a76128203aa8345c02ac0d1706df0345c2e6c0d170baf0345c2b740d1709690345c25940d17095f0345c25640d1709530345c028c0d17009f0345c17e40d170b6705784132e173604cb84ba8132e0dd204cb83a58132e12e604cb840d8132e0cee04cb85d78132e15ba04cb84b48132e12ca04cb84af8132e12b204cb84a98132e137204cb84508132e00ca04cb809f8132e15e204cb81338132e16ce04cb839b8132e0f0204cb84d18132e00c204cb83738132e0a1204cb826382d72096f07eb048c412ae024a0b7a81dcc1f7c077307dd01dcc17d4077305f701dcc17e407730b8902f740dd6076e037585c380dd612ee037584b980dd60492037580b880dd616da037585d580dd610620375841680dd6100a0375840080dd613d6037584fd80dd6144a0375850c80dd60a520375858980dd606ea03b981ce80ee60fbe03b983ee80ee6141603b982fc80ee60bf603b98532817ba020709c50081c04440207010301dcc05d402c903b784bb80ede12e603b781db80ee607720b6c801fc25d4007f0745001fc25c4007f0147001fc25cc007f088b001fc1ce4007f0165001fc05a4007f04e3001fc22c4007f003f002440c7e0f7a031f819f80c7e0872031e8204c1024095705110255c13bc095700a70255c02cc0957063d0255c185c095704430255c10e408cd04a385858128e12a604a384ac8128e12be04a384b28128e12d204a3856e8128e0c7e04a382878128e088204a383208128e166a04a380a68128e049a04a3814e8128e122604a381478128e052a04a380b18128e0e62026681c2c146c070b049301c2c0e140945048784188121e105a048783ee8121e069a048781858121e076e048781ca8121e12ee048782958121e12f204878477825f20707082f01c1c20b4070706eb01c1c0e0c09810449837b811260df20b768071c2e7401c708170071c201401c708010071c204c01c707fd0071c203c01c7081b0071c19dc01c7098b0071c26dc01c7099f0071c254401c7099d0071c255c01c70abf0071c257401c706f304b140386020a00e180818038601c200e3807182b5a087b0387021ec0e341625040d8404810361036040d8206828ea087705f3021dc183c080307df0200c1ef41485000d839180036001a00ce80c1c14b40307052b00c1c05f4030701830200c24c40803087f034540ff6105e03fd841580ff612da03fd824380ff6087604b680b3c2d1c12d9) (ReplayFast.packedGroup 3 0xdd85a580376041600dd84ca80376132200dd859780376164a00dd801780376151600dd81a08248200db04c305d4401ae1756006b85c2801ae0d16006b84ba801ae1086006b850a801ae02de006b80b5801ae12e2006b80a3801ae0e8a006b839c801ae16da006b81db801ae0dae006b82ef801ae0cee006b828e801ae0dbe006b80e8801ae00da006b8512801ae0dce006b806e801ae09ce006b8025801ae1422006b80d7801ae164a006b8443801ae00d6018b85b48062e00c2018b801b8062e04560a9a806ec2e6c01bb006d006ec12dc01bb0517006ec1fac01bb06df006ec2eac01bb0b85006ec1a2c01bb0975006ec210c01bb0a15006ec089401bb03b7006ec2e1c01bb0b13006ec146401bb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xdd80a3803760e8a00dd839c80376103600dd833b80376175e00dd856e8037612d200dd84b28037612be00dd84ac8037612a600dd84dc80376129600dd84db8037612a200dd84ab8037612ba00dd84b1803760de600dd82ef80376101200dd83fe8037609ce00dd802580376142200dd82748037600ca00dd809f8037615e200dd83f4803760996) (ReplayFast.packedGroup 1 0x376173a00dd85cd8037609f200dd8036803760dd200dd83458037612ea00dd842180376142a00dd813b8037602de00dd80b58037612e2))))
def a1 : List (Nat × Nat) := [(6,0x9402a00d004901c00c0052005), (31,0xe2013c0820300100044018008), (53,0x3880f307803801b80ce05d8278100070), (54,0x3fc1fa0f307803841760ac), (110,0x7101fe0f307803841b80bb04f02000e004f02080b403e019), (112,0x25c0ae03901b80c803e01b80c005e02d011004801c004), (113,0x1e60f003801a80cc064), (129,0x6342fb830015c06e02080f8078038016809804000e), (179,0xed6100079833417607c), (193,0x1c507982a00ca028), (399,0x38419a0bc04e826411801c), (449,0x8003cc1e00de05f82bc0fc070), (450,0x3c41d80e8068033c15e0ad), (475,0xe203cc19c0bf), (510,0x1dac1e60cd05e02b413a07c), (512,0x1e60bc05b829013a099), (516,0x1f00f3070836019e0cd03c0104042011), (518,0x79833c19a0a9050024411c08c), (541,0x7983001780b70520100038018), (542,0x1e60ef06702c4152091), (548,0x2aa0210046004), (579,0x3cc1800bf05b82a413e087), (593,0x3f01e60e106f833c18009e036019009e04101e00ec06001e), (597,0x78030010007103701b00a004101f00f007002d), (603,0xfd07983b01b80bb), (837,0xe203cc1e00dc038010404201f)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x82b00c7c25cc031f087900c7c1f44031f036300c7c25ac031f096700c7c063c037b01bd00e4c15ac039309c100e4c1b1c0393095900e4c04840393011500e4c2ccc039306a300e4c0b0c122d01bd83ea806f60fa201bd808e806f6022201bd8092806f60d4e01bd82b7806f60d1e01bd81618245a031f04fd00c7c25dc031f07eb00c7c1fa4031f097500c7c0e8c031f03a500c7c0e84031f07d500c7c1f5c031f082b00c7c25cc031f087900c7c25c4031f04ff00c7c1f44031f09f100c7c063c037b01b700dec0334037b047500dec0d64037b035f00dec0b0c037b034b00dec15ac037b011102b2406de09fa01b78402806de100201b7808e806de021e01b782b5806de0d4601b7847c806de034201b78276806de05c601b781c0806de06f601b781c9806de092201b7842a806de06de03288066c13f4019b03630066c25ac019b09670066c2584019b06930066c1824019b06890066c2ccc019b05610066c0ab4019b01110066c2564019b09c70066c257c019b08f90066c2594019b09a90066c25a4019b0add0066c2c9c019b06f50066c0334036f068d00dbc0684036f04ed00dbc0b8c036f038100dbc0e4c10a901a185b68068609220b868066c23e4019b05110066c0704019b012d0066c2d64019b02e30066c25bc019b049101bd4017612e2005d839e8017609fa005d84bb801760fd2005d84b9801760faa005d83e88017602d6005d8124801761426005d811b801760a2a005d80998017600c2005d802e803360e2600cd826e80336019a01a181ac81822031f07d500c7c25dc031f07d700c7c20ac031f097300c7c21e4031f07d100c7c2014031f080100c7c1ff4031f06c900c7c15c4031f011d00c7c0444031f069100c7c2b44031f02c3048b404a609ce01288096c2014025b08010096c2db4025b09eb050c404a60fae012983e8804a6106201298416804a6060e012981ce804a606320129818b804a609e60129819b804a609ba01298162804a615060560808cc02dc023307e5008cc25f402330975008cc0e8c02330971008cc051c02330739008cc0edc02330973008cc1f9c023307eb008cc1fa4023304ff008cc1f440233051b008cc0ae402330b95008cc05b402330177008cc07bc02330225008cc09dc023301e3008cc063c023301a1008cc0704023301c9008cc218c023304fd008cc04b402330129008cc2c040233011900dbc0494036f01d100dbc158c036f068500dbc18c4036f02e300dbc0d2c070101a180c780686057201a1805b8068612fa01a184b88068612ea01a180a3806860e7201a181db80686159e01a184b980686106201a1841680686100a01a18400806860ffa01a184b68068615c201a1834f806860dea01a184a880686024a01a185938068612ae01a184ae8068612c601a1837980686041a01a180db80686037a01a184cc80686132a01a184d580686039601a18429806860a1201a180d080856033e021583b3808560ed2021582fe808560dda0215809a80856124602158279808560a2a021581ce8085610ca02158183808560a320b868106c063c041b051b0106c1444041b097d0106c0edc041b082f0106c20b4041b08630106c0784041b050f0106c073c041b05090106c1bc4041b0b830106c12fc041b05190106c1344041b02150106c1454124501c980c780726057201c984be8072612e201c984ba80726028e01c9839c80726016e01c980b280726044a01c980f7807260a2201c981db80726105e01c9841680726038201c984318072603c201c98453807260a1e01c980e7807260392020d828480836041a02338350808ce17060233825f808ce0a3202338268808ce042a0233828a8248a041b05090106c09dc041b02250106c1474041b02070106c27b4041b025f0106c2dec041b05150106c08cc041b07770106c1de4041b07850106c083405a709230169c19e405a705e104f14078e0db601e3834d8078e038201e381038078e04c601e3812f8078e027e01e3839b8021203bf04ed00efc211403bf032b00efc0c2c03bf04e100efc1eb403bf03730178406b60e9e01ad83a4806b612f60974805dc02ec035b04e700d6c0044035b01ad002d406761736019d840d806761346019d82f6826e2032304e300c8c0bf40323030300c8c0b6c032304df016a4062e06c6018b84b58062e12ce018b84e08062e12b2018b85998062e09ce018b84988062e002a018b802d8062e0a12018b80d88062e16c606c8806ec1dcc1679006d83ee828b200670b9b0019c0edc006706d70019c25d4006709730019c25c4006705df0019c20240067081b0019c19dc00670baf0019c2b74006709690019c25940067095f0019c2564006709530019c26e40067094b0019c2634006708310019c20bc0067082d0019c20ac00670bab0019c2db400670b850019c2e1c00670b990019c210c006707390019c1d14006701470019c149c0067068b0019c2c4c006704f90019c00cc00db05290036c27ec00db04bf0036c2ea400db050f0036c1ba400db02ad0036c1b9c00db0b7f0036c1f8400db0b5d0036c21bc00db0ae50036c268c00db05090036c114400db04550036c24c400db034b0036c012c00db039d0036c2dc400db07a30036c1e9c00db07870036c01ac00db01650036c05ac00db016f0036c017400db0b250036c002c146d006b827e801ae0246006b817e82a2a00670b9d0019c2e6c006703b70019c2e64006704f90019c2eac00670b850019c1a2c006709710019c25d4006701470019c1d14006708430019c2db4006706d70019c177c006708090019c206c006706770019c2ebc00670add0019c25a4006709650019c257c006709590019c254c006709b90019c252c0067098d0019c26dc006709510019c255c0067095d0019c258c006706f30019c1ff400670a150019c05b40067016f0019c01ac0067006d0019c1ba4006700dd0019c17e400670b670019c2bc4006700650019c2a9c00670b970019c2284006709950019c014400670b2f0019c2c5c0067003300c5c2de4146d) (ReplayFast.packedGroup 3 0x1b100e4c0174142901bd827f806f60faa01bd83e8806f611da01bd81af806f609ba01bd815f806f60a2a01bd80ce806f6015e01bd80d8821ea024308f90090c0d2c024301a10090c0b8c070100cd80db80336019a0690808ac13f4022b0977008ac25d4022b03a3008ac0e84022b07d5008ac1f5c022b082b008ac25cc022b0879008ac1f44022b0809008ac206c022b01150090c0474024301110090c0494024306a70090c15bc0243068f0090c0d2c024309170090c0e04024302bd043e4045609fa011581b18045612d6011584b3804560ad6011584e080456175a011583638045612b20115809080456022a01bd8599806f60d4601bd81a5806f605c6038080c7c1f54031f097700c7c1f5c031f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1bd84b9806f610f201bd81b1806f612d601bd84b3806f612c201bd8402806f6100201bd83fe806f6024201bd8306806f60d5201bd8568806f6138e01bd83c0806f6055a01bd84a9806f6037a01c981c980726039201cb82738072e057e031680e4c1f540393097700e4c1f5c0393082b00e4c25cc0393087900e4c25d40393019d00e4c02bc0393) (ReplayFast.packedGroup 1 0x6f612e201bd84ba806f6028e01bd839c806f60fa201bd84f8806f609fa01bd84bb806f60fd601bd83f4806f6074601bd81d0806f60faa01bd83eb806f61056))))
def a2 : List (Nat × Nat) := [(25,0xe203cc1e00dc06702ec13c070), (46,0x1c40a083e01e60bd04c02000f207402c00c4040019), (53,0xafc0d0050024811c08802080c405a012), (54,0x1e60be05b82a413e087), (93,0x4600c204901c0064028011), (102,0xfc07c03cc1e20c005f02dc1540a804e026807803b01b80c405a010), (110,0x1c0c1e6023), (138,0x7101e60f005e80c405a010), (140,0x79833817a0bb038818408201d), (144,0x1e60f105f02dc1600af05502a412202e), (148,0x12807983601920be05e82dc13e09901b80c005a010), (150,0x1e60f1070033817c09e), (197,0x4601e60c806002dc15004001c0080032014), (199,0xe203cc1b00c905e80c405a010), (200,0xd006602801380910470228110084), (206,0x2e803cc130018), (208,0x1e60f106702f815e09e), (214,0x13807a01d), (219,0x7983c41800be05b82a813403701880b4052010), (222,0xe203cc1e20d805e82a412204902080c405c028), (239,0x1bc0ce05f02dc1620ab050027c134090)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xef83eb803be105600ef84b9803be10f200ef83f4803be0c1e00ef8389803be0fd600ef8365803be159e00ef827f803be04d200ef84e5803be01de025e802cc1c4c00b30781002cc2ba400b30805002cc200400b307fd002cc06a400b301a5002cc0164032b09af00cac29c41335018f85ce8063e00ae018f80048063e0faa018f84bb8063e0fae018f84158063e12e6018f843c8063e0fd2018f83078063e0be6018f83898063e1036018f832f8063e136e018f84a88063e12ae018f84df8063e12ca018f84b48063e0fd6018f83658063e0d92018f83c08063e12e2018f839f8063e159e018f84ba8063e09fe018f813e8063e13a6018f80778063e156e018f803d8063e034a02dc8077c1f5401df09770077c1f5c01df082b0077c25cc01df08790077c1c8401df06890077c1c9401df04dd0077c24c401df05c50077c202401df081b0077c197c01df03630077c25ac01df09670077c270401df09590077c254c01df09b90077c252c01df098d0077c1fac01df06cb0077c1f4401df02070077c082c01df06c70077c1b0401df04750077c106401df03590077c0d7401df03db0077c0e3401df034d0077c0f3401df056b0077c00041291007b813e801ee0486007b8389801ee0f02007b839f801ee09f2007b8133801ee156e007b809e801ee05ba007b807b801ee009e007b8115801ee00f60aec8004c2e74001307d50004c25dc001307d70004c20ac001309730004c21e4001307e90004c183c001305f30004c1c4c0013081b0004c197c001309b70004c2544001309570004c26fc001309650004c25a4001307eb0004c1b2c001306c90004c1e04001309710004c1cfc001309750004c0e94001303a10004c13fc001307d10004c06c4001300ef0004c15ac0013018f0004c1374001300150004c0024032b000b00cac1a24032b01bd00cac245c032b06c700cac1a8c032b020700cac280c032b01f900cac0544032b00df00cac29fc032b0ba300cac0864032b084f00cac090c032b0a7700cac2aa4032b06cd00cac1464032b020f00cac065403930b810560406f60faa01bd84bb806f60fae01bd8415806f612e601bd843c806f60d1201bd82e2806f6101201bd840d806f60cbe01bd81b1806f612d601bd84b3806f6138201bd84ac806f612a601bd84dc806f6129601bd84c6806f60fd601bd8365806f60d9201bd83c0806f612e201bd839f806f60fd201bd8307806f612ea01bd81d1806f6074201bd827c806f609fe01bd83e8806f6071a01bd85d8806f6024201bd81ac806f6129201bd8351806f60a2a01bd85bc806f602a201bd806f806f6046a01bd8033806f6003601bd811f806f6048601bd8123806f611c601bd8040806f604ae00f680c7c2e74031f05f300c7c1b24031f01b100c7c1c4c031f081b00c7c197c031f09b700c7c2544031f095700c7c26fc031f096500c7c25a4031f073f00c7c1b2c031f018f00dec08f4037b027d00dec016c037b005f00dec13bc037b009b00dec02c4037b04e500dec013c037b063700dec1b14037b02dd00dec2114037b0b5f00dec11140d99018f80d88063e0e26018f856e8063e0f02018f839f8063e102e018f84098063e101e018f85038063e046a018f80998063e0456018f81148063e03ea018f802f8063e05ba018f84d08063e04d2018f812f8063e040a09868077c06c401df07130077c1e0401df073f0077c007401df00ad0077c004401df005b0077c022401df023d0077c01fc01df0a070077c08ac05b9005784bb8015e0fd6005784ba8015e0746005781d08015e0faa005783eb8015e1056005784b98015e10f2005784b88015e0fa20057827e8015e01de005780918015e024e0057808f8015e0226005783658015e0d12005783638015e0d46005784f88015e0696005783648015e022e005781bf8015e06be005780e58015e0342005782488015e08ea005784fe8015e0d9a005784988015e02aa00568077c13f401df09770077c1fac01df07e90077c25d401df03a30077c0e9401df03a10077c1f5401df07d70077c20ac01df09730077c21e401df09710077c13fc01df07d10077c063c01df09310077c045401df09f10077c06dc01df00cd0077c06f401df056b0077c1b2c01df06c90077c048401df06a30077c054401df01cb0077c015c01df04e70077c0afc01df03170077c0e4c11d9005785ce8015e0faa005784bb8015e0fae005784158015e12e60057843c8015e10360057832f8015e136e005784a88015e12ae005784df8015e12ca005784b48015e0b8a005784048015e06c6005784b58015e12ce005784e08015e12b2005784a98015e1372005784a58015e131a005783f58015e0d96005783648015e0f02005784b88015e0e7e005783f48015e0c1e005784ba8015e07420057827e8015e0fa2005785d88015e159e0057827f8015e0be6005783898015e0362005780778015e09ba005780048015e0016005781ac8015e11da005784a48015e0a2a005782798015e16f20057811a8015e00ce0057800d8015e047e005781228015e01020057842f8015e05ba0057802b80726045601348077c06c401df07130077c1e0401df073f0077c072401df023d0077c09f401df09d30077c017c01df00ef00f1c013c03c702dd055b4072e0a5201cb81558072e052e01cb83628072e0d9a01cb84958072e143201cb822282eaa039301b100e4c1c4c0393078100e4c1cfc03930a0700e4c04cc0393022b00e4c017c039302dd00e4c09a4039309cb00e4c03bc04bd0121827d80482037b04ff00dec25c4037b097300dec25d4037b07d500dec25dc037b07d700dec20ac037b087900dec0e84037b03a500dec0e8c037b07e900dec1fac037b011500dec1f44037b09f100dec0334037b01b700dec063c037b093100dec13f4037b073900dec051c037b011100dec06f40393054b00e4c15c40393057300e4c1594039302ad00e4c0d2c0393011700e4c23b40393035f00e4c0684039304dd00e4c1454039309fd00e4c1524039300af00e4c06c410f5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xef812f803be0e4e00ef8114803be040a00ef84c38268200b30b9d002cc015c00b30009002cc1f5400b30977002cc1f5c00b3082b002cc25cc00b30879002cc1fa400b3060f002cc17cc00b30713002cc206c00b3065f002cc26dc00b30951002cc255c00b309bf002cc259400b30969002cc1fac00b306cb002cc1b2400b30781002cc25c400b3073f002cc25d400b303a5002cc0e8400b30817002cc204c00b3018f002cc016401df02370077c04cc01df022b0077c089c01df02dd0077c1b3401df00ef00cac0184032b04ef00cac02b4032b009b00cac02c4032b056b00cac18dc032b06c500cac1114032b0b8100cac2864032b032b00cac1464032b02e500cac0b8c092d00ef83ea803be12ee) (ReplayFast.packedGroup 2 0x1df07130077c2b7401df07810077c1cfc01df00ef00c7c017c031f013300c7c08dc031f023f00c7c09f4031f09d300c7c01ec031f026500c7c03c4031f013f0040403be0f0200ef839f803be102e00ef8409803be101e00ef811e803be04d200ef84e5803be046e))))
def a3 : List (Nat × Nat) := [(4,0x3880f807982f4130080024810006002d), (43,0x3880f306c02f406202d), (44,0x3880f8079836017a098040010005a009), (61,0x1abc2f20fc07c03cc17609804001f40f206c02c00f007603701800b403a019), (119,0xd5e0fc07c03cc1760b704e026010007d03c81700b003c01d80dc0640300168074032008), (144,0xf307882f816e0b005782a8152091), (229,0x7983c41800be04081f40f2040)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9570077c26fc01df09650077c25a401df07eb0077c1b2c01df06c90077c1e0401df07e90077c183c01df00570077c25d401df03a10077c25c401df04ff0077c1f4401df0ae90077c20c401df082d0077c201401df08010077c1ff401df00ef00e2c1c64038b01c500e4c0c1c039301a900e4c0e740393031700e4c1b14039304f300e4c1374039301ab00e4c067c0393093100e4c26bc039302c500e4c266c0393068900e4c227c0393026f0541407160e2e01c5838c8071606c601c584b58071612ce01c584e08071612b201c584a9807160d9201c583658071612ea01c584b88071609f201c585d580716161601c5803280716037a01c5829380716121e01c580e28072609a201c985c080726092a01c983518072601be02a280e2c2e74038b036300e2c25ac038b096700e2c2704038b095900e2c254c038b0b0b00e2c0194038b015300e2c2eac038b081b00e2c197c038b09b700e2c2544038b095700e2c26fc038b096500e2c25a4038b05c500e2c2024038b09b900e2c252c038b098d00e2c1e04038b0ae900e2c2014038b080100e2c1ff4038b0a1900e2c063c038b050f00e2c1b14038b01c100e2c0284038b019f00e2c26bc038b099b00e2c227c038b025100e2c09b4038b09d500e2c221c038b008f00e2c1c2c038b005100e2c2de416ed01bd85ce806f600ca01bd80a9806f60e3201bd840d806f60cbe01bd84db806f612a201bd84ab806f6137e01bd84b2806f612d201bd83c0806f615d201bd8402806f6100201bd83fe806f60d9a01bd80ea806f6049a01bd8113806f6050201bd85a2806f6052a01bd84cd806f616be01bd84d7806f600f20b428077c2e7401df00090077c1f5401df09770077c1f5c01df082b0077c25cc01df08790077c206c01df065f0077c26dc01df09510077c255c01df09bf0077c259401df09690077c0d8c01df096b0077c259c01df09c10077c256401df09530077c1fac01df06cb0077c1b2401df07810077c25c401df073f0077c1fa401df060f0077c015c01df09750077c0e8401df0acf0077c13e401df04ff0077c1f4401df0ae90077c201401df00ef00dec1d64037b019f00dec1d9c037b076900dec068c037b076500dec266c037b06c500dec24c4037b005900dec0714037b06c100dec105c037b01a900dec2c2c037b015300dec0194037b019500dec09b4037b027300dec09f4037b09d100dec2274037b008b00dec04d4037b0ba100dec1c84037b04ef00dec0274037b04e100dec13cc037b051500dec1a24037b056b00dec2dcc037b0a1b056140656173a0195840d806560cbe019584db8065612a2019584ab80656137e019584b28065612d20195856e806560d9601958364806560f020195839f80656102e019580ca806f60d8e01bd8103806f614de01bd85d1806f604ce01bd84c3806f6049a01bd85d2806f60d9a01bd810c806f60a320b8080cac2eac032b06cb00cac063c032b06cd00cac0934032b01950133406a609ce01a983eb806a60fa201a98183806a60676031880cac0d8c032b096b00cac259c032b09c100cac2564032b095300cac2eac032b0b0b00cac054c032b006500cac063c032b06cd00cac2d3c032b028d00cac2734032b00eb04714063e08820a18802cc002400b307d5002cc25dc00b307d7002cc20ac00b30973002cc21e400b307eb002cc1b2c00b306c9002cc1e0400b30971002cc1cfc00b30975002cc0e8400b304ff002cc020400b3005900c7c081c031f0b5f00c7c1b1c031f06cd00c7c2864031f044500c7c1104175500ef85ce803be001200ef83ea803be12ee00ef83eb803be105600ef84b9803be10f200ef840d803be0cbe00ef84db803be12a200ef84ab803be137e00ef84b2803be12d200ef83f5803be0d9600ef8364803be0f0200ef84b8803be0e7e00ef83f4803be0c1e00ef84ba803be074200ef827f803be15d200ef8402803be100200ef83fe803be05ba00ef8040803be040e00ef8363803be00b200ef844f803be16be00ef84cd803be0d9a00ef84d7803be143200ef80d3803be0d8a00ef8222803be08820baa802cc2e7400b30971002cc1f5400b30977002cc1f5c00b3082b002cc25cc00b30879002cc1b2400b307eb002cc1b2c00b3073f002cc1e0400b30009002cc020400b30209002cc206c00b3065f002cc26dc00b30951002cc255c00b309bf002cc259400b30969002cc2b7400b30813002cc203c00b30817002cc081400b30987002cc268400b30229002cc2b3c00b304ff002cc09ac00b3027d002cc274400b300590077c281c01df07210077c24c401df02c50344402060faa008184bb802060fae008184158020612e60081843c802060fd600818365802060fd2008183078020600ae008185678020612ea0081827c8020609fe0081855b8020604d6008181388020613a200818390802060d120081802c80206057e008182b580206003a0081807b8020602760080802cc139c00b30363002cc25ac00b30967002cc1f5400b30977002cc1f5c00b3082b002cc25cc00b30879002cc270400b30959002cc254c00b307e9002cc183c00b30975002cc13fc00b307d1002cc0c5c00b30315002cc0c1c00b304ef002cc24f41615000985ce800260faa000984bb800260fae000984158002612e60009843c8002610360009832f80026136e000984a88002612ae000984df8002612ca000984b4800260fd600098365800260d92000983c08002612e20009839f800260fd2000983078002600ae000985678002612ea0009827f800260fa20009857480026100a00098400800260ffa000982f9800260e26000980048016612620059802c803be01de018f80d48063e034a018f84d78063e05ba018f84cd8063e00d2018f844f8063e14e2018f81288063e04d6018f84e88063e015a018f80408063e0e42018f82b58063e01e2018f80748063e0d12018f85358063e0586018f80a88063e122e06a28077c1c4c01df07810077c1cfc01df00ef00c7c0b74031f004f00c7c08ac031f005f00c7c08f4046d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x81802b8020612ea008181d28020607420081827f802060fa20081857480206102e0081840280206100200818409802060ffa0081840780206060e008180d480206062e0081818c802060d8a0081826e8020609de0081819b802060382008182b580206003a008180e2802061336008180e480206135e0081838c8020610e2008180408078e047e01e381028078e041201e3811b8078e130e01e3811482682039304ed00e4c1cfc0393022b00e4c2bd40393023700e4c143c0393023b00e4c0ca4039304e100244071600d201c5844f8071604d600828077c2e7401df00090077c139c01df07d50077c25dc01df07d70077c20ac01df09730077c21e401df081b0077c197c01df09b70077c254401df) (ReplayFast.packedGroup 2 0x206173a0081807780206001200818273802060faa008184bb802060fae008184158020612e60081843c8020610360081832f80206136e008184a88020612ae008184df8020612ca008184b48020615ba008183f5802060d9600818364802060f02008184b8802060e7e008183f4802060c1e))))
def a4 : List (Nat × Nat) := [(4,0x1c407c03cc1b00bd04c020008002d), (44,0x7101f00f3070836017a08002e010005a014), (64,0x1c407c03cc1b00bd04f820008002d), (119,0x1c407c03cc1b00bd040016408002d), (199,0x1fe0f3078838419e0be), (202,0x5f01f80f807983841800be04f02000ae04001e00ec06e03201800b403a014), (212,0x1c20d805e82dc13e099), (222,0xfe079830010007d03c810007803b01b807c03a015)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f784fe82712000309770000c1fac000304ff0000c25d4000303a10000c0e8c000300570000c0024000309710000c1ce4000301470000c1f54000307d70000c20ac000309730000c21e4000307e90000c0204000301630000c1864000301e30000c18fc000305e30000c20240003081b0000c19ec0003096d0000c1bd400030b270000c2b74000309690000c25940003095f0000c2564000309530000c26e40003094b0000c263400030ae10000c2544000301750000c05cc000301690000c0e94000304f90000c1f44000301f70000c04ec000300670000c292c000301c90000c0834000309c50000c07e400030a8b0000c0074000309270000c0124000307210000c0004041f0b330107c27f40bf9020d827d80836018e010880fbc25dc03ef07eb00fbc13fc03ef097500fbc0e8403ef03a300fbc015c03ef000900fbc25c403ef073900fbc051c03ef07d500fbc1f5c03ef082b00fbc25cc03ef087900fbc1fa403ef008100fbc058c03ef061900fbc078c03ef063f00fbc178c03ef080900fbc206c03ef067b00fbc25b403ef06f500fbc2c9c03ef0add00fbc25a403ef096500fbc257c03ef095900fbc254c03ef09b900fbc252c03ef098d00fbc2b8403ef095100fbc05d403ef017300fbc05b403ef03a500fbc13e403ef0aa700fbc07dc041b05730106c07e4041b04fb0106c037c041b01090106c291c041b00c70106c006c041b0b7905bb407e6100a01f98400807e6138a01f9847c807e6071601f98171807e6070201f981bd807e6072601f98248807e610aa01f981b780ca203ef097700fbc1fa403ef07eb00fbc186403ef005700fbc25c403ef000900fbc1ce403ef04ff00fbc25d403ef014700fbc1f5403ef07d700fbc20ac03ef097300fbc21e403ef03a100fbc020403ef016300fbc05a403ef07d100fbc138c03ef001d00fbc224403ef004900fbc1c4c03ef04dd00fbc17f403ef0307018b4078e0bc601e384048078e103601e3833d8078e12da01e3837a8078e164e01e3856e8078e12d201e384b28078e12be01e384ac8078e12a601e384dc8078e129601e384c68078e02e601e380b78078e02da01e384b88078e12ea01e380a38078e09f201e382768078e013e01e380328078e154e01e380778078e034201e3847c8078e151601e3800e8078e148e01e380728078e039201e380148078e00a2009280e4c2de416ed00ef84ba803be00ca00ef80b6803be154e00ef82f1803be101200ef840d803be0cf600ef84b6803be0dea00ef8593803be15ba00ef84b4803be12ca00ef84af803be12b200ef84a9803be137200ef84a5803be131a00ef80bc803be02e600ef827c803be0d5200ef806f803be148e00ef8471803be003600ef8549803be006a00ef85bc82dda010305290040c0164010306190040c1bb4010302b70040c0ad4010302a10040c1b8c010306e90040c1bc401030b810040c2864010309090040c12440103050f0040c1114010306db0040c1aa401030b850040c00ec0103009f04a3401660a5200598402801661002005983fe8016605660059815880166055a0059814e801660dc20059830b801660dce005983778016617020059850c80166121200598248801660a1e00598222801660db20059856880166170a0059801d80166013e09468004c25dc001307eb0004c25d4001303a10004c1f54001307d70004c20ac001309730004c21e4001306cb0004c1b2400130009002cc0aa400b301cb036340026173a000983ea8002612ee000983eb800261056000984b98002610f20009840d800260cbe000984db8002612a2000984ab80026137e000984b28002612d20009856e8002606c6000984b58002612ce000984e08002612b2000984a9800260fd600098365800260d92000983c08002612e20009839f800260fd2000983078002612ea0009827f800260fa20009857480026102e000984028002610260009840780026001200598077801660102005985858016602a6005980328016600b201c984cd80726113e01c981288072604ea01c9813e8072611c601c9811a80726046e01c980738072601be01c9828a80726045201c984c3807260d4601c984d08072603ee01c980fa807260d1201c9849880726069601c9816280d7200b30b9d002cc0d8c00b3096b002cc259c00b307d5002cc25dc00b307d7002cc20ac00b30973002cc21e400b309c1002cc256400b30953002cc020400b30b0b002cc2eac00b300ef002cc206c00b3065f002cc26dc00b30951002cc255c00b309bf002cc259400b30969002cc1fac00b306cb002cc1b2400b30781002cc25c400b3073f002cc1fa400b3060f002cc015c00b30975002cc0e8400b30acf002cc13e400b304ff002cc071400b306c5002cc0164039302dd00e4c08ac0393023700e4c090c0393027d00e4c06540393073300e4c06f40393007d00e4c03cc0393018f00e4c081c0d8d005985ce801660faa005984bb801660fae005984158016612e60059843c8016609fe005984b88016612ea005981d0801660fd6005983f4801660c1e005980778016606c6005984b58016612ce005984e08016612b2005984a98016601020059858580166038a005983628016617560059840d801660cbe005984db8016612a2005984ab80166137e005984b28016612d200598365801660d92005983c0801660e7e00598400801660ffa0059802c807260e3201c980de80726135e01c980c780726045601c9836380726046e01c981038072604fa0ab680e2c2e74038b006500e2c054c038b081b00e2c197c038b09b700e2c2544038b095700e2c26fc038b096500e2c25a4038b06cb00e2c1b24038b078100e2c1cfc038b01c100e2c0284038b01c900e2c0aec038b023f00e2c071403c70133011b407260a2201c98400807260ffa01c984d78072615e60af480e2c1444038b06cb00e2c1b24038b078100e2c0264038b01eb00e2c08fc038b026b00e2c219c038b01e100e2c08d4038b0b5f00e2c097c038b050f00e2c084c038b06cd00e2c28640d8d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8790015c058c005701730015c05c40057016b0015c05b4005703a10015c1f440057002b00fbc04ec03ef00e500fbc037c03ef0aa700fbc224403ef01c900fbc271403ef071300fbc1c1c03ef06ff00fbc17f403ef09fd00fbc2a0c0d25002b84bb800ae0fd2002b83f5800ae0c32002b800e800ae0bc6002b8404800ae1036002b833d800ae12da002b837a800ae164e002b856e800ae12d2002b84b2800ae12be002b84ac800ae12a6002b84dc800ae1296002b84c6800ae15c2002b84a8800ae12e2002b839c800ae12ea002b81d0800ae12e6002b827c800ae09fe002b83e8800ae148e002b8525800ae124e002b8033800ae0e66002b8390800ae0392002b846c800ae1666002b8015807de0bfa) (ReplayFast.packedGroup 2 0x15c25dc005707eb0015c178c005708090015c206c0057067b0015c25b4005706f50015c2c9c00570add0015c25a4005709650015c257c005709590015c254c005709b90015c252c0057098d0015c2b84005709510015c1fa4005706190015c25c4005707390015c13fc005709750015c051c005707d50015c1f5c0057082b0015c25cc0057))))
def a5 : List (Nat × Nat) := [(0,0x3880f807983c41b00bd03e00b404000e), (4,0x7101f00f306c02f408002d), (21,0xe203cc17a09f04001f0082030016808002200f), (44,0x1f00f305f02dc13808103e810406e030), (64,0x1f80f807982f816e09c040810406e030), (119,0x1c40a083f01e60ae03e00f8078030016808003e01d), (226,0x36d03f01f00f306002f816e080030816008003c01d80dc03e01d), (228,0x2aa002800c004), (241,0x38814107e03cc1e20be05501f008203c01800b403e01d), (252,0x6342fb83cc1e20be05b82a813e09a04880dc05c01e), (262,0x9700f806e03001780a801c007)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x21583e880856101202158585808561372021584a580856131a021580e48085600aa0215811980856042a01348119c20c40467082d0119c13cc046707030119c0e74046703070119c23140339021584b98085612e202158115808560ece021583b58085613020215837a80856164e02158109808560352021584d880856038201e48109c06740427071300304083e159e020f84b88083e0e3a020f833c8083e0f02020f81158083e122a01348101c25d40407016d0101c09dc040701e30101c05dc0407016f0101c2b3c040709730101c25c4040708050101c2004040708090101c1ff40407081b0101c019404070b970101c2a9c040701b10101c07c4040701c90101c03a404070add0101c2664040709690101c25940407095f0101c2564040709530101c07dc040709510101c255c0407095d0101c258c040706f30101c2654040709ab0101c1d6c04070a910101c26340407071d0101c26e4129501fb83c0807ee0456023680fbc2e7403ef080900fbc206c03ef094f00fbc26dc03ef094b00fbc1bec131900e98032803a6036200e980b6803a6154e00e985cb803a604ee00e980f1803a6049200e98112803a602f200e980b7803a60a3a00e98593803a601ba00e9837a803a6130200e983c0803a603ee00e98433803a60a1e00e9852b803a603e600e984ee803a612de00e98386803a6049a00e9842f803a6139200e980748238a03ef070f00fbc04cc03ef00530556407ce0a4e01f383c0807ce105e01f38416807ce102e01f3850c807ce097a01f385d7807ce0a3201f38103807ce14de01f3810c807ce130e0ba480f8c2e7403e304ed00f8c2ba403e3080500f8c266c03e30acf00f8c25c403e3082f00f8c200403e307fd00f8c206c03e306f700f8c014403e309b700f8c024c03e308a100f8c254403e3070700f8c00d403e3095700f8c2a4403e3013500f8c257403e3096300f8c1bcc03e3099500f8c26ac03e3099900f8c26bc03e30b2700f8c25a403e309a700f8c1bd403e3096500f8c260403e3095f00f8c089c03e309c500f8c25bc03e3049505524078e113e01e3839b8228a000300570000c25c4000300090000c1ce4000304ff0000c25d4000301470000c1f54000309770000c1f5c0003082b0000c25cc000308790000c0e84000307e90000c1fac000300810000c058c000301770000c05bc0003016d0000c2b3c0003082f0000c20240003081b0000c25b4000306190000c19ec000305e30000c1bb4000306f50000c2c9c00030add0000c25a4000309650000c257c000309590000c254c000309b90000c252c0003098d0000c000403c70b0b00f1c027c03c7006500f1c03bc03c70aa700f1c06c403c701c900f1c014403c7009300f1c228403c7070700f1c1b6c03c7013500f1c089c03c706f100f1c1254154901b180b9806c602da01b1827c806c6003601b180728291a0073096d001cc1bd400730b27001cc2b7400730969001cc25940073095f001cc256400730953001cc2c2c00730975001cc25c40073082f001cc014400730093001cc228400730b4d001cc1b6c007306f1001cc12541549002b838c800ae0eba093c8000c25dc000307eb0000c0004005706e90015c206c0057067b0015c25b4005706f50015c2c9c00570add0015c25a4005709650015c257c005709590015c254c005709b90015c252c005707fd0015c2014005708010015c2b84005709510015c255c0057095d0015c258c005706f30015c2afc005706ed0015c178c005707e90015c1864005700570015c25c4005700090015c1ce4005704ff0015c25d4005701470015c1f54005707d70015c20ac005709730015c21e4005703a10015c0204005701630015c0924005701730015c05ac0057016d0015c20240057002b001cc00e40363019d00d8c1c4c036301e300d8c06bc03630b2900d8c06c403e306e300f8c266403e3093100f8c01a403e3089100f8c287c03e3057300f8c143403e3041f00f8c0cf403e3046100f8c119c03e3044b026b4078e12ee01e383f48078e0fd601e3830c8078e12da01e3837a8078e164e01e3856e8078e12d201e384b28078e12be01e384ac8078e12a601e380ce8078e0e2601e383fe8078e100a01e384008078e15c201e384a88078e12ae01e384ae8078e12c601e383798078e157e01e383768078e12ea01e381d08078e12e601e384b88078e09fe01e383e88078e106201e384168078e102e01e384098078e101e01e385098078e00c201e380f98078e03e201e380fd8078e09ca01e380998078e133a01e385998078e073a01e3842b8078e133e01e381a58078e0e6a01e384c48078e0d5201e3810182202007304ff001cc1f5c007307d1001cc139c007301a9001cc0c1c007309b1001cc0c5c00730319001cc137400730337001cc2a2c0073001d001cc06641161002b84bb800ae0fd2002b83f5800ae0c32002b84b9800ae015e002b805b800ae0bfa002b80d481b8a000309770000c1fa4000307eb0000c1864000300570000c25c4000300090000c1ce4000304ff0000c25d4000301470000c1f54000307d70000c20ac000309730000c21e4000303a10000c0204000301630000c0e8c000301e30000c18fc000300010015c02bc005700b70015c17f4005701a903714000612ee000183f58000609fe000184ba800060742000181d18000600ae000180048000612e20001839c80006028e000183ea800060fae000184158000612e60001843c800060fd2000180408000602c60001830c8000603c60001831f800060bc6000184048000610360001833d8000612da0001837a80006164e0001856e8000612d2000184b28000612be000184ac8000612a6000184dc800061296000184c68000615c2000184a8800060dda000180bb8000602e6000180b680006074a000185678000609f200018000800ae0056003982b9800e603f20039806f800e614960039801c807de039201f78033807de00360a46801cc1c1c0073003900fbc1c1403ef06db00fbc04d403ef0ad900fbc089c0de1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xc7802b8031e12e200c780048031e0e7200c780a38031e0faa00c784bb8031e0fae00c784158031e12e600c7843c8031e074200c783f48031e0fd600c780408031e02c600c780d88031e02da00c785538031e000200c781018031e04ee00c780f18031e049200c780bb8031e02d200c785678031e06c600c784b58031e12ce00c784b08031e12b600c784aa8031e15d200c784028031e101200c783fe8031e103600c783aa8031e0eb600c781078031e042a00c784dd8031e12a600c784ac8031e12be00c784b28031e12d200c7856e8031e132e00c785938031e0dea00c784c08031e0f0200c780fd8031e045600c7848a8031e047200c785038031e034a00c780cf8031e026a00c7828a8031e126200c784da8031e009200c780e48031e131a00c784a58031e134a00c780d4826f2009304f30024c254c009307d50024c1f44009303630024c25ac009309670024c25840093095b0024c031c009307070024c0314009307030024c271c009309c30024c0d7c0093035d0024c0e1c009302c50024c15240093001d002440856173a021583fe80856100a02158400808561036021584b8808560e72021584ba80856028e021584b98085612ee021581d0808560fd2021583f58085601020215827f808560faa021583eb8085610560215843c8085602c6021580bb8085604920215810780856136e021584a88085612ae021584ae8085612c60215837980856157e021583ad8085603de021580b580856159e) (ReplayFast.packedGroup 0 0xc7827f8031e12ea))))
def a6 : List (Nat × Nat) := [(0,0x7101f00f306c02f40f802d), (21,0x11c04e01640aa03c01d808003e01d), (28,0x38813608f03f01e60af04f01f00b603e01c0080034007), (36,0xba211007983a01920bd01b80c005a0270100074030007), (99,0x3880f8079836017a057016808003a01a), (116,0x7030a083e01e60be05b827010007d01f00f007603801b80c806002d010007c03a006), (216,0x14101e00ec06002d010007403400b), (241,0x2f811c04e02000fa05b01e00ec04001d), (248,0x1c409b04781f00f302d015007c038010007c034007), (249,0xe0617c0b803fc1e60de05f02000fa07901e00ec06002d), (251,0x1738aaa0f3), (253,0x17807c02000fa07902c015c070037), (257,0xe205041f00f305f027010007d01f00f0070030016808003e01d), (263,0x7102f013607c03cc10007d02b80f8070023), (265,0x5d008c03cc13005801c008003a016), (266,0x17403880f8079836017a07d02b810406002000f0074014004), (281,0x2e803cc1800be05c02dc13e04101f00e0060027010007402c007)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1a581d0806960fd201a583f580696010201a580b180696049201a58024806960c2e01a58000806960f0201a580b78069602e601a581128069604ee01a580f780696034601a580d380696047201a5811b8069615e201a584a98069612b201a584af8069612ca01a584b48069615ba01a580bb80696159e01a5840b80696102601a5840780696122a01a580d280856026a021582f4808560efa021580d4808560c020215844e80856027e0215813380856040a0215810480856130e09a08107c2e6c041f0af10107c254c041f09590107c257c041f09650107c25a4041f0add0107c2c9c041f06f50107c1e04041f08170107c204c041f080f0107c0994041f0b5f0107c097c041f013d0107c093c041f096f0107c081c041f02090107c261c041f0b810107c1854041f09a10107c1464041f04910107c1df4041f085903064069e173601a785788069e12a601a784ac8069e12be01a784b28069e12d201a7856e8069e164e01a7837a8069e06c601a784b58069e12ce01a784b08069e026601a781138069e12de01a785c08069e03e601a782038069e0a1e01a782228069e135201a783008069e10ce01a780468069e027601a7809f8069e007601a785578069e138e01a782488185203470b9b00d1c2bc40347095300d1c25640347095f00d1c25940347096900d1c2b7403470b2700d1c1bd40347061700d1c1e0403470ae900d1c20140347080100d1c1ff40347061300d1c031c0347099b00d1c067c034709af00d1c069c034701bb00d1c079403470b5f00d1c143c034701f304b74067e033e01fa8063c0944018f01b501324012600020049802b8012612e200498004801260e720049827f8012612ea004980a3801260faa004984bb801260fae004984158012612e60049843c801260742004983f4801260fd6004980408012602c60049813b8012602e6004980b68012609f200498402801261002004983fe8012603c6004980638012602760049809f8012600ce004985258012603ee004984a88012612ae004984ae8012612c60049837980126009201a3803a8068e051a01a384ca8068e055601a384d58068e038201a384cc8068e04ca01a385938068e0f0201a384c081bd200eb0785003ac070c04c90049802b8012612e200498004801260e720049827f8012612ea004980a3801260faa004984bb801260fae004984158012612e60049843c801260742004983f4801260fd6004980408012602c6004980b98012609f200498063801260276004985258012600ce0049809f801260e22004980008012604060049813b801260492004980bb8012602d200498567801260a3a0049810780126042a004984a98012612b2004984af8012612ca004984b48012615ba00498593801260dea004984c0801260f02004980fd8012604560049848a8012604ca0049813380126034a004980d18012604720049809a8012600ea004981028012612620049828a801260efa004984e48012600920a688146c1ff4051b09750146c031c051b00670146c015c051b09710146c0024051b07390146c13fc051b01470146c1f54051b09770146c1f5c051b082b0146c25cc051b08790146c0e84051b07e90146c1fac051b00810146c058c051b01730146c13e4051b013b0146c292c051b01f70146c2544051b09570146c2574051b09630146c1bcc051b09950146c1444051b07110146c0004051b02030146c2ba4051b08050146c05b4051b02770146c078c051b099b0146c05dc051b0acf0146c1f44051b08010146c1474051b09af0146c25a4051b09650146c257c051b09590146c254c051b0b0b0146c06a4051b02a30146c0674051b09ab0146c2664051b0b270146c0374051b02d30146c1bd4051b09dd0146c03dc051b09810146c0134051b02050146c0824051b02330146c04d4051b022904f1407de173a01f7840d807de136e01f780fb80a360dee01c88063c2e74018f04ff0063c25dc018f09750063c0e84018f07e90063c015c018f09710063c0024018f07390063c051c018f09730063c1fac018f00810063c1f54018f07d70063c20ac018f08790063c058c018f00010063c080c018f0ae90063c2014018f016d0063c09dc018f01e30063c266c018f0acf0063c2004018f07fd0063c206c018f0aa70063c06c4018f00c70146c095c051b09690146c2594051b095f0146c2564051b09530146c2c2c051b02730146c0a3405ab01c1016ac0a8c05ab085f016ac0aac05ab02d3016ac266405ab09ab016ac265405ab06f3016ac258c05ab095d016ac255c05ab0951016ac26dc05ab01f7016ac1bdc039102d3813b80b4e044a02d3859380b4e0dea02d384c080b4e0f0202d384e480b4e01e202d3813380b4e049a02d384b780b4e088a01f28155c2e7405570ae90155c2014055708010155c1ff40557081b0155c26d4055706710155c26ac055709b70155c2654055709510155c1bcc055709570155c258c12b902a3800080a8e00ae02a384b880a8e001202a3839c80a8e09fe02a384ba80a8e028e02a383ea80a8e12ee02a383eb80a8e105602a384b980a8e10f202a381d080a8e0fd202a383f580a8e010202a380b180a8e049202a3828e80a8e0e1a02a3839980a8e0e6e02a3838980a8e13b602a3847b80a8e033a02a3810280a8e041202a380d480a8e0dc202a3856080a8e04520ab88146c13fc051b09770146c25d4051b03a10146c1fa4051b00570146c25c4051b00090146c1ce4051b01470146c25cc051b07eb0146c0204051b07d50146c1f5c051b082b0146c21e4051b01630146c0004051b02030146c05b4051b0ae90146c2014051b02770146c078c051b099b0146c031c051b02570146c25a4051b09650146c257c051b09590146c254c051b0b0b0146c1f44051b08090146c206c051b0a1f0146c0214051b00830146c0674051b070d0146c0074051b03070146c0c64051b03370146c1564051b0a8b0146c26e412950273838c809ce03860084812bc200404af07fd012bc26bc04af02dd012bc1c640109) (ReplayFast.packedGroup 3 0x1630024c0a3c009302770024c0924009302250024c07bc009301790024c05d4009301730024c05bc009303630024c25ac009309670024c258400930ae90024c2014009308010024c1ff40093004900d2c2bc4034b061700d2c254c034b078100d2c2564034b095f00d2c2594034b096900d2c2b74034b0b2700d2c1bd4034b01a300d2c069c034b023900d2c083c034b090b00d2c0694042b09af010ac266c042b0251010ac1dbc042b0771010ac099c042b0851010ac238c042b0207010ac25bc042b00df010ac1854042b0b81010ac1244138d01a585cd8069600ae01a584b880696001201a5839c8069609fe01a584ba80696028e01a583ea8069612ee01a583eb80696105601a584b98069610f2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1a5810480696130e01a5830a80696132601a584d08069616ca01a5820e80696045201a582878069608c201a58428806960992096e8024c2e6c009300010024c015c009309710024c0024009307390024c13fc009309750024c051c009307d50024c25dc009307d70024c20ac009309730024c21e4009303a10024c1fa4009307eb0024c02040093) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1a584b28069612d201a5856e80696164e01a5837a806960f0201a581b180696102e01a5840980696101e01a581328069604ce01a5828680696040a01a58103806960416) (ReplayFast.packedGroup 0 0x1a585cd806960a2201a585788069612a601a584ac8069612be))))))
def a7 : List (Nat × Nat) := [(36,0x7101f00f306c02f405a020), (58,0xbe03f010007d03d015407801d), (99,0x17c07e02000fa074030816c07803b), (207,0x17807c02000fa079030815c070037), (209,0xbe05e02e016007e03e01e60e005f027010007d01e00ec07003701800b404001c), (210,0x17e0be03f01e60e106c028013808003e81e80f203e01e00dc05a01c), (211,0x2f817009604781e60e105f02ec16e09c04001f40f207701f00f007603701800b404001c), (251,0x2e703cc014004), (299,0x1b68d5e11c07982700fa05601e008003a01a), (313,0x8e02700fa05501e008003a01a), (341,0x1e60e003001680ac054)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb7d0075c2b3c01d7020b0075c05b401d708a30075c0a3c01d701770075c05ac01d704f90075c272401d700f90075c285c01d700f30075c1e1401d7071f0075c04ec01d700e50075c008c01d70a1f0075c070401d700eb0107c2aac041f070f0107c013c041f004d04ee4082e0e4e020b83c18272201d705070075c25c401d709750075c051c01d707130075c1cf401d704e70075c25dc01d7024d0075c07fc01d70ab10075c01d401d70aaf0075c1c7c01d7013b0075c277c01d708910075c066c01d709330075c1c3c01d7004f04f140126173a004983898012612e20049839e801260a52004984bb8012612ea0049840d801260cbe00498365801260d8e004984db80126040e004984a88012612ae004984df8012612ca004984b48012615ba00498024803ae027200eb8263803ae0d9a00eb8126803ae03fe00eb859f803ae043200eb8148803ae01d6020b84a28082e0506020b83b580b7203ff0acf00ffc25d403ff072700ffc2b3403ff078304e8404e60d8e01398365804e60a5201398417804e60d8a01398269804e6038201398293804e601d60139810c804e6123e0139828c804e60d860139822382a5a01d7021d0075c09ec01d700850075c04fc04c500498363801260d96004982948012602aa004980a880126027200498366801260d460049848e80126098e00498361801260d8a0049848f8012603820049813d8098a001307d10004c20b4001300010004c14840013082b0004c12b4001307d50004c25dc001307d70004c25cc001308790004c25d4001309710004c13bc001300090024c012401d701470075c055401d701a50075c1b3401d700b10075c131c0d89004985ce8012601d60049800080126001200498277801260fa200498491801260a2a00498416801260a420049841580126095a004982948012613e20049802b8012612ee004983f58012612ea004981d2801260742004983ea801260fae004984b98012610f2004984b88012609fe0049840b8012610260049840780126103600498564801260cbe00498365801260d8e004984db8012612a2004984ab80126137e004984b28012612d20049856e80126034a0049805880126009201ff8362807fe052201ff8111807fe04f601ff8263807fe0d9a01ff8126807fe159a01ff8558807fe155e01ff84d0807fe01ce098680d2c1f54034b097700d2c1f5c034b082b00d2c25cc034b087900d2c02040be500eb8000803ae001200eb8277803ae0fa200eb8491803ae0a2a00eb8416803ae0a4200eb8415803ae095a00eb8294803ae13e200eb802b803ae12ee00eb83f5803ae0fd200eb84ba803ae074a00eb81d0803ae0faa00eb83eb803ae12e600eb843c803ae044a00eb813b803ae009200eb8040803ae0be600eb80ce803ae0bfa00eb858e803ae0bee00eb82fc803ae12a600eb8263803ae040e00eb84ac803ae0bfe00eb810c803ae12be00eb8566803ae12ca00eb859f803ae15ba09688040c1f5c010307d10040c0c1c0631004982768012609de0049805780126015a00498058801260d9600498363801260ad60049836280126040e0049848f801260d86004982218012605ca032a8004c1f54001309770004c1f5c0013082b0004c25cc001308790004c0024009300af0024c026c0c6d000983ea8002612ee000983eb800261056000984b98002610f200098004801260be60049804f817aa001304ef0004c1f54001309770004c1f5c0013082b0004c25cc001308790004c1f44001303150004c0024009306370024c0274009300a10024c15ac009306c50024c0b041235000983e8800260fae0009827780026062a0009810580026013e00098059800260c72000982a7800260582091a8000c015c000309770000c1fac000307e90000c25d4000303a10000c1f54000307d70000c20ac000309730000c21e4000309710000c13fc000307d10000c0d8c0003096b0000c259c000309610000c256c000300090000c1ce4000301470000c0204000301630000c05c4000300490000c13bc000301a50000c02bc0003009f0000c02cc000300010075c2c2c01d7063d0075c17ac01d7054f0075c0c5401d704dd0075c0b0401d702bf0075c24c401d709c30075c1c8401d701ff00674000612e6000180248000609de00018004800060416000180d280006015e0001804f80006041e00018000803ae00ae00eb84b8803ae0e7200eb827f803ae12ea00eb80a3803ae0faa00eb84bb803ae0fae00eb8415803ae10f200eb81d0803ae0fd200eb83f5803ae010200eb80b1803ae04ee00eb8112803ae02f200eb8567803ae035200eb80ce803ae0bf600eb84a9803ae0f0200eb84ac803ae12be00eb84b2803ae12d200eb856e803ae164e00eb837a803ae00f200eb8038803ae049a00eb84b7803ae088a01f28038c099400e300710471401e604ee0079809e801e604ca00798133801e600f200eb807582722042b0363010ac25ac042b0967010ac2584042b0831010ac20b4042b039d010ac2154042b04f3010ac1384042b02e3010ac271c042b00df00844083e0fae020f83e88083e0c72020f82fb8083e060e031880d2c0024034b004900d2c082c034b097700d2c1fa4034b01a503094082e09de020b84bb8082e0fd2020b84b98082e0fae020b83e88082e163a020b85908082e017a020b818380c62034b0b9b00d2c25dc034b07e900d2c2bc4034b095300d2c2564034b095f00d2c2594034b096900d2c2b74034b0b2700d2c1bd4034b061700d2c0124034b04ef00d2c0004034b005700d2c25c4034b000900d2c1ce4034b04ff00d2c25d4034b014700d2c1f54034b07d700d2c20ac034b097300d2c21e4034b03a100d2c1fac034b008100d2c058c034b028f00d2c09dc034b022500d2c05c4034b016f00d2c1f44034b01a50105c04fc0417024d0105c25bc041701f30105c11140417050f0105c180404170a9f0105c029c041705e90105c152c041703150105c1374041702c10105c0afc041709310105c1824041707210105c07fc019d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x273010ec0724043b0995010ec083c043b0233010ec26ac043b0061010ec1d9c0269019b8033806c201d70acf0075c25c401d7073d0075c1c4c01d709750075c051c01d701630075c082c01d7016d0075c228c01d702770075c089401d701770075c05cc01d7016b0075c139c01d709770075c081c01d7084f0075c086401d7091f0075c2df401d705070075c2b2c01d700eb00cdc1c6c0337073500cdc1c9403370ab700cdc099c033701c100cdc070c0337013f00cdc2244033701b100cdc083c0337093300cdc2a84033709df00cd4083e0e1e020f80278083e009a09dc8075c25c401d7073d0075c25d401d701470075c058c01d701730075c09dc01d70acb0075c25dc01d707130075c081c01d7) (ReplayFast.packedGroup 2 0x43b0b9d010ec206c043b09b7010ec2544043b0957010ec2574043b0963010ec1bcc043b0713010ec25d4043b04ff010ec25dc043b07e9010ec228c043b0971010ec051c043b073d010ec139c043b03a1010ec1f54043b07d7010ec20ac043b0973010ec21e4043b0acf010ec1f44043b0801010ec1474043b07fd010ec2a9c043b))))
def a8 : List (Nat × Nat) := [(0,0x3880f8079836017a02d), (4,0x7101e60d805e80b404201d), (36,0x38810107e03e41e60f006002f813e09c0340100078030016808003a019), (56,0x17c09d03f010007d03d01d007c03c01d80a804201d), (60,0x2820fc05d82000fa07401e00ec07003201680ac04201d), (64,0x36017a0b7050027c132018), (117,0x1c407e03c018009c04001f40e40710340104078030016808003a019), (156,0x4041f80f307803801800be05d827c13806c034010007803b018008003a014), (205,0xa080f0076030016808003a00b), (210,0xe203cc1b00bd050027c080018), (255,0x38808003f81f40e206501e00e005a014), (261,0xa081f40ca03c01c00c805a014), (263,0x7202d015006e02200c805c014004), (266,0x2fc84b81e60e105f02e016e09f04d025812203e01d80c005a01e), (270,0x36c1740aa81c409b04702300f305e827c0fa04101800b404402000e806803200a)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8f6810ec25d4043b0973010ec25c4043b021d011cc04c404730233011cc2ebc047301a5011cc081c04310233838e808ce100a02338400808ce10120233840d808ce15ba023384cc808ce12d2023384d5808ce12ca023383ad808ce12be023384ac808ce12a602338585808ce137202338049808ce129602338383808ce131a01c8810ec25d4043b0805010ec2004043b0199010ec081c043b0219010ec0694043b0add010ec2664043b0969010ec26ac043b0965010ec2a44043b095f010ec2c2c043b095904a940696164e01a5837a8069612de01a5856682cfa0333080500ccc200403330baf00ccc18ec0333099900ccc2a4413550139813b804e602e6013984bb804e612ea0139809d804e6027e01398032804e6155e063a8094c25d4025309710094c1ce4025301470094c058c0253019b0094c05dc0253016f0094c05b4025308050094c2004025308090094c1ff40253081b0094c25b402530ae10094c19ec025305e30094c18fc0253021d0094c1bd4025309510094c0194025300ef0094c2c9c025309570094c2b740253095d0094c25a4025309630094c2594025306f30094c257c02530abf0094c2564025309530094c26e40253094b0094c2634025301c90094c0144025300390094c219c025308a10094c024c025309990094c143c025306db0094c00a4025307070094c15cc02530a910094c26ac025309950094c1c64025302bb0094c24f4025309b10094c1434025303430094c104c08cd004983e880126105a00498000801260a420049841580126095a00498294801261246004984f88012612ee004983f58012612ea004981d0801260faa004983eb8012612e60049843c8012610620049840980126103600498024804a6025201398365804e60dd2013982fe804e61456013980d4804e6060e01398371804e609a6013981ce804e6062e0139808c804e609e6013981aa804e6123a03508094c08cc025300490094c0024025307d10094c20b4025300010094c14840253082b0094c12b4025305290094c015c025309770094c1fac025307d50094c1f5c025309730094c21e4025309750094c13e4025304ff0094c04a402730207009cc04e40333073300ccc1cdc033308f700ccc2854033301a500ccc17cc0333033700ccc06a40333056b00ccc1b140333001d00ccc0704033300f300ccc09c404bd012983e8804a6105a01298000804a60a4201298415804a6095a01298294804a613e20129802b804a60faa012984bb804a60fae012984b9804a610f2012984ba804a612e20129827f804a60d8e012982fc804a6028e012980b1804a602e201298112804a202730233009cc012402730009009cc1f4402730001009cc248c02730515009cc20b402730521009cc20ac027304ad009cc14a4027309f1009cc015c02730977009cc1fac02730975009cc0e84027307d5009cc1f5c02730973009cc21e402730acf009cc25c4027304ff009cc20bc0273013900ccc051c0333016300ccc05c40333022500ccc082c0333012900ccc0674033305f900ccc254c0333021900ccc247c0333095900ccc1464033305f500ccc257c0333096500ccc25a403330add00ccc2cfc033305ff00ccc131c03330447054b404a60fa201298000804a612460129828a804a6105a01298290804a6105601298256804a60a52012984f8804a600ae012984bb804a612ea012981d0804a612e6012984b8804a60fae01298418804a6035201298183804a6073a0129818b804a609e60129826e804a606aa012985b1804a613ea01298519804a60252019984f6806660332068c809cc25dc027307eb009cc1fa402730975009cc0e84027307d5009cc1f5c0273082b009cc25cc02730879009cc13fc027305f3009cc06a4027102338024808ce0012023383e8808ce000202338491808ce0a2a02338416808ce0a4202338415808ce095a023384f8808ce00ae023384bb808ce0fd6023383f4808ce12ea023381d0808ce0faa023383eb808ce12e60233843c808ce12e20233827f808ce0e5e0233839c808ce0d9602338363808ce0be602338103808ce035201388111c1c94044707170111c008c044704f90111c05b4044701730111c27240447007f0111c097401e5021d84ba8087612ee021d838b808760046021d83928087610da021d8365808760dd2021d80b1808760722021d80b682a9a009300090024c1f44009300010024c248c009305150024c20b4009305210024c20ac009304ad0024c14a4009309f10024c015c009309770024c1fac009307e90024c25d4009303a10024c1f54009307d70024c25cc009308790024c25c4009304f90024c13fc009308090024c206c0093073d0024c1c4c00930049010ec051c043b0163010ec05b4043b016b010ec05cc043b019b010ec08740447096d0111c19ec044705e30111c1bd404470b270111c2b74044709690111c25940447095f0111c2564044709530111c26e40447094b0111c2634044702230119c072404670aa70119c04ec14950223839e8088e09ce022380268088e00c6022384998088e000e022384988088e08ee0692810ec2e74043b04ff010ec25d4043b0057010ec0024043b0971010ec1cf4043b07d5010ec25dc043b07d7010ec20ac043b0973010ec21e4043b03a1010ec1fa4043b07eb010ec0004043b07d1010ec27c4043b082d010ec1484043b04ad010ec248c043b0515010ec0124043b0147010ec14a4043b0163010ec066c043b0277010ec05dc043b0173010ec05ac043b016d010ec1c4c043b04e7010ec2b3c043b04f9010ec2014043b0801010ec2024043b051d010ec1ff4043b081b010ec228c043b00eb010ec177c043b0baf010ec2d44043b0add010ec2664043b09b7010ec25a4043b0951010ec2594043b0957010ec257c043b095d010ec2564043b0963010ec254c043b06f3010ec26e4043b094b010ec2634043b021d0111c04ec0447013f0111c292c044700750111c0724044709950111c083c044702330111c26ac044700610111c1d9c0269) (ReplayFast.packedGroup 3 0x1f700ccc25440333095700ccc25740333096300ccc1bcc0333013900ccc09cc0333099500ccc08740333052700ccc131c0333023300ccc066404bb0207012ec086404bb0519012ec2b2c04bb0a97012ec143c04bb0239012ec093c04bb04e5012ec04d404bb0aa1012ec219c04bb0ac1012ec168c04bb0629012ec070404bb01e5012ec1d9c13c5024f83eb8093e0fa2024f818b8093e0632024f816480d1a04730977011cc25d404730727011cc1e0c11ed0233813b808ce044a023380b9808ce02de023384bb808ce12ea023384b9808ce12e20233840b808ce102602338407808ce026202338119808e6175e02398103808e6043202398565808e60efe023984c3808e6134202398393808e60f06))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5210094c20ac025304ad0094c14a4025307d50094c25dc025307d70094c25cc025308790094c058c0253019b0094c09dc025302250094c07bc025301770094c05cc0253016f0094c05b4025300490094c248c025305150094c27c4025307eb0094c1fa4025303a10094c2b3c0253082f0094c1474025307fd0094c04a40333022300ccc078c0333) (ReplayFast.packedGroup 1 0x25304ff0094c25d4025300570094c0024025309710094c1ce4025301470094c1f440253082d0094c00040253))))
def a9 : List (Nat × Nat) := [(36,0x7101e60d805e827c05a01d), (148,0x1c4079836017a09902080b403a018), (156,0xe205041e60f004f02000fa03c01800b403a01b), (210,0x7030be03f81e608003e81c40de03b), (273,0x50413807d01e00e0064030016808003a005), (284,0x1c40a082000fa06c03280f006002d), (295,0x1c00d806002f413c09c04c8258040018)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x13850a8004e0492001381128004e03de001380b98004e02e2001380b78004e0c02001380668004e0c2a001380248004e12e2001380a38004e0e72001380008004e0a12001383f58004e0746001381d08004e09fe001383e88004e105a0013802b8004e0a42001384378004e01d6001384988004e0a2a001382398004e0c12001383908004e1402001380678004e018600138009804a60c1a012982a5804a611f201a0802bc186400af005700d140336009200cd84b88033612ea00cd83ea8033612ee00cd83eb80336105600cd84b98033610f200cd83f4803360c1e00cd80a3803360e7200cd83f5803360c3200cd8000803360a1200cd81d08033609fe00cd83e880336056200cd809280336040e00cd847480336047200cd80b78033602e600cd80f780336044a00cd812480336019a0129828a804a601d60129802b8068a01d7082d0075c20ac01d70521025740336173600cd828d8033615e200cd84a98033612b200cd84af8033612ca00cd84b48033615ba00cd848f80336043200cd830880336034a00cd859f8243a00af0617002bc1e0400af01a7011b4012612e2004984ba801260faa004984bb801260fae004984158012612e60049843c801260fd20049830780126028e0049839c801260fd60049830c801260002004982848012607420049827f801260a520049850a8012602de004980b980126044a004981248012604ee004981478012600920057830b8015e0f020057811b8015e00ae00cd830a8033609a200cd80928069a00af0977002bc1fa400af0617002bc25c400af0001002bc142400af07d5002bc1f5c00af082b002bc25cc00af0879002bc183c00af0739002bc25d400af0529002bc285400af0249002bc1fac00af0619002bc1e0400af0237002bc089c00af061b002bc08d400af0515002bc09dc00af0225002bc07bc00af03a3002bc0e9400af03a1002bc13fc00af07d1002bc200400af07fd002bc132400af01a3002bc10bc00af08f3002bc13f400af0123002bc047400af02cb002bc0d640199004985cd8012615e2004984a98012612b2004984af8012612ca004984b48012615ba004980a3801260c320049840b8012610260049840780126086600498309801260092005781028015e040e005781048015e130e0057830a8015e1342005782628015e0c36005780e98015e045a08748024c2e6c009305290024c2bc4009309530024c25640093095f0024c2594009309690024c051c009306190024c2ba4009308050024c2004009307fd0024c2e7c0093099b0024c0024009309af0024c2bcc009300530024c219c0093013b0024c04fc0093002b0024c1854009304c50024c2d3c0c35002b809282aba001307850004c06ec04bd000185cd8000612ee000183f5800060fd2000183ea800060fae000184158000612e60001843c80006159e000184ba8000612e20001827f800060fa20001841780006105a0001840b800061026000184078000600ae00018000800260a42000984f880026095a00098491800260a520009828a800260012002b8578800ae0c32002b8307800ae0c2a002b84a9800ae0e72002b80a3800ae02c6002b8103800ae12b2002b80b9800ae02ee002b8112800ae04ee002b811c800ae123e002b84af800ae0432002b8308800ae12ca002b828c800ae1596002b84b4800ae130e002b856e800ae1342002b859f800ae034a002b8550800ae098e002b8563800ae09ca002b8309800ae088e002b8590800ae0c02002b8025800ae049e05e88004c1f44001300010004c248c001305150004c20b4001305210004c20ac001304ad0004c14a4001309f10004c015c001309770004c1fac001307e90004c25d4001303a10004c1f54001307d70004c25cc001308790004c25c4001304f90004c13fc001308310004c204c0013081b0004c0024005700490015c00ac01d706cb0075c1b1c01d706370075c081c01d701530075c019401d700eb0094c06640253012900d9c219c0367093700d9c13940367013100d9c17cc0367039d00d9c0c5c0367031900d9c28ac036702c900d9c0d540367056b00d9c0d440367001d0110406660f0a019980e180666172e019981358097a02530b9d0094c206c0253065f0094c26dc025309510094c255c025309bf0094c2594025309690094c075402530af30094c1b34025304c70362403ae173a00eb840d803ae0cbe00eb84db803ae12a200eb84ab803ae137e00eb84b2803ae12d200eb856e803ae0d8e00eb8365803ae0a5200eb804c803ae043e00eb8136803ae043200eb80d2803ae098e00eb8362803ae038200eb849e803ae0e6e025e8015c0124005700090015c1f44005700010015c248c005705150015c20b4005705210015c20ac005704ad0015c14a4005709f10015c015c005709770015c1fac005707e90015c1f54005707d70015c25cc005708790015c25d4005709710015c13fc0057051d0015c1ce4005701470015c058c0057016d0015c05ac0057016f0015c04a4005704e70015c1c4c005701990015c01940057004b0015c24f400570a9f0015c2aec005700610015c24cc005701dd0015c1dbc0057002b0075c227401d701b30075c071c01d709db0075c2a5401d700eb02ef406660a3a0199831f8066601d6063a8094c13fc025309750094c015c025300090094c25c4025307390094c051c025307d10094c20b4025300010094c14840253082b0094c12b4025305290094c1f54025309770094c1f5c025309730094c21e4025301630094c066c025302770094c0894025301770094c05cc0253016f0094c05b4025300490094c248c025305150094c27c4025307eb0094c1fa402530acf0094c0d8c0253096b0094c259c025309610094c256c025309550094c20240253051d0094c206c0253012900ccc17f40333057f00ccc17b4033305eb00ccc17e40333022300ccc078c0333013900ccc26ec03330b9700ccc081c033309a500ccc08640333023900ccc263403330acb00ccc2a74033301c900ccc01440125) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4ff0009c004c009302770024c2e54009301650024c04a40c29001384bb8004e0fd2001383008004e0092001384b88004e12ea001383ea8004e0fae001384158004e12e60013843c8004e0c1e001380a38004e0e72001383f58004e0c32001380008004e0a12001381d18004e07420013827f8004e0fa2001384168004e019a0013830a8004e0252001380b28004e002601a3802c8068e056601a381568068e10de01a380758068e0c2601a384988068e0a2a01a382398068e16fe01a383048068e0bd201a3800a82c3a025304fd0094c048c0253011d0094c04440253054b0094c18240253012103064004e0faa001384bb8004e0fae001384158004e12e60013843c8004e12ea001383f48004e0c1e) (ReplayFast.packedGroup 2 0x1260faa004984bb801260fae004984158012612e60049843c801260fd2004983078012612ea004981d18012607420049809480452002709710009c25d4002707d50009c25dc002707d70009c20ac002709730009c21e4002707e90009c183c002701470009c1ce4002703a30009c0e840027))))
def a10 : List (Nat × Nat) := [(0,0x1c4079836017a02d), (4,0xbe03f010007d03601840aa03c), (9,0x7101e60bd04f00b404001c), (21,0x2f812c04001f40f407102080f005a02a), (36,0x7101e60bd01880b4038010), (43,0xbe05e02e016009604781f80f807982f81760b704e02000b003e01e00ec07003701800b404001c), (117,0x10007c83cc1d00b8), (204,0x1f808003e81b00aa03c01d808003e01d)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdb0087c13ec021f00a30087c004c021f0a8d0087c15ac021f09750087c25c4021f01530087c2eac021f07eb0087c1b2c021f00010087c0e84021f0acf0087c13fc021f04f50087c0e34021f00cd0087c04b4021f018f0087c1b34021f01950087c09d413fd00db85d58036e12ee00db84ba8036e074600db81d08036e0faa00db83eb8036e105600db84b98036e10f200db83518036e092600db806d8043e0712010f81a580dfa01b70013006dc1f5401b70977006dc1f5c01b7082b006dc25cc01b70879006dc25d401b703a1006dc2eac01b703a3006dc1a8c01b708f9006dc15ac01b7001d006dc124c01b705c5006dc202401b7081b006dc197c01b70363006dc25ac01b70967006dc270401b70959006dc254c01b709b9006dc252c01b7098d006dc18dc01b70065006dc25c401b70153006dc028c01b7009b006dc1fa401b704f9006dc13fc01b707d1006dc20c401b7082d006dc1a2401b700db0087c0e74021f03790087c1394021f04e10087c21dc021f08df0087c024c021f04d90087c000c021f0a410087c0394039100db83ea8036e12ee00db83eb8036e105600db84b98036e10f200db83448036e0e4200db84b88036e0e7600db82b58036e12ea00db80098036e0c6e00db80328036e175600db80518036e013600db80008036e0fd600db83f48036e074200db85678036e09fe00db82798036e021e00db80c78036e001e00db82f98036e084e00db82148036e126200db80ca8036e04de0a008007c0074001f07130007c003c01b70087006dc036c1505010f84b88043e12e6010f81c98043e09e6010f83ea8043e12ee010f83eb8043e1056010f843c8043e0d12010f80098043e0ad6010f800e8043e12ea010f831b8043e00ca010f83f58043e0d96010f80518043e0136010f83f48043e09fe010f83e88043e0d8a010f81a38043e0382010f80418043e01b6010f85418043e09ba010f80078043e063605f28051c004c014709770051c25d4014703a30051c0e84014707d50051c1f5c0147082b0051c25cc014708790051c13f4014700a30087c2eac021f06370087c0344021f010f00d1c13ec034708f900d1c124c0347037f00d1c15ac0347034b00d1c047c0d11010f84ba8043e12e2010f80a98043e0faa010f84bb8043e0fae010f84158043e12e6010f843c8043e0fd6010f83658043e09fa010f80008043e0a12010f83f48043e0742010f827f8043e0d46010f85d38043e021e01a382b58068e0d1201a380668068e0d9201a3839f8068e0f0201a380948068e025a01a380c78068e0d9a01a381138068e13fe01a38123808da025b05090096c1f54025b07d10096c2004025b07fd0096c10bc025b08f30096c0afc025b047501ac403360d1200cd83ea803360fa200cd82908033608e600cd85ab8033606b200cd826780336058600cd815f82442014704fd0051c026c014700130051c0004014705090051c25dc014707eb0051c1fa4014709750051c0e8c014703a10051c1f54014707d70051c20ac014709730051c21e4014709710051c13fc014707d10051c048c0147011d0051c0444014701150051c0284014700650051c03340147012d0051c2db4014701a10051c1324014706a90051c1a1c014700a300d1c11cc01d500cd81d180336074200cd83ea803360fae00cd84158033610f200cd80668068e0ac201a382b28068e069601a3824980dfa019b05090066c1fac019b07e90066c0e8c019b03a10066c13fc019b07d50066c1f44019b08f90066c1aa4019b06870066c028c019b04730066c03ac019b03590066c133c019b02c30066c0afc122100a385ce8028e103600a383268028e136e00a384a88028e138a00a384af8028e12ca00a384b48028e0e7200a385748028e100a00a384008028e0ffa00a385688028e055a00a3850a8028e02da00a381248028e04ee00a380fd8028e03c600a384cd8095a01430b850050c153c014308f903194026e0026009b80008026e12ee009b83f58026e0fd2009b84ba8026e0746009b81d08026e0faa009b83eb8026e1056009b84b98026e10f2009b85678026e12e2009b827f8026e0146009b804d80286013e00a1805980286022200a185c2802860a9e00a1808a8028611f20632804dc1b2c01370bab004dc18dc013700d1004dc054c013700a1004dc026c019b009d0066c1b14019b05f30066c15ac019b018f0066c10a4019b04270066c23e4019b06cd0066c1b24019b09310066c28fc0d4500a385ce8028e0a1200a3840d8028e014600cd832f803360d9600cd85d5803360c6e00cd84db80336014200cd804d8033612a200cd8362803360be600cd84ab80336085200cd821380336137e00cd836480336126200cd84b28033612d200cd856e80336025200cd80668068e049601a3813e8068e032a01a38220807ca032b0b9d00cac1b2c032b0bab00cac1b24032b012900cac206c032b065f00cac26dc032b095100cac255c032b09bf00cac2594032b096900cac18dc032b06cd00cac06f4032b0b5f00cac065405b901298294804a6052e0129848781b32019b06c90066c1cfc019b0a090066c280c019b06cd0066c1b1c019b04c904954028e0a1200a3839c8028e028e00a380578028e013e00a3805b8028e0c7e00a385c28028e0bd600a3831c8028e085200a382138028e0c7a00a3802c8028e126200a385648028e049200a385048028e161200a380c78190200270b9b0009c0004002705090009c25dc002707eb0009c1fa4002707d50009c1f5c0027082b0009c25cc002708790009c25d4002709710009c13fc002708170009c204c0027080f0009c2bc4002706190009c183c002706010009c254c002707390009c051c002709590009c257c002709650009c25a400270add0009c004c01470b210051c028c019b00a70066c184c019b05e90066c10a4019b04270066c185c019b09310066c1e04019b02ad0066c0124019b0ac90066c0924019b02770066c08dc019b02350066c08a4019b01f50066c2684019b09870066c08141589) (ReplayFast.packedGroup 3 0x7d7006dc20ac01b70973006dc21e401b7081b006dc197c01b709b7006dc254401b70957006dc26fc01b70965006dc25a401b70add006dc25d401b70013006dc18dc01b70065006dc25c401b70153006dc2eac01b707eb006dc1b2c01b700a3006dc026c01b70001006dc142401b707e9006dc0e8401b704ff006dc2ba401b70805006dc036c021f010f00c7c1a24031f072100c7c030c031f012d00c7c1b34031f0a1900c7c063c032b090f00cac143c032b06c500cac27dc032b052900cac0704032b01c500cac0794032b099b00cac09441119012d806f804b6049a012d8531804b61512012d810482bf2021f07d50087c25dc021f07d70087c20ac021f09730087c21e4021f07e90087c18dc021f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xfd840d803f60cbe00fd81b1803f612d600fd84b3803f6138200fd84ac803f612a600fd84dc803f6129600fd84c6803f612ea00fd8009803f60c6e00fd8032803f612e200fd80a9803f6014600fd804d803f609f200fd827f803f609f600fd806f803f601fa010f85248043e0036010f80e48043e006a0a58806dc2e7401b707d5006dc25dc01b7) (ReplayFast.packedGroup 1 0x3f601b600fd83ea803f612ee00fd83eb803f6105600fd84b9803f610f200fd82e2803f61012))))
def a11 : List (Nat × Nat) := [(7,0xa804e00f006e03001680a404c02000e8068032011), (9,0x3880f305e827805a01c), (77,0x3880f305e827805a021), (80,0x7983c417c0aa04f00b803c010), (81,0x3880f305e827806202d), (102,0x1f20f307883641800bd0580244080028), (109,0x7101e60f105e827808002d), (126,0x7101e60bd04f010005e02d), (148,0x79833c1800be04081f40f2040), (150,0x70307981fc0fa03e01e00ec06002f016809804801a)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc5840280316100200c583fe8031600aa00c5816e80316018a00db839b8036e0e3200db84d78036e133600db80348036e04a200db80418036e11c600db807680982018b063f0062c2c2c018b09530062c2564018b095f0062c2594018b09690062c0154018b02dd0062c1c14018b01470062c2ba4018b08050062c2004018b07fd0062c228c018b007f0062c0214018b099b0062c0074018b013b0062c04fc018b09af0062c0834018b00750062c0284018b02b1031d4026609fe009984ba80266013600998009802660146009984b8802660036009980a3802660faa009984bb802660fae009984158026612e60099843c802660e72009980b2802660336009980b580266000200998284802660fd6009983f480266159e009981b18026612d6009984b38026612c2009984ad8026612aa009984048026610360099804c803160c7e00c582d1803160c5200c584de803160bd600c5811180316129600c583898031600c200c5802d80316131a00c5838080722013304ff004cc25d40133009b004cc004c013300a3004cc25c40133001b004cc051c013307d5004cc25dc013307d7004cc20ac01330973004cc21e401330739004cc05940133019b004cc05c40133016f004cc05ac0133016d004cc000401330509004cc0e84013307d1004cc0d8c0133096b004cc259c01330961004cc256c01330955004cc20c40133082d004cc20240133081b004cc019401330aa7004cc025c0133057f004cc17b4013309bb004cc26940133098d004cc0724013304db004cc014401330b71004cc024c0133039d004cc00d401330707004cc1bfc013305f1004cc0d2c01330a8302f74025e0e260097802580182004f004b00304006e173a001b80518006e0136001b80098006e0002001b82848006e12ee001b83f58006e0fd2001b84ba8006e0742001b83ea8006e0fae001b84158006e12e6001b843c8006e12e2001b827c8006e09fe001b81b18006e12d6001b84b38006e1012001b840d8006e0cbe001b84e08006e0b8a001b83658006e1756001b831b8006e136e001b84ac8006e12a2001b84a98006e12ae001b84dc8006e137e001b84a58006e12ca001b84c68006e12d2001b856e8006e01b6001b85d78006e040e001b807e8006e0d46001b800d8009e027a002780728009e004e009783448025e0e76009783908025e012e009980118026603920099802880266018a0099804c8040603fa010180698040601b2010181208040604260101828480406084e01018214804061262010183648040602520a02804cc2e740133081b004cc197c013309b7004cc254401330957004cc26fc01330965004cc25a401330065004cc1b2c013306c5004cc0704013302af004cc223401330199004cc2bcc03c9009785ce8025e0faa009784bb8025e0fae009784158025e12e60097843c8025e10360097832f8025e136e009784a88025e12ae009784df8025e12ca009784b48025e15ba009785d78025e0fd6009783658025e0fd2009784ba8025e0746009781d08025e09fe009783e88025e1062009784168025e04420097813f8025e09ca039c8013c2e74004f09750013c006c004f00e50013c1f54004f09770013c1f5c004f082b0013c25cc004f08790013c03f4004f06a30013c1fac004f06cb0013c206c004f065f0013c26dc004f09510013c255c004f09bf0013c2594004f09690013c2b74004f00db0013c2ebc004f02070013c1714004f08090013c0d8c004f096b0013c259c004f09c10013c2564004f09530013c26e4004f094b0013c2634004f00130013c18dc004f00650013c25c4004f01530013c2eac004f00a30013c026c004f07e90013c0e8c004f03a10013c13e4004f04ff0013c1f44004f08310013c20b4004f034b0013c043c004f039d0013c15ac004f04e50013c0074004f0a4f0013c009c012f00f3004bc1ccc012f0725004bc021c012f01c9004bc0264012f002900494006e173a001b83ea8006e12ee001b83eb8006e1056001b84b98006e10f2001b807e8006e0d46001b840d8006e0cbe001b84db8006e12a2001b84ab8006e137e001b84b28006e12d2001b856e8006e01b6001b85d78006e12ea001b80098006e0c6e001b80328006e12e2001b80a98006e1756001b83f58006e0d96001b80518006e0136001b83f48006e0746001b81d08006e09f2001b827f8006e0fa2001b84188006e105a001b800d8025e0442009785298025e1482009781ce8025e049a009782728025e0d9a0097813f8025e01260097824a8025e09c20a30800dc2e74003700a3000dc13e400370975000dc004c003707d5000dc25dc003707d7000dc20ac00370973000dc21e400370637000dc0194003704ff000dc026c00370a49000dc03f4003706a3000dc1fac003706cb000dc206c0037065f000dc26dc00370951000dc255c003709bf000dc259400370969000dc2b74003700db000dc2ebc00370207000dc171400370809000dc0d8c0037096b000dc259c003709c1000dc256400370953000dc26e40037094b000dc263400370971000dc054c00370bab000dc0e8c003703a1000dc00740037001b004bc15ac012f01c9004bc0144012f00970080c024c020307070080c1bfc0203010f0080c1a2402030a830080c1c8402030101007c4043e0696010f81c38045a012f0b9d004bc25c4012f07d5004bc25dc012f07d7004bc20ac012f0973004bc21e4012f0637004bc028c012f04f9004bc25d4012f0013004bc0194012f04ff004bc026c012f0a49004bc1714012f0809004bc206c012f065f004bc0d8c012f096b004bc259c012f09c1004bc2564012f0953004bc26e4012f094b004bc2634012f001b004bc0724012f0051004bc0074012f056b004bc03f4012f06a3004bc1fac012f06cb004bc26dc012f0951004bc255c012f09bf004bc2594012f0969004bc2b74012f00db004bc2ebc012f0207004bc0004012f0509004bc1f44012f00970087c03fc021f00f90087c1cb4021f07210087c084c021f06890087c0afc122d) (ReplayFast.packedGroup 3 0xaa10083401ce09f200738399801ce01ca0073809d801ce00e600fa8072c1ccc01cb0b0b0072c254c01cb09590072c257c01cb09650072c25a401cb0add0072c2e1401cb063f0072c13e401cb0ae90072c201401cb00db0072c04f401cb02510072c093401cb00f90072c266c01cb06410072c094c01cb02070072c095c01cb090f0072c2ebc01cb04c50072c07ec0c7900db83998036e15ba00db827c8036e102e00db84098036e101e00db84718036e01ce00db84c38036e00fa00db80798036e010600db81048036e05ba00db84d08036e046200db8065804d200fb0737003ec01f401b700ed013040316161600c584a98031612b200c584af8031612ca00c584b4803160c7e00c580a38031615d2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x96b0050c259c014309610050c256c014309550050c206c014309bd0050c252c01430b850050c168c014301770050c05d4014301730050c051c014304f90050c205c014308090050c1474014308130050c203c014309c90050c03e4014309270050c0964014302050050c2a2c014301390050c261c014300a10072c23e401cb09a10072c2b5c01cb) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x9770050c25d40143013b0050c2b3c014309710050c1ce40143020b0050c2c2c014309530050c25640143095f0050c2594014309690050c2b74014306290050c0d8c0143) (ReplayFast.packedGroup 0 0x143))))))
def a12 : List (Nat × Nat) := [(13,0x3880f305e827808002d), (19,0x11804c0160070037010007c032014), (57,0x5f02f013a09b04b02380fc07982f817609e04e016007c03c01d80e006e03201800b404001e00e805802a007), (62,0x2f80fc03e81e807802d015807402a00d), (75,0x11804c0160070037010007c03a019), (76,0x3880f305e827813002d), (80,0x7102820f305f02a813c07d02080f006002d012007803a01b00b0050014004), (98,0x2f813a09704701f80f305f02ec15409e04e010407803b01b80c005a02000f007402e007), (109,0x6af0be04e826c12c08e03f01e609c03e81e807c03c01d80e006e03201800b404001d00d005802a007), (135,0x33c17c0b705782a8152091)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x298493800a601be00298354800a613fa00298349800a6000600d4800dc13cc003704ed000dc204c0037081b000dc0cdc0037032f000dc20ec003702e301a84004e0002001384bb8004e0fd6001383f48004e12ea001381d18004e0742001383ea8004e0fae001384158004e12e60013843c8004e159e001384b88004e09fe001385748004e100a001384008004e0ffa001380098006e0136001b80518006e00360029839c800a6028e002980b2800a602da002980b7800a602e2002980b9800a602ee002980bc800a604ee002980cd800a6013200298039800a600ca00298553800a603ee002984a8800a6007a00298386800a60e320029803e800a60dee00298028800a6114200298049800a600520035801a800e60e0e0039837f800e6152200398048800e6135e00398043800e613360039801c803ba012309570048c2574012309630048c1bcc012308090048c206c012309690048c269c012309650048c257c012309590048c2714012309530048c26e40123094b0048c2a2c0123010f0048c2a0c16650087838c8021e15d2008784028021e1002008783fe8021e135e0087806d8021e04a2099a803ec25d400fb019b003ec05b400fb0065003ec2a9c00fb01f7003ec254400fb0957003ec257400fb0963003ec1bcc00fb07fd003ec1c6400fb0995003ec1c3400fb0179003ec05dc00fb016f003ec25dc00fb0971003ec201400fb0801003ec202400fb01c9003ec263400fb094b003ec01dc00fb007d0043c1dcc010f071d0043c1c7c010f0b3d0043c2a44010f08e30043c26ac010f025104cc401f60e1a007d8404801f60336007d80b6801f600ca007d8553801f60392007d84c6801f61296007d803b801f60e32007d839b801f60e66007d813b801f602f2007d80b7801f606c6007d828e801f61036007d84dc801f612a6007d84ac801f612be007d84b2801f612d2007d856e801f6164e007d837a801f600fa008784508021e0122008784d48021e0a1e008780ea8021e12de008784878021e1432008782948021e175e00878103823da00fb0719003ec1c3400fb0065003ec2a9c00fb0053003ec295400fb09dd003ec094400fb007d0471401de1036007784b6801de0cf60077837a801de137200778593801de12a60077856e801de12b2007784b4801de12ca095e801ec13fc007b0013001ec026c007b00a3001ec25c4007b0975001ec006c007b0147001ec1f54007b0977001ec1f5c007b082b001ec25cc007b0879001ec1ce4007b0165001ec05b4007b03a1001ec0e8c007b07e9001ec1fac007b0001001ec0264007b0073001ec0194007b0aa7001ec139c007b019b001ec05c4007b0acf001ec1f44007b0363001ec25ac007b0967001ec2584007b095b001ec20c4007b082d001ec2024007b081b001ec021c007b001d001ec00f400ef070f003bc139400ef0131003bc014c00ef0051003bc0e7400ef01c9003bc263400ef094b003bc01dc0143067b0050c03bc014309d70050c26e40143034b0050c270c014307210050c035401430a010530401de02da00778032801de154e007780fb801de12a2007784ab801de12ba007784b1801de0de600778402801de10020077828e801de0ffa007785cb801de114600778105801de132a007784ee801de13560077859e82662007b016d001ec25d4007b0073001ec0194007b0087001ec0074007b0abb001ec24f4007b0277001ec0894007b0179001ec05d4007b0173001ec05bc007b0971001ec051c007b0739001ec2284007b0091001ec024c007b076f001ec01dc007b00a1001ec0704007b003d0062c13ec018b00df0062c27fc018b08e30062c0954018b02030062c2acc018b04290062c1b7c018b09f70372400f602da003d84ba800f6172e003d8270800f6127a003d83b7800f600ca003d8043800f6003a003d8553800f60336003d80bb800f602de003d84b8800f60e72003d8567800f612e6003d828e800f6007a00c580ed80316018a00e585518039613b200e5838e82a42018b019b0062c05b4018b00650062c2a9c018b01f70062c2544018b09570062c2574018b09630062c1bcc018b07fd0062c2e5c018b09950062c0704018b076f0062c051c018b07390062c2014018b08010062c1d6c018b05d90062c26ac018b0a8f0062c10a4018b09990062c0a7401d100a180b68028612ea00a1803280286154e00a180cd802860cf600a182f18028601de00a1827d82a8a00ef0975003bc019400ef0177003bc05c400ef016f003bc05b400ef0973003bc25c400ef0707003bc1bfc00ef0a91003bc01dc014300ef0050c1b6c014305730050c043c01430a830349401de12ea00778032801de172e007780e0801de03e20077821480aaa00e709750039c066c00e702770039c092400e701790039c05dc00e701750039c05cc00e7016d0039c25c400e701470039c1ce400e705090039c2b3c00e709770039c25cc00e703630039c25ac00e709670039c258400e7095b0039c255400e70ae90039c201400e708090039c206c00e7063f0039c2c2c00e705a30039c18a400e709bd0039c088c00e709530039c252c00e709590039c263400e7095f0039c072400e709650039c25a400e700c50039c01cc00ef08a3003bc266c00ef00770050c0214014302570050c0704014306390050c10a40143063d0050c016403f500778567801de12e20077839c801de0c7e00778105801de12ea007784bb801de02da007780ba801de02f20077813b801de033600778111801de0b4600778404801de0c52007781b1801de12d6007784b3801de12c2007784ad801de12aa0077840d801de137a007784a5801de131a007780e4801de018a00778585801de12a6007784ac801de12be007784b2801de12d2007780bb801de02e6007780a3801de09f20077809d801de027e00778050801de0e6a00778072801de04c20077803b803da01cb0add0072c205c01cb08130072c203c01cb02050072c03c401cb09870072c01fc01cb09a10072c0b7401cb02310072c032c0269) (ReplayFast.packedGroup 3 0x16d001ac25c4006b0975001ac1f54006b0977001ac1f5c006b082b001ac25cc006b0879001ac1fac006b06cb001ac051c006b0739001ac01dc006b07e9001ac1864006b0013001ac0e84006b04f9001ac13fc006b07d1001ac0074006b08d9001ac217c006b09a3001ac04ec006b00fb001ac2294006b0721001ac1aa4006b09fd0349400a617360029826d800a602e6002980b8800a612e2002983ea800a612ee002983eb800a61056002984b9800a610f2002983f5800a60d960029839c800a600ee002983f4800a60c3200298009800a612ea002981d2800a607420029827f800a60fa200298418800a6105a00298399800a60e26002984d1800a6060e002981ce800a609e60029800d800a60ae6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7d70014c20ac005309730014c21e4005306cb0014c1ce4005307e90014c1864005300130014c0004005305090014c25d4005303a50014c0e84005304db0014c00a4006b0573001ac006c006b05fd001ac01340425001b83eb8006e0fa2001b84188006e105a001b81838006e0036039c8014c2e6c00530029001ac05d4006b0173001ac05ac006b) (ReplayFast.packedGroup 1 0x53016b0014c25dc005307eb0014c25b4005306f50014c2c9c00530add0014c25a4005309650014c257c005309590014c254c005309710014c1f540053))))
def a13 : List (Nat × Nat) := [(9,0x1c407982f413c02d), (13,0xf305f02f416e09f04d0264122086), (20,0x1c40a083cc17a07c01800b4040007), (59,0x2d383f01e607c)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x70705004021e03f609808001c07dc000709510001c20c40007082d0001c20240007081b0001c2564000709c50001c254c0007019d0001c26e4000703070001c27f40007094b0001c0e7400070b330001c2634000704f30001c03540007000300e4401f60372007d80e0801f60e32007d8389801f60e66007d8386801f60a3a007d816e801f6121a007d8155801f613c6007d84b4801f60196007d84b2801f612be007d84ac801f6138a007d84a9801f6033a007d8213801f613fa007d8498801f614020b32802ac09dc00ab016d002ac1fac00ab07e9002ac0e9400ab03a1002ac13fc00ab0363002ac25ac00ab0967002ac258400ab095b002ac255400ab0ae9002ac201400ab0801002ac202400ab07fd002ac206c00ab0541002ac156400ab0a8b002ac26ec00ab094b002ac253400ab09b9002ac263c00ab0953002ac072400ab0959002ac257c00ab0965002ac25a400ab0051002ac139400ab004d002ac015400fb09a5003ec0b7400fb0073003ec15b400fb02b3003ec078c00fb007d0043c266c010f071904d7401461036005182ac801461012005182a0801461516005184a5801461372005184a98014612b2005184af8014612ca005184b480146028e0051839c8014604ee005180f78014602ee005180b58014602da00518284801460fd6005183f480146074a005181d08014609fe005183e88014615d20051841880146105a00518402801461002005183fe8014600a2008781838021e073a008782798021e026a008780398021e0ada008781598021e03820087801a8021e0ed60087803e8021e03c60087838c8021e133609ae803ec09dc00fb016d003ec2ba400fb0805003ec200400fb07fd003ec228c00fb099b003ec021400fb013f003ec01d4135d00738276801ce067600738213801ce085200738196801ce1262007382b8801ce0a1e00738222801ce16d605748028c152400a307130030400e612e2003984ba800e6028e0039839c800e6051e0039813b800e602ea003980b5800e602da00398014800e6002600398276800e6000200398284800e612ee003983f5800e60fd2003981d2800e60742003984b9800e609fe00398574800e6100a00398400800e60ffa0039800d800e6007200518272801460426005184a98014612b2005184af8014612ca005184b48014615ba00518593801460dea0051801e8014600a20073819e801ce065600738287801ce088a007384b7801ce053a00738126801ce10ea00738117801ce03c60073803a801ce133609ae8028c25d400a300130028c05d400a309710028c051c00a300390028c1ce400a309730028c25dc00a303a10028c0e9400a3001b0028c05ac00a300010028c142400a304e50028c084c00a309530028c00f400a309590028c257c00a309650028c25a400a30add0028c037400a303930028c00a400a307eb0028c0e8c00a307d50028c1f5c00a3082b0028c21e400a30acf0028c13fc00a307d10028c0d8c00a3096b0028c259c00a309610028c256c00a3082d0028c200400a3051d0028c1ff400a309110028c10bc00a305030028c0f7400a305210028c03ac00a305290028c014400e707210039c01cc00fb09c7003ec0e0400fb0379003ec0e2c00fb04d3003ec2ebc00fb0495003ec081c00fb0119003ec23dc00fb0a7902fb401ce0e420073827a801ce028e0073839c801ce02ee007380b9801ce02e20073827c801ce01be00738533801ce018600738069801ce01f20073809a801ce0ef6007383ba801ce040a007384f08080200a307d50028c1f4400a309c30028c0b0c1531003d84ac800f612be003d84b2800f612d2003d856e800f6164e003d837a800f606c6003d84b5800f612ce003d84b0800f609c2003d8172800f605c6003d8193800f61352003d84e3800f601be003d8082800f60a32003d8108800f61706096e801cc25cc00730977001cc25d4007303a1001cc0e9400730013001cc006c007304ff001cc2b3c007307e9001cc25c400730739001cc00a400730223001cc066c00730147001cc0a3c00730175001cc05ac007304ed001cc000400730509001cc1f4400730831001cc20b40073039d001cc13cc00730039001ec0b94007b02f3001ec0b8c007b032d001ec143c007b003d0028c085400a304450028c254c00a302130028c04cc00a308750028c1aac00a306dd0028c037c15cd003d80f7800f602ea003d8284800f61002003d83fe800f61222003d8217800f607ba003d8075800f60a52003d801a800f60d4a003d836a800f601be0ae6801cc09dc007301ef001cc05ac0073016d001cc13b400730509001cc1fac007307e9001cc0e94007303a1001cc13fc007307d1001cc20040073051d001cc1ff400730329001cc21540073050f001cc24440073042f001cc0f74007300eb001cc14a4007301e3001cc00d4007305f7001cc19c400730713001cc01840073020f001cc09cc0073013f003a400d6038201e4800dc13b400370307000dc0cdc0037001b001ac0b84065d00298009800a612ee002983f5800a60fd2002984ba800a6074a002981d0800a60faa002983eb800a61056002984b9800a610f2002984b8800a609fe00298365800a60c320029839c800a6028e0029801a800a60072002980148059200730b9b001cc01dc007307d7001cc1f4400730831001cc20b4007300af001cc02dc007300b3001cc268c007306e3001cc15cc00730307001cc21840073001b001cc1e940739003584bb800d60fd6003584b6800d60dea00358593800d615ba003584b4800d612ca003584af800d615c2003584a8800d60faa003583eb800d61056003584b9800d610f200358365800d6002600358276800d612ea003581d1800d6074a003581d0800d612e200358091800d602220035808a800d603f205728014c05cc0053016d0014c25dc005307eb0014c178c005308090014c01dc0053094b0014c2634005307e90014c1864005309750014c13e4005304ff0014c066c00530029001ac0724006b0aa7001ac04ec1495) (ReplayFast.packedGroup 3 0x1d0001c07dc000709510001c0924000701730001c05c4000701690001c05b4000705090001c0e84000704f90001c1f44000703630001c25ac000709670001c25840007095b0001c255400070ae90001c2014000708090001c1ff40007081b0001c1c34000707330001c1c4c000707190001c249c000700f30001c1c7c0007013b0001c039c000700df0001c081c000702090001c26ec000700830001c0704000701b90001c096c0007007d0001c000c0123095f0048c2594012309690048c2b74012309970048c2c9c01230baf0048c26d4012306f50048c021c012304290048c1094012304330048c03ac012309a50048c0674012309310048c11cc0123098d0048c2914012309c30048c07240123))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7d84b5801f612ce007d84b0801f612b6007d8212801f60866007d8075801f61262007d8522801f609c2007d842a801f609ca007d8109801f600c2007d84e1801f608e605f88001c25c4000709730001c25d4000709770001c2b3c000700010001c004c000700290001c13fc0007019b0001c1fa4000707390001c088c000700390001c01540007) (ReplayFast.packedGroup 0 0x1f602d6007d80b4801f609da007d8284801f606c6))))
def a14 : List (Nat × Nat) := [(1,0x38814107982f4082030016808003a015), (13,0x7982f817a0b704f8268132091), (20,0x1c407982f40f802d), (26,0x16007002000fa06102f016004001d), (28,0x38814107982f412204101800b404001d), (30,0x17e425c0f304f825c12208f01f00ec06002d), (40,0x141079836417a0bb05b827c12007d02080ec06e032010007402c010), (42,0x2820f306c82f41760b704f82400fa04101d80dc06402000e8040014004), (57,0x1e60e106c82f813e09a04c825812007d02080ec06e010), (62,0xa083e41e60e106c82f817009f04d026012007001c00c005002000e805002200c), (67,0x76b0bc03e010007d02c015c070037)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1180098004609da00118000800460a12001184bb800460fd2001184ba80046074a001181d0800460faa001183eb800461056001184b98004610f2001185678004612e20011827f800460fa20011830780046000a001182f9800460e7a0011838980046015a00118058800460416001182b5800460d8a001180088011609ca0045802f80116008a005781958015e09c2005781728015e05c6005783618015e0d46005780a88015e01be005780828015e0a32005781088015e170606cc8022c2e74008b081b0022c197c008b09b70022c2544008b09570022c26fc008b09650022c25a4008b0add0022c20b4008b082b0022c143c008b04430022c1114008b04530022c1b0c008b06cd0022c2cd4008b01550022c244c008b02970022c0a64008b06c90022c12bc008b086f0022c1b1c008b04730022c24c4008b0015034440046173a0011840d800460cbe001184db8004612a2001184ab80046137e001184b28004612d20011856e8004609da0011841880046105a001181ce80046065a001181978004609e60011817a80046088a00118171800460d8600118366800460d460011859a8004602aa0011806f82162000b07d50002c25dc000b07d70002c20ac000b09730002c21e4000b07e90002c183c000b00130002c13b4000b00010002c25d4000b03a50002c0e84000b07d10002c139c000b03070002c006c000b031b0002c0cb4000b032f0002c15ac000b04dd0002c0b2c000b02f50002c1384000b001d0002c24c4000b06c30002c06340089000380b98000e02d2000380b68000e0052000380098000e0002000382848000e12ee000383f48000e12ea000381d28000e0742000383ea8000e0fae000384158000e12e60003843c8000e159e000384b88000e09f20003827f8000e0006000583078001603360005800280046060e0011800d800460ad60011800e80046013200118362800460382001184348004601060011839980046027600fa8002c1714000b08090002c206c000b065f0002c0d8c000b096b0002c259c000b09c10002c2564000b09530002c26e4000b094b0002c2634000b060f0002c05ac000b05f30002c1cf4000b02230002c084c000b004d00e44000e1736000381478000e04ee000381248000e044a000380f78000e02e6000380b78000e0052000380098000e0002000382848000e12ee000383f58000e0fd2000384ba8000e0742000384b98000e12e20003827f8000e0fa2000385748000e100a000384008000e0ffa0003839c8000e028e000380018001615e2000584a98001612b2000584af8001612ca000584b480016000a001182f48004600b20011802b800460022007d8290801f60e66007d839b801f60e2a007d847b801f6040e007d830a801f600fa009b83098026e15ee009b80638026e098a009b84cd8026e0c36009b84d78026e049a009b81178026e039a0850803ec148400fb05e9003ec142400fb082d003ec20ac00fb0425003ec10cc00fb0931003ec12bc00fb0515003ec11cc00fb0b15003ec00540c110059841780166105a005982948016600b2007d8156801f6053a007d857b801f60c36007d8222812fa00230b9b0008c25c4002307390008c0004002305090008c00140023016b0008c25dc002307e90008c000c002305e90008c0184002304e50008c02440023005b0008c2bc4002309530008c25640023095f0008c2594002309690008c25d4002301470008c09dc002302490008c0894002301ef0008c05d4002301730008c05bc002300290008c004c002304ed0008c1fac002303a50008c0e84002307d50008c1f5c0023082b0008c25cc002308790008c13fc002307d10008c015c002300550008c184c002302150008c10940023054b0008c004412610055857480156100a00558400801560ffa00558288801560032005582878015603ca005580da801560376005584cd826ba003304ed000cc211400330329000cc0bcc0689000584bb800160fd200058001800160c0e000582c98001612e2000584ba80016028e0005839c8001604ee0005812480016044a000580f78001602ee000580b98001602de000580b4800160052000580098001609da00058000800160a12000583f580016074a000581d08001612e60005827f800160fa20005841880016105a0005828e80016060e0005800d80016073a000582a58001609e60005803e8001600ae0005802a80016085200058215800160a1e0005801c800160c2600058498800160652000580cb8001609c2000580f080016148a0005802080016036a000580dd8001600320005837e80016000a09dc803ec016400fb02b3003ec10a40c250055813b801560492005581128015603de005580b98015602de005582848015600ae0055821480156085600558309801561262005580cb8214a00730971001cc25d400730147001cc1ce400730acf001cc1db40073076b009a4000e12e2000384ba8000e028e0003839c8000e051e000381248000e02ee000380b98000e02d2000380b68000e0052000380098000e0002000382848000e12ee000383f48000e074a000381d08000e159e000384b98000e09f20003827f8000e0fa2000384188000e105a000380cd8000e04460003801c8000e00aa0003800e8000e0006007d8451801f60416007d803f801f610e2007d842f801f60386007d8388801f60276007d809f801f6124e007d807b801f60e36007d839a801f60e42007d8102801f6040e007d812d801f600fa009b81838026e073a009b82798026e0132009b85608026e0556009b836f8026e0d1a009b804d80286046200a1823980286026a00a18075802860eda00a1826280286050206e4804dc1b840137022b011b4026609da009982138026610aa009984988026609c20a44803ec092400fb016b003ec142400fb051d003ec026400fb02ab003ec278c00fb09dd003ec01f4013708d9004dc17ec01370229011b402660492009980b5802660a1200998048802660bee0099803e8026603f605fa8048c013c00c1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xa1805b802860166056c804dc184c013700bf02a5402660a1e009982148026600e6009982228026601660099830d8026616d60616803ec13b400fb0b1d003ec17a400fb019d003ec17dc00fb00b3003ec254c00fb021502a44015e0a1e005781c98015e060e005781938015e163a005782fb8015e0886005782228015e0bea005780228015e1622005784a28015e0a32005781088015e06f205f0801ec13bc007b04ed001ec2114007b032b001ec0c1c007b0057001ec17a4007b019d001ec02cc007b0953001ec00f40a91005785cd8015e015e0057805c8015e15e2005782a58015e007a09528022c186c008b00af02ff4004600060011827780046051e001180ba8004602d6001180b4800460052) (ReplayFast.packedGroup 2 0x15e12e6005784ba8015e12ee005781d08015e074a005783f48015e0026005780ba8015e0006005780088015e12e2005780a38015e007a005782778015e051e005780148015e0002005783f58015e0746005783eb8015e0fa20057802b801f600fa0099800d802660636009981658026612620099804c8026e0136))))
def a15 : List (Nat × Nat) := [(1,0x7102820f305e80c005a020), (2,0x1c408803cc17a0a004c810006002d), (8,0x7102820f305e810006002d), (12,0x1c00de06002f813e09c04d026012c020), (28,0x38813602f815c082026), (30,0x25c0f306f02f816e09f04e026808203e01d80c005a021), (34,0x3f81e609c04c01f8082021), (42,0x35785801e60c005f027c13809a04c025810007d03081600ac020), (43,0x7102820f305e80c005a018), (44,0xf305f02e016e09f04e026010207d02080dc06001c), (72,0x11804c01600ae03801b8080032014), (77,0x1e60e004e0240082021)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9770028c1f5c00a3082b0028c25cc00a308790028c206c00a3065f0028c26dc00a309510028c255c00a309bf0028c259400a309690028c2b7400a307e90028c183c00a303630028c25ac00a309670028c270400a300290028c004c00a304ed0028c25d400a303a30028c0e9400a303a10028c2b3c00a309710028c13fc00a3001b0028c17cc00a3073d0028c1c4c00a300b10028c1b1400a30051002ec017400bf06c7002fc07e400bf0151002fc030c00bf005f0037c1b3400df0445050c4017e01be005f827d8017e0e42005f80968017e00de005f84248017e021a005f84e78017e020e005f83c182bf200bb04ed002ec205c00bb0813002ec146c00bb01fd002ec015c00bb06a3002ec0b8c00bb0855002ec0cac00bb0393002ec110c00bb0445002ec22e406f10057827a8015e01860a6c8028c1f5400a309770028c1f5c00a3082b0028c25cc00a308790028c1fa400a3060f0028c25d400a303a10028c0e9400a300130028c006c00a305f30028c02c400a306c50028c004400a304ef0028c00a400a304ed0028c000400a306890028c014400af06c7002bc015c00bb0387002ec1a8c00bb0059002ec1b3400bb0445002ec2e0400bb032b002ec0b940879005984ba8016612e2005980a88016605320a7e802bc1f5400af0977002bc1f5c00af082b002bc25cc00af0879002bc000400af0975002bc0e8400af03a5002bc004c00af001b002bc014400af06c7002bc1a2400af006d002bc1fa400af060f002bc17cc00af00b1002bc1b1400af0713002bc25c400af073d002bc004400af04ef002bc00a400af04ed002bc142400af07d1002bc20c400af082d002bc202400af081b002bc015c00b30433002cc03ac00b30059002ec137400bb0355002ec0af400bb039d002ec2c3400bb0839002ec139400bb032b002ec24ec00bb005f002ec143c00bb0445002ec1a8c00bb0285002ec1b3400bb0151002ec09341205005983ea8016612ee005983eb801661056005984b98016610f2005980008016612ea005981d080166074a0059800980166003600598028801660d8e00598344801660fd200598307801660be600598058801660d8a005980088016609de005980148016609da005984b8801660fa20059847680166122e005982798016607260059835180166065a005981978016602a20059806f801660a1e005982228016609c200598084801660d9a0059814580166049a0902802bc2e7400af0029002bc1f5400af0977002bc1f5c00af082b002bc25cc00af0879002bc000400af0975002bc0e8400af03a5002bc004c00af001b002bc014400af06c7002bc081c00af0689002bc25c400af05f3002bc1cf400af081b002bc197c00af09b7002bc254400af0957002bc26fc00af0965002bc25a400af07e9002bc183c00af0509002bc1fac00af04ff002bc1f4400af0801002bc1ff400af06c9002bc10b400af0781002bc0aa400af02c3002bc01ec00af0359002bc1454046900518344801460a12005183ea801460fa200518400801460ffa005181c680146019a005182168014608ea0051816180d62002307d50008c25dc002307d70008c20ac002309730008c21e4002307e90008c183c002300130008c0004002305090008c25d4002303a30008c0e94002303a10008c25c4002307d10008c2004002307fd0008c13f4002300570008c15ac002301150008c06dc0023001b0008c1a24002300cd0008c10b4002304750008c0b0c06b1000380098000e0002000382848000e12ee000383f48000e12ea000381d18000e074a000381d08000e0faa000383eb8000e1056000384b98000e10f2000384b88000e0fa2000384008000e0ffa000380018004609fa00118008801460c1e005180288016600ae005982b580166022a005980db8016600360059834480166019a005982168016608ea0059816180d6200af011f002bc044c00af00ad002bc1a2400af06a3002bc27f40be5005181b18014612d6005184b3801460faa005184bb801460fae005184158014612e60051843c801460022005184e08014612b2005184a9801460fd200518307801460006005180b580146002600518000801460a12005184ba801460742005184b8801460fa20051841880146105a005180288015e0ad60057808f8015e0226005783448015e0d46005784fe8015e0696005782f98015e073a0057839e8015e09ca02128028c004400a300030028c13f400a300290028c004c00a300010028c142400a309770028c25d400a303a30028c0e9400a303a10028c1f5400a307d70028c20ac00a309730028c21e400a309710028c138c00a3001b0028c045400a301b70028c17cc00a300cd0028c1b2400a307810028c072c00b9001180018004609fa001180b580046005200118009800460002001182848004612ee001183f48004612ea001181d180046074a001181d080046159e001184b98004612e2001183ea800460fa200118400800460ffa0011839c8004602460011808e8004602220011802480046022a0011801e8004600a20011800d800460022005783898015e11e2005780308015e09ba005782728015e00ae005983438016606b20059823a8016608e6042c802bc13b400af0805002bc200400af02e3002bc23e400af0855002bc0ca400af037b002bc124406dd005181d0801460fa20051841880146105a005180288015e0ac2005782b28015e09ca005781a580e72007b00af001ec0044007b0549001ec026c007b03070039400460036001182f880046024205ee8001c2e6c0007028f0001c05d4000700290001c004c000704ed0001c25dc000707e90001c25d4000703a30001c0e94000703a10001c25cc000709710001c1f44000700030008c0044007b0147001ec00f400af050f002bc015c00b304e7002cc02bc00b300b9002cc02f400b30af1002cc016400fb054b003ec184c00fb0953003ec110c00fb0445003ec085400fb0611003ec011400fb0393003ec0c9c00fb0945003ec146400fb0211003ec0de40c19) (ReplayFast.packedGroup 3 0x9690008c2b74002308170008c204c0023080f0008c1b24002307810008c089c002302970008c08dc002302930008c09140023027d0008c0a0c002302810008c2d7c002302670008c0b74002302050008c08240023076d0008c261c00230aa104d0400160faa000584bb800160fae000584158001612e60005843c800160fd200058307800160052000580098001609da000580008001612ea000581d2800160742000584b88001609de000580088001600a2000582b580016015a0005805a800160be60005836280016060e000580028017e084e005f82148017e065a005f811d8017e1262005f83648017e088a005f839f8017e0d9a005d814b8282200a30b9d0028c004400a304ef0028c1f5400a3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1582948005605360015814c80056095e00158437800560d8a00158363800560a2a0015823980056126200158214800560d12001582f9800560e420015838980056002a005180c58014601b20051806780146023e01b68008c2e740023024d0008c0554002305270008c206c0023065f0008c26dc002309510008c255c002309bf0008c25940023) (ReplayFast.packedGroup 0 0x560a4200158416800561056))))
def a16 : List (Nat × Nat) := [(1,0x1c40a083cc17a02d), (2,0x3880f305e810005a021), (8,0x3f01f00f306001fc0fa05802000f007603801b80c805a01d), (10,0x1f20f306c830017c0b805b82a813408103f81f408003801b80b404001d), (30,0x7983c41b20be05e82dc1600aa04f827013407d02080ec06e02e014008403a010), (43,0x7d03881a007603801b80bc05a029), (44,0x7100fe07d03880c005e02d), (46,0xbc03e00fe07d03c8124070037)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb80018002e0052000b80098002e0002000b84bb8002e0fd2000b81d28002e0742000b83ea8002e0fae000b84158002e12e6000b843c8002e09fe000b83e88002e105a000b82948002e0566000b81588002e053a000b82578002e001600118239800460022001583468005615ee0015808e8005600360015804d80592002304290008c008c002300450008c1a540023011d00b24002e0dd6000b801181b7a000b00290002c0004000b07d50002c25dc000b07d70002c20ac000b09730002c21e4000b09710002c1f44000b00050005c1cf40017073b0005c1cfc001705f30005c1a24001706c90005c10a4001706c50005c0044001705290005c0abc00170b57036340016000a000b83ea8002e12ee000b83eb8002e1056000b84b98002e10f2000b83f48002e0c1e000b80148002e0026000b80008002e0a12000b83f58002e12ea000b81d28002e0742000b827f8002e1002000b83fe8002e00160015836680056002a00518364801460f02005180288015600aa005f83638017e1432005f82878017e088a005f83628017e085e005f80e08017e006a005f800d8017e03d6005f813c8017e0ad6005f81328017e003a005f809f8020a00ab0b9d002ac1f5400ab0977002ac1f5c00ab082b002ac25cc00ab0879002ac25d400ab03a1002ac00a400ab0015002ac1b2400ab0051002ac1e0400ab000b002ac1b3400ab0005002ac206c00ab065f002ac26dc00ab0951002ac255c00ab09bf002ac259400ab0969002ac0d8c00ab096b002ac259c00ab09c1002ac256400ab0953002ac1fa400ab060f002ac004c00ab0001002ac142400ab07eb002ac0e9400ab0971002ac13e400ab04ff002ac081c00ab0055002fc017c00cf001b0033c15ac00cf001d0033c049c00cf00670037c08ac00df02dd0037c097c00df026b0037c09c400df00830037c04ec01ed006781038019e0f020067827c8019e046e006785288019e047e006781218019e027e0067809e8291a00bf04ed002fc142400bf082f002fc20b400bf0801002fc1ff400bf042f002fc084c00bf0445002fc139400bf04bf002fc117c0659005583c080156047a005581348015603f60055816e82ada00a302a90028c072c0d8d001583ea8005612ee001583eb800561056001584b98005610f200158005800560d9a00158002800560fd20015830780056005200158009800560002001582848005612ea001581d2800560742001583e880056105e00158416800560a4200158011800560d8a0015800a8014603820051829480146055e0051825f8014610de0051857b801460d8e005182878014612620051800d8014616ae005182b5801460d120051800e80146023e08ba8011c20bc0047082d0011c10cc00470445025f40056173a00158290800560faa001584bb800560fae001584158005612e60015843c8005600160015836680056000a0015840d800560cbe001584db8005612a2001584ab80056137e001584b28005612d2001582e2800561012001581b18005612d6001584b3800561382001584ac8005612a6001584dc800561296001584c6800560fd2001583078005600520015800980056000200158284800560fd6001584ba80056074a001581d08005612e20015827f800560fa20015836280056038200158008800560be60015857b800560e2600158262800560d8e0015810380056002a0023803f8008e1132002380428008e0046005180e480146027e005180268014604c6005181348084a002b0713000ac0224002b01eb000ac084c002b0091000ac139400a9001183ea8004612ee001183eb800461056001184b98004610f2001183f4800460c1e00118014800460d8a001180e080046000a0011800980046000200118284800460fd6001184ba80046074a001181d08004609fe0011800d800460856001182b58004612620011800e80046032e0011842d8004603c20011839b8004603d60011844780046027e00828005c0014001707d50005c25dc001707d70005c20ac001709730005c21e4001707e90005c183c001700290005c004c001700010005c1424001707eb0005c25d4001703a30005c0e94001703a10005c2b3c001709710005c13fc001707d10005c0934001700110005c00540017000b0028c1b1400a301c10028c014400bf001b002fc10ac00bf056b002fc24c400bf001d002fc065c00bf088f002fc1cdc10b5005185ce801460c1e00518362801460382005181268014610360051832f80146136e005184a88014612ae005184df8014612ca005184b48014606c6005184b58014612ce005184e08014612b2005184a98014615d200518402801461002005183fe801460be6005183898014600a2005f81098017e0112005f80f48017e04d2005f84518017e006a005f803a8017e1336005f80e6826ba00a301550028c139400a301330028c006400a3050f05754002e173a000b82908002e1036000b832f8002e136e000b84a88002e12ae000b84df8002e12ca000b84b48002e15ba000b82e28002e1012000b81b18002e12d6000b84b38002e1382000b84ac8002e12a6000b84dc8002e1296000b84c68002e0c1e000b82848002e0fa2000b82148002e084a000b82198002e0be6000b84988002e0e26000b80288002e0426000b80c58002e00b6000b80488002e009a000b85ab8002e0016005f816e8017e0d8e005f80e48017e00ce0b408028c2e7400a3060f0028c1c4c00a3024d0028c055400a305270028c206c00a3065f0028c26dc00a309510028c255c00a309bf0028c259400a309690028c2b7400a304ff0028c1f4400a30ae90028c20c400a3082d0028c201400a308010028c204c00a307fd0028c022400a301370028c09a400a302850028c228c00a300750028c266c00a309af0028c08bc00a3004f0028c0a0c00a302810028c250c00a301350028c146400a301a50028c143c00a306c30028c13cc00a306c70028c104400a3039d0028c2d5c00a3030b0028c1a2400a308fb0028c030c00a303ff0028c0bbc0d45) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6bb0001c185c000704bf0001c2b44000705190001c143c000704450001c037c000700310001c18f400070b8f0001c01940007010b004740006105e000184168000612ea000184bb8000607420001800980006005200018002800060002000382948000e0566000381568000e053a000380058000e0dc2000383778000e088a04be8000c25c4000309750000c0014000301470000c1ce4000300030000c00a4000300130000c0004002309770008c1fa4002303a30008c0e94002303a10008c1f54002307d70008c20ac002309730008c21e400230a150008c2b2400230b6f0008c13f40023011d0008c0444002300490008c00f40229000b82908002e12e2000b84ba8002e000a000b80a38002e0e72) (ReplayFast.packedGroup 2 0x705290001c00040007082f0001c20b4000708050001c2004000707fd0001c0acc000702b10001c0ab40007029d0001c1b84000706e70001c1bbc0007092b0001c1b640007097d0001c2c8c0007015d0001c1f94000707ed0001c0f1c000701590001c241c00070b190001c15c40007))))
def a17 : List (Nat × Nat) := [(0,0xe203cc17a02d), (1,0x3e01e60bd04081f408202d)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1490003c243c000f09350003c1aac000f06f10003c25bc000f067d0003c1794000f05ff0003c1acc000f04e50003c0c2c000f07f30003c1bd4000f03990003c186c000f0b270003c13cc000f034b0003c1c4c000f0add0003c1a54000f09690003c1c84000f0ab50003c2594000f095f0003c2564000f09530003c26e4000f094b0003c2634000f001f0003c24c4000f03cf0003c2524000f00070027c018c009f00d9006a4007e1266001f806c82802002f0001000bc25e4002f0003000bc00c4002f09ef000bc002c002f004d000bc1f44002f003d000bc13fc002f0165000bc007c002d004d8221801360a22004d8294801360a5a004d819d801360092004d800280136121e004d815a801360de2004d8375801360822004d82328013608c6004d821b80136084e004d83698013616ea09308024c1444009305290024c0a94009302a10024c1b9c009306ed0024c1044009304650024c118c009304370024c109c009306d10024c2dd41261001785ce8005e02f2001780b58005e02da001783e88005e00160017801e8005e0002001780018005e0062001782948005e0a5a001782958005e09fe001784028005e1002001783fe8005e1036001780288005e0542001780248005e0dda001782f08005e0cf2001784c08005e0bf6001783588005e009a001780278005e0fe6001784db8005e0dea001783948005e0c2e001784a88005e164e001784568005e0336001783898005e12ae001784cc8005e12ba001784d58005e12c6001783798005e132a001783b08005e0ec6001783af8005e02f6001780c38005e00fe001784e48005e11e2001784eb8005e003a001783908005e09ba00168028c05ac00a300010028c14b400a3052b0028c13fc00a308090028c206c00a3090f0028c1bc400a3096f0028c19f400a305e50028c17fc00a306b30028c1fcc00a306f50028c186c00a30b270028c066c00a307130028c2b7400a309690028c259400a3095f0028c256400a309530028c26e400a3094b0028c263400a30051002ac24c400ab017f002ac24cc00ab004d00e44014615c6005184a88014612ae005184ae8014612c6005184b7801460dea005185938014615ba005182ff801460c36005183898014616620051833e8014602d6005180b6801460a5a005182958014609fe005183e880146100a0051828e8014610fe005181e78014613220051855d80146030a005180348014613320051810782caa003f016b000fc05b4003f0443000fc1444003f07d1000fc00f4003f0529000fc14ac003f04ff000fc20c4003f082d000fc27cc003f08ef000fc0e5c003f04e5000fc0124003f0005000fc243c003f02b5000fc1bc4003f096f000fc2b8c003f06eb000fc17fc003f07f3000fc1bd4003f0951000fc1044003f061b000fc2c9c003f0957000fc1c4c003f0add000fc2574003f0061000fc24cc003f0963000fc1424003f0931000fc118c003f0469000fc21fc003f033d000fc1434003f0991000fc15d4003f001f003f40126173a004980b58012602da00498221801260a22004982948012609fe0049840d80126054a00498150801260dce00498376801260cf2004984c0801260bf600498208801260fe6004984db801260dea0049830b8012612a200498593801260e26004984ab8012615ba00498030801261266004984ae801260a12004984988012612c6004982318012608d20049843f80126067a00498286801261322004982b880126003e007e801ec1ce4007b0939001ec283c14090029806f800a609f60029827c800a602e6002980ba800a6033600298525800a610b200298082800a60e0e01c88005c0004001700030005c00c40017000b0014400c60a520031801b800c612fa00318018800f60542003d8376800f60fd606ba8018c243c0061003783f2800de0fde06bc8018c1bc4006307eb035f400a60a5200298011800a614f60029815b80012004702a10011c0a9c0dc1000b85ce8002e0006000b82948002e0002000b82968002e09fe000b83e88002e1062000b84168002e100a000b84008002e1012000b83fe8002e1036000b80058008e0a4e002380a68008e054a002381508008e16da002383738008e0dda002382f08008e0cf2002384c08008e0c7a002382088008e0fde002383f98008e136e0023837a8008e12f20023830b8008e12a2002385938008e03b20023804f8008e00ca0023856e8008e12d2002384b28008e12be002384ac8008e12a6002384dc8008e1296002384c68008e00360023800a8008e0e720023849c8008e0e82002381cc8008e1666002381a58008e15a20023806f8296a00370969000dc25940037095f000dc255c0037095d000dc258c00370111000dc004c0037049304e24002e0006000b82948002e0002000b82968002e09fe000b84048002e0ffa000b840d8002e000a000b83a18002e056a000b80058006e16da001b83788006e0c82001b84b78006e0dd6001b85718006e0cfa001b82f28006e1662001b82088006e0fde001b83f98006e0dea001b84a88006e12f2001b830d8006e164e001b84ab8006e165a001b856e8006e12ba001b84b48006e12c6001b84b28006e0de6001b84af8006e132a001b84ac8006e165e001b84a98006e1372001b84a58006e131a001b800a8006e0222001b80098006e092609c4800ac0194002b014b000ac0594002b016d000ac05bc002b019b000ac2a9c002b0b17000ac00dc0391001384b48004e12ca001384af8004e12b20013827e8004e023a001382508004e1082001385998004e13220013823a8004e16ea09308008c048c0023002f0008c05940023016f00474002e0a52000b80008002e09f2000b827f8002e105e000b84168002e121e000b825f8002e12fa000b85c28002e0a1e000b85918002e02ba000b83f68002e0fde000b80ad8002e02b2000b82b98002e0c32000b83748002e0db6000b800e8002e005e000b80328002e0342000b80478002e0d52000b806f82902000b06ed0002c1bbc000b07ef0002c243c12f9) (ReplayFast.packedGroup 3 0x3d8150800f6121e06f08018c002c006304430018c1444006300030018c14a40063012f0018c048c006301110018c00c4007b02a1001ec243c007b0575001ec1aac007b06f1001ec1bac007b0421001ec0cf4007b092d001ec12d408c900318221800c60a2200318402800c61002003183fe800c60dda00318373800c60ae200318568800c608220031819e800c6125a0031825a81192002f0529000bc005c006302a10018c1bb4006305fb0018c1fcc006300af030b4005e121e001783788005e0fe600448003c0004000f00030003c002c000f004d0003c1f44000f003d0003c00c4000f05290003c14b4000f052b0003c20c4000f082d0003c2024000f081b0003c005c000f01570003c051c000f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x58003800160046000580028002e056e000b83718002e0dca000b83f78002e121e097c8003c002c000f00030003c14a4000f00010003c20bc000f082d0003c001c002f097d000bc1fbc002f06ed000bc0a84002f06f1000bc1114097d000780058001e0006000782948001e0002000780268001e002e000780188001e000e003d83f7800f60dda) (ReplayFast.packedGroup 0 0x16000600058294800160002))))
def a18 : List (Nat × Nat) := [(2,0x3e01e60be05e820408202d), (8,0xc004f017809e04101f00f007002d010007c034011), (9,0xd5c68508003f41e60f1077034019e0c5038010406202d), (10,0xaa80c004f017809e04101e00ec070030016808003e01d), (13,0x6ae2fb84001fa0f3078834019e0c5038010406202d), (15,0x54026009203801800a404c024010006402c014), (17,0x1f00f307002040fe041), (20,0x155028206e01f00f007603001780b404001d), (27,0xf306082f40f803a), (36,0x7c03cc1c20de067831414009904081fc0f8041)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5010005c0f1c0017097d0005c25e40017000b0008c1444002300110009c1fac002707f30009c005c002705e10009c19e4002709810009c1aec002706170009c1bd400270b270009c2b74002709690009c25940027095f0009c2564002709530009c26e40027094b0009c26340027001b0009c1b9c002701250009c0a94002706ef0009c1104002704c10009c1464002704950009c0fcc002703fb0009c2b44002700df0009c00a4002700130012c1cbc004b09390012c0f04004b063d0012c0194004b0a5d0012c00941499002984c0800a60dea00298593800a615ba002984b4800a612ca002984af800a612b2002984a9800a60a22002983fe800a6101e00298277800a6016600298057800a608ca002982b8800a6033a0029821b800a6124a002985ad81fda00370b9d000dc13fc00370001000dc14ac0037052d000dc000c00370005000dc0f1c0037097d000dc25e40037000b000dc0044003707eb000dc1fcc00370017000dc2604003706f5000dc2c9c00370add000dc25a400370965000dc257c00370959000dc254c0037081b000dc19e4003709b7000dc254400370617000dc1aec00370501000dc14a40037051b000dc24ac00370411000dc00f4003706ef000dc006c005306d10014c0614005300290016c0134005b002d001dc13bc007700af001dc01240339002d830b800b6004a002d82f0800b61012002d840d800b60cf2002d84c0800b60dea002d8593800b615ba002d84b4800b612ca002d84af800b612b2002d84a9800b61372002d84a5800b6131a002d80b2800b602da002d80b4800b60336002d801d800b60392002d82b8800b60312002d80168010a009b05290026c0044009b003d0026c1b44009b0b750026c24c4009b092b0026c1bbc009b04110026c1fac009b05110026c0f1c009b05010026c2814009b07410026c0124009b04270026c1a44009b033b0026c11a4009b04750026c0f0c009b04b50459400a6173a00298001800a6000200298002800a6078e002984be800a6001600298008800a60fe60029827f800a60a5600298296800a612f2002983f5800a6002e0029830b800a60a520029801e800a60da200298012800a60a36002984c0800a60dea00298593800a615ba0029840d800a60cf2002984db800a612a200298208800a6003600298495800a60bc200298404800a612d2002984b2800a612be002984ac800a612a6002984dc800a61296002984c6800a60d7600298280800a60fa200298418800a6105a00298287800a60886002981e1800a60c7a002981e2800a606a60029804f800a611de002981ca800a6002a00298272800a60e5e086a800bc1404002f0529000bc2024002f081b000bc0a84002f0743000bc0ad4002f00170014c25bc00530ae30014c19f4005305e50014c1afc005306eb0014c186c005306f50014c2544005304110014c2c9c00530add0014c25a40053001b0014c25940053095f0014c2564005309530014c26e40053094b0014c2634005300290026c0594009b016d0026c05a4009b019b0026c00f4009b06d30026c0614009b00250026c0724009b004d0027c00ec009f050f0027c110c009f00150320401360aea004d80168013603120042801ec20bc007b082b001ec10dc007b0481025d400ee1736003b8288800ee16ea003b8012800ee1262003b8018800ee1346003b8389800ee1576003b803f800ee00ca003b8286800ee1616003b819e811920063034305ad400a612de0029837a800a6164e0029856e800a612d2002984b2800a612be002984ac800a612a60029830d800a60a22002983fe800a6101e00298277800a6013e00298022800a6016600298585800a60aea00298221800a605ca00298492800a608ca002985ad800a6086e07f6800bc1444002f0501000bc13e4002f082f000bc20b4002f0809000bc1ff4002f080f000bc206c002f0441000bc24ac002f0383000bc1304002f0615000bc2ebc002f0677000bc177c002f06b9000bc1a9c002f0b03000bc1464002f03f3000bc0fec002f0add000bc25a4002f0965000bc257c002f0959000bc254c002f09b9000bc252c002f098d000bc004c002f04ef000bc02cc002f00af000bc1194002f0463000bc15bc002f019d000bc10dc002f0427000bc24940fed0013801480592002305290008c1bb4002302a10008c0ad4002306f10008c24ac0dd1000b80018002e00160011837680046056e06e28005c2e74001700230005c0004001700050005c0f1c001709790005c25f4001705010005c14a40017052d0005c14ac001704ff0005c20bc0017082d0005c2014001708010005c2024001707fd0005c206c001707eb0005c1fcc001700070005c1784001706790005c1b84001709810005c1bbc001706bb0005c185c001709b70005c0304001702b90005c1bd4001709510005c1b9c00170b270005c255c0017048f0005c2b740017095d0005c1304001709690005c258c0017050f0005c0cc4001703f10005c2594001700130005c18f40017095f0005c0194001709590005c254c001709b90005c252c0017098d0005c00540017072b0005c24e4001703bf0005c2b44001700df0005c00ec001701410005c050c011d000782808001e0a52000784178001e105a000783fe8001e101e000783a18001e056a0007815b8001e0dbe000783728001e0d6e000783098001e091e000782608001e0a1e000781988001e07e2000781fc8001e0c720007804f8001e00ca000780088001e0ada000780038002e09fa000b808e8002e0942000b84208002e146a000b83468002e0f3e000b823a81fda000f06390003c1404000f009f0003c0194000f00110003c15b4000f05d90003c19c4000f0ae90003c26cc000f08010003c2024000f07fd0003c206c000f01650003c0054000f016f0003c2634000f0b170003c2284000f094b0003c00ec000f09b90003c1a94000f09530003c0efc000f092d0003c2564000f06af0003c1204000f095f0003c014c000f06cf0003c2594000f01810003c26bc12d1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4d80a380136159e004d811680136154202828024c2e740093081b0024c26dc009306f900fb4010e12ea004384b88010e028e004383b28010e045e0874801dc0f24007707e5001dc25ec12ed002d827d80dea005308310014c20bc00530af901d44009609de0025820a8009608220344800dc20bc0037082d000dc149c09790017827d80de2002704df016c40046102e00118402800460f6209e68005c14b40017052b0005c06040017017b0005c1b440017087f0498400160fae000583e880016084e0005816280c52000700010001c14b40007052b0001c13e4000704ff0001c20bc0007082d0001c2014000708010001c20240007051d0001c1ff40007081b0001c14a4000700030002c00140017) (ReplayFast.packedGroup 2 0xbf04e3002fc0e2400bf04fb002fc13d400bf035b002fc127400bf0499002fc0c0400bf07ab01be401560fba005583e380156057a09168029c14ac00a709790029c23bc12f90051838d801460e3e00f88027c0824009f078301334013612e2004d839c8013612ea))))
def a19 : List (Nat × Nat) := [(1,0x1f00f305e820408202d), (2,0x3841920bd0548280132018), (3,0xfd079838019e0c506002fc17409c04081f80f204f022810407802d), (5,0x1c507c03cc0f0055), (8,0x79833019609b), (9,0x19809c0480234114084), (11,0x1dc0be05782a814c08e), (13,0xff07983b81bc0be), (18,0x3c41a20cf0600284138098), (20,0x7141e60c105f02f017609a), (22,0x1dc0be05802bc15408e), (24,0x2000e106f0324132091), (29,0x6082f414204e), (30,0x4001fa0f3078838419a07c), (33,0xe205f81fc07f03e81640ae041), (36,0x17381e6004), (38,0x38817e09b03f810007f03d019c082016), (39,0xbe03f010007d03d019407802d), (40,0x4b015806c01e00c005a023), (41,0xe2830016e037), (42,0xb705782a4122085), (47,0x1e20ed05c02bc1520a60488238116088)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb5814a802d604e200b584a1802d60a7a00b582d8802d60b1e00b5800e803d2015f02670057c098c015f07810057c1654015f01c102ed4016e0bba005b82cc8016e0b06005b82f38016e0e7a005b83898016e0f02005b80d78016e1396005a804cc0e24013307dd004cc13d40133034b004cc0d7c013307c5004cc13c4013307d5004cc220c013304fb004cc0dfc013304f7004cc13b4013307b7004cc1eec0133039b004cc201c01330803004cc1ee4013304dd004cc146c01330517004cc25f401330975004cc0e9c013300990057c1494015f04810057c122c015f04b90057c1284015f050d0057c141c015f00ad0057c108c015f036f0057c0b14015f032d0057c13bc015f00af0058c02c4016b08bd005ac22bc0b9500b18058802d60b8e00b582e1802d60a7200b582bd802d60b7e00b582d6802d6035e00b58010802d60e8e00b580f0802d603da00f48058c1d1401630a150058c05cc016301ef0058c02c4016b00f9005ac048c016b0547005ac14fc016b01cf0431402c60b6600b182dc802c6039e08628057c25f4015f09750057c14f4015f05cf0057c1754015f05d70057c16c4015f05c10057c0084015f07430057c0554015f074d0057c048c116100ad83db802b60f7200ad822d802b6089a0844804cc0e24013307dd004cc13d40133034b004cc0d7c013307c5004cc13c4013307d5004cc13ec0133037f004cc13dc013307b7004cc1eec0133039d004cc147c0133039b004cc1ee401330089004cc146c01330517004cc1224013303ef004cc128401330529004cc1354013300a1004cc22fc013300990056c1174015b044f042240286066a0a7c804cc14140133097d004cc25d4013307ff004cc1374013303ed004cc14bc013307f5004cc0b140133008f004cc0264014307490050c0284015b053d0056c16c4015b05c10056c02cc015b09270056c05cc142900a184ba80286014200ad8051802b6015e00ad8126802b60b7200ad82c1802b60a8e00ad8091802b6015a00b1800e800fa015f05b70057c1604015f05450057c048c015f00ad0057c0074007d00a382e58028e049a08d28050c25d4014307490050c2b3c014300a10051c171c014705cb0051c15ec014708d30051c1cfc014707810051c0554014709430051c1c4c139900a184ba80286014200a382dc8028e0b0600a382a38028e024600a380568028e003a003e8050c051c014307390050c1d24014309430050c0a3c014309f90050c2dbc014300af02984026612fa009984ba802660b32009982cb802660b1e009982c3802660a66009982c58026602aa009983a880266049a0099809180266150e09428047c1ed4011f07b90047c13ac06410089827a80226103e0089841180d7a00ff0389003fc13d400ff048d003fc126400ff081d003fc208c06bd006781a58019e07120067827d8019e0fba0067827a8019e00ce007f8175801fe05d2007f83d6801fe00e6007f803d801fe06fe007f8246801fe0932007f8413801fe06be007f83e48207200f703af003dc0ed400f7097d04bb401ce0342007381df82db200cf04dd0033c0d2c00cf03890033c13ec00cf07dd0033c13d400cf00610033c25dc00cf052d0033c208400cf006f0033c01cc00cf007b0033c1f5400cf07d70033c13fc00cf035f0033c11c400cf03d90033c126400cf049b0033c207400cf02c70033c234400cf037d0033c019c00ff03af003fc1ebc00ff07ab003fc120400ff03e7003fc014c00ff03ad003fc240400ff04eb003fc0c440649007b83ee801ee0696007b8039801ee0712007b8037801ee00c2007b84bb801ee0a5a007b8410801ee0a56007b83c8801ee09ba007b827d801ee0a36007b828b801ee00d2007b8244801ee07de007b843f801ee07a2007b81f0801ee07ce007b81f4801ee058e007b803d801fe11a2007f81be801fe075e007f81df801fe0f5e007f84bc801fe12fa007f803f8022611ca008982898022608e200898250802260a520089804180226010a008981fb8022608da0089825480226094a0089840580226087e04d48042c1014010b03d30042c202c010b050b021a4020e0a4604b2803fc25dc00ff0389003fc0d2c00ff08d1003fc0ebc00ff0053003fc25f400ff04fb003fc0df400ff04f7003fc0efc00ff03bd003fc140400ff087f003fc1f7400ff051b003fc204c00ff0801003fc240400ff08fb003fc139400ff030f003fc0c4400ff0313003fc101400ff0a43003fc0a7c00ff093f003fc27c400ff050f003fc28a400ff04f1003fc2c7c00ff04a1003fc14a400ff007f0041c18dc010706c90041c1b340107060f0041c1ad4010706cb0041c1e04010700650041c093414d5007f858f801fe00fa007f803f8020e0a9e008385a48020e0a96008382ba8020e0ad2008383c08020e00ca00838126829aa00ff0977003fc25f400ff0979003fc020c00ff0123003fc01fc010b00f90042c0074010b01730042c185c010b074300b14020e0d2e008383508020e0c16008383188020e049a008380328020e01660a38803fc048c00ff00f5003fc05cc00ff08a9003fc058c00ff07430204401f60c32007d834f801f60d7a007d82b9801f60c7e007d800e801f60246007d80598293a00f7048d003dc124400f70493003dc207400f70b6d003dc25fc00f7097d003dc0ecc1445007381c4801ce09f60073827a801ce0f8a007381b2801ce06be0073824c80df200df04fb0037c209c00df082901be401a612ee00698296801a60696006981c4801a60a4a0069823f801a608f200698240801a6091600698033801a6103a00698246801a600d2006f8238801be11a2006f83fb801be1106006f81df801be0ff6006f8406801be0972006f8291812c200d3051b0034c11bc00d303d702504019e0a5a006781a58019e0712006783ee8019e0a36006783fe8019e105a006784188019e0fee0067823a8019e07ae006782508019e0922006782498019e16da006784bf8019e12fa006781d88019e111603988030c13ec00c303b50030c0da40701) (ReplayFast.packedGroup 3 0xb98140802e611c600b9805b802e603a600b9803281642016f05a5005bc167c016f073f002e402660712009981a580266016a0099817780262016b04fb005ac209c016b082901bf402660f6e009981a5802660f76009983ee80266073a0099828f8026607360099840480266100e0099826e802660712009980448026609f60099827a802660a2e009984f48026600fe009981bf8026609ee0099840e8026608e20099825380266094a009981af802660faa00998278802660f8a0099843980266013200b58445802d615a600b58449802d614ea00b581e5802d612ea00b58567802d609de00b5819c802d6066600b58294802d6099a00b5846a802d60e9600b5802d802d602aa00b58126802d6015e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x893005cc0f2c01730975005cc14a4017304cd005cc127c01730489005cc2354017308cb005cc1d2c017303e1005cc0f94017303e3005cc23340173008f005cc02e4017b05dd005ec1664017b05e7005ec1734017b01c1005ec1cfc017b0781005ec2adc017b027d0503402e60e9600b980aa802e6049a00b98057802e6052a00b9813a802e604fa) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x7c5005cc1f54017304fb005cc0dfc017304f7005cc02d4017307b7005cc1eec0173039d005cc147c0173039b005cc022401730517005cc22240173088b005cc2b4c0173) (ReplayFast.packedGroup 0 0x5cc0e24017307dd005cc13d40173034b005cc0d7c0173))))))
def a20 : List (Nat × Nat) := [(45,0x1fc0f8070027013009303f01f40780370190090040008), (48,0x2ec16e0b0057829811c08b), (51,0x3c41da0b705782a4144090045822410c084), (52,0x7e83c41da0bc05d02dc15e0a90510238112084), (55,0x1da0eb05802bc14c08e), (57,0x1e60f106702dc15e09e), (61,0x6702fc16e0af), (62,0xfc07982e815809e04e02400f806c02f010407c016), (63,0x1e40f107783b41d40b805782a414c0a2), (65,0x1fc0fc07d83c81d40ba), (66,0xfa07903b81ce0de06e03501a00cf065026812408e), (68,0x1da0e505c02c01520a6), (71,0xdc05e027412608c), (76,0x1e20ed05f02dc15e0a9051027c1260900478228112084), (80,0x1c20cd05e027c13a093), (81,0x7f03f01e20c004981ec08003b), (86,0x1c20dd06882f813e093), (87,0x5f01f80f8070027012608003e81e80d803c), (88,0x1fc0f807003301800bb056026012609003601700a004f01d80a8048020), (90,0x1da0eb05f02c015e0a6), (91,0x17807c032013c09303f81f406e01e), (92,0x7f03e01e20ee07683a019e0c606082f816e0af0548278126089)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1230067c029c019f07810067c1d0c019f00410067c08ec140d006783a88019e049a0067843a8019e051e0067814a8019e04ce006783988019e0f02006780b18019e0ab6006780918191a00c709770031c25e400c706210031c153400c7061f0031c18bc00c7062d0031c187400c7062b0031c1d0c00c707510031c048c00c7024d0031c058c00c7028f04a1400860696002183ee8008600ce0021841c800860f6e002183dd800860042006384bb8018e0196006380298018e00c600cf81de80e6a01970ad30065c0ebc0735006384bb8018e0fba006381c48018e0696006384048018e0132006383dd8018e0f6e0063827d8018e12fa006380298018e0926006381cd8018e0a02006381df8018e00c600cb82708032e00de00cb843980df2004300670010c20e4004308090010c0d2c004303890010c1f74004303b50010c02d4004300210065c01fc11f9006383ee8018e0712006381a58018e10120063804c8018e0ffe006380448018e12ee006382968018e12fa006382498018e00c600cb82058032e081e07f6804cc0224013304f5004cc11f4013307c5004cc20740133047101af4018e0f6e006383dd8018e0696006383ee8018e12ee006380298018e072a0063828f8018e12f2006382968018e1006006381c48018e09ea0063828d8018e0a2e0063803180266013200cb84f28032e08e200cb81af8032e094200cb82788032e0a5200cb82458032e019600cf82cc8033e0b1200cf82cb8033e0b2a00cf82c58033e0b0a00cf81268033e03b200cf83a28033e0f0200cf843a8033e052a02668065c032c016700b30067c027c019f009d029c402ce0a6a00b3805981672019709770065c25e4019700cb0067c033c01a700d3006ac029401ab0535006ac167401ab00b902cd4034e0b9200d382db8034e017205448067c16e4019f05cb0067c02e40a8d00cb82dd8032e0a6e00cb805c816aa014b01d90052c0934014b0b170052c0a1c1285009983db802660f76009981a5802660fba009984bb8026600a6009981ca802660a3e009984bc802660a5a00998404802660ffe009981c48026601120099827a802660a360099828b80266094a0099823980266103a009981af8026609420099823c8026608f600998278802660a5200998267802660fee0099816280266013200a58065802960b9600a582e1802960af600a582dd802960b3a00a5846980296014a00cd80e08225a019708c70065c032c019b00b90066c151c019b05450066c14fc019b05370066c22540a6900cb82d98032e0b7200cb82d58032e0b6e00cb80e08032e112e059a805cc1d3c01730123005cc00740173015f005cc05cc01e5009982cc802660b2e009982c3802660a66009982c5802660b22009982c2802660b1a009980918026603260099805380266039e009980df822aa00c708090031c200c00c700890031c13d400c704eb0031c018c0133081d004cc279401330479004cc11ec01330473004cc0d7c013307d5004cc236c013304df016b4018e01120063827a8018e0a360063828b8018e1022006382388018e06be006382508018e0faa006382458018e0912006381f38018e07d2008e8010c1384004300670010c20e4004308090010c1eec004307b70010c1374004307dd0010c0e240043034b0010c0224004304fb0010c13d40043051b0010c145c0043039d0010c0e6c004300b50010c20740043007f0010c11c4004304a70010c1294004308250010c0dfc0043035f0010c220c004304f70010c1f54004304f10010c1f14004308730010c0264004308b50010c02e4004300530010c25d400430a210010c0e9c004300210031c104400c704a10031c14a400c7048b0031c122400c700cb0031c0b1400c700630066c10e4019b0a7d0066c023c019b04570066c0f940805006380618018e0e72006383a28018e118e0063850a8018e02d6006380b98018e019a006382998018e0a620063829a8018e0096006383898018a019b08c70066c0334019f05870067c048c01f100cd839c80336124e00cd82bc80336119200cd83898018a019704dd0065c0b1c019700cd0065c29f4019700c30065c1ce4019707450065c051c019700cb0067c1514019f00c50067c05cc16dd00cb80a38032e0e8a00cb839c8032e019600cf82c38033e0a6600cf82ca8033e024600cf85b78033e0f0208f68065c051c019707390065c032c019f0a150067c2dbc019f009f029a4032e028e00cb83a28032e02e600cb80bc8032e049200cb813b8032e019600cf82dc8033e124e05468066c13bc019b033f0066c030c019b07450066c051c019b0a150066c05cc019b01790066c0924019b02770066c0314019b00cb0066c1664019b05b90066c249c0a8d00cb805b8032e049a00cb84718032e04ce00cb80328032e0f0205948062c16dc018b05970062c249c0a8900c382e38030e0b9600c382d68030e0b3a00c384698030e014600c382c58030e0f0200c380aa8030e0e8e00c38032829aa0183001d00a74011e09ce004783db8011e0f6a0047822e8011e08b203188010c13740043051b0010c02f4004305250010c12040043048b0010c12e4004304a10010c1434004305070010c103c004302c70010c0084008f08bd0023c22bc0b95002180608008602aa00218023800860a7e002182e8800860b86002182d9800860b4200218053800860246002180108030e0e7200c383a2822c2008f01550023c011c018705090061c2214018704ef0061c030c018b01ab0062c150c018b05d30062c16d4018b084d0062c048c018b00210062c1d34018b073904584030e0b3e00c3829d8030e0b7a00c382d78030e03a600c38091822aa008f08030023c1ffc008f04310023c2214008f04ef0023c0784008f01ef0023c079c008f0a150023c14e4008f05ad0023c16fc008f00210023403060bba00c182e5803060bce00c182a3803060b5200c182e680306015200c1850a80306035600c180f780782017b051b005ec145c017b0489005ec0fbc017b04a1005ec14a409a9) (ReplayFast.packedGroup 3 0x6780338034e019e00d3833f8034e054206828067c0a74019f02ad03404019e0f26006784268019e0cc60067814b8198200c709770031c25e400c707930031c018c00cf00670067c2134019f06630067c193c019f06610067c1e04019f024d0067c1d2c019f09430067c0a5404cd006784bb8019e12f2006780338033e0aba00cf832b8033e0cfe00cf83248033e0cd200cf80c68033e024600cf80538033e0e8a00cf83a18033e008200cf80b48059200cf09770033c25e400cf00cf0033c019c01a706810069c19ac01a7055f0069c192c01a707810069c1d0c01a7018d0069c048c01a700a70069c281c01a7023b00204019e03b200668067c190c019f05510067c1954019f06510067c0634019f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8b84bc8022e03b2008b8045802ae02de00ab8136802ae02c200ab8133802ae015600d5805380356049a05668069c157401a7067f0069c1a0c01a7062d0069c19a401a706730069c063401a700a70069c076401a701ab04734018e12ee006382968018e102a0063828b8018e0a3e006384f28018e0ff2006383fb8018e0902006382428018e00c6) (ReplayFast.packedGroup 0 0x22e0e86008b83c08022e12ee))))
def a21 : List (Nat × Nat) := [(16,0x1e20ed05b82bc1520a2048022410c084), (35,0x2020e106e82e0132093), (49,0xfe07c03dc1e20ed07203201800ba051827812008604200f801c008), (51,0x7f03f01f00c00518218108081), (69,0x1f80e006002e813c09004001fc0fa079036010407c03c00f806802c00e), (76,0xf207883b41700b005682a414c0a2), (82,0x4f02000fe07d03b013c07c03b010007c03a00e), (89,0x18009e049824004201d), (92,0x300158080036010407c02d012008003a011), (94,0xfe07e03e01e20ee07683a81d00e407003001600ac), (96,0x2b013807f03c81b00b8041016807c03a011), (97,0x3f81f80f8078830015809e04e024c10006c02000ec06e02a), (98,0x4b01f80ac04e024c12007c02080f0054024), (101,0xe283041700b705902bc14c096), (102,0x1fc08003f81f40ec06101d808003e01d), (103,0x1fc0f805182040fa041), (105,0x3f81f80f8070032014609e04802000f804f02080f803400e)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6380448018e09f60063827a8018e0a360063828b8018e01320063840e8018e00fe006382388018e11c2006381bf8018e11a2006381af8018e06b60063827b8018e09c20063817d8018e05c60063843e8018e05be0063817c8018e0faa006383e78018e057e006381618018e06d6006382508018e0f6e006384678018e0a52006382458018e073a0063846e8018e0a3e006382538018e094a0063853e8018e1182006380318019610860a5e8031c030c00c707390031c051c00c708c70031c285400c7016f0031c05dc00c702490031c0a3c00c7004b0031c169c00c700b702d44012e0092004b80258018e0aee006382c08018e0b0600638052815f2009307290024c04d4009300930024c01940093058f0024c2d840b310041840d80106101200418416801061062004185918010610fa0041841c801060732004180298010600c209768017c1f74005f03890017c0d2c005f00890017c00bc008300b50020c0104009300490031c018c00db006d0039c01cc00fb0117003ec20b400fb078d003ec1e3c00fb07dd003ec21cc00fb07cd003ec0e7400fb07a7050e4018e07120063805a8018e0f1e006380448018e09ea0063840e8018e00fe006382388018e11a2006383d080d6a0093078f0024c1f74009304f50024c0d7c00930bb10024c11c4103900418017801060f1e004181a5801060712004183ee8010609ea004183e280106176200988017c1e34005f078f0017c0d2c005f03890017c13ec005f07dd0017c13d4005f03af0017c0ed4005f007b0017c25dc005f04930017c0bb4005f00530017c01bc005f037d0017c21cc005f07c50017c0264005f03610017c1e8c1201001d83ee800760712001d81a5800760112001d827d8007609ea001d800e800be11da002f81ad800be0f7e002f83e7800be0f8e002f8238800be08e6002f824c800be0042002f81d7800be077e002f81da800be00f6002f84bb800be00a6002f80178010606fa0041843b801060f6e004184018010613ca03948017c0e24005f034b0017c1f74005f00890017c0074005f08ed0017c1efc005f07c70017c13d4005f035b0017c11c4005f04990017c0084005f03af0017c0ed4005f09770017c014c005f09790017c14b4005f052b0017c01ec005f03bf0017c0ef4005f05010017c126c005f049d0017c11d4005f04730017c1f14005f04f10017c1f64005f07d50017c145c005f04f70017c20a4005f03770017c21cc005f081d0017c1ebc005f07b30017c1eac005f07fd0017c2004005f09310017c2404005f07f70017c23ec005f017f0017c05f4005f04e50017c1204005f03e70017c1014005f050f0017c0104005f06b50017c15a4005f06970017c18d4005f0b050017c00bc009300a70024c048c0093008d0024c03fc01f1004180248010612a2004184ab801060a1e004184bb8010612f2004180208018e0c6e006383668018e0d32006385ab8018e0d96006384df8018e052e006381268018e0e8e006383c08018e12ca006381338018e12d20063814a8018e15fe0adc8020c28a40083050f0020c25dc008309790020c2c14008300630020c010400fb0631003ec153c00fb012302514010606c6004184b58010612ce004184b08010612b6004184aa80106167200408031c2c1400c703210031c01f400c7060b0031c185c00c7054b0031c186c00c701230031c0ab400c707810031c093400c700f90031c09c404cd004185828010609d60041804f8010600ca0041858b8010600fa0041851c8010601fe00418126801060d4200418493815d2004304fb0010c02d40043037f0010c23440043081d0010c1eb400430809041c400760fba001d81c4800760696001d80448007609f6001d827a80076003a002183c5800860f8e002183cb800860f32002181af800860a5a00218238800860932002184ba8008612ee002181da80086016a002181bf80086103a002181d18290a003b04dd000ec1f74003b0389000ec0d2c003b0089000ec13ec003b04f5000ec145c003b0021000ec1efc003b07c1000ec1f0c003b035f000ec1454003b02cd000ec11cc003b049d000ec1264003b049b000ec0b1c003b037f000ec0df4003b0501000ec0ebc003b03bd000ec0efc003b03b5000ec01ec003b04e1000ec25dc003b052d000ec25e4003b0053000ec0fe4003b03f5000ec018c003b0395000ec1394003b0309000ec0c3c003b0311000ec0c4c003b0041000ec1204003b0483000ec1fdc003b0095000ec2034003b0837000ec20fc003b046b000ec1fcc003b001d0045c20cc011705570045c18140117066f0045c18940117066d0045c02a40117018d0045c0274011702a70045c0764011701ab0473400760aaa001d8332800760cd6001d8328800760c46001d8322800760c06001d800e8022e013a008b80e78022e02460a4e8020c25dc0083052d0020c145c008300670020c0104011704850045c1fdc0117080d0045c20dc0117083f0045c11ac011704ff0045c1fc4011700950045c022c015700a90055c20cc015706510055c188c015700650301402a60c0a00a98312802a600ca0652804ac196c012b0833032c4010600ce0041840c801061036004180418010612ee004184bc801060a5a00418295801060f86004183df801060f2a004183c9801060a2e004182448010607a2004181f38010610160041841e8010608d600418285801060fb60041821a8010609fe0041827480106008200958426802560c4200958331802560aa60095832c802560cba009580ec80256031a009580d580256015208e68020c25dc008309790020c022c008306670020c156c008306470020c1a040083062b0020c0634008300a70020c048c008301d90020c02340083009500204022e12ee008b84bc8022e01a6008b8045802ae0c5e00ab8335802ae0abe00ab833a802ae031a00ab8053802ae03a200ab80d58239a011707430045c1e04011709770045c25e40117008b0055c1534015706230055c189c0157018d0055c073c015700bf0055c06ac1069) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5f82958017e0a5a005f80298017e12f2005f80378017e06fa005f827b8017e00c6005f83ea8017e0f8a005f81b58017e0f22005f802f801a60f5e006983d9801a60f560069815f801a606ae00698034801b605fe006d8250801b60912006d81e8801b607ce006d8032801b60106006d840e801b6010a006d8289801b607ee006d822b801b608da006d8252802f200cb0b7104804018e0696006381c48018e0fba0063827a8018e122e006381af8018e057e006382388018e103a006385b8824020083034b0020c0e24008304fb0020c1f74008304f50020c010400c707bf0031c1f0400c7035f0031c126406fd004183ee801060712004181a580106005e0041800e8010600aa004180208018e016a) (ReplayFast.packedGroup 2 0x17c144c005f03d30017c12a408d9001d83ee800760a36001d828b8007609f6001d81c4800760696001d804480076005e001d800e8010609c60041802a801060082005f81d78017e077a005f81df8017e076a005f803d8017e12ee005f81738017e0926005f820a8017e1096))))
def a22 : List (Nat × Nat) := [(14,0xf107682dc15e0a9), (16,0x3b81da0e607202f81600af053028810c084), (23,0x3b81d00e706b833c16e0a6), (36,0xbf04d823c0fe06702ec16e09e04e024c10007601f00ec070037010007c02c00e), (37,0x17e09b04781fc0fc06702ec16e09e04e026012608003b00f807603801b808003e00e), (50,0x7982e016e0af04f026010c036), (74,0x38a0cc0640300146040), (84,0x3301740a304f027009801b)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x39f002fc129400bf0825002fc0f0c00bf04d5002fc27bc00bf005f0031c28bc00c708b704614017e07c2005f82718017e108e005f822b81012008304e50020c1edc0619) (ReplayFast.packedGroup 0 0xbf0489002fc00bc00bf0041002fc0e5400bf))
def a23 : List (Nat × Nat) := [(32,0xd604f026012e086), (47,0xe284041f80ee07683a81d00e7072034019e0c506002fc1780b805b82c81600ae056029814409e04c024410c08404001b007c036)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1503 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1503 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1503 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1503 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1503 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1503 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1503 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1503 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1503 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 11, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1503 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<587) : outRef i%2≠0 → outRef i/2<1503 ∧ newAt (outRef i/2)=i := by
  by_cases he0_5 : i<320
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
      · by_cases he3_4 : i<256
        · have h := routePg3 ⟨i-192,by omega⟩
          rw [show 192+(i-192)=i by omega] at h
          exact h
        · have h := routePg4 ⟨i-256,by omega⟩
          rw [show 256+(i-256)=i by omega] at h
          exact h
  · by_cases he5_7 : i<448
    · by_cases he5_6 : i<384
      · have h := routePg5 ⟨i-320,by omega⟩
        rw [show 320+(i-320)=i by omega] at h
        exact h
      · have h := routePg6 ⟨i-384,by omega⟩
        rw [show 384+(i-384)=i by omega] at h
        exact h
    · by_cases he7_8 : i<512
      · have h := routePg7 ⟨i-448,by omega⟩
        rw [show 448+(i-448)=i by omega] at h
        exact h
      · by_cases he8_9 : i<576
        · have h := routePg8 ⟨i-512,by omega⟩
          rw [show 512+(i-512)=i by omega] at h
          exact h
        · have h := routePg9 ⟨i-576,by omega⟩
          rw [show 576+(i-576)=i by omega] at h
          exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<587 → wantedMask (newAt (0+i.val))=get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<587 → wantedMask (newAt (64+i.val))=get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<587 → wantedMask (newAt (128+i.val))=get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<587 → wantedMask (newAt (192+i.val))=get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<587 → wantedMask (newAt (256+i.val))=get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<587 → wantedMask (newAt (320+i.val))=get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<587 → wantedMask (newAt (384+i.val))=get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<587 → wantedMask (newAt (448+i.val))=get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<587 → wantedMask (newAt (512+i.val))=get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<587 → wantedMask (newAt (576+i.val))=get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<587 → wantedMask (newAt (640+i.val))=get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<587 → wantedMask (newAt (704+i.val))=get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<587 → wantedMask (newAt (768+i.val))=get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<587 → wantedMask (newAt (832+i.val))=get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<587 → wantedMask (newAt (896+i.val))=get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<587 → wantedMask (newAt (960+i.val))=get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<587 → wantedMask (newAt (1024+i.val))=get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<587 → wantedMask (newAt (1088+i.val))=get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<587 → wantedMask (newAt (1152+i.val))=get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<587 → wantedMask (newAt (1216+i.val))=get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<587 → wantedMask (newAt (1280+i.val))=get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<587 → wantedMask (newAt (1344+i.val))=get4 s24 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<587 → wantedMask (newAt (1408+i.val))=get4 s24 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 31, newAt (1472+i.val)<587 → wantedMask (newAt (1472+i.val))=get4 s24 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1503) : newAt i<587 → wantedMask (newAt i)=get4 s24 i := by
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
theorem oldPg0 : ∀ i : Fin 64, outRef (0+i.val)%2=0 → outRef (0+i.val)/2<6504 ∧ wantedMask (0+i.val)=rootMask (outRef (0+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg1 : ∀ i : Fin 64, outRef (64+i.val)%2=0 → outRef (64+i.val)/2<6504 ∧ wantedMask (64+i.val)=rootMask (outRef (64+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg2 : ∀ i : Fin 64, outRef (128+i.val)%2=0 → outRef (128+i.val)/2<6504 ∧ wantedMask (128+i.val)=rootMask (outRef (128+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg3 : ∀ i : Fin 64, outRef (192+i.val)%2=0 → outRef (192+i.val)/2<6504 ∧ wantedMask (192+i.val)=rootMask (outRef (192+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg4 : ∀ i : Fin 64, outRef (256+i.val)%2=0 → outRef (256+i.val)/2<6504 ∧ wantedMask (256+i.val)=rootMask (outRef (256+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg5 : ∀ i : Fin 64, outRef (320+i.val)%2=0 → outRef (320+i.val)/2<6504 ∧ wantedMask (320+i.val)=rootMask (outRef (320+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg6 : ∀ i : Fin 64, outRef (384+i.val)%2=0 → outRef (384+i.val)/2<6504 ∧ wantedMask (384+i.val)=rootMask (outRef (384+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg7 : ∀ i : Fin 64, outRef (448+i.val)%2=0 → outRef (448+i.val)/2<6504 ∧ wantedMask (448+i.val)=rootMask (outRef (448+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg8 : ∀ i : Fin 64, outRef (512+i.val)%2=0 → outRef (512+i.val)/2<6504 ∧ wantedMask (512+i.val)=rootMask (outRef (512+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg9 : ∀ i : Fin 11, outRef (576+i.val)%2=0 → outRef (576+i.val)/2<6504 ∧ wantedMask (576+i.val)=rootMask (outRef (576+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldEq (i : Nat) (hi : i<587) : outRef i%2=0 → outRef i/2<6504 ∧ wantedMask i=rootMask (outRef i/2) := by
  by_cases he0_5 : i<320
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
      · by_cases he3_4 : i<256
        · have h := oldPg3 ⟨i-192,by omega⟩
          rw [show 192+(i-192)=i by omega] at h
          exact h
        · have h := oldPg4 ⟨i-256,by omega⟩
          rw [show 256+(i-256)=i by omega] at h
          exact h
  · by_cases he5_7 : i<448
    · by_cases he5_6 : i<384
      · have h := oldPg5 ⟨i-320,by omega⟩
        rw [show 320+(i-320)=i by omega] at h
        exact h
      · have h := oldPg6 ⟨i-384,by omega⟩
        rw [show 384+(i-384)=i by omega] at h
        exact h
    · by_cases he7_8 : i<512
      · have h := oldPg7 ⟨i-448,by omega⟩
        rw [show 448+(i-448)=i by omega] at h
        exact h
      · by_cases he8_9 : i<576
        · have h := oldPg8 ⟨i-512,by omega⟩
          rw [show 512+(i-512)=i by omega] at h
          exact h
        · have h := oldPg9 ⟨i-576,by omega⟩
          rw [show 576+(i-576)=i by omega] at h
          exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.H2 := by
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
