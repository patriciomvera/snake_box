import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2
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
  let v : Nat := (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x376da341ea0e2b30a4d323088dd53090d290a60293696cd342c241dc31c4c680760c676864c2a2bfc14e2d901101dac8d71d5c9c81d748c768bc26d09ec273685c1f6166021107f41d31f2c1d11f1c1cf07387c51f101cd162813804d010b185810703f01c309181b906e017c03c80f1 else 0x6985a4668e02a643702ab0aa82a947dd0ed68dd1a608982534318251430825043041e507901e34565158687c15a06250bd06210b9061d0b442cd0b204750ee046d0e743910e36a55a80690da356878a06281ca142828a08294ca44291ce263fd8a4c38a0e213f34ff42780ddf2748f95) else (if page < 3 then 0x4884e113824e0e3830de437bd20a35291b535251b446cd34830dcc3d4530c3545293236b35ac86ae9aa26a61a62691da396884a3028b8a2c28a89e527c09e627b49ef23b08f223ad1ae23c48ea23c129546b077f1e1c77e45107851df51431e1126a450913a44e51a54691aa16a0da78 else 0x5669544550c1a1546d4c052fc0dc41f107d420d07e421108841fd085422508c6be9af96bddaed6b45aa66a21a4b68f52b43f84fe06be1af66bb1aa56929a3c3f0cfc03efcfbd3e6cf9d4a68f9c4a7134d6bd5aeb6a91a3b688cf073c04f0049cd3296ba9ace6a8da85698da4868e9a22)) else (if page < 6 then (if page < 5 then 0x60597fe3728dc737118023474d0f3430d0d5fa955f5f8955e5f857d13038b5b2d614e05378a325b7d71c5b5d6d65cdd6dc5c656d326c89bb26e49b726d16bb572d71d22ac8ac22b56fa5c115585bfd55655556fc5bed5545b807421cd073b1cd860c18394d653516b353494c95534227 else 0x48958ef645991156f11ea47811e54791210485d21a467d8c756a18c563115a7630d5696419902559590063fd12d54ad8c054a58be62f58b953958d36349753427909a429909c42810a742750a14294fea5cf97446075747607973d61cd8743dccf7c3de0f763dd170939097d060057c8) else (if page < 7 then 0x4e593944e4d83a66718214d4d80a602581064919236039922668999d4cc132f4cad32c4cb57d95f617df63f17d75f798fb5f758fa664d31e4bd92f04bd52f34bc92f15da576c656192c65b19734a8172c5c9591c646d72a65a991a4a3d96249f52795bc56f65bc16f55bd19554995226 else 0x1e24634176c2e909681e6064411f51258aa62ad98262b18af660d98562b58b066118b266198b3661d9b36705443510143f50f9894626989b50994225085420507941f621d97665d597967093ee61f196f65b987d65c59a74f8d3e04f893e1658d96765919bf4f0d3c0656d95d6665399))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x392cb26172c1d403c1b510f343c90f203d80f1c3c40ef83b80ed43b40eb43930e0c3720f4435e0d203330c283d00bc907a62d50b1516544750a53f54fb13c84efd3a54db93604d3933e4ca93014b112b04a7528c49d123b45390f7400cfd838ecdf5352cc7d30f8b7829809f323cc7db else 0x5b958635bad7d35a416a85e8569f62256a35a8986161116a15e6d8405e51698559155c554553e53914d753314c852f94ba53113bd31e91684d253472dd0b7743d932743d07d91f611654a5063318c063249b863143c4fd1238cd3a3e3cf120004c2e1768b33174cfd62cbcf181754e4f) else (if page < 11 then 0x5dd81d751c52f45074dd137481fc381ce0d28bc66e0374c1007dc73958e4a2028a4f0326d4a2b28b4e0b3c08e014e40a0551718a3285913866f57f5643590c66957f3642d9a366857be6389994664977b665590a5c4196b64216cc5b298df59019575c898065c7d8845c858055bb17d4 else 0x4e9d3a862751e93b09b526d29b406cfdb3c6cedb376cd9b2e6cb5b286c9c03653d4a1b37897563f049fd56dc13c5d554f6643977a58f5642590427a58ed77c58fc73d1e90c2d4e384b8081476a56e188b50254182838a04289c8e016841ca2800a1534d953b4bb934063a977405152ef)) else (if page < 14 then (if page < 13 then 0x5182a501853cd37dcdec165ce033ef9305481930834682a04cd542d34c134201412073be412e303536f49dd42e1dd8ef75dd47921e454b151a4de35c7804f5de582d532cdc61d30c323be8afd34f8b552d1c7b31824d5d3b04ec03480f8129eca7a48fd3064c35293493c2ea4d14043 else 0x490009c0eb03bc0f3c3b349d92410ee4842479d9b40c2c3d40c18f0826c0d06374177858e957b22809fb6d18e001dec8d0052923d51c14b01fc8144602c7a550957da0badb4551e147e52b91f827fd6cf61b475b56ed5b600c88e455e0a135d612eb1d0c26b55f4b0709fc141280c765) else (if page < 15 then 0xc88dc10e9c35a0c9c2890ca03250c6c3af0c783b60edc3a40c843a50c703bd0c983230e8c3a80c911dd0f5563e434032c0f4c3b051a9477167031a5ddd8a63d5425b28083b20a7cfdb301d29e47e83c10f2938f323404a0eac29b377404b0f3143b0f2d87e519c3d756c43c051ac3d6 else 0x1b550ca83580eec3ae0c7432b0c7c3200d5c3a60d643ba0120a3609e03c50ca428a0f18e0f))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 4 then (if page < 2 then (if page < 1 then 0x4200b401d868e0002002430b060c0bac16c02bb05700ad415202a3053e0a5c14a029005140a20143828604f009d0138026704c8098012f0244048408e411c0235043a08580f881ef002507a40ef81c8037c06f40b101540290051009e81310208040c08100c500e0000e005400680960128019809c003d else 0x1958329864d0c1e17e82d2859c0b2213ec25504a609201228240847a08f211e023b846908ce118022d845a088410cc21883d700050f581ea83d4000b00721e90001879e0f381e603cb000f0f0c1e103c107800efc1de03bb00230ee400cc0178017035a1d983b20762011e009c3aa0279006a007439206d6) else (if page < 3 then 0x27fc4fe09fb13f427e44fc09f713ec27904ea89cb139227184e209b0135e26b84d5095f11ec23a047388e611b2236046908d01194230045e88bb116a22d0421081910301fc83f807ed0fbe1ea83d287a10f141de83bc87750ee01dbc3b7075b0eb41d643aa07470e4a1b9437086d40d8a1b1034a86860cbe else 0x3ca87930f111e103bf000c4ec31d1e393471e00939c34383c6ff8dfe1bf237406e78dc81b8200526d28d771ad2350000fcd3d1a6634186730ce2193231b06238c3c186630a060f8c1c1836306860b8c0717de2f105d58ba917382e245a20b0e161a2c205828a7d14a829445268a3f146c00225068a0c1404)) else (if page < 6 then (if page < 5 then 0x4e609c7800fa7184e209c3938626fe4c1002bc00c80b700f6970129e24ec49bc9209240247a48108fd11f923f0479c8ef91b221b64340004c025a11c422c845108221024200839906020be415c828904d2098412881b9030205c3fe47fb8fe51fbc3f6c7ec8fcf1f9c3ec47d20f8b1f063dbc7b70f551ea4 else 0x5860b0395f22bdc57b4af615c92b9056c4ad795932b18560cabd95762ae8556801055302a1c5418a82950029f253e001f54b5295e52b8a53149628fc51f0a3c147728e051b0a35946a28d0519ca2d145828ae5150a299451287650c4a180045a85401b2a1294102818500c9ff93fa27d64fa89ee93d7279c) else (if page < 7 then 0x61b0c35984d30940056c22982c30546044c0597da2f4e5e3c04dd7782eee5dc0bab97542e745c30b7b800dad9e5aa4b5216a02d065a08b40167f2cf859ecb3b16752ce859ccb3916712ce059bcb3716692cd0599cb3316652cc8598cb2e16552ca65948b2496462c86016ab1f163c2c74006eb1b96282c3a else 0x6d38da31b453368651cca3191e32266324c6418a6313c61f8c3a986d017b)))
  (v >>> (15*(i%64))) &&& 32767
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x74016604cc1d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d004841d007401d0074016e039800000f405f060c04301380fa013403e06ec0eb0118018014003f04f404206a4135013000604880c30160005018003a001c064017403b else 0x7401d007401d007401d007401d007401d007401d007401d007401d007401d0074014b07401d007401d007401d007401d007401d007401d007401d007401d004d018707401d004d81d007401d007401d007401d007401d007401d007401d007401d0011c1d005341d007401d007401d0) else (if page < 3 then 0x7401d007001d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d006c81d007401d007401d007401d003d41d007401d007401d007401d007401d007401d007401d007401d007401d007401d0 else 0x7401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d0074004b07401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d0)) else (if page < 6 then (if page < 5 then 0x7401d0074004407401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d0 else 0x7401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d0) else (if page < 7 then 0x7401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d0 else 0x7401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d0))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x7401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d0 else 0x7401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d0) else (if page < 11 then 0x7401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d0 else 0x7401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d0)) else (if page < 14 then (if page < 13 then 0x7401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d0 else 0x7401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d0) else (if page < 15 then 0x7401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d0 else 0x1d007401d007401d007401d007401d007401d007401d007401d007401d007401d007401d0))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then (0x8203f01d80be7611d9d02e80f403e01e00ec06401a810388104063c4082031014f102080c405b0406202d014f102080c405f0406202f014c101880bc05b2e05701b807c03001780a801d2e05701b807c030017809801d2d094f103680c405b2c05601b007803001680a8049ac05e02b005eb01d80bc057ac05e02d015de02d015802fb01780b40572908cf103480c40532805401a007003001480980492805401a007003001480900119c05e029013de029013801f08104042019c204101080760808403a019c2041010807e0808403e0198202100f80763e11d8f02780bc02000f806802c00e8f02780bc03e010007c03400e8f02780bc03e010007c02c00e8e84663809c01e008003a01a00a00323809c02e00f004001d00d00523809c02e00f004001d00d00323809c02e00f004001d00a0032d80ec03600bb603b00f806ed807c03600bb603b00e806ed807403600bec03a01b005db00f8074037d807c03a01bf807403600b8c02600b0038010006402c0148c02600b0038010006402c0088c02600b00380100064028008ae01f00b801eb807c032017f806402e007bc03e00f003de01f007802e680b403a00d9a01d006802ed00e803401724052019004c900c802400f48064012007,0xe5c0e2e0e180db40d850d570d290cfb0ccd0c9f0c710c0d0ba90b930b650b010ad30aa50a770a4a0a1d0a0709d90975091108e308b60888085a082c07fe07d007a2078c072806c40660064a05e60582051e04ba048c045e0430040203d403a70379034c032002bc025801f401c60198016c013f011200e400b60089005b002d0000) else (0x53c2534f08fd3c23b4e03701780a004f025011801d4e06701b80bc050027812808d4e06701b80bc050027812801d4e06701b80bc050027811801d4e06701b80bc04f025011801d9e06f028813f3c0a204f023d3423b840ba051026d3019806c02e014009a04a0066d026811401bb40ba04d022d1026811401b740a204d022cd025811401bb409a04b022eb02d812c017ac09e04b005db027812c017ac09e04d025db02781340974908cd2019006802c0140092046004590248114013a40b2049022d10248114013640a2049022c90238114013a4092047022d9024811c08b44092047022e7027811c00f9c0ae04f023e7024811c00f9c0ae049023e7027812408f5c09e049023d0427741097d0423f4108ed0423340040010407c03c01c00c004140060010407c03c01c00c004140060020008203e01e00e004140060020008203e01e00c004140060020008203c01c00c004182081020808704082031010e08104072021c102080f40638208102080ff0408203f010e0810407e0318203f01c80c70408203f01ec081fc08203ffe04101f807ff810407e02f8203f017807ff810407e03b,0xd230d0d0cf70ce10c7d0c190bb50b510aed0abe0a8f0a790a4b09e709b9098b095d092f090108d308a508770849081b07ed07d707730745071706e906bb068d065f0631060305d505a70579054b051d04ef04d904c304ad04970481041d03b9035502f1028d025e022f020001d101a201730144011600e700b8008a005c002e0000)) else (if page < 3 then (0x2e00f004001c40dc06c0340142e00f004001c40dc06c03400c2e00f003881b80d806802800c2e00f004001c40dc06c02800c2e00f004001c40dc06802800c37819c09e02ffe06f03380bff81bc0ce04ffa07103680b7e81c40da04dfa06d03580b7e81b40d604de206d0358137e81c40da06bf206902480a7c81c40d2029f207103481274819c092029e20690338127c81c40d2067b0853ec214db08526c2141b084eec2129b0847ec211db08466c00e004001840bc05c02c0082c00e004001840bc05c0280082c00e004001840bc0580280082c00e004001840b80580280082f815c09e01ffe05f02d807ef816c09e01fc205f02b807f0817c0b601ffa05d0268077e81840ba01dc205d0268077e81840ba04dfa05d02d8076e816c09a01dc205d02d8077e81840ba05bc205d02d8137c8164092019f206102c806708164092019f206102c8127c81640ae019b20570248067c81640ae049c205902b8067c81840b2057c205902b81278814409e049c205102781278814409e04dc205102781369e141a784be9e12d,0xc460be20b7e0b1a0ab60a520a2409f609c8099a096c093e091008e208b408860858082a07fc07ce07a0078a0774075e07480732071c070606f006da0676061205ae054a051c04ee04c0049204640436040803da03ac037e0350032202f402c60298026a023c020e01e001b201840156012800fa00cc009e00700042002c00160000) else (0xcd056827411b9a09d046822eb413a08d045e502a813408e046022c015920a904c822724132089043d48264112087c6053025811c088043801a040e2061020c081e40c20418103c81c40830207d0308106040fa071020c081f40f20418103f81840830207f0388106040fe079020c081fc0fa041bf85f6fe179bf85c6fe161bf853efe141bf84befe11fbf8476fc0fe04001fc0f4076037017afc0fe04001fc0f406e02f00fafc0fe04001fc0ec06e02f00fafa179be85c6fa161be8506fa11fbe8476f80fc04001f40f407403600f2f80fc04001f40f407402e00f2f80fc04001f40f406c02e00f2f80fc04001f40e806c02e00f3d81ac0b603bfe07b02d80eff81ec0d605bfa07b02d80eff81f40f605bfe07d03d81aef2171bc8586f2141bc8476f2119bc03e010007903b01d00d0038bc03e010007903b01a00b0038bc03e010007903a01a00b0038fe07903b815ff81e40ee067b88586e214fb88506e212fb884a6e211fb88476e2119,0xb5c0b2d0afe0acf0a790a4a0a1b09ec099609670938090908da08ab087c084d081e07ef07c007aa0794077e07680752073c0726071006fa0696063205ce05b805a2058c05760560054a04e60482041e03ba038c035e0330030202d402a60290027a0264024e023801d40170010c00de00b0009a0084006e00580042002c00160000))) else (if page < 6 then (if page < 5 then (0x3c41820b1057f882c415e0adee05f02c015e0aa05300bbb817c0b005782a811c02eee05f02bc1540a604700bbc41da0b1056f602f01600ad0550290059d80bc05802b415408c0167602f015a0aa0520230059d80bc05802b414808c0167582ec15e0abbb05682ac117d60af05682aebc15a0ab045dd82bc15a0abf107482c4153d00b805802a41480880147302d815c0a8053828804dcc0b6054029c1440860137382a414e087af054829c10f800a104f0270130090010708304142099e1060828413bc20a104e82670414209d04cf0830414209fe1050827c133c20a104f82768413e09d04cef028013e09a04b023803dbc0be050027c13409600f6f02f814009f04d023803dbc0be050027c12c08e00f6f02f813e09a04b023803d7e0a104f825e8413e097047f0837414209ddc050027413409404600737017809d04d025011801cdc05e028013a09404600728413e09d04ded82ec13e09bdb04f826c117b60bb04e826f6c13a09b045dd827413608bdb04f82741377609f04e826e7c13a09b045f08364142099d805c028013209604a00636017009904b0250110018d805c02801320960440063601700a004c8250110018b604f026012e092043005b5816c09e04b824810c016d704f825c10fae09904b821f5c13e09904bcf826412e087af04f823c10f5e09f047822eb0138090046822810800c,0xfb60f870f580f020eac0e560e270dd10d7b0d250ccf0ca00c710c420c130be40bb50b5f0b090ab30a840a5509ff09d009a109720943091408e508b60887083107db0785072f06d906aa067b064c05f605a0054a051b04ec04bd048e045f0430040103d203a30374031e02c80272021c01c601700141011200e300b4008500560000) else (0xf0070034419c0c80480143c41c20d1064f883841a20cde1068833c19bdc0de068033c1940c60477703781a00cf065031809dbc0d0067832818c08e0277703781a00cf065023809ddc0de068033c18c08e02768833c11e04fd1067831c09fa20cf065813fb01b80d0066832811804ced06e833418ba20cd0628237b41a20cd062ee834419a0c5cd065831411bda0cd0658317ac19e0cb045f5836c19e0cbeb06d83341979e0cd065822fac19e0cd065ed833c19a0cbe806c03401920c60440123a41920c5044f483641920c5d10648314113d20d10648317641a20c9062f4832418e0c5cf064831c10fce0cf064831f5c19e0c9063c001820be05e02e01600a0808304142041c105882840830106082f4083820bd05081070417a0b1020c041820bf020e082fc142041c105f82c4083820bf05e81070017e0ba05b02b813c03eff05f82bc13ffe0bf05d827ffc17e0bb057ff830417e09fff06082fc15f820bf057827ffc1820bf05dff83ec17e0bbbe05e02ec1640aa04d00ebe817c0bc05d82c815403afa05f02f01760b204d00ebe817c0bc05d82a813403afa05e02ec1640aa04d00ebec1760ab04df902e816c0b30510248065e20c105882a7c41820b1056e082c415a0a9,0xe340dde0daf0d800d510cfb0ca50c4f0bf90ba30b740b450b160ac00a910a620a330a0409d509a609770948091908ea08bb088c0836080707d807a9077a074b071c06ed06be068f0638060805d905a9057a054b051b04ec04bd048e0438040903da03ab037c034d031e02ef02c0026a021401be0168011200e3008d005e002f0000)) else (if page < 7 then (0x10007883b81d80e805801c2000f107703b01a00b00384001e20ee07403401600708083c41d20b18083c41de0e9ef075833c15ff80ed07503901980ac0367e83b419a0adf1076833415bfa0f107682b7f41e20ed066fe83b41d60cdf107683ac15be20ed0758337f41e20ed075c041f20f1074fc03c01d20e607203200d1f00f007483981c80a80347803a41cc0e406402a00d1f00e907303901900a80347c03c01d20e406402a00d1f20e906482a7c41d20c9054fc83c41d20a9f907883a4193d20e706482a7e41d20e7054fc83a41ce0c9f1074839c153e20e90738327e41e20e9073fb03b81d00e706302980cd0007083781b80d80680183841bc0dc06c03401400608003841bc0dc06c02800c10007083781b80d00500182000e106f03601a00a00304001c20dc06c03401400608083841b20a18083841be0a1ff070837c1afc20df06b833ffc1c20df06dc041fa0e106efe03741b40d406602700b9fa0e106e8277841ba0cd04efe83841ba0cdfd06e836c19bc20dd06d8277f41c20dd06df083741b60cdfa06f03701b60ca04d016a020f90708367e01c00d906b0350190058f806c83581a80c804c0163e41b20c904cfc83841b2099e106c8324133f20d906b8267841b20d704cfc83841b20d7f606f03601ae0c604b015bc01c00d10670330120050,0xf290ed20e7b0e240df40dc40d950d3f0d100ce10cb20c830c540c250bf60bc70b970b410aeb0a950a3f09e909ba098b095c092d08fe08cf08a008710842081307bd0766071006b90662060b05b405840554052504f604c704970441041203e303b403850356032702f802a20272021c01c6019701680139010a00db00ac00560000) else (0x2640332e0179500ac7803e3401b1600b89004c3801e020fc07c03c01c00c00404041e20e1060c041f20e1060c041f20f1070c041fa0e1060c041fa0f1060c041fa0f1070c041fa0f9070c041fe0e1060c041fe0f1060c041fe0f1070c041fe0f9060c041fe0f9070c041fe0fd060c041fe0fd070c041fe0fd078c041fe0fd07cc001fe0fa07b03b81bc07e8003fc1f40f606f02f80fd0007f83e81dc0de05f01fa000ff07b03b81bc0be03f7f83dc1be0bfff07d83dc17f0107f83dc17f0007e83e81e80ec06e01f2000fd07d03d01d80bc03e4001fa0fa07a037017807c8003f41f40ec06e02f00f9fa0fa07a03b01b80bc03e4001fa0f4076037017807c8083f41ba0bd8083f41da0ddfd07d83b41bb0107e83ec1bb0107f83f41f7f80fb07903a81b40ba03d7f83ec1d60bbff07d83ac1b7fa0fb075836ffc1fa0fb05dff83f41f60dbff07e83ec1d70007c83d81e80d805c01e3e41ec0f407403601700788003e41ec0e806c02e00f10007c83d01d00d805c01e3e41ea0e906cc041f20f506cfc83dc1d20d98083fc1f20f7fe07c03dc1e40e605b01dbe01ee0f2073035816c076ff07b839c1affe0f907b835ffc1f20f7073c001e20ee07603a01a0070,0xdfa0de50dd00dbb0da60d910d7c0d670d520cfb0ccb0c9b0c6b0c3b0c0b0bdb0bab0b7b0b4b0b1b0aeb0abb0a8b0a5b0a2b09fb09a4094d08f6089f08700841081107ba0763070c06b5065f060805d805a805790549051904c3049404650436040703d803a9035202fc02a5024e021f01ef01c00190013a00e400b5008600570000)))) else (if page < 12 then (if page < 10 then (if page < 9 then (0x1c80ced0148097a01900acb00d802ee009003f40396ff02d812007e01b0043f016c09003e00d8021f00b604801e006c010f305b024006c010b604801cc06c010f005b02400e00360087002d812006001b00433816c09002700d8021980b6048013006c010c805b02400900360085d02d812003a01b0042d815c09001b00b80216c0ac04800d8058010b6054024006c0280085b028c1200360085b024006c0230085b027812003600f0042d813809001b00700216c09804800d8030010b6049824006c010b604800d8026010cf062830409e045020f14189c5022404103fe07ffd03efd81efe40f3ee077f503af881c7bc0dfda06deb035f481a79c0cfc2061df02fee81776c0b7b2059d702be88147240938e047bf01fde80f6c40635e02fad016d580aea40534e027a1010cf807e7403b3601b,0x9990986096609470926090708ef08a6085d081407d8079c0753070a06c10678062f05e6059d0554050b04cf0493044a040103b8037c034002f702e102cb02b502a0028b02760261024c02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (0x1720a904cfc8304173820b904ce082e4153e80bc05c02c8148094f504afa82969412bea0bdbd04adc8256f4173ea0b3b304ad98296e41675a0a9052ce826412b960ab045e5826c1179608f045c782341178e0a7043d3825c10f4e08f043cb823c10f2e089043c7822410f16087fa07903aed03580af681ac097ec0da06bde06d035e7023809fb819c04fdc0ce047ee06f033e9033811ef816c037740b601bba05b025df02e816fb815c02f5c08e017be05700bf702f815ec815c02f640ae047fa04101ec101e8076080f405b0407a03bf204101cc101c8066080e4053d402bd404b28057a80f7d012f501cf2015ea033,0x77d075b0739071706f506ac06970682066d06580643062e0619060405ef05da05c505a30581055f053d051b04f904d704b504930471044f042d041803f703d603b50394037303520331031002ef02ce02ad028c026b024a0229020801e701c601a50184016301420121010000df00be009d008900750062004e003b002700140000)) else (if page < 11 then (0x7903bc1c80cf057828a5c0ae03700f806002f013002f3c15e0a2049023c1090007d83841b60d80500182000ff07e83d01c20db05e01f2e008003881a009e04901800bee008003881a00c204f01800be000fa06102f014007802000e80500197003c81c40dc06803081400617004001c40dc06802800c2c008003081780b80500107003601800b804f026412c09004400800319e0c9053025811c088043801bc41920b805682a41100288e00f004001d00d0050019820b804e826412c08800c79037c1a80cf04f824a000fe07a03b01840bc05802800f80416003081780b80580280082f007903b01d00e205801c7082f813e09a04b023803d6003c81c40c205e02c01400416004001840bc0580280082e008003881b00d00500185e010007903b01a00b0038b802000e206e036013c09a0308003f41e20ee0678334160070fe04001fc0f406e02f010407c03c01c00c0041440920450218109c20de06e03601a00c1f807002000f207403401840bc05802800e0041c50268127f41f20f5fb07582afec1d60cbef075832fec1de0ebed07582afb41d60cbfb07683afbc1da0ebe9073829fa41ce0c7f7074839fbc1d20e7f207503981c80a2eb073fd836c197ba0db04dfd83741b7ba0db065fb835c12fb20d704bec835c18fe40da06b0350125b60d7fd05e8277f417a0adbd0568277f41820bdc105e82770417a0adf905c8267e41720a9,0x10230fda0f760f2d0ed60e720e0e0daa0d2d0cc90c720c1b0b910b2e0ad80a810a2b09e20965090e08b7086107fd07a6074f06f8069406300599055d0514047d045a0438041603f403d203b0038e036c034a0328030602e402c202a00264024f022d020b01e901c701a5018301610125011000ee00cc00aa00880066004400220000) else (0x76a3a083c80e5d5c1e4072e28338181c5060013b88036eac72fe086ddd6468bd60689d14661d1065fcc0639cbc637bf45d3bf05d1b50581b4c57faa808604200180097009f04e826412c088fc04001f40e8071030817809a03c0105c0100071034018409e041017c001fe0e106e033c19a0a0be01fc0fa07a03c817007940038818408203e01e00a4041dc0bb05802bc14c08e8c02600b004101c0074032008fe07e03c01c20de06e03401800a0b805802a414c0a40444001f80e106f03681b00d40680333fc1e40ef072033c145fe0f907b03c81c20df05c024be41e40e106d0364125fa0f207083741ac0928003081780b005001f008003e01a0077f83c81be0d404f824bfc1e40f10778390145fe0f206f835019e092d8060827413208800c4e80f403e01e00ec05401abc01f40f20740308124070029ff07e83c41dc0d005802b40e17e07f02000fe07d03c81c80dc06603201780a803e011004a38061026810404001d00c8032c00e004001840bc04f0248080033dc0be05802bc14c08e8003fc1ec0e7070833c17d0007e83d01d60bb05681f2000fd07a03c41d60bb03e50018008002080f8060020a0030010004101e00e005e020b0038010006102e015c0a0020be02000fa07402d80f007601d8e02700f605b01e008003a0148e02700b803c010007402800be206e03601840bc058028010405a020a002fc16208002080e00417c07e02000fa074030813407802dea06d033019608a8003b41c20d80668314140060ff07603ac19e0ca05d82a80d5c50668327c81de0e907202ac145f00c004c02000f206802c010407c03c01c00800320088003841b60d00678334140060,0x131712e512c0129d127a1264124c1234121c120411ec11d411bc11a4118c1174115c1144110510bc103f0fdb0f840f2d0ec90e800e1c0dac0d630cf20ca90c460bfd0bb40b370aee0aa50a5c0a1309bc095808f5083607d20761071806c1066a061305bc055804f40490042c03c8034c02f50284024801e40181015e011500640000))) else (if page < 14 then (if page < 13 then (0xf804001e40d006102f01600a003801000640116106702000fe06e03381780a004f01f003aaa053823c0ce04502100dc05e028013c07c02000f8013b5840418207c03c50018008002080f807603801875638181c40de064017c7013804d01e008003a01a00a5c010007103701a009a030be02000fa0740360170079d58e0606a0330193ab1c0c0e206f032013fab1c0c1c807f03881bc0c9d80cd06082b415209d0165702000fe07103381780a003e01800bc01dd58e060e403c81c40d4069ff07c83c81dc0e406a033c1820be05102480fdd58e0617007202000e206e028012406002dff07703ac19e0cd05d82b40d555010804f017803c009d58e060e403f81bc0c804ffe07c03c81e20ee072034019a0b005102000fe07903a01c00dc06702f00f80713c09802f016007c02000f806402c00e0047382e01600a90520220051d042020f206081f80e4070bc03e010007903b01a00b1fe0f907903b81c80de06a030417c0a204901faf00f804001f40f207102480e0033f40f407903b01c40d805801e00e3c81da0e606682b41451e04f01fc09e03e017808003e01afe04f02000fe07602780f805e02000f806b3415a0a2049023410ddc0be05782b41520a20490238109d58e060e4037819009e02ff106682c015a0a904ed54042013c03e00f0027903c41de0e4067828be41e20ee0760340161700b0054829011e087ee05f02bc1540a904700ba3809c02e010404001d00d0066e00f004001c40dc05002481040537807c02000fa07903881600920389402a009203801800a404c024b803c010007d03881a00a0041016dfc1cc07603701a00ce0460134741cc07603701a00ce0460135041b407a02f01700b604a00d5e41ac07602f01600ae04600b6382fc82d815c0360176382fd82d806d8d8bf20b601b5fa2e882b0059980c6e0ba01d5d22d48288045740b4e0a20116dc35883581a805602a72e38183981c806603272c38183900c9c10db60da02d6da35883500a9600aaa0920480048021d58e5a0ea0355540450210014004,0x175016b9162e157a153b14d7148b142713d01379133a12ee1295123f11b5115c10c510380fd50f890f300e310da70d510cf80ca10c0a0b990b2a0ae10a7009e6099d092d08d4088b083f07f607ad0764070e06aa063905c8056404f3048f042b03c70363031702e502b30281024f021d01eb019f0153012100ef00bd0071003f0000) else (0x1c10d620d702d0152d81200360080017fc1b60c105b02a813e09001d00d80216c09002a80d80216c09004280d8021820b604e826412008b02080d8021d58e0617807c039010007f03c81c40d406402c70435883500fe06102f81538a0f005b02400a204f01b0042e915fc16c0a204e00d8039c5058828409dc141e5820b6050827c06c0180087141980c805b024006c010b6048022410e03601400600217804001f40f207603400e3c81a80cf05f028013e09a049023803d780af05682a411808b01675638185c0100071036014008a030017ff83c81de0e4057828bc81c20df06a027c125ea0dc0500274119fa0e106683041780ad04e81f00394003e81c408203e01800a4041c10d67d58e061c50b802000fa071028013c09a030e086b10b0035010006102a014009e04d0208067821ac42c00d404001840a804f026808003b5008003f81e80dc06802f010407c03801800a4040008e086b106a01680ac054cf051027c12408f0426e03341780a204e826812408d0437003701800bb04e826012809004600800394905401a00b003001480800320088003f41e80f106e02b6740ba03d00f807602a00d4001fa0fa078838419a07c8003c41dc0ec06802a6bf0240024010e046b1f207203781a00cf065031815e0a20490213c41c80d4068833c18a084ec05d82c015a0a2049023010dc10d620d4030817c0a804fe086b107e03801a807d03c81840a804f02680f005a0208003e01c20dc06a03401900a004c7f03ec1e40ea06d02ea600fa079030812408a01d00cf702f81600af055023bb817c0af055029811d5500140060024e01e8077701780a004e82681194006001c408203e01e00e0041e20e106f03701b00a08003841bc0d00648304132060c9062830417009d04c82580311f07f033810007f03901b80c805e02a014009e04d01f008802400ebc05802b41540a40464b015804d02280f006002d01500923c09e02f00f807602000f807401d4105402600d005801c00c005202000c8023c81c409e04902080f80780380178082a010007903401240700300148090040019,0x17e117a2176616e916ad167116011567150e14aa14511421140913b3135c12f912a2122511cf114f110610bd108110110fad0f950f080e6e0de10d300ce40c9b0c2b0ba10b300ae60a8f0a3809ee09bc09a4091a08c408610808075406e3069a063705ee05a505730552050904a5045c03f8039502bc0273020201910106008a0000)) else (if page < 15 then (0x5c41fc0e106702d812008003e81e40dc05002780f806c01900877039c17c0bb05802bc144092047021005ddc0be05b02bc12008e03880d8062010fe078033c1800b604f824011c05e02800f80700360100043f81e00cf05b027812004f01b0064021d58e060c003f81c40dc06402f014008203e017808001d9e0c005b024011e07f03881780a003600c8042020fe07082d812007102700d8032010fe06782d815c09004782000dc06701e00d80600190084001d60e105b024007a0360085002000eb07082d812008e040013807c0360180064021dc0eb06f034016c090047013806c010eb06f034016c0af048013806c010eb06f034016c090038813806c0310087f03ac1d00ce05b02400d805e02800d806201900875833c16c09003881b406c03100850019e0c005b024010003c01b00c0032010bf04001fc0fd07603ac16c09004001d80dc05e01b0042e210007f03b01d60e106702d8120080037014009e03600c8042e20e106702d812006e02f014009e04601b0064021fc0f0075038419c0c105b026012006c02480d8060010e8073830416c09003880d8062010fe06702d813c09004001b80ae05002680d80320108003841bc0d0067833418c0c5060828813e092042013b841a20cf05b024006c010f2070837c1a80cf04975638197e8ba210007e83d01b8071036819808be20e805b024006c0190084001fe0f907703b41c20de05f02d81200360087703b41c20cf05b024010203f01b0043c81dc0e405f02c015e0a9051024811c084f206a033c17c0a2050027c13a09204247013807d02680f005a02000e80533c16c09001f80d80420190087903c41de0e4057828a000fd07c83a01b00c1fa07703b01d60be05e02ec15408b03500ebab1c0c25a0ce05401b80c805e028013c09a04802280c0052024011004802000ea001fc0c204101e00e006002f0105b024008003600875638182b810007f03881b80c805e028013408a03e01800bc01d0007f03e81b80d805e02d813407dd00b805802a41480870145f01f808003e81e80d805ce086b106a01fc0be054027c001dc0ed066830416c0a904801c006c0108003b419e0cc05f02d815809003f00d80210007883b81a00cd06082b40e1d58e5a5fa2e883c81dc0de067833418a0c105d02e015c0a9051024807602f016756381955025c0ae03881b80c803e01d80c005e00e0025e02000cf05f02d812008003f01e40d003801b00433018dc25c0ff06082fc15c06e01800bc05a00eeac70307e039010007d03c81c40dc05c028013c09a03b017d5409702b80dc06701f00ec06002f0070012000fd06782f816c09003f00d8021fe0fd07703781820bb03f4001ec0ee06782f816c09003f00d80210007e83e81e80cd06282f3c81a80cf06082f814409f04e824811c084e505b024006c010f206d835019e0c105f027c13a0920475b02400ca0360087903c41c80de06a033c1940c6062828811c084d505b024006c010,0x217b20af20251fa81eea1e6d1db91d221ca41bf31b8f1add1a6019f0197318cf185f17d41722165615b11500149013ec133a12e4129b120111ab11131096100c0f8f0f1e0ebb0e720e280d9e0c9c0c2b0bef0b210ab10a5b0a0409ab092008950831072f067b05d6053c047b03ee037d032702a9025201c8018c010f00d3003c0000) else (0xe085d12bf83c81e00e8067830416c0a204802000fe07103081780a004101b0080032010ff074033c16c09001b0064021fe0c105f82d812008003881b00a003c01c00d8040010b604801c40c205101b0043fc1dc0de06082d812003d01b0043a019e0c005b02400780360180064021d00e105b024006c0190087f83c01ce0e1067830016c09004001ac06c03000c8042020ff078038419e0c005b02401000360180064021fe0c005f82d813e09004001c406c0300100043fc1dc0b604f824011c07101b00c402140077030016c09004702000e203c01c00d8040010b803c01d60cf05b024010007d03c81b80a003600870435895501a80c004f02000a804f02080f807802000f806401c0048003841bc0d8068030013c09804800823c09e02b813c07c02000f806401dfe0eb070833c1800b604c024010207101b0043fc1d60e1067830016c09004781c40a003600c80430015c08003881b80ce05002080f805e0200077f83a01c20c105b024010207101b0043ab1c0c2e00f007202000fa07903881b80a0030,0xc300b140ab10a0009aa093a08bd086707b60711067a05fd055804b303d8035a02e9025201ae0117009a0000)))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<981 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<6997 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6MidBank) i else 0x100000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005010000008002004000040001000180020002400100020040000102010000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<6998 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<6998 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<6998 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<6998 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<6998 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<6998 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<6998 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<6998 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<6998 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<6998 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<6998 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<6998 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<6998 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<6998 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<6998 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 21, refAt (960+i.val)<6998 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<981) : refAt i<6998 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_8 : i<512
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
        · have h := seedPg7 ⟨i-448,by omega⟩
          rw [show 448+(i-448)=i by omega] at h
          exact h
  · by_cases he8_12 : i<768
    · by_cases he8_10 : i<640
      · by_cases he8_9 : i<576
        · have h := seedPg8 ⟨i-512,by omega⟩
          rw [show 512+(i-512)=i by omega] at h
          exact h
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
    · by_cases he12_14 : i<896
      · by_cases he12_13 : i<832
        · have h := seedPg12 ⟨i-768,by omega⟩
          rw [show 768+(i-768)=i by omega] at h
          exact h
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<6998, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<981) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<6998, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<981
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2718236809c60dd202718367809c60be2027182f6809c60bd20271830d809c60bca02718309809c60bc202718302809c60d66027182ef809c60c220271830b809c604ce02718282809c604e2027b826a809ee0a8e027b8267809ee040a027b813d8138e08a604e3814d8138e0cf604e380b8811ca075f073101d7c012c075f009501d7c10b4075f049301d7c0d14075f034301d7c0d1c075f046101d7c11bc075f045901d7c0474075f0005033f40a660e62029982fb80a660bf60299804780a660e120299838280a660dfa0299837b80a6608960299822680a6608aa0299822b80a6608da0299837480a660d9e029982f880a660bda029982f480a660c36029982f280a660c26029982f080a660c0a0299835980a660bbe0299830880a660bc60299830c80a660bce029982f580a660bde0299835880a6608d6029982fe80a660bea0299829280a660c1a0299813c80a6605360299814c80ebe08e603af822980ebe0cb203af831c819f204f30411013cc104c04f30731013cc1c2404f306f7013cc115c04f3044d013cc11b404f30743013cc09e4075f045901d7c099c075f0073022d40a4e04ee0293821a80a4e0826029380d080a4e02a20293823680a4e0dd20293822b80a4e08aa0293822580a4e0d66029382ef80a4e0c22029382f180a4e0c32029382f380a4e0bd6029382f780a4e0e020293837c80a4e0d520293839880a4e00960293821480a4e012a0293821680a4e09260293838480a4e0e0a0293837b80a4e0d620293836780a4e0be2029382f680a4e0bd20293823580a4e0bfa029382fa80a4e089a029382fb80a4e088e0293822280a4e0c6e0293835680a4e0892029381be80a4e0c6a0293823780a4e023e029382a780a4e0a860293824480a4e098a0293805080a4e0b3a0293823880a4e082e0293830e80a4e07a2029382bd80a4e08e6029382d380a4e0322029382968183204ef0413013bc063c04ef0151013bc11b404ef06e9013bc115c04ef0455013bc112c04ef06b3013bc177c04ef0611013bc178c04ef0619013bc179c04ef05eb013bc17bc04ef0701013bc1be404ef06a9013bc1cc404ef004b013bc025404ef042d013bc124c04ef0709013bc1c1404ef06f7013bc1ac404ef06cf013bc17c404ef05ed013bc17a404ef046b013bc17f404ef044d013bc17dc04ef0447013bc111404ef0469013bc19ac04ef05d7013bc05fc04ef0075013bc01dc04ef061d013bc10c404ef0459013bc09dc052704490149c1d840527057b0149c15fc052705250149c1e4c0527052d0149c125c052705cf022f409de08ae0277822a809de089602778359809de0bbe02778308809de08da02778374809de0d9e027782f8809de0bda027782f4809de0c360277830b809de09be02778209809de02ae027780a5809de0e6202778384809de0dfa0277837b809de089a027782f2809de0c26027782f0809de0c0a027782fb809de0bf602778047809de0a0a0277827c809de04e602778132809de0b0a027782a3809de0cf602778319809de08a60277814c818fa012b0731004ac124c012b0709004ac1c04012b06f9004ac1bdc012b0457004ac1154012b044b004ac1acc012b05df004ac1844012b05e3004ac1864012b05e7004ac17ac012b05ef004ac11b4012b06e9004ac1b3c012b05f1004ac17b4012b05e9004ac186c012b044d004ac17dc012b0749004ac11a4012b079d004ac119c012b004b004ac07bc012b07a3004ac09dc012b05fb004ac1194012b06a9004ac0a4c012b018f004ac055c012b00c1004ac104c012b0071004ac01d4012b0077004ac0254075f075501d7c1874075f061701d7c1164075f052501d7c1414075f04f901d7c137c075f026701d7c09cc075f068b01d7c1cac075f043101d7c14bc075f054701d7c1d8c075f07a501d7c13540ef500c1822b8030608aa00c18225803060d6600c182ef803060c2200c182f1803060c3200c182f3803060bd600c182f7803060d6200c182368030608d600c182fe803060e0a00c182348030608ca00c18335803060ada00c18060805e20527046d0149c1ba40527079d0149c119c052704570149c11540527044b0149c1acc052705df0149c1844052705e30149c1864052705e70149c17ac052705ef0149c1c04052706f90149c09dc052704650149c1aa4052707490149c11a4052707a30149c1cc4052701ef0149c012c052705f70149c16a4052706cb0149c11840527058702314030608ae00c1822a80306089600c18359803060bbe00c18308803060bc600c1830c803060bce00c182f5803060bde00c183588030608da00c18235803060bfa00c183828030608ca00c18335803060bee00c182228030601820293823080a4e0b0e0293823180a4e01b6029380b380a4e01ee02938259819b20183066b0060c056c018300c10149c19b4052704c1007b409de0e9202778234809de0f3a02778233809de0f4602778398809de009602778249809de07fe02778384809de0e020277837c809de0dee02778236809de0dd202778367809de0be2027782f6809de0bd20277830d809de0bca0277822b809de08aa02778225809de0d66027782ef809de0c22027782f1809de0c32027782f3809de0bd6027782f7809de089a027782fb809de0f4e02778239809de0de2027783d4809de0bf2027783b9809de0eee02778202809de0abe027783bc809de082e02778042809de01020277830e809de08be027782bf809de0ef6027783cf809de082a0277824c809de09360277824e809de0c2e02778376809de08e202778131809de043e0277813b80a4e051a0293814980ebe047603af827180ebe09ca03af826880ebe0a8e03af80fd80ebe04de03af81d781afa0f53046d03d4c1ba40f53045703d4c11540f53044b03d4c1acc0f5305df03d4c18440f5305e303d4c18640f5305e703d4c17ac0f5305ef03d4c1e740f53046703d4c1c040f5306f903d4c1e9c0f53047303d4c1bc40f53074903d4c11a40f5307a303d4c1cc40f5301ef03d4c012c0f51) (ReplayFast.packedGroup 3 0x4608138c1cc404e305f70138c0a4c04e305fb0138c023c04e307090138c115c04e304550138c112c04e306b30138c177c04e306110138c178c04e306190138c179c04e305eb0138c17bc04e306b10138c11b404e3046b0138c17f404e305f50138c1c1404e306e90138c1c0404e306f90138c1aa404e302770138c0ebc04e3060d0138c149404e304130138c068404e301570138c012c04e300950138c10b404e304930138c1cec04e302990138c0fe404e30271013dc01cc04f70459013dc0d4c04f70351013dc118404f7046f013dc047404f700b3013dc153c04f704b50079409c60822027182fb809c60bf6027180ab809c602960271837e809c60dee02718225809c6089a0271822a809c608ae))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2718374809c60e020271837c809c60d520271813b809c6075e02718306809c602ae0271804a809c60e620271837e809c60dee02718226809c60d9e027182f8809c60bda027182f4809c60c36027182f2809c60c26027182f0809c60c0a02718149809c604e2027b822e809ee0cb6027b831e809ee00de027b8079809ee08b2027b8059809ee06a6) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x271822a809c6089602718359809c60bbe02718308809c60bc60271830c809c60bce027182f5809c60bde02718358809c608da02718235809c60bfa027182fa809c60e0a) (ReplayFast.packedGroup 0 0x2718384809c608ae))))))
def a0 : List (Nat × Nat) := [(74,0x1d00b604800d8032010), (96,0xb805381e00ce05b024010005e02800d8060010), (312,0xb083b016c09004001840a004f01b00c4032010), (315,0xb083c016c09004001840a004f01b00c4032010), (316,0x1dc0eb05f02d815e09004700d8062010), (471,0x3c41ce0b604802000c205e02800d8032010)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x45b00d2c1264034b02d700d2c11cc034b01a5016dc104c05b7027f016dc0a1405b7045d016dc116405b706850399406960e6201a5822b8069608da01a583848069608d201a5831b806960e4201a5822d80696093201a5813d806960e0a01a5822a80696089601a58359806960bbe01a58308806960bc601a5830c806960bce01a582f5806960bde01a58358806960c1601a58235806960bfa01a581be806960a9601a582188069606ca01a583928069608e201a583018069608b201a580d280b6e098a02db82d880b6e038601b6816bc18dc05af05b7016bc0a6405af037d016bc0d9405af02db016bc149405af052b017a40a6608820299821680a6605520299814280a66078e0299829480d62052705f70149c09c4052705f90149c1194052707a30149c03a4052706e50149c09ec052704450149c1184052700c70149c0474052704570149c11b4052707090149c11a4052706370149c1074052707310149c012c052700950149c10b4052704930149c0ffc052707010149c1134052703510149c0d84052703430149c1164052707210149c14940527045b0149c0d94052704990149c01cc052706350149c1a14052702a90149c09fc052700a50149c1174052700850149c198408e5027b822b809ee08da027b8384809ee08d2027b831b809ee0e62027b8380809ee089a027b8221809ee03da027b80f1809ee03d2027b8237809ee08e6027b8238809ee0cc2027b81548152a029b05f700a6c1114029b00e900a6c1184029b00c700a6c0474029b06e500a6c09c4029b046500a6c115c029b046d00a6c1c24029b07a300a6c11a4029b063700a6c1074029b05f900a6c1cc4029b004b00a6c124c029b03ff00a6c051c029b014d013dc068404f70017013dc122c04f7048f013dc09ec0527046f0149c07b404ed027b8234809ee012a027b8216809ee0e62027b8249809ee06a2027b81b0809ee08b2027b8028809ee0e42027b80398116a04ef0095013bc10b404ef0731013bc124c04ef01950237403a60f4600e98234803a60bee00e98138803a60bf200e98398803a6009600e98214803a6012a00e98216803a6092600e98382803a608ae00e9822a803a6089600e98359803a60bbe00e98308803a60bc600e9830c803a60bce00e982f5803a60bde00e98358803a60e1200e98305803a608ea00e98236803a60dd200e98367803a60be200e982f6803a60bd200e9830d803a60bca00e98235803a60bfa00e982fa803a6088e00e98222803a60b0e00e98160803a6069e00e981a2803a608c600e98237803a60a4a00e98306803a601d202778070809de03da0277808f809de04ee027b80a2809ee0292027b80d0809ee0b56027b82a7809ee032a027b8376809ee0322027b821b809ee098a027b8283809ee08e6027b8328809ee08e2027b81b1809ee073a03bc813bc119404ef0457013bc11b404ef0709013bc1e8c04ef0469013bc18dc04ef041d013bc115404ef044b013bc1acc04ef05df013bc184404ef05e3013bc186404ef05e7013bc17ac04ef05ef013bc1be404ef0701013bc181c04ef06f7013bc1ba404ef044d013bc109c04ef0769013bc0bd404ef06c3013bc0b5c04ef0453013bc04d40c11027182fb809c604e202778083809de021602778231809de0b0e04608138c11b404e306e90138c115c04e304550138c112c04e306b30138c177c04e306110138c178c04e306190138c179c04e305eb0138c17bc04e307010138c1be404e306a90138c1cc404e3004b0138c025404e307090138c1c1404e306b10138c11ac04e305fd0138c17d404e305f70138c09c404ef0443013bc07b404ef01ef013bc078c04ef01e9013bc11bc04ef0469013bc11cc04ef0471013bc0d3c04ef0351013bc0d0c04ef053f013bc118404ef06e5013bc116404ef0525013bc183404ef011d013bc0d9404ef039d013bc09ec04ef03bf013bc054c04ef042502ad409c608da02718374809c608ae0271822a809c6089602718359809c60bbe02718308809c60bc60271830c809c60bce027182f5809c60bde02718380809c60df202718354809c60e6202718025809c60852027182fb809c604e2027782d4809de0d9602778230809de0b0e04628138c025404e3042d0138c1c1404e304570138c115404e3044b0138c1acc04e305df0138c184404e305e30138c186404e305e70138c17ac04e305ef0138c1ac404e3046d0138c11ac04e305fd0138c063c04e30271013bc09dc052704690149c19ac02ed02778138809de0342027780a9809de029a027780a8809de08da02778374809de08ae0277822a809de089602778359809de0bbe02778308809de0bc60277830c809de0bce027782f5809de0bde02778380809de0df202778354809de0e6202778025809de08520277804a809de085a02778249809de0e1202778382809de0d6202778235809de0bfa027782fa809de075e02778306809de04ee0293822c80a4e04f6029381a780a4e08de0293808f80a4e0a9e029382a180a4e0972029382468014a04f70095013dc10b404f70461013dc047404f700b3013dc0014019902778384809de08ae0277822a809de089602778359809de0bbe02778308809de0bc60277830c809de0bce027782f5809de0bde02778358809de08da02778235809de0bfa027782fa809de0e0a027781d7809de0c1a02778292809de0e6202778025809de08520277804a809de085a02778249809de0bee027781a9809de06a202778230809de0dca02778237809de023a027781b2809de0a9e027782a1809de032202778244809de086e02778262809de08e60277804e809de08e2027781ee809de0a12027781ce80ef204e3046d0138c1ba404e304570138c115404e3044b0138c1acc04e305df0138c184404e305e30138c186404e305e70138c17ac04e305ef0138c1c0404e306f90138c1aa404e300950138c1cc404e307090138c17dc04e302770138c0ebc04e305250138c09c404f70367013dc0d9404f7045b013dc1b9404f70073013dc0d4c08b1) (ReplayFast.packedGroup 3 0xe982f2803a6089a00e98235803a6088a00e983d1803a608d200e980748051608c20145837280516023a0145805e80516029a0145813d8051605260145823780516034a0145832880516055a0145815b8051607ca014583788051608e2014580a280b6e0d4202db826280b6e024a02db837680b6e04ee02db837f80b6e0d8a02db83a080b6e032602db830f80b6e0026045280d2c0a4c034b046f00d2c17dc034b044500d2c03a4034b046100d2c031c034b011d00d2c1b94034b027100d2c1194034b045700d2c11b4034b070900d2c1e8c034b046900d2c18dc034b041d00d2c17e4034b073100d2c012c034b009500d2c10b4034b049300d2c0ffc034b070100d2c1134034b044700d2c1c84034b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xe982fb803a60bf200e98398803a6009600e98214803a607fe00e98382803a608ae00e9822a803a6089600e98359803a60bbe00e98308803a60bc600e9830c803a60bce00e982f5803a60bde00e98358803a60e1200e98305803a608ea00e98380803a60df200e9837b803a608da00e98374803a60d9e00e982f8803a60bda00e982f4803a60c36) (ReplayFast.packedGroup 0 0xe98138803a608ca))))
def a1 : List (Nat × Nat) := [(116,0x2d812006102880d8032010), (312,0x2d812006102780d8032010), (315,0x2f00f805b024010007402c00d8032010), (317,0x19e0cd06082d8120081038018406c010), (332,0x8003fc1f00f107703a41c80de0640304162041), (363,0x4001fe0f807903c41d20e406a034019e0cd06403141820a204901c009c041)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8f83788023e0876008f83988023e08d6008f83828023e0d62008f83848023e0c16008f823a8023e0bfe008f82fe8023e034e008f80d68023e0356008f82388023e0cf2008f822f8023e0c06008f829f8023e0a12008f82d08023e0b46008f81de8023e08d2008f822d8023e0862008f83348164a011707310045c012c011701e30045c11b4011706e90045c115c011704550045c112c011706b30045c177c011706110045c178c011706190045c179c011705eb0045c17bc011707010045c1be4011706f10045c03a4011704290045c0504011701470045c0524011702710045c1194011705f70045c17e4011704930045c0ffc011706070045c1bf4011706f70045c1134011706cf0045c17c4011705ed0045c17a40117061b0045c1794011706130045c1784011706050045c105c0117008b0047c0204011f00850047c021c011f045f0047c1874011f04530047c15ec011f055f0047c1c2c011f04510047c11ec011f05cd0047c006c011f03fd0047c11dc011f023b0047c1a6c011f022b0047c1654011f01270304401ee0e62007b80f1801ee08da007b8374801ee08ae007b822a801ee0896007b8359801ee0bbe007b8308801ee0bc6007b830c801ee0bce007b82f5801ee0bde007b8380801ee0df2007b8378801ee0852007b80a0801ee03aa007b8220801ee0e12007b8382801ee0d62007b8235801ee0bfa007b82fa801ee0aba007b80e3801ee0cd2007b825a801ee08d2007b81a181832005b00e90016c17dc005b02710016c17e4005b07310016c012c005b04290016c0254005b042d0016c1c24005b07050016c1c04005b06f90016c115c005b04550016c112c005b06b30016c177c005b06110016c178c005b06190016c179c005b05eb0016c17bc005b06b10016c11b4005b06e90016c11ac005b05fd0016c11bc005b01ed0016c047c005b01450016c10d4005b002d003dc110400f706f1003dc19a400f70141003dc075400f7018f003dc068400f70177003dc05fc00f706f3003dc023c00f704bf00e3400b608de002d808f800b60e62002d80f6800b601d2002d8138800b608ca002d82fb800b60bf2002d8025800b60852002d804a800b6085a002d8249800b607fe002d8384800b60e02002d837e800b60df2002d8225800b6089a002d822a800b608ae002d8236800b60dd2002d8367800b60be2002d82f6800b60bd2002d830d800b60bca002d8309800b60bc2002d8302800b60d66002d82ef800b60c22002d82f1800b60c32002d82f3800b60bd6002d82f7800b608e6002d82e2800b60b6e002d83d0800b6029a002d833f800b60282002d82a1800b6028e002d80a7800b60342002d8247800b60902002d8262800b60036002d82a7800b608e2002d823b800b60872002d8254800b607aa002d8388800b60d36002d81e6800b60d8a002d81e3800b60c2a002d821e800b6082e002d8016801ea029b047300a6c11bc029b011f00a6c1cc4029b01ed00a6c17dc029b027100a6c17e4029b014d00d2c09dc034b029300d2c1314034b03d5023840536023e014d83988053603da014d80748053604e2014d8232805360bee014d82fc805360096014d8214805360926014d81ff8053608ae014d822a805360896014d8359805360bbe014d8308805360bc6014d830c805360bce014d82f5805360bde014d837c805360e02014d8303805360dee014d8236805360dd2014d8367805360be2014d82f6805360bd2014d830d805360bca014d8226805360336014d80d080536027e014d8255805360d8a014d830480536026e014d82528053608a6014d800d805360d86014d814e8053608f6014d838381bb2028b046f00a2c047c028b073100a2c07b4028b00e900a2c09c4028b046500a2c17dc028b05f900a2c012c028b042900a2c124c028b03ff00a2c115c028b045500a2c112c028b06b300a2c177c028b061100a2c178c028b061900a2c179c028b05eb00a2c17bc028b06f900a2c1c04028b060700a2c1bdc028b046d00a2c1ba4028b06cf00a2c17c4028b05ed00a2c17a4028b061b00a2c1794028b044d00a2c11a4028b014500a6c0534034b047300d2c069405b70293016dc066c05b701a1016dc04fc05b704ab016dc1b1405b70609016dc04dc05b704a5016dc114c05b7001b016dc1b0c05b7029d016dc11ec05b70707037640a4e08e60293808f80a4e0e62029380f680a4e04e20293823280a4e0bee029382fc80a4e012a0293821680a4e09260293838080a4e0df20293822b80a4e08aa0293822580a4e0d66029382ef80a4e0c22029382f180a4e0c32029382f380a4e0bd6029382f780a4e08da0293837480a4e0a9e0293838d80a4e09460293814e80a4e0d8a0293809a8114a034b046d00d2c09c4034b046500d2c1134034b070100d2c11bc034b046900d2c0534034b047300d2c16dc034b014500d2c115c034b070900d2c18dc034b011f00d2c1cc4034b01ed00d2c03a4034b004b00d2c10a4034b009500d2c10b4034b049300d2c0ebc034b014100d2c150c034b052500d2c0684034b04c500d2c153c034b047100d2c10e4034b039d01e640536023e014d83988053603da014d8074805360096014d821480536012a014d8216805360926014d8384805360e0a014d8380805360df2014d822b8053608aa014d8225805360d66014d82ef805360c22014d82f1805360c32014d82f3805360bd6014d82f7805360d62014d82368053608d6014d82fe805360bea014d8374805360de2014d81d7805360282014d8306805360342014d80c88153a028b046900a2c11bc028b011f00a2c1cc4028b01ed00a2c03a4028b05f700a2c09c4028b05f900a2c012c028b042900a2c0254028b042d00a2c124c028b070500a2c115c028b045500a2c112c028b06b300a2c177c028b061100a2c178c028b061900a2c179c028b05eb00a2c17bc028b06b100a2c1c24028b060b00a2c11d4028b070100a2c1be4028b046d00a2c1ba4028b046b00a2c1944028b03e500a2c1bc4028b047100a2c13140a85) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7b8384801ee0e0a007b8358801ee08d6007b82fe801ee0bea007b80a0801ee031e007b80a9801ee0116007b803d8023e011e00b58362802d6023e00b58234802d6069e00b581a8802d6068600b58230802d608b200b58306802d6016a0127800280332023f0705008fc115c023f0455008fc112c023f06b3008fc177c023f0611008fc178c023f0619008fc179c023f05eb008fc17bc023f06b1008fc1c24023f060b008fc11b4023f046b008fc17f4023f0435008fc19a4023f0177008fc05fc023f0761008fc12fc0c05008f821e8023e08da008f83748023e08ae008f822a8023e0896008f83598023e0bbe008f83088023e0bc6008f830c8023e0bce008f82f58023e0bde008f83808023e0df2) (ReplayFast.packedGroup 2 0x7b8236801ee0dd2007b822b801ee08aa007b8225801ee0d66007b82ef801ee0c22007b82f1801ee0c32007b82f3801ee0bd6007b82f7801ee0e02007b837c801ee0de2007b8398801ee03c6007b8016801ee01d2007b8138801ee08ca007b82fb801ee0bf2007b8025801ee0852007b804a801ee085a))))
def a2 : List (Nat × Nat) := [(22,0x3e016c09003080d8032010), (61,0x5b02400fe06102c00d8032010)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x46d008ec1134023b000f008ec119c023b0701008ec044c023b06d7008ec110c023b0095008ec1cc4023b0493008ec1c24023b0705008ec1bf4023b06f7008ec112c023b0455008ec115c023b06e9008ec1b3c023b05f1008ec17b4023b05e9008ec186c023b05e5008ec184c023b05e1008ec1814023b06b3008ec177c023b0611008ec178c023b0619008ec179c023b05eb008ec17bc023b06b1008ec11ac023b05fd008ec17d4023b05f7008ec111c023b046f008ec0794023b01eb008ec11c4023b0469008ec03a4023b05b9008ec1b94023b02c9008ec0b14023b0345008ec0cdc023b0525008ec1834023b024b008ec1db4023b0363008ec0e74023b05f9008ec0df4023b03c9008ec104c023b02a3008ec0a84023b00a3008ec1174023b0615008ec02b4023b065b008ec18f40e29011382218044e001e011382338044e012a011381ff8044e0e62011383848044e0e020113822b8044e089a011382368044e0bee011382238044e005a011382378044e03be011380f28044e03d6011382398044e08e2011382348044e016a011382dc8044e01d2011383728044e0592011381628044e068a011383c68044e066e011382928044e056a011381b180df201d304570074c1c2401d3046d0074c11a401d305b90074c113401d307010074c003c01d304670074c02d401d304710074c025401d3042d0074c1cc401d304930074c0ffc01d306e90074c1b3c01d305f10074c17b401d304550074c112c01d306b30074c177c01d306110074c178c01d306190074c17dc01d305870074c0bec01d3036b0074c1adc01d304610074c1ad401d3037d0074c0e8401d304590074c104c01d302990074c185401d300050074c1a1401d304970051400b60886002d8007800b608ce002d804a800b60e62002d8384800b60e02002d822b800b6089a002d8236800b60bee002d8016803a603c200e980ee803a608d200e98238803a6069e00e981a1803a60a7e00e98372803a60a4a00e9817d803a606d600e9835b803a6064200e981da803a6074600e98284803a60a2600e982e0803a60bf600e9819680cfa005b04430016c003c005b04670016c0254005b03ff0016c1cc4005b07090016c1c04005b04570016c1134005b046d0016c17dc005b04470016c11cc005b00b50016c00b401d306e50074c0b2401d302c50074c0d3c01d303490074c1e3401d303370074c11a401d305250074c0ac401d302ab0074c079c01d3064d0074c11c401d305370074c14bc01d3053f01de400b608da002d8226800b60e02002d8007800b608ce002d8239800b6016a002d8221800b6012a002d8398800b60e12002d822b800b60bee002d8223800b6005a00e982fd803a6011e00e98326803a60b7200e98293803a608d200e98292803a603ce00e9829b803a608e200e9829f803a60a12070c805ac0cbc016b032b02894023e09fa008f80078023e08ce008f83988023e089a008f82368023e054e008f81558023e0116008f81e28170a011704430045c003c011704670045c0254011707310045c11340117046d0045c17dc011704470045c01ec011702fb0045c0b7c011704690045c0cec011701e70045c1704011703930045c15dc08e1007b819b801ee0672007b818c81702005b04730016c003c005b04670016c0254005b03ff0016c1cc4005b07090016c1c04005b06f70016c115c005b044d0016c11b4005b074d0016c1d3c005b05c50016c00b400f7004b003dc1e3400f7038f003dc170400f703c7003dc0f3400f702cf003dc0a5400f703a5003dc0a9400f70525003dc14ac0d5d004b82e28012e055606608016c1604005b05c1019b4003e012a000f83988003e0e12000f83808003e0dfa000f82258003e089a000f822a8003e08ae000f82368003e0dd2000f83678003e0be2000f82f68003e0bd2000f830d8003e0bca000f83098003e0bc2000f83028003e0bee000f80258003e04e2000f82fc8003e08ca000f80748003e005a000f803d8003e08e6000f82e28003e0cc2000f820b8003e0536000f814e8003e08ba000f82298003e0116000f80068003e001e008f809b8023e0026008f801c8023e0296008f82a98023e03de008f82348023e04f6008f81a781b92001f044b0007c1134001f04550007c115c001f046d0007c1ba4001f06cf0007c17c4001f05ed0007c17a4001f061b0007c1794001f06130007c1784001f06050007c1bf4001f05f70007c17e4001f04730007c1194001f07010007c1c24001f05c50007c1984001f029b0007c1174001f029d0007c114c001f000d0007c1acc001f05df0007c1844001f05e30007c1864001f02970007c1854001f04170007c16dc001f03d90007c1cc4001f06f90007c179c001f05eb0007c17bc001f05f30007c111c001f060f0007c1b14001f03850007c04d4001f002b0007c0f34001f008f0007c1b94001f05bd0007c07bc04f5000d80068003e001e069a8047c0b14011f02c10047c0d24011f02f50047c14ec0a49008b82368022e04e2008b82328022e089a008b83808022e00f6008b82398022e0b6e008b80168022e0bee008b82fc8022e07b2008b822b8022e0e12008b82e28022e012a008b837c8022e08aa008b82258022e0d66008b82ef8022e0c22008b82f18022e0c32008b82f38022e0bd6008b82f78022e0dd2008b82f98022e088e008b80898022e023a008b83078022e08c2008b81c28022e058a008b81608022e0692008b81e68022e05ea008b829d8149200f7002d003dc03a400f70731003dc012c00f70429003dc025400f7042d003dc1c2400f70705003dc1c0400f706f9003dc115c00f70455003dc112c00f706b3003dc177c00f70611003dc178c00f70619003dc179c00f705eb003dc17bc00f706b1003dc11b400f706e9003dc11ac00f705fd003dc17dc00f701e3003dc1bc400f7007b0045c044c0117011d0045c1b14011704610045c161c0117034f0045c0d54011704630045c11a4011704590045c048c011706690045c01dc011701430045c063c02ed) (ReplayFast.packedGroup 4 0x7982fb801e6022600798239801e6023a0079808f801e60dca00798230801e608da00798226801e6001e00798233801e60e020079836b801e608860079804a801e6085a00798398801e60926007981ff801e60e1200798382801e608ae0079822a801e6089600798359801e60bbe00798308801e60bc60079830c801e60bce007982f5801e60bde00798358801e608d6007982fe801e60bea007982fc801e60bf6007983a7801e600f600798123801e608a20079824d801e600f2012782348049e06a2012781a18049e08b2012783068049e000a012780598049e0b9a012780678033200f305f7003cc17ec00f305f9003cc110c00f3000f003cc119c00f30095003cc10b400f30731003cc124c00f303ff003cc1c2400f30705003cc115c00f30455003cc112c00f306b3003cc177c00f30611003cc178c00f30619003cc179c00f305eb003cc17bc00f306b1003cc11b400f306e9003cc1b3c00f305f1003cc17b400f305e9003cc186c00f3046b003cc17f400f30445003cc10d400f300790093c079c024f06950093c19ac024f07890093c11c4024f018b0093c1494024f053f0093c0c84024f017b0093c10ac0e95011f82368047e089a011f80078047e08ce011f83808047e0dae011f82218047e012a011f81ff8047e0e12011f822b8047e0bee011f82238047e0592011f81628047e069e011f81a48047e066e011f82348047e0a4a011f81258047e0f1205fa808ec11cc023b))
def a3 : List (Nat × Nat) := [(6,0x554017807c01e004), (7,0x16c09003080d8032010), (22,0x1f20b604f024010203e01b0080032010), (37,0x7f83e41e40e406a033c1820a205082480fc041), (60,0x6002d812008103f01600a003e01b0080032010), (61,0x2000f907903841bc0d00668280124060), (69,0x7f83e41bc0cd05e02d814009004080d8032010), (71,0x3fc1f20cd06082fc16c09004080d8032010), (90,0x1fe0f2070837c1a8092), (116,0x2000ff07c033416c09003e01c00b003e01b0080032010), (137,0x16c09e04802040b003e01b0080032010), (142,0x3e016c09004081f80b003e01b0080032010), (143,0x1fe0f906482d813e09004080d8032010)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6150074c125c01d300e900a7c11a4029f017b00a7c053c030b02f900c2c17ec030b046500c2c0a6c030b0683022e405ee087a017b8190805ee063203a880a7c105c029f049300a7c0ffc029f05f700a7c1a94029f033f00a7c0aac029f031100a7c145c029f05f900a7c17ec029f058300a7c1a0c029f03f300a7c000c029f061d00a7c1774029f057b00f8403a60e6200e98236803a60dd200e98367803a60be200e982f6803a608ae00e9822a803a6089600e98359803a60bbe00e98308803a60bc600e9830c803a6052a00e9830a803a6092e00e9821e803a6082e00e98384803a6012a00e98007803a608ce00e982fb803a60dca00e9809b803a6029a00e98291803a608c200e98237803a6085a00e98249803a607fe00e98380803a6086a00e9817d803a6068e00e980748053e08b2014f821f8053e000a014f81d48053e0b06014f828e8053e055606a480a6c10b4029b052500a6c0d7c029b035900a6c0bec029b0365035a404de085a013782dc804de0a4e035e8049c11b40127044d0049c1c040127000f0049c119c012704730049c02d4012700790049c02540127042d0049c1cc4012704930049c1c24012704570049c17dc012703d70049c023c01270093009bc1494026f076d009bc04dc029b014500a6c1184029b06e500a6c0524029b038f00a6c0f34029b05b900a6c1b64029b05c500a6c11a4029b045d00a6c1194029b007100a6c15d4029b018b005240526012a0149823680526089a0149838080526001e014982338052608e60149805a8052607ae0149804780526085a01498398805260e120149837e805260df20149837b8052608960149822a8052608ae01498374805260d9e014982f8805260bda014982f4805260c36014982f2805260c26014982f0805260c0a01498359805260bbe01498308805260bc60149830c805260bce014982f5805260bde014982f9805260bee0149822380526028e0149817d8052605f20149816f8052608d2014982fd8052608ca0149819d80526055601498125805260c9a014981e58052608a60149836c80526070a0149831c8052608ba014983078052600e2014982ba80526030a078a80a3c0f5c028f00b500a3c0cfc028f033700a3c0c64028f051300a3c0e14028f03cd00a3c0f2c028f05c500a3c0aac0bf5014580078051608ce0145804a80516085a01458398805160926014582fb80516088e01458222805160b0e0145816480516058a014581a78051606aa0145823180516067e0145819b8051608d20145822c80516084a0145811a8051600ee0145822880516014a0145823d805160152014580c580516005e0145807281542026f0709009bc11b4026f0457009bc01e4026f0093009bc1494026f0095009bc1134026f0701009bc003c026f0467009bc11cc026f00b5009bc0f5c026f008f009bc1154026f044b009bc1acc026f05df009bc1844026f05e3009bc1864026f05e7009bc17ac026f05ef009bc1be4026f0607009bc1ba4026f06cf009bc17c4026f05ed009bc17dc026f0447009bc0e74026f008b009bc14dc026f0531009bc0e94026f03a7009bc14f4026f0471009bc0f0c026f0609009bc1704026f0615009bc04dc028b058700a2c0b140b8d01378007804de08ce01378384804de08da0137822b804de0a4a013783b6804de00f20137804a804de085a01378398804de0926013781ff804de0e0a01378374804de0d9e013782f8804de0bda013782f4804de0c360137822a804de089601378359804de0bbe01378308804de08d6013782fe804de0bee01378230804de0dca0137809b8051608d2014581a88051605f60145822c8051606fa014580028051608260145834281642026f043b009bc10b4026f05e3009bc1864026f05e7009bc17ac026f05ef009bc1ac4026f05e5009bc17dc026f0435009bc0d6c026f0501009bc0e6c026f04ef009bc13cc026f0437009bc049c026f00a5009bc062c026f01bd009bc05dc026f0627009bc1664026f066b009bc185c026f06ed009bc199c0bf1012782098049e00ea012781398185a012700950049c11b40127044d0049c1c040127000f0049c119c012704730049c02d4012703d70049c023c0127042d0049c1cc4012704930049c0ffc012706e90049c1b3c012705f10049c17b4012704570049c11540127044b0049c1acc012705df0049c1844012705e30049c1864012703430049c0d24012705290049c149c0127034b0049c11a4012704610049c0f34012703c70049c1164012702950049c01dc012700050049c1854012706850049c125c0149008f82398023e0e12008f83808023e08ae008f82268023e08da008f820b8023e011e009380458024e0a4a009382948024e0a4e03c68047c105c011f04730047c1cc4011f07090047c1c04011f04570047c1134011f046d0047c17dc011f03c90047c0f2c011f05850047c1b64011f05c50047c0e14011f045d0047c17ec011f05130047c020c011f007f0047c1bec08a5008b829b8022e074a008b81e38022e070a0512803cc003c00f30467003cc025400f30731003cc1c2400f30701003cc115c00f3044d003cc11b400f305f7003cc110c00f300790045c105c011700930045c0224011705fb0045c11cc0117074d0045c1714011707130045c1c3c011703c90045c11c4011705290045c0794011705250045c11bc011703a50045c0e140a2500798221801e6001e00798233801e6012a00798398801e60e1200798380801e608ae00798226801e608da007982fb801e602260079836b801e600f2008b80f08022e03ba008b80ef8022e08d2008b82388022e08de008b81a78022e0686008b83728022e0a4a008b817d8022e0d6e008b81908022e0746008b82e080cfa00f3046d003cc113400f3000f003cc119c00f30701003cc044c00f306d7003cc1cc400f30709003cc115c00f305f7003cc11cc00f3011d003cc047c00f306e5003cc01e40117008f0045c092c0117064d0045c022c024f05b90093c1424024f04690093c079c08e1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x14f82fe8053e0bee014f82308053e01d2014f81ef8053e07b6014f81e98053e0bf2014f82348053e06be014f82388053e0cd6014f82918053e0c96014f83018053e0346014f80b2805fa01d3046d0074c115c01d307090074c025401d304730074c04dc01d305f70074c1b9401d304610074c11bc01d3044d0074c1c0401d3000f0074c119c01d300b50074c10b401d307310074c124c01d306fd0074c1bdc01d3044b0074c115401d306e90074c1b3c01d305f10074c17b401d305e90074c186c01d305e50074c184c01d305e10074c181401d306b30074c177c01d306110074c178c01d306190074c053401d305230074c14a401d3052d0074c14ac01d303c70074c0f3401d304170074c0a5401d3) (ReplayFast.packedGroup 2 0x53e0126014f82378053e08e6014f803c8053e001e014f82338053e012a014f82168053e0e62014f82498053e0e0a014f822b8053e08aa014f82258053e0d66014f82ef8053e0c22014f82f18053e0c32014f82f38053e0bd6014f82f78053e0d62014f83848053e0c16014f82368053e08d6))))
def a4 : List (Nat × Nat) := [(60,0xb604802040b005001b0080032010), (69,0x4001fe0fb07c83c81d60de06a02f812407e), (71,0x2000f9074837816c09003f00fc06c010), (73,0x1f20b604801f80b005001b0080032010), (116,0x8003e01900b604802000fc05801b0080032010), (147,0x5fa2e883b01780aa05201c4082031), (155,0x7f83e01e40ef07483901900a2), (162,0x2000f906f032416c090040014007c03c01b0080032010), (163,0xe283fc1f40f907903901c20d806a034019a0a204901f80c0041), (164,0xfa07c836019a0b604802000fc04901b0080032010), (166,0x4001f00f207703a41cc0e407083341900a2), (167,0x1900b604801f80b005001b0080032010), (189,0x3ec1e40ea070837419a0ba)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd98359803660bbe00d98308803660bc600d9830c803660bce00d982f5803660bde00d98358803660be600d98235803660bfa00d982fa803660bee00d982228036608de00d9813b803660a9e00d9821b80366098a00d9821c80366032200d980c98036608e200d98306803660c1e00d9829580366029e00d9800480366069a00d981a3803660dca00d98234803660cd200d980bb8036602fe00d982098036600ca00d98218803660e9600d9830b8036607ce00d9819880366066600d9826f803660a1a00d9812a80366060600d9813680366041a06408004c053c001307010004c115c001304550004c112c001306b30004c177c001306110004c178c001306190004c179c001305eb0004c17bc001306f90004c11b4001306e90004c11bc001300930004c01e4001300950004c10b4001307310004c124c0013044d0004c1b3c001305f10004c17b4001305e90004c186c001305e50004c184c001305e10004c1814001306fd0004c08ec0013054f0004c064c001306c50004c1c24001306b10004c11ac001305fd0004c17d4001307050004c06440013060d0004c19b4001302770004c1314001304710004c10dc0013048d0004c003c001304670004c0ffc001304590004c002401b305cd006cc015c01b30051006cc01dc01b30073006cc11a401b30617006cc0f8c0d75000983988002609360009823d8002608060009804a800260dfa0009822580026089a0009822a8002608ae00098236800260dd200098367800260be2000982f6800260bd20009830d800260bca00098309800260bc200098302800260bee0009800280026000200098230800260d36000982c380026068a000982ca8002601b2000982318002608d200098075800260012027180b38039a029f044b00a7c1134029f045500a7c115c029f046d00a7c1ba4029f06cf00a7c17c4029f05ed00a7c17a4029f061b00a7c1794029f061300a7c1784029f060500a7c1bf4029f073100a7c08ec029f009300a7c01e4029f014f0138c078c08b1023b824d808ee08f6023b8201808ee0926023b81ff808ee033a023b80cd808ee0b2a023b82e6808ee0036023b823b81a6a03c7046f00f1c003c03c7046700f1c025403c7042d00f1c1cc403c7049300f1c1c2403c7070500f1c115c03c7045500f1c112c03c706b300f1c177c03c7061100f1c178c03c7061900f1c179c03c705eb00f1c17bc03c706b100f1c11b403c7046b00f1c17f403c705f500f1c17dc03c7027700f1c153c03c704c500f1c064403c7047100f1c183403c7032100f1c0d340dc9014f82378053e0896014f82268053e08aa014f822b8053e08da014f83748053e0d9e014f82f88053e0bda014f82f48053e0c36014f82f28053e0c26014f82f08053e0c0a014f837e8053e0e62014f82018053e03aa014f80498053e00f2014f80078053e08ce014f804a8053e085a014f82498053e0e12014f83828053e0d66014f82ef8053e0c22014f82f18053e0c32014f82f38053e0bd6014f82f78053e0d62014f82358053e0bfa014f82fa8053e0bee014f811d8053e04ee014f82a78053e098a014f80c88053e08e2014f83068053e0642014f83728053e068a014f82348053e0cd2014f803b805da012700790049c003c012704670049c02540127042d0049c1cc4012704930049c1c24012707010049c1bf40127044b0049c1134012704550049c115c0127046d0049c1ba4012706cf0049c17c4012705ed0049c17a40127061b0049c1794012706130049c1784012706050049c17dc012704470049c11cc012700b50049c024c029f046f00a7c053c03c7058700f1c0b2403c702c500f1c0b0403c7046300f1c061403c7033f00f1c0cdc03c7042500f1c08d403c7045100f1c075403c701e30138c11a404e305b90138c0d1404e303530138c149404e304590138c08ec04e302770138c153c04e304c50138c10e404e304710138c0e740799023b824d808ee08f6023b8249808ee07fe023b80ce808ee0336023b82ca808ee0b9a023b800081a6a03c7046d00f1c113403c7070100f1c003c03c7046700f1c02d403c7033700f1c025403c7042d00f1c1cc403c7070500f1c1bdc03c7045700f1c115403c7044b00f1c1acc03c705df00f1c184403c705e300f1c186403c705e700f1c17ac03c705ef00f1c1ac403c706e900f1c1b3c03c705f100f1c17b403c705e900f1c11ac03c705fd00f1c069403c702b100f1c0ad403c701ad00f1c10cc03c7066b00f1c19d403c7046500f1c0bbc03c7057b030e40756093601d5823d80756092601d581ff80756030601d580c0807560b2a01d582e680756003601d5823b81a6a035b043500d6c1cc4035b070500d6c115c035b045500d6c112c035b06b300d6c177c035b061100d6c178c035b061900d6c179c035b05eb00d6c17bc035b06b100d6c1c24035b060b00d6c11b4035b06e900d6c1b3c035b05f100d6c17b4035b05e900d6c186c035b046b00d6c17f4035b017700d6c05fc035b007100d6c01d4035b007700d6c10c4035b016700d6c1874035b061700d6c1164035b060300d6c099c035b04df0139406960e6201a5823680696089a01a5838080696001e01a5823380696016a01a5819b80696067e01a5811a8069608a201a5824d80696012a01a5821680696092601a581ff806960e1201a58382806960dee01a5822b8069608aa01a58225806960d6601a582ef806960c2201a582f1806960c3201a582f3806960bd601a582f7806960d6201a58235806960bfa01a582fb806960bf201a582fd806960f1a01a58335806960b8a01a58361806960f2601a583ca806960316056c80c2c11bc030b000f00c2c119c030b009500c2c10b4030b070500c2c115c030b045500c2c112c030b06b300c2c177c030b061100c2c178c030b061900c2c179c030b05eb00c2c17bc030b06b100c2c11b4030b046b00c2c17f4030b05f700c2c0f7c030b03db00c2c0f4c030b05f900c2c11a4030b047100c2c19ac030b04c500c2c05b4030b027700c2c068c02fd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x493005bc0ffc016f0709005bc1c14016f06fd005bc112c016f044d005bc1154016f0457005bc11b4016f06e9005bc1b3c016f05f1005bc17b4016f05e9005bc186c016f05e5005bc184c016f05e1005bc1814016f06b3005bc177c016f0611005bc178c016f0619005bc179c016f05eb005bc17bc016f06b1005bc11ac016f05fd005bc17d4016f01d5005bc0364016f0065005bc1164016f00eb005bc11a4016f034f005bc1184016f0005005bc1734016f0037005bc033c016f0595005bc0334016f069b005bc02dc029f03430306403ae086a00eb8334803ae00ee01768032c10b400cb07310032c1c2400cb07050032c115c00cb04550032c112c00cb06b30032c177c00cb06110032c178c00cb06190032c179c00cb05eb0032c17bc00cb06b10032c11b400cb06e90032c1b3c00cb05f10032c17b400cb05e90032c186c00cb046b0032c17f400cb05f70032c0d4400cb034b0032c11a400cb05250032c19a400cb01770032c05fc00cb00650075c01c401d704310075c1d8401d706170075c187401d705fb0075c099c01d705050075c137c024d00d9822580366089a00d9822a8036608ae00d98236803660dd200d98367803660be200d982f6803660bd200d9830d803660bca00d98309803660bc200d98302803660dfa00d9839880366047600d982018036603aa00d980498036600f200d980078036608ce00d9804a80366085a00d982498036607fe00d98384803660e0a00d98380803660df2) (ReplayFast.packedGroup 1 0x16f0731005bc126c016f047b005bc100c016f0093005bc01e4016f0095005bc10b4016f))))
def a5 : List (Nat × Nat) := [(4,0x7c02d815009002e01600a00360100074032010), (50,0x5c01f20e905b02a412008003f814006c010), (73,0xb604801f80b005001b0080032010), (91,0x2d814209002e01600a00360100074032010), (117,0x3ab1c0c2e00e404001fc0e20680320140082029), (194,0x8083fc1f00b604802000b005002680d8032010), (210,0x2000ff06c03401800b604802000e205001b0080032010), (214,0x17005e02d816009004001c40dc068028013406c010), (234,0xaa817104e01700b00410100074032004), (241,0xbc03e01ba0b6054824010007f02c00d8032010), (285,0x5540bc81700b00410100074032004)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5001ac0c8c006b01ff001ac08bc006b04f1001ac0fec006b026d001ac005c006b0413001ac0a0c006b00a7004e400960a16002580078009608ce0025804a800960e62002583848009608ae00258236800960bee0025824e8009608e2002581f180096064a002583b680096076a00258292800960daa002581a28009603fe06e48003c024c000f04410003c01e4000f000f0003c119c000f00950003c10b4000f07310003c124c000f07090003c1c04000f06fd0003c1be4000f06f70003c112c000f044d0003c1154000f04570003c11b4000f06e90003c1b3c000f05f10003c17b4000f05e90003c186c000f05e50003c184c000f05e10003c1814000f06b30003c177c000f06110003c178c000f06190003c179c000f05eb0003c17bc000f05f70003c111c000f00070012c1bb4004b02510012c091c004b02350012c17e4004b05fb0012c114c004b074d0012c1d3c004b07770012c021c004b06390012c10d4004b06370012c1e3c004b04870012c1264004b049d0012c185c004b04710012c0f8c004b036d0012c1aec004b033f0012c0df4004b06b50012c14fc004b02c90012c104c004b04590012c11bc004b068102304001e01260007803c8001e001e000782338001e012a000782168001e0e62000782498001e07fe000783848001e0e0a0007822b8001e08aa000782258001e0d66000782ef8001e0c22000782f18001e0c32000782f38001e0bd6000782f78001e0df2000783808001e0c0e0007837e8001e0dee000782268001e08da000783748001e0d9e000782f88001e0bda000782f48001e0c36000782f28001e0c26000782f08001e0c0a000783588001e08d6000782fe8001e0bea000782fb8001e08060007823d8001e09360007805b8001e084a000780a78001e006a000782348001e06a2000781a38001e06a6000782378001e0a4a000783068001e08c2000783728001e0322000782a08001e05f6000781b28001e0c9e000780ce8001e033e000780cd8001e0b9a000781f98001e0006000782ee8001e0d36000782638001e04aa0007822d8001e000e00258100800960ac60025817380096004a0257816a8182204ab0469012ac1c2404ab046d012ac115c04ab0095012ac0d1c04ab0525012ac17dc04ab0353012ac1b9404ab0365012ac003c04ab0467012ac0bec04ab0261012ac1cc404ab0493012ac103c04ab04df012ac01f404ab045d012ac167404ab03ed012ac0ac404ab0721012ac161404e5007d826f801f6081e007d812b801f604ce007d82e4801f609d20272801ac053c006b00b7001ac1cc4006b049b001ac11ec006b0403001ac024c006b0079001ac0254006b042d001ac1c14006b0457001ac1154006b044b001ac1acc006b05df001ac1844006b05e3001ac1864006b05e7001ac17ac006b05ef001ac1ac4006b0709001ac182c006b06fd001ac1bdc006b044d001ac11b4006b06e9001ac1b3c006b05f1001ac17b4006b05e9001ac186c006b05e5001ac184c006b05e1001ac1814006b046b001ac17f4006b05f7001ac1114006b0435001ac19a4006b0271001ac104c006b0071001ac01d4006b061d001ac185c006b04df001ac0954006b0065001ac05fc006b0431001ac038c006b0463001ac161c006b035f001ac148c006b0603001ac130c006b0165001ac12fc006b0471001ac1434006b0127001ac09b4006b0263001ac0994006b03f7001ac1854006b0601001ac0204006b0023001ac1ae4006b007d001a409560e620255824d8095608f602558201809560926025581ff809560e120255837e809560dee0255822580956089a0255822a8095608ae02558236809560dd202558367809560be2025582f6809560bd20255830d809560bca02558309809560bc202558302809560bee025580c5809560302025582e6809560036025581f98095608ee025582ee8095604ae025582e48095609f2025582fd8095604aa029382bf80a4e0d8607928138c1c2404e3046d0138c11ac04e305fd0138c115c04e304550138c112c04e306b30138c177c04e306110138c178c04e306190138c179c04e305eb0138c17bc04e306b10138c1c1404e306690138c003c04e304670138c025404e3042d0138c1cc404e304930138c15b404e3018b0138c029404e3009d0138c021c04e3024b02294053e016e014f83988053e0936014f80498053e00f2014f80078053e08ce014f804a8053e085a014f82498053e0e12014f83828053e08ae014f822a8053e0896014f83598053e0bbe014f83088053e0bc6014f830c8053e0bce014f82f58053e0bde014f83588053e08da014f82358053e0bfa014f822c8053e0252014f803b8053e01d6014f80c58053e014a014f804e8053e010e014f81258114a025304590094c003c025304670094c02540253042d0094c1cc4025304930094c0ffc025305f70094c11a40253012900a7c0d0c029f052700a7c0d14029f046f00a7c1184029f06e500a7c0014029f02fb00a7c1734029f005700a7c066c029f027700a7c1234029f04c500a7c0144029f047100a7c104c029f036b00a7c0f8c06f901298212804a6001e01298233804a60e120129822b804a608aa01298225804a60d66012982ef804a60c22012982f1804a60c32012982f3804a60bd6012982f7804a60df201298380804a60c0e01298236804a60dd2012982fb804a60a4a01298067804a60b0e01298231804a60252014f80998053e0c12014f82388053e0746014f81b18053e07c600d981df8036609de03b88067c1c24019f04570067c1154019f044b0067c1acc019f05df0067c1844019f05e30067c1864019f05e70067c17ac019f05ef0067c1ac4019f046d0067c11ac019f05fd0067c17d4019f07050067c1834019f05250067c003c019f04670067c0254019f042d0067c1cc4019f04930067c0ffc019f07010067c1134019f05f70067c1184019f06e50067c0014019f02fb0067c1734019f00cf006cc033401b30419006cc02cc01b30465006cc1d3401b30637006cc0b4405e9) (ReplayFast.packedGroup 3 0x4550012c177c004b06110012c178c004b06190012c179c004b05eb0012c17bc004b06f90012c1c04004b06070012c1ac4004b046b0012c17f4004b05f50012c1134004b05f70012c111c004b0025001ac00d4029f02c900a7c0b14029f034f00a7c0d14029f046f00a7c1834029f019100a7c193c029f01c300a7c02dc029f042500a7c0c94029f031d00a7c11c4029f060900a7c069c0ba500b7819a802de0d2600b781f6802de0e9a05fa801ac115c006b046d001ac1ba4006b06cf001ac17c4006b05ed001ac17a4006b061b001ac1794006b044b001ac1acc006b06ed001ac0094006b050b001ac103c006b000f001ac119c006b0731001ac124c006b03ff001ac17dc006b0461001ac1b94006b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x35837c800d60e0200358303800d608da00358374800d6084a00358192800d6063a00358238800d60c120035824e800d602da003580d3806ca004b04570012c11b4004b06e90012c1b3c004b05f10012c17b4004b05e90012c186c004b05e50012c112c004b06b30012c1bb4004b000f0012c119c004b00950012c10b4004b07090012c1c14004b) (ReplayFast.packedGroup 1 0x358398800d608ae0035822a800d6089600358359800d60bbe00358308800d60bc60035830c800d60bce003582f5800d60bde))))
def a6 : List (Nat × Nat) := [(3,0xb605082400b005001b0080032010), (18,0x3c41d80b6056828012008003f816006c0290100070032010), (26,0xbe03841ba0b604e824010007f038813406c010), (62,0x7603ac1600af05682a4110087), (91,0x7141e40f107083701b00d40680280124060), (103,0x7883981900b604801600a00360148074032010), (108,0x2000fd07d03b01b807c), (148,0x5b02a012008003801740b005001b0074032010)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3e30012c1bfc004b012b023840066000e001980498006608820019803c80066001e0019823380066012a001982168006607fe00198384800660e0a00198380800660df20019822b8006608aa00198225800660d66001982ef800660c22001982f1800660c32001982f3800660bd6001982f7800660d6200198236800660dd200198367800660be2001982f6800660bd20019830d800660bca00198235800660bfa001982fa80066089a001982fb800660dda0019800c80096004a005181a880146068e005181a98014608de00518306801460dca005180c88014605f600518191801460c9e0051805b801460d4a005180ec801460622005181f68014607c60051837f801460bf200518238801460cb20051839380146034e01c88012c0064004b04570012c11b4004b06e90012c1b3c004b05f10012c17b4004b05e90012c186c004b05e50012c112c004b06b30012c1bb4004b00070012c024c004b00790012c003c004b04670012c0254004b042d0012c1cc4004b07090012c1c14004b04550012c177c004b06110012c178c004b06190012c179c004b05eb0012c17bc004b06b10012c11ac004b05fd0012c17dc004b04470012c11a4004b06690012c009400a305870028c0b2400a302c50028c0d5400a3034d0028c118c00a3046f0028c149400a3042f0028c1bcc00a301a30028c070c00a301770028c05fc00a300350028c104c00a307610028c0cd400a301ad0028c0acc0bf50025800c8009608ae00258236800960dd200258367800960be2002582f6800960bd20025830d800960bca00258225800960d660025837680096000e002580078009608ce002583988009608aa002582ef800960c22002582fb800960dca0025819180096004a0051820a80146092e0051824c80146093a0051822f801460c2e005182388014609be005180ff8014606e20051836a801460d2e0051813780146051203b68012c115c004b046d0012c1ba4004b06cf0012c17c4004b05ed0012c17a4004b061b0012c1794004b044b0012c1acc004b06ed0012c003c004b04670012c17dc004b06e50012c0c8c004b04610012c1c24004b046b0012c17f4004b04550012c177c004b06110012c178c004b06190012c179c004b05eb0012c17bc004b06b10012c024c004b07050012c11a4004b06690012c0064004b00070012c01e4004b00950012c10b4004b07310012c124c004b00250028c185c00a3050b0028c137c00a301ff0028c08bc00a304eb0028c0fec00a30051002bc104c00af026d002bc10c400af0647002bc0dc400af017f002bc0d2c00af0471002bc068c00af064b02374014609be00518205801460926005181ff801460ada005180c58014603020051804e80146002e00518333801460502005181f9801460ca606468012c003c004b04670012c17dc004b06e50012c0c8c004b04610012c1c24004b046d0012c11ac004b05fd0012c115c004b04550012c112c004b06b30012c177c004b06110012c178c004b06190012c179c004b05eb0012c17bc004b06b10012c1c14004b06690012c1cc4004b04930012c1c04004b044d0012c01d4004b065f0012c062c004b009d0012c0294004b05070012c105c004b00810012c021c004b045f0012c114c004b06d70012c087c004b06970012c0904004b023f0012c13340d810019822b8006608da00198374800660d9e001982f8800660bda001982f4800660c36001982f280066089600198359800660dda001980038006601260019803c80066012a00198216800660e6200198249800660e12001983828006608aa001982ef800660c22001982f1800660c32001982f3800660bd6001982f7800660d6200198235800660bfa0019822c80066004a0019822d800660932001980398006608fa0019800c8014608d200518075801460316005180c3801460382005180288015e029e005780028118200330459000cc001c00330093000cc01e40033000f000cc119c00330095000cc10b400330731000cc124c003303ff000cc1c04003306f9000cc115c00330455000cc112c003306b3000cc177c00330611000cc178c00330619000cc179c003305eb000cc17bc0033046d000cc1ba4003305f3000cc1134003305f7000cc066c00330461000cc1b9400330005000cc1a04003302fb000cc0c8c00330051000cc1af40033046f000cc02dc00330057000cc033400330305000cc0064033b04a703074066e001e019b82338066e012a019b82168066e0e12019b83828066e08ae019b822a8066e0896019b83598066e0bbe019b83088066e0bc6019b830c8066e0bce019b82f58066e0bde019b837c8066e0e02019b83038066e0d62019b82368066e08d6019b82fe8066e0bea019b83748066e089a019b82fb8066e088e019b81648066e058a019b81a78066e068a019b805b8066e08de019b83068066e084a019b81928066e063a019b80c88066e08e2019b83048066e0c9e019b80d38066e038605d28012c001c004b00930012c01e4004b00950012c1c24004b04570012c11b4004b05f70012c066c004b04690012c0094033b036700cec0dbc033b052500cec0d140dc9019b822b8066e08da019b83748066e0d9e019b82f88066e0bda019b82f48066e0c36019b82f28066e0896019b83598066e0dda019b82858066e000e019b80498066e00f2019b80078066e08ce019b804a8066e085a019b83988066e0926019b81ff8066e0e12019b83828066e08aa019b82ef8066e0c22019b82f18066e0c32019b82f38066e0bd6019b82f78066e0d62019b82358066e0bfa019b82fb8066e01d6019b80c58066e0302019b80e08066e029e019b82308066e0dca019b80028066e0646019b80ff8066e002e019b81fd808ba029f073100a7c01dc029f000f00a7c119c029f009500a7c1c04029f044d00a7c11b4029f05f700a7c111c029f058700a7c0b24029f02c500a7c118c029f003500a7c0cd4029f033d00a7c1b5c029f074d00a7c114c029f05fb00a7c021c029f03e700a7c1b4408e1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x25822380096058a0025816480096001200258234800960e620025800c800960936002582018009601260025803c80096001e0025823380096085a00258249800960e1200258382800960e020025837e800960896002582268009608aa0025822b8009608da00258374800960d9e002582f8800960bda002582f4800960c36002582f2800960c26002582f0800960c0a00258359800960bbe00258308800960bc60025830c800960bce002582f5800960bde002583588009608d6002582fe8009600ee00258075800960316002580ea80096013a0025805280096084a002582a280096010e0025836b8114a001300190004c01e4001300950004c10d4001300250004c0d3c001303530004c04a400110025821a800960032002580038009601260025803c80096012a002580128014608b20051809480146019e005181a180022004b000f0012c119c004b05f70012c1b94004b02fb0012c0254004b042d0012c0ffc004b07310012c1c24004b07050012c1c04004b06fd0012c1be4004b044b0012c1134004b04550012c115c004b046d0012c1ba4004b06cf0012c17c4004b05ed0012c17a4004b061b0012c1794004b06130012c1784004b06050012c1acc004b05df0012c1844004b05e30012c1864004b05e70012c17ac004b05ef0012c1ac4004b046b0012c17f4004b05f50012c0d44004b03470012c11bc004b060d0012c0644004b064f0012c08ec004b04250012c02dc004b06a50012c0c44004b) (ReplayFast.packedGroup 0 0x25804a800960bee))))
def a7 : List (Nat × Nat) := [(4,0xf105b02400b005001b0080032010), (12,0xb604801600a00360100070032010), (18,0x1920b604801600a00360148080032010), (205,0xf106482d814009d04802000fe05801e00d8032010)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf0003c119c000f03230003c1134000f07010003c010c000f04530003c1b5c000f04070003c0bec000f00af0003c0ce4000f046f0003c09dc000f03e30003c131408e1000582208001608ae00058236800160dd200058367800160be2000582f6800160bd20005830d800160bca00058225800160d660005839880016000600058023800160dda000580078001608ce000582fb800160dca000581918001608c2000580d18001603ae00058226800160e02000580218001608a60005836b80016080e0005804a80016085a000582498001607fe00058384800160e0a0005837c8001608aa000582ef800160c22000582f1800160c32000582f3800160bd6000582f7800160d6200058235800160bfa00058234800160cd2000580028001e000e001982378006604ee00198315800660de6001982a780066086e0019823880066032600198287800660d8a001980d580066001200198352800660ee2001981f3800660e4e001982fd800660e7a01c68004c111c001302f90004c0b84001305fb0004c0f9c0769000780078001e08ce0007804a8001e0e120007822b8001e08da000782fb8001e088e000781a58001e015e000782928001e05f2000781708001e0bf6000782328001e07d6075a8002c1c24000b046d0002c11ac000b05fd0002c115c000b04550002c112c000b06b30002c177c000b06110002c178c000b06190002c179c000b05eb0002c17bc000b06b10002c1c14000b04690002c19a4000b04410002c1ba4000b06cf0002c17c4000b05ed0002c17a4000b061b0002c1794000b07310002c011c000b06ed0002c003c000b04670002c17dc000b06e50002c0c8c000b04610002c1134000b07010002c010c000b04530002c1b5c000b04070002c0254000b042d0002c0ffc000b060b0002c1be4000b04590002c0d5c000b035b0002c01dc000b00af0002c148c000b02f90002c180c000b05fb0002c1194000b07570002c0244000b07270002c12fc038d0003804a8000e085a000383988000e0926000381ff8000e0e12000383828000e08ae0003822a8000e0896000383598000e0bbe000383088000e0bc60003830c8000e0bce000382f58000e0bde000383588000e08da000382358000e0bfa0003803c8000e01260003800c8000e0012000382348000e004a000382308000e00060005822c80016000a000780758001e030205cc8001c0094000700090001c0064000704030001c001c000700930001c01e4000700950001c1cc4000706fd0001c112c0007044d0001c1154000704570001c11b4000706e90001c1b3c000705f10001c17b4000705e90001c186c000705e50001c184c000705e10001c1814000700030011c07540047023b0011c0194004701e300114000e0bee000380128000e0dca000382308000e0e12000382368000e08d6000382fe8000e08ae0003822a8000e0896000383598000e0bbe000383088000e0bc60003830c8000e0bce000382f58000e0bde000383588000e0126000383828000e0012000382348000e0cd20003800c8000e08f6000380038000e08820003803c8000e001e000382338000e012a000383988000e0926000381ff8000e088e000382228000e084a000380118000e0306000380c08000e03ae000380c68000e0346000382e68000e0036000381f98000e0006005180618014607fa005180288015e0696005782928015e00ae00cf80578033e05f200cf81708033e0bf600cf82328033e07d6075a8057c0ce4015f0315019e4015e001e005782338015e0e02005782268015e08da005782138015e0e9a005783ac8119200a306f70028c1bf400a3044b0028c113400a304550028c115c00a3046d0028c1ba400a306cf0028c17c400a305ed0028c17a400a3061b0028c179400a306130028c178400a306050028c177400a305f70028c009400a306e50028c1c2400a3046b0028c17f400a306b30028c177c00a306110028c178c00a306190028c179c00a305eb0028c17bc00a306b10028c024c00a307050028c002400a304690028c19a400a307310028c006400a3049b0028c11ec00a304030028c110400a300790028c003c00a304670028c025400a3042d0028c124c00a307010028c1be400a304470028c11bc00a3035f0028c153c00a3052d0028c14ac00a301930028c07c400a306c50028c0fe400a305970028c12ac00a304ad0028c071c00a300f90028c021c00a305f90028c119400a307710028c114c00a3074d0028c1d3c0ea1002382fb8008e0dca002383848008e08da002382358008e0bfa0023822b8008e08aa002382258008e0d66002382ef8008e0c22002382f18008e0c32002382f38008e0bd6002382f78008e0d62002383828008e08d2002383348008e0e620023824d8008e001e002382338008e012a002382168008e0926002381ff8008e0c16002383808008e0dfa0023837b8008e089a002383748008e0d9e002382f88008e0bda002382f48008e0c36002382f28008e0c26002382f08008e0c0a002382238008e00ca002380bb8008e02fe002381af8008e0826002380388008e00ea002382188008e0a460023830e8008e0c2e002383018008e09be002380b28008e097e002382618008e08e2002382868008e024e002381368008e04ca002381318008e05c6002383008008e0c2a002383528008e0102002380118014607ce005182d980146015e06948012c1c24004b046d0012c11ac004b05fd0012c115c004b04550012c112c004b06b30012c177c004b06110012c178c004b06190012c179c004b05eb0012c17bc004b06b10012c024c004b07050012c0024004b04690012c19a4004b00190012c01e4004b00950012c10b4004b07310012c1bf4004b044d0012c1ba4004b06cf0012c17c4004b05ed0012c17a4004b061b0012c1794004b06130012c1784004b06050012c17dc004b04450012c161c004b04630012c009400a304590028c0d5400a3034d0028c11bc00a305250028c10bc00a306f30028c068c00a3023b0028c038c02fd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x50004c11cc00130009000cc0f5c003300af000cc0cec003305d5000cc0b8c003305c1000cc17ec00330221000cc141c0d2d000982fb800260dca000980038002608d20009822b8002608da00098374800260d9e000982f8800260bda000982f4800260c36000982f280026089600098359800260e6200098023800260dda000980078002608ce000981918002608c200098226800260e02000980218002608a60009836b80026080e000982498002608de0009813b800260c560009821b8002608e2000981e9800260a1e0009800480ce2000f04570003c11b4000f06e90003c1b3c000f05f10003c17b4000f05e90003c186c000f05e50003c112c000f06b30003c1cc4000f00470003c1bb4000f) (ReplayFast.packedGroup 2 0x2c115c000b046d0002c1ba4000b06cf0002c17c4000b05ed0002c17a4000b061b0002c1794000b044b0002c1acc000b07310002c000c000b00470002c1bb4000b000f0002c119c000b05f70002c1b94000b03230002c068c000b044d0002c1c04000b00430002c114c000b06d70002c101c000b04470002c001c000b))))
def a8 : List (Nat × Nat) := [(1,0x5b02400b005001b0080032010), (2,0x2e20c805b024010005802800d8032010), (3,0x5e01e20cd05b024010005801b0084032010), (87,0x3e41c20de06e0340140060)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x46f0003c17e4000f05fb0003c11c4000f06e50003c1964000f07270003c1314000f073d0003c001c004b06570012c07640b59002380078008e08ce002382fb8008e08d2002383778008e0bf2002381ef81dc2001307310004c003c001304670004c115c0013046d0004c1ba4001306cf0004c17c4001305ed0004c17a40013061b0004c17940013044b0004c1acc001300470004c1bb4001300030004c1074001304070004c1134001307010004c010c001304530004c1b5c001305f70004c111c001300950004c0b240013033d0004c0c94001304710004c1274001300050004c110c001303db0004c066c08e50005823680016089a000580078001608ce00058380800160e62000580218001608a60005836b8001608ae00058374800160d9e000582f8800160bda000582f4800160c36000582f28001608960005835980016008e0005837680016080e0005804a800160bee000582238001606720005819b8001606460005816481b920007000f0001c119c000707310001c1c040007046d0001c1ba4000706cf0001c17c4000705ed0001c17a40007061b0001c1794000704570001c11340007044b0001c1acc000705f70001c000c000b04070002c011c000b00430002c1bb4000b04530002c1b5c000b00090002c1b94000b03230002c0014004704430011c026c004703390011c0be40bf50005822b8001608da00058374800160d9e000582f8800160bda000582f4800160c36000582f280016089600058359800160e620005800180016008e0005837680016001e00058233800160bee00058004800160dca0005819180016000a002382268008e0e02002380218008e08a60023836b8008e080e002380118009606720025822b8009608da00258374800960d9e002582f8800960bda002582f4800960c36002582f280096089600258359800960e620025800180096008e0025837680096001e00258233800960bee00258004800960dca0025819180096080e00258226800960e02002580218009608a60025836b80096000a0025801180096067a002581ff800960e1200258382800960df20025837b8009608aa002582ef800960c22002582f1800960c32002582f3800960bd6002582f7800960d6200258235800960bfa0025800c80096062200258288800960dfe0025828a800960a2e00258012801460d860051839e801460e820051812180146055a0051810f801460bf2005180288015e07b6005780038015e07c6005782398015e03b2005782388015e034e0057832c8015e0e4e01c68028c17dc00a305f90028c113400a304570028c1bdc00a306c30028c003c00a304670028c1b9400a303230028c11b400a307010028c1b5c00a300950028c10b400a307050028c115400a3044b0028c1acc00a305df0028c184400a305e30028c186400a305e70028c17ac00a305ef0028c1ac400a307090028c182c00a3046b0028c17f400a304470028c11a400a3035f0028c19ac00a305230028c149c00a3017f0028c15b400a306030028c0bdc00a307950028c10c400a301650028c0b7400a305cb0028c1a8c00a306d50028c143c076d002580078009608ce0025804a80096085a00258398800960e0a0025822b8009608aa00258225800960d66002582ef800960c22002582f1800960c32002582f3800960bd6002582f7800960d62002582368009608d6002582fe800960bee002582fd8009608ca002581f680096013200258234800960cd601768011c003c004704670011c02540047042d0011c1cc4004707050011c115c004704550011c112c004706b30011c177c004706110011c178c004706190011c179c004705eb0011c17bc004706b10011c11b40047046b0011c17f4004705f70011c0bec004702f90011c11a4004705fb0011c11940047066b0011c026402ed001980578006607d60019817c817ea001300050004c11b40013044d0004c003c001304670004c1c04001307310004c000c001300430004c114c001306d70004c101c001300950004c10b4001307090004c1c14001304570004c11540013044b0004c1acc001305df0004c1844001305e30004c1864001305e70004c17ac001305ef0004c1ac40013046b0004c17f4001305f70004c111c001302c90004c0b14001303370004c110c00130009000cc0f5c0033034f000cc0d5400330473000cc11a4003300eb022c400260e62000980078002608ce0009822b8002608da00098374800260d9e000982f8800260bda000982f4800260c36000982f28002608960009835980026000600098023800260dda000982fb80026088e0009804a8002605920009820380026089a0009838080026008600098229800260dae0009816280026067a000981928002608e20009824e8002608aa000982ef800260c22000982f1800260c32000982f3800260bd6000982f7800260df20009830380026063a0009830480026066e0009822180026084a000982c38002608c60009823780026030a000982628002608e60009813b80026034e000980e18174a000b046d0002c1134000b000f0002c119c000b07010002c1cc4000b00030002c010c000b04530002c1b5c000b04570002c1ba4000b06cf0002c17c4000b05ed0002c17a4000b061b0002c1794000b044b0002c1acc000b00470002c1bb4000b04070002c0254000b05f70002c111c000b01a30002c0704000b00050004c0b24001302c50004c0cf4001303370004c0c94001304430004c11c400130009000cc11bc003304c5013b400260886000982fb800260b0e0009823180026001e0009823380026012a000981eb80026069e0009823980026006a04688002c11b4000b044d0002c003c000b04670002c1c04000b07310002c000c000b00430002c114c000b06d70002c115c000b06e90002c1b3c000b05f10002c17b4000b05e90002c186c000b05e50002c112c000b06b30002c011c000b06ed0002c101c000b05f70002c1b94000b03230002c0014001304430004c026c001303390004c0be40bf5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x981b08002607da000981bc8002606ee000981f18002608e600098237800260bf60009823880026098a0009824e8002604ee000980cf800260ebe00098050800260b3a0009820b8002601020009830e8002608be000982bd8002604f2000983be81492000f00030003c1074000f000f0003c119c000f00950003c1cc4000f04930003c1c24000f07050003c1c04000f06f90003c115c000f04550003c112c000f06b30003c177c000f06110003c178c000f06190003c179c000f05eb0003c17bc000f06b10003c11b4000f06e90003c11ac000f05fd0003c17dc000f00050003c110c000f00230003c10d4000f03db0003c0d84000f03ed0003c0de4000f03770003c0f8c000f00090003c11cc000f) (ReplayFast.packedGroup 2 0x26000e0009800180026001e0009823380026012a0009839880026092600098384800260dee00098236800260dd200098367800260be2000982f6800260bd20009822b8002608aa00098225800260d66000982ef800260c22000982f180026089a000982fb800260886000980118002607b6))))
def a9 : List (Nat × Nat) := [(1,0x2d812005802800d8032010), (2,0x80034016c09001b0084032010), (3,0x2d812005801b0084032010), (4,0x40416c09002c00d8032010), (12,0x1c508083e41c20de06e0334140060)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1783118005e087203cc8009c1104002704350009c0aac002702b50009c0f240027053101be40046001200118003800460006001180078004608ce0011804a80046085a00118398800460e1200118382800460dfa0011822580046089a0011822a8004608ae00118236800460dd200118367800460be2001182f6800460bd20011830d800460bca00118309800460bc200118302800460d66001182ef800460c22001182f1800460c32001182f3800460bd6001182f7800460d6200118235800460bfa001182fa800460bee001182228004608e60011800b800460046001180088004e08de00138009800960dca0025823180096068a0025806f800960a4a00258306800960eda002580c8800960c9e0025811d800960dda002581288066a002704730009c0044002700170009c10d4002700090009c000c0027041d0009c003c002704670009c0ffc002707310009c1c24002707010009c11b4002706e90009c1b3c002705f10009c17b4002705e90009c115c002704550009c112c002706b30009c177c002706110009c178c002705f70009c111c002705870009c004c004b00850012c021c004b061d0012c114c004b073b0012c09fc004b024b0012c0df4004b02e503524004e08e6001380088004e08de001380118004e012a001382168004e0e12001383828004e0e020013837c8004e08ae0013822a8004e0896001383598004e0bbe001383088004e0bc60013830c8004e0bce001382f58004e0bde001383588004e08da001382358004e0bfa001382fa8004e0dd20013800980096086600258293800960c6e002583068009608ca002580c8800960e4e002583278009603b201c48009c17dc002704450009c000c002705870009c1184002700c70009c0044002700230009c005c002704350009c0024002700070009c10740027000f0009c119c002700950009c10b4002707310009c124c002703ff0009c1c24002704570009c11b4002707210009c05340027045b0009c0d1c002704990009c1164002700730009c1a1401490011800480046000e0011800180046083a001180078004608ce0011804a8004607fe00118398800460e1200118382800460e020011837e800460df20011837b800460896001182268004608aa0011822b8004608da00118374800460d9e001182f8800460bda001182f4800460c36001182f2800460c26001182f0800460c0a00118359800460bbe00118308800460bc60011830c800460bce001182f5800460bde001183588004608d6001182fe800460bee0011822280046069e00118230800460dca0011805e80046018e001180128004600f600118213800460dae001183a68004608a60011823280046010e0011832c800460c720011832a80046002200138009801460d36005183628014600520051806a8014600760051807e803c2004b000f0012c119c004b00090012c1c24004b046d0012c115c004b00950012c0d0c004b05250012c1db4004b05f70012c0d3c004b06e50012c0d94004b04450012c000c004b04610012c031c004b03510012c1164004b00230012c005c004b04350012c001c004b041d0012c1cc4004b04930012c0ffc004b024b0012c0ad4004b02510012c114c004b037d0012c1144004b00870012c1cec004b05cd0012c1174004b00a70012c01bc01490023800b8008e0012002380038008e00060023820e8008e001e002382338008e012a002383988008e0e02002382268008e08da002382fb8008e03be002380448008e08de002380898008e069e0023836b8008e04960023803d81b92002f0009000bc000c002f041d000bc003c002f0467000bc0254002f0731000bc1c24002f0701000bc115c002f044d000bc11b4002f05f7000bc17ec002f074d000bc005c004701dd0011c077c004704710011c11bc0047034f0011c0d0c004706e50011c1494004706b70011c0c84004703a30011c1704067d0017822b8005e08da001783848005e0bee001782fd8005e0c6e001780048005e000e001780018005e083a001780078005e08ce0017804a8005e085a001783988005e0926001781ff8005e088a0017800b8008e069e002381a18008e06a2002382308008e0dca002382928008e08b2002380638008e06ca002383b68008e0c6a002382098008e0d0a009c800bc115c002f046d000bc1c24002f05f7000bc17ec002f0637000bc0024002f0007000bc000c002f041d000bc0254002f042d000bc1cc4002f0493000bc0ffc002f0705000bc1154002f044b000bc1acc002f05df000bc1844002f05e3000bc1864002f05e7000bc17ac002f05ef000bc1ac4002f046b000bc17f4002f05f5000bc1114002f046f000bc008c002f0471000bc0094002f00a7000bc067c002f0277000bc153c002f048f000bc0644002f00170028c183400a300c70028c0d1408c10025822b8009608da00258384800960bee002582fd800960c6e0025821a800960e6200258374800960d9e002582f8800960bda002582f4800960c360025822a80096089600258359800960bbe0025830880096004a00518050801460b3e0051824c8014608260051830b8014606da037c8012c115c004b046d0012c1c24004b05f70012c17ec004b06370012c1cc4004b06f70012c1ba4004b06cf0012c17c4004b05ed0012c17a4004b04550012c112c004b06b30012c177c004b06110012c178c004b044d0012c105c004b00810012c0214004b045f0012c1874004b057b0012c009400a304130028c09f400a3009d0028c126408b50025821a8009606fa002583be8009606c605248011c11bc004705f70011c17ec004700070011c1cc4004704930011c1c24004706f70011c11b4004706e90011c1b3c004705f10011c17b4004705e90011c115c004704550011c112c004706b30011c177c004706110011c178c0047044d0011c1274004704c50011c09dc0047019f0011c1d7c004700a10011c1674004704130011c105c004700810011c18740047045f0011c15ec004702790011c1df40a49) (ReplayFast.packedGroup 3 0x1837b8000608960001822a800060dd200018367800060be2000182f6800060bd20001830d800060bca00018309800060bc200018302800060d66000182ef800060c22000182f1800060c32000182f3800060bd6000182f7800060d6200018235800060bfa000182fa800060bee0001822380006088a000183728000608c6000181648000605820001816580006068a000181a98000601c20001806f80006066e0001819f800060a4a000183068000608b20001811a800060eda000182288000608f60001801780006006e000182e6800060036000180008005e07fa001782ee8005e0026001782fc8005e0bf6001783c68005e01de001780768005e0d86001782b38005e0e06001782048005e0a76))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb5000bc1104002f0009000bc001c002f0095000bc03a4002f014d000bc0474002f0529000bc105c078d0001822b800060e1200018236800060022000182dc80006089a0001838080006001e0001823380006016a00018220800060012000180038000600060001820e80006012a00018216800060e62000182498000607fe00018382800060dfa) (ReplayFast.packedGroup 1 0x2f05f7000bc0004002f0587000bc115c002f0709000bc11b4002f0011000bc16e4002f044d000bc1c04002f000f000bc119c002f))))
def a10 : List (Nat × Nat) := [(0,0x78833016c09002c00d8032010), (8,0x7f03c416c09002c00d8032010), (9,0x2000ff07883b81d60de0680304142041), (11,0x7c03c416c09002c00d8032010)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1783988005e08da001783748005e0d9e001782f88005e0bda001782f48005e0c360017822b8005e08aa001782258005e0d66001782ef8005e0c22001782b68005e00ea001782098005e0c2e00178282806b2000f04330003c0004000f000f0003c119c000f00950003c10b4000f07310003c1c24000f07010003c1be4000f04570003c1154000f044b0003c1acc000f05df0003c1844000f05e30003c1864000f05e70003c17ac000f05ef0003c11b4000f06e90003c17dc000f04450003c161c000f04610003c0484000f00c50003c02fc000f046f0003c001c002f0465000bc1c9c002f0759000bc0044002f02fb000bc11a4002f035b000bc078400c900118236800460dd20011822b8004608aa00118225800460d66001182ef800460c22001182f1800460c32001182f3800460bd6001182f7800460df2001183808004608ca00118393800460002001182fb800460b0e001182308004602420011823780046001e00118233800460bf6001181f580046022e0011836280046088a0011805f80046018a0011822080046084200118398800460dfa0011837b80046089a00118367800460be2001182f6800460bd20011830d800460bca00118309800460bc200118302800460a8a0011819b800460642001181258004608e2001182298004603ba001180d380046010e0011831c80046038e001180e9803ca000f00010003c1184000f01210003c11bc000f05f70003c1114000f00c50003c10cc000f07090003c115c000f04550003c112c000f06b30003c177c000f06110003c178c000f06190003c179c000f05eb0003c17bc000f06b10003c11b4000f046b0003c17f4000f05f50003c1c14000f060d0003c1494000f04410003c0254000f042d0003c1cc4000f07010003c1bf4000f06f90003c1bdc000f044d0003c1ba4000f06cf0003c17c4000f05ed0003c17a4000f061b0003c1794000f06130003c1784000f06050003c18dc000f03750003c11a4000f035b0003c1174000f01e10003c0194000f00850003c01c4000f018b0003c000c000f07270003c196c0cc9000383988000e08ba000380388000e0e120003822b8000e08aa000382258000e0d66000382ef8000e0c22000382f18000e0c32000382f38000e0bd6000382f78000e0d62000382368000e08d6000382fe8000e0bea000383828000e0c1a000382928000e001e000382338000e0ee2000383b58000e0eda076e8000c003c000304670000c02540003042d0000c1cc4000304930000c0ffc000307090000c1c14000307010000c115c000304550000c112c000306b30000c177c000306110000c178c000306190000c179c000305eb0000c17bc000306b10000c11b4000306e90000c1b3c000305f10000c17b4000305e90000c186c000305e50000c11ac000305fd0000c17d40003044d0000c17dc000304470000c1114000300030000c1074000300070000c0024000300010008c11a4002306ef0008c17e4002304650008c1d3400230011000bc1104002f01e1000bc19a4002f0017000dc14940037060d000dc1db400370767000dc1d940037076f000dc117400370769000dc021400370539000dc0294003702f3000dc029c003702c1000dc1184003706e5000dc0d7c003700c7000dc01ec003705cd000dc09440dd9001783848005e08da001782358005e0bfa0017822b8005e08aa001782258005e0d66001782ef8005e0c22001782f18005e0c32001782f38005e0bd6001782f78005e0d62001780008005e08d2001783828005e0022001783348005e0e62001780f08005e089a001783808005e001e001782338005e0bee001780018005e0dde001782328005e0e9a001782fc8005e000e0017820e8005e012a001782168005e0926001783058005e0dfa0017837b8005e0dd2001783678005e0be2001782f68005e0bd20017830d8005e0bca001783098005e0bc2001783028005e0a46001782938005e0a56001783018005e05de0017817a8005e07f2001783618005e0af60017826b8005e08a60017822e8005e0c02001780438005e00e2001780308005e00d6001780568005e0312001780528005e0ce20017820a8005e09320017834c8005e093a001782318005e0c2e001783768005e0da604708008c11b40023044d0008c1c040023000f0008c119c002305f70008c000c002300010008c1bbc002304650008c1d34002305f90008c00240023041d0008c0254002307310008c1c24002304570008c11cc002305c50008c0044002f0523000bc14a4002f052b000bc0f1c002f03cd000bc0bbc002f02f5000bc0aac002f0297000bc1484002f04d7000bc0ce4002f017b02c6400460bee0011800180046000200118377800460bf20011823680046089a0011838080046001e001182338004608ca001183a68004608ae00118384800460b8a001183d08004608d20011800380046083a0011804a80046085a0011839880046092600118382800460dfa0011837b8004608960011822a800460dd200118367800460be2001182f6800460bd20011830d800460bca00118309800460bc200118302800460d66001182ef800460c22001182f1800460c32001182f3800460bd6001182f7800460d6200118235800460bfa001182fa800460a4a0011830680046085e001183b3800460eca001183b48004608ba001181fc800460d860011833a8004608a6001180418004602260011805280046015a001180c5800460e2a001180358004602fa001183388004608be00118206800460862001182318004605a205888000c0024000300070000c000c0003041d0000c003c000304670000c02540003042d0000c1cc4000304930000c0ffc000307090000c1c04000304570000c11340003046d0000c17dc000304450000c0044000304410000c02d4000305b90000c0004002f0587000bc1184002f00c7000bc005c00370343000dc0d440037008f000dc01ec00370525000dc116400370365000dc1db400370013000dc18d400370413000dc1a140145) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2382108008e001e002382338008e0e62002383848008e07da0023839d8008e06a6002382e38008e08ba0023822c8008e0eba002380428008e00de002380e7815f20037046d000dc1ba400370457000dc11540037044b000dc1acc003705df000dc1844003705e3000dc1864003705e7000dc17ac003705ef000dc1be400370701000dc119400370727000dc17dc003705fb000dc118c003706e5000dc10cc00370709000dc1ac40037046b000dc17f4003705f5000dc1c140037060d000dc11040037000f000dc119c00370095000dc10b400370731000dc1d6400370017000dc11a40037073b000dc0d3c00370353000dc11740037046f000dc116400370085000dc06440037004f000dc18940389) (ReplayFast.packedGroup 2 0x8e08da002383748008e08ae0023822a8008e0896002383598008e0bbe002383088008e0bc60023830c8008e0bce002382f58008e0bde0023837c8008e0e02002382328008e0e4e002382fb8008e0bf60023804a8008e088e002383728008e058a002382978008e0866002382208008e0002))))
def a11 : List (Nat × Nat) := [(0,0x16c09002c00d8032010), (1,0x5001fc0e606782d815c09004001c40dc04e01f00d8032010), (3,0x1de0e606f033416c09003f80d8032010), (8,0x3781a00ce06682d812007f03700d8032010), (11,0xb8030416c09004001c40dc068028013406c010), (13,0xef07303381980b604802000fe05002300d8032010), (17,0xf107783ac1bc0da067033016c09004001fc0ec036013006402000b)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b82f18006e0c32001b82f38006e0bd6001b82f78006e0df2001b82368006e0dd2001b80008006e08c2001b808b8006e0d8a001b82fb8006e088a001b80658006e0dca001b80018006e0e12001b82928006e000e001b82108006e001e001b82338006e012a001b82168006e0e62001b82498006e0e0a001b83588006e08d6001b82fe8006e07d2001b81a88006e06ca001b817d8006e0eda001b819b8006e067e001b822c8006e0c6a001b83758006e056a001b811a8006e0826001b832c8006e0e4e001b80508006e08a2001b83638006e0152001b823d8165a000f00010003c1084000f000f0003c119c000f00950003c1cc4000f07010003c1134000f046d0003c17dc000f04430003c0774000f01df0003c0224000f01e10003c11c4000f046f0003c11a4000f034f0003c1b94000f02fb0003c0c84000f00050003c0cfc000f06d700164000e001e000382338000e0e62000383808000e089a000382368000e00060007836b8001e08a6000780218001e010e000780038006e03be001b8016811ba000f046d0003c1134000f07010003c003c000f04670003c000c000f074d0003c1194000f06f70003c112c000f04550003c115c000f06e90003c1b3c000f05f10003c17b4000f05e90003c186c000f05e50003c184c000f05e10003c1814000f06fd0003c1b5c000f04530003c18e4000f07310003c021c000f04270003c10cc000f07090003c1acc000f05df0003c1844000f05e30003c1864000f05e70003c17ac000f05ef0003c1ac4000f046b0003c17f4000f05f50003c1c14000f060d0003c1104000f00010003c0254000f05f70003c1114000f0007000dc1cec0037045d000dc006c004700c50011c11840047034f0011c0d4c0047046f0011c1164004701910011c013c0047006f0011c0714004701cf00344006e08da001b822b8006e0e12001b80038006e0e76001b822e8006e001e001b82338006e0a4a001b82fb8006e089a001b83808006e0006001b83a68006e0bf6001b81f68006e0eda001b82328006e0dee001b82258006e08aa001b83748006e0d9e001b82f88006e0bda001b82f48006e0c36001b82f28006e0c26001b82f08006e0c0a001b837e8006e0dae001b82298006e0c72001b83988006e010e001b80218006e084e001b82978006e0866001b83598006e0bbe001b83088006e0bc6001b830c8006e0bce001b82f58006e0bde001b83588006e08d6001b82fe8006e0bea001b83828006e0c1a001b82208006e0df2001b83ad8006e0046001b82308006e0b0e001b82318006e0036002583a9800960d1a0025805d800960d8a00258322800960052069a8011c1194004700010011c0254004707310011c124c004705f70011c1114004701210011c02fc0047046f0011c03cc004700650011c0414004704590011c01bc0149000782368001e089a000783808001e001e000782338001e0006000783a68001e08ca000782138001e0866000780008001e012a000782168001e0e12000782fb8001e088a000783778001e000e002382c38008e08c2002381ad8008e06be0023805f8008e0eb200648003c17dc000f046d0003c1134000f07010003c003c000f04670003c000c000f074d0003c1194000f06ef0003c11a4000f07310003c1b5c000f04530003c021c000f05fb0003c109c000f04330003c1c24000f04570003c1154000f044b0003c1acc000f05df0003c1844000f05e30003c1864000f05e70003c17ac000f05ef0003c1ac4000f046b0003c17f4000f05f50003c1c14000f060d0003c1104000f00950003c10b4000f04630003c006c000f00170003c12dc000f01d700e24000e0866000383848000e08da0003822b8000e0a4a000382208000e012a000382168000e0e62000383828000e0e020003837e8000e0df20003837b8000e0896000382268000e08aa000383748000e0d9e000382f88000e0bda000382f48000e0c36000382f28000e0c26000382f08000e0c0a000383598000e0bbe000383088000e0bc60003830c8000e0bce000382f58000e0bde000383588000e08d6000382fe8000e0bee000382228000e000e000382318000e00460003831b8000e06ea000382348000e08ba000380f08000e010a000380388000e0ce2000380c58000e000600258393800960dde0025832d81cba004700950011c17dc004704470011c001c004706e50011c0b14004700010011c10840047000f0011c119c004707310011c17ec004700230012c110c004b009b0012c077c004b00890012c0cdc004b046f0012c092c0059002382328008e0bee002382fd8008e012a002382238008e000e002383728008e058a002383848008e08ae0023822a8008e0896002383598008e0bbe002383088008e0bc60023830c8008e0bce002382f58008e0bde002383588008e08da002382358008e0bfa002382fa8008e0e0a002383068008e0882002380008008e0842002380078008e08ce002383988008e0e020023837c8008e0dd200238011800960dde002581f6800960e76002581a780096000a0025819b8009608ba002582378009604960025812880096010a002580c8800960232002582298009608a20025836280096004206428011c0004004704210011c003c004704670011c0254004705f70011c111c004700070011c1b94004702c50011c17ec004705450011c1094004704650011c118c004707090011c11b4004704570011c14940047052f0011c10cc004704550011c112c004706b30011c177c004706110011c178c004706190011c179c004705eb0011c17bc004706b10011c11ac004705fd0011c17d4004707050011c1834004704410011c10b4004707010011c1bf4004706f90011c1134004706e90011c1b3c004705f10011c17b4004705e90011c186c004705e50011c184c004705e10011c1814004705f30011c006c0047049f0011c12ec004700bb0011c12dc0047060f0011c1a6c004705110011c008c004b04690012c005c004b01c10012c1d6c004b00350012c0f9c064d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xf0011c119c004700950011c10b4004707310011c124c0047046d0011c11ac004707050011c115c004704550011c112c004706b30011c177c004706110011c178c004706190011c179c004705eb0011c17bc004706b10011c1c240047060b0011c11d4004705ff0011c17f4004705f70011c161c0047034f0011c0d54004704630011c11a4004704590011c19a4004700770011c19c40047018b0011c1b44004700a50011c167c0047067903b64006e08da001b82268006e001e001b82338006e0e02001b836b8006e0e12001b822b8006e0a4a001b80038006e0882001b80008006e012a001b82168006e0e62001b82498006e0df2001b822a8006e0896001b83598006e0bbe001b83088006e0bc6001b830c8006e0bce001b82f58006e0bde001b83748006e0bee001b82228006e08c2001b83728006e018a001b800d8008e08d2002381ad8008e00ca002380c58008e0046002583b88009607d600258393800960bf6002583b981de2004700010011c10840047000f0011c119c004707310011c124c0047046d0011c1ba4004706cf0011c17c4004705ed0011c17a40047061b0011c115c004704550011c112c004706b30011c177c004706110011c178c004705f70011c111c0047076d0011c0294004700a10011c104c004700710011c01d40047024b0011c1874004706170011c162c004702670011c1414004704df01394006e0e02001b822b8006e08aa001b82258006e0d66001b82ef8006e0c22) (ReplayFast.packedGroup 0 0x47043b0011c001c0047))))
def a12 : List (Nat × Nat) := [(1,0x77839816c09003f80d8032010), (3,0x2d812008103f80d8032010), (13,0x7c83981900b604f82400fe03e01b0080032010), (17,0x3e41d60c905b02400fe03e01b0080032010)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x659000dc1c9c00370449000dc1b940037069d000dc0d140037045d000dc11a4003706ef000dc02140037065b03ba4000e001e000382338000e0e62000383848000e0e020003837b8000e08da000383748000e0d9e000382f88000e0bda000382f48000e08ae0003822a8000e0896000383598000e0bbe000383088000e0bc6000382268000e0bee000382928000e0006001b800d8008e082e002380408008e010a002380438008e08be0023830e8008e08a6002381358008e0dae002380148008e040a0023834f8008e0d3a002382688008e0aae0023811e8008e0456002382038008e056a002382898008e0bf60023820f8008e0e9e002382368008e0dd20023822b8008e08aa002382258008e0d66002382ef8008e0c22002382f18008e0c32002382f38008e0bd6002382f78008e0df2002383808008e089a002380078008e08ce002383988008e0036002380438008e08a60023836b8008e0e12002382928008e0d9e002382f88008e0bda002382f48008e010a0023830e8008e0ece002383938008e00460035837b800d600060035820b800d601020035822f800d604d600358014800d6040a0035834e800d609a60035834f800d604f200358003800d6088200358000800d60842003582f9800d60bee00358307800d60d8a00358106800d60aae0035811e800d6045a0035815a800d608a2003582fd800d606060035823d800d60936003583af800d6087200358054800d603a2003582cb80722005305470014c080c005306310014c1a7400530409012d4006e0e12001b822b8006e08aa001b82258006e0d66001b82ef8006e0c22001b82f18006e0c32001b82f38006e0bd6001b82f78006e0d62001b82368006e08d6001b82fe8006e0bea001b83828006e0c1a001b80038006e0882001b80008006e001e001b82338006e012a001b83988006e0e02001b837e8006e0df2001b837b8006e089a001b83748006e0d9e001b82f88006e0bda001b82f48006e0c36001b82f28006e0c26001b82f08006e0c0a001b82fb8006e088e001b800d800a608de002980c8800a602420029808c800a608c200298362800a60b0e00298162800a608c600298011800a6006a00298213800a60dae002983a6800a6038a00298229800a608ca002980e6800a603a600298021800a60c7200298068800a601e20029801d800a601760029801481a6a006b000f001ac119c006b0095001ac17dc006b0447001ac0004006b001b001ac11bc006b0121001ac1184006b02c5001ac008c006b02c1001ac1c04006b0457001ac1154006b044b001ac1acc006b05df001ac1844006b05e3001ac1864006b05e7001ac17ac006b05ef001ac1be4006b046d001ac1ba4006b0119001ac1b14006b05f3001ac183c006b0441001ac1c24006b06b1001ac11ac006b05fd001ac17d4006b0705001ac1834006b0191001ac0e2c006b0003001ac1494006b0007001ac1084006b042d001ac1cc4006b0493001ac0ffc006b0303001ac00d4006f0727001bc0714006f01cb001bc0744006f01d9001bc0664006f06e1001bc1224006f048f001bc11c4006f00370023c0284008f05450023c0f9c008f04250023c0c94008f03370023c1144008f024b0023c00cc008f00210229400de000200378210800de001e00378233800de080e00378002800de0652033c801ac0ff4006b06f7001ac115c006b044d001ac1194006b0769001ac1b0c006b04cd01084008e0e120023822b8008e08aa002382258008e0d66002382ef8008e0c22002382f18008e0c32002382f38008e0bd6002382f78008e0d62002382368008e08d6002382fe8008e0bea002383828008e0c1a002382928008e0e02002383748008e0d9e002382f88008e0bda002382f48008e089a002380b88008e02e6002382328008e0c3a002383a681d9a00370003000dc1c2400370457000dc11540037044b000dc1acc003705df000dc1844003705e3000dc1864003705e7000dc17ac003705ef000dc1ac40037046d000dc11ac003705fd000dc17d400370705000dc183400370525000dc003c00370467000dc0254003705f7000dc006c004706690011c008c006b0469001ac0d3c0dc9001b80078006e08ce001b83848006e08da001b822b8006e0a4a001b80128006e0002001b82108006e012a001b83988006e0e02001b83748006e0d9e001b82f88006e0bda001b82f48006e0c36001b82f28006e089a001b82258006e0d66001b82fb8006e088e001b800d800d6080e00358023800d6008600358376800d608a60035836b800d6006a00378002800de067600378162800de064606e4801ac001c006b000f001ac119c006b0095001ac115c006b0455001ac112c006b06b3001ac177c006b0611001ac178c006b0619001ac179c006b05eb001ac17bc006b06f9001ac1c04006b0607001ac11b4006b06e9001ac17dc006b0361001ac0fac006b03e1001ac11a4006b05f9001ac17ec006b0471001ac1c9c006b074f001ac02bc006b0323001ac0c74006b0463001ac1824006b016d0396400960e620025824e800960eda002581f0811c2004707010011c1bdc0047046d0011c1ba4004706cf0011c17c4004705ed0011c17a4004704570011c11540047044b0011c1acc004705df0011c1844004705e30011c1134004701710011c05cc004704650011c18740047074d0011c1d3c004702d10011c15ec05e1001b80078006e08ce001b83848006e08da001b822b8006e0a4a001b82fb8006e0046001b83728006e0e02001b822a8006e0896001b83598006e0bbe001b83088006e0bc6001b830c8006e0bce001b82f58006e0bde001b837c8006e0dd2001b80008006e08c2001b808b8006e0d8a001b80128006e003600358229800d6027600358222800d6018a00358001800d6000e00358220800d6012a00358216800d60e6200358249800d60a92003580e3800d60826003580eb800d600ca003581ad800d606ca0035817d818d2004b043d0012c069c004b04710012c0f84004b03690012c0c8401b1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1182f1800460c32001182f3800460bd6001182f7800460d6200118235800460bfa001182fb800460bf600118232800460a8a00118125800460cb20011821280046066e0011811f800460022002381f38008e043a0326800dc14ac0037052d000dc149c00370731000dc1c2400370705000dc1c04003706fd000dc1be4003706f7000dc112c0037044d000dc115400370457000dc11b4003706e9000dc1b3c003705f1000dc17b4003705e9000dc186c003705e5000dc184c003705e1000dc1814003706b3000dc177c00370611000dc178c00370619000dc179c003705eb000dc17bc003706b1000dc11ac003705fd000dc17dc00370447000dc1114003702f7000dc0bbc003702d3000dc136c0037) (ReplayFast.packedGroup 2 0x460dee001182268004608ae001180008004608420011823680046001e00118233800460e020011836b80046012a00118001800460a520011829580046083e0011818180046041a001182a3800460a2200118202800460e12001183828004608aa00118225800460d66001182ef800460c22))))
def a13 : List (Nat × Nat) := [(1,0x39816c09003f80d8032010), (8,0x6b834019c0be05b027c12008e03f80d8032010), (13,0x1d20e706f034019e0be05b024011c08b03f80d8040010), (18,0x7c83ac1c20b604800f406c010), (20,0x77039817c0b605782a814409f049021810802e)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5e90008c186c002305e50008c184c002305e10008c181400230011001ac11a4006b03db001ac0d4c006b05b9001ac0014006b0337001ac171c006b0459001ac004c006b039d001ac0d8c006b05f9001ac1e34006b03c9001ac0df4006b0417001ac0a8c006b0413001ac1644006b045d001ac02b4006b0175001ac196c006b004f0034400460e12001182368004608ae0011823780046000e0011829280046012a001182fb80046088e00118000800460242001182308004605960011816080046058a00118226800460e02001180078004608ce001180018004608e60011805a80046085a00118398800460dee00118374800460d9e001182f8800460bda001182f4800460c360011822a80046089600118359800460bbe00118308800460bc60011821a8004606ba00118008800d60bf2003582fd800d60dde003582e2800d60f0e00358011800d605ee003583cc800d60a660035816c800d6082600358038800d600ea003582a3800d60c3a0035803e8185a004705f70011c10d4004705f90011c1bbc004700030011c11cc004700010011c10840047000500d2400460e12001182368004608ae00118003800460a4a001182fb800460002001180908004608c2001182c38004608c600118374800460be60011822a80046089600118359800460bbe00118308800460bc60011830c800460bce001182f5800460bde0011837c800460e020011808c800460c1e0011828880046012a0011822380046058a0011836280046089a001180078004608ce001180018004608e60011805a80046084200118398800460dfa0011837b800460d9e001182f8800460bda001182f4800460c36001182f2800460c26001182f0800460c0a001181ef800460a8a0011800280046066e001182e380046084a0011811a8004604960011815580046073a001182288004608a60011838980046079200118010800460c5e001182328004608660011807d8004602720011831c800460dde00118068803d2000f00950003c17dc000f04470003c0004000f01210003c1184000f02c50003c11b4000f044d0003c1c04000f000f0003c119c000f00030003c11cc000f00b50003c1084000f07310003c14a4000f05270003c0d14000f034d0003c11a4000f04590003c07ac000f00770003c001c002303df0008c0cdc002302ab01e34001e08da000782358001e0bfa000783828001e08ae0007822a8001e0896000783598001e0bbe000783088001e0bc60007830c8001e0bce000782f58001e0bde000783588001e0e12000783058001e0a46000783018001e0006000782398001e001e000782338001e0bee000783cd817ea000700010001c02540007042d0001c1cc4000707050001c115c000704550001c112c000706b30001c177c000706110001c178c000706190001c179c000705eb0001c17bc000706b10001c1c240007060b0001c1c04000706f90001c11b4000706e90001c17cc0007046b0001c17f4000705f70001c1104000700070001c000c002305230008c180c002300230008c183c002306c50008c0044006b01ab001ac114c006b0087001ac04ec006b0035001bc11bc006f0121001bc1184006f0587001bc0d14006f034d001bc118c006f0469001bc1164006f0167001bc19a4006f0077001bc05f4006f01d700e3400d60e020035822b800d608aa00358225800d60d66003582ef800d60c22003582f1800d60c32003582f3800d60bd6003582f7800d60df200358236800d60dd200358001800d6004600358362800d60be600358307800d6002200358229800d6027600358398800d6010e00358021800d608d6003582fe800d60e0a00358358800d60e1200358305800d60a4600358301800d6035600358003800d600020035804a800d6085a00358249800d60bee00358222800d60686003581a4800d6069600358234800d608c20035822c800d60cd200358065800d600ee06c68011c0004004700950011c0464004701170011c11bc0047034902304004600360011823680046089a001180078004608ce00118380800460dae0011804a80046000600118295800460a52001180038004608820011800080046084200118216800460e6200118384800460e0a0011837b8004608ae0011822a80046089600118359800460bbe00118308800460bc60011830c800460bce001182f5800460bde001183588004608d6001182fe800460bee0011820f80046060600118106800460a8e001180088008e0d86002381018008e046e002382fd8008e08ca0023822e8008e066e002381f58008e07da002381f38008e0cb2002380428008e08de002382348008e0dde002382388008e0efe00238038815b2002306f70008c1134002304570008c0004002304210008c11b40023000f0008c119c002307010008c1b5c002300950008c000c002305290008c14ac0023041f0008c0c0c0023020d0008c151c0023046b0008c17f4002307050008c11540023044b0008c1acc002305df0008c1844002305e30008c1864002305e70008c17ac002305ef0008c1ac4002307090008c182c002305230008c180c002306e90008c1be4002306ff0008c06ac0023001b0008c149c002300070008c1104002307310008c17dc002300110011c105c004702390011c0cdc0047033d0011c0ab4004703290011c1094004705f90011c17ec004704710011c1964004707270011c0bdc004701c70011c0b4c004701db0011c118c0047016903944006e08da001b82268006e001e001b82338006e0e02001b836b8006e0002001b82108006e012a001b82fb8006e088e001b81628006e0e9e001b82308006e0dca001b82fd8006e0242001b816f8006e0496001b82378006e0032033a8008c1bdc0023044d0008c115c002300010008c10840023046d0008c003c002304670008c1c04002306d70008c0254002300030008c14a40023052b0008c107c002303030008c0834002305470008c1014002305270008c0044003702f7000dc006c004704d90011c101c047d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x7804a8001e0e62000782498001e07fe000783848001e0e0a0007837e8001e0df20007837b8001e08960007822a8001e08ae000783748001e0d9e000782f88001e0bda000782f48001e0c36000782f28001e0c26000782f08001e0c0a000783598001e0bbe000783088001e0bc60007830c8001e0bce000782f58001e0bde000783588001e0be6000782358001e0bfa000782fa8001e0bee000782238001e08de000780908001e0232000782308001e0c1e000782c38001e058a000782888001e000e00118292800460c1a00118008800d60886003580f5800d60eda00358002800d6066e003582e3800d608d2003581ce800d606c6003581a9800d60b72003581e4800d606fa0035822c800d600260035820b800d6082600358375800d60f1a00358051800d6054600358056800d608ba003580ba800d60cb600358027801a2002307090008c115c002304550008c112c002306b30008c177c002306110008c178c002306190008c179c002305eb0008c17bc002306b10008c11b40023046b0008c17f4002305f50008c1c140023046f0008c001c0023060d0008c1494002306e90008c17cc002306f90008c1c04002300010008c04640023060f0008c1444002300950008c17dc002304470008c0484002304610008c0b14002305870008c11340023000f0008c119c002300030008c11cc002300b50008c1084002307310008c124c002303ff0008c1bf4002306f70008c1b3c002305f10008c17b40023) (ReplayFast.packedGroup 1 0x782368001e089a000783808001e001e000782338001e0006000782398001e016a000780008001e0842))))
def a14 : List (Nat × Nat) := [(1,0x16c09003f80d8032010), (3,0x1f00b604800d8032010), (13,0x34416c09f04800d8032010), (17,0x2000d006002d812008003880d8032010)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11837c800460dee0011822a80046089600118359800460bbe00118308800460bc60011830c800460bce001182f5800460bde00118374800460d9e001182f8800460bda001182f4800460be600118307800460a260011818c80046067e0011819e800460886001181ed8004607ae001181e980046080e001182348004608de0011823880046092a0011808a80046093a0011831580046033e001183c9800460b3a001182bd81872001f05f70007c0014001f05fb0007c1d3c001f05f90007c10a4001f00010007c113c001f07310007c1c14001f04570007c1154001f044b0007c1acc001f05df0007c1844001f05e30007c1864001f05e70007c17ac001f05ef0007c1ac4001f07090007c182c001f07010007c11b4001f046b0007c17f4001f044d0007c1084001f030b0007c0c1c001f030d0007c086c001f04610007c1b94001f05130007c11bc001f05810007c1254001f04430007c0f6c001f03d30007c11a4001f06ef0007c11c4001f066b0007c057c001f062b0007c068c001f017f0007c1e44001f016503014001608da00058226800160e020005805a8001608520005800080016089e000582fb8001607be0005812980016000a000f83488003e066e000f819c8003e0dca000f81838003e063205128002c0004000b044f0002c094c000b04fb0002c0f7c000b046d0002c1134000b07010002c02d4000b04410002c1cc4000b07090002c1c14000b06fd0002c1be4000b06f70002c112c000b04550002c115c000b06e90002c1b3c000b05f10002c17b4000b05e90002c186c000b05e50002c184c000b05e10002c1814000b06b30002c177c000b06110002c178c000b06190002c179c000b05eb0002c17bc000b06b10002c17cc000b046b0002c17f4000b05f70002c1074000b074f0002c1194000b00030002c11bc000b04950002c0014001f04210007c0c2c001f03070007c1184001f06e50007c183c001f05130007c0bec001f04690007c07ac001f066b0007c057c001f00070007c1874001f06d90007c0a6c001f03c70007c0f24001f04390007c0e24001f039f0007c065c001f05290007c11c4001f01a30007c1d540f01000780af8001e03d6000780588001e092a0007832d8001e00e2000782ba8001e031a000780d18001e01e6000782518153a000b07310002c11b4000b044d0002c1c04000b00b50002c0f7c000b00010002c113c000b04fb0002c094c000b00030002c11bc000b04950002c1d3c000b04650002c10a4000b07090002c1c14000b04570002c1154000b044b0002c1acc000b05df0002c1844000b05e30002c1864000b05e70002c17ac000b05ef0002c1ac4000b046b0002c17f4000b05f70002c111c000b04450002c0cec000b04250002c0b7c000b06e50002c118c000b02c50002c0bf4000b02c70002c11a4000b05b50002c0854000b02130002c1e0c000b066b0002c1144000b03fb0002c001c000b045d0002c003c000b04530002c01040009000f82368003e089a000f822b8003e0e02000f83848003e0002000f82278003e04a6000f827d8003e0bee000f82238003e016a000f82148003e07be000f819d8003e05be000f83728003e058e000f810a8003e000e000f822e8003e0426000f82728003e09da000f822a8003e0896000f83598003e0bbe000f83088003e0bc6000f830c8003e0bce000f82f58003e0bde000f83588003e08d6000f82fe8003e0e0a000f83a78003e08ca000f817e8003e08d2000f83358003e058a000f83c18003e08c6000f82128003e0006000f82378003e083a000f837b8003e040e000f81048003e053a000f82a38003e0a26000f82df8003e0452000f828e8003e08e2000f838b8003e051e045e8003c0f7c000f00b50003c10a4000f04410003c1b64000f029b0003c0f1c000f03c90003c1464000f057902894001609360005803880016010600058052800160152000580c580016005e0005807281532000704290001c00040007044f0001c17dc000704470001c10ec0007030d0001c0cec000702df0001c1b94000702c50001c0b1c000703950001c13d4042500018398800060e12000183808000608ae000182268000608da000182fb80006088e0001804a80006001e00018233800060002000382108000e00060005823980016016a000580038001607ae000580478001600460005800280046058a0011800d8004608c2001183728004608a60011816f8004600860011819d80046005a0011815580046029200118326800460a6e0011829381492000b00230002c0044000b00950002c11b4000b044d0002c1c04000b000f0002c119c000b00030002c11cc000b00b50002c001c000b03d70002c023c000b00010002c1084000b07310002c1c24000b04570002c17dc000b00050012c0cdc004b02510012c092c004b02ab0012c012c004b04510012c00b4004b064d0012c1194004b049b0012c149c004b06ef0012c0514004b05250012c1b94004b008b00a34008e0022002382348008e001e002382338008e0006002382398008e000e002381eb8008e08da002382268008e0e020023805a8008e0002002382108008e07fe002383988008e0bee002382fd8008e0e9e002380028008e067e00238011800960f1a002580f380096023e0025823880096064206e48008c02540023046d0008c1134002307010008c003c002304670008c000c002304730008c02d4002300070008c0f5c0023008f0008c0004002304210008c1cc4002304930008c1c24002306f90008c115c002304550008c112c002306b30008c177c002306110008c178c002306190008c179c002305eb0008c17bc002306e90008c1b3c002305f10008c17b4002305f70008c0d3c002303430008c16e4002304610008c1b94002305250008c045c002302fb0008c01ec002303650008c0094002306c50008c051c002300050008c0cfc002300130008c18d4002303a70008c1094002302350008c104c002306150008c1144002300a30008c009c0023047b0008c02a40065) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x6e90012c115c004b04550012c112c004b06b30012c177c004b06110012c178c004b06190012c179c004b05eb0012c17bc004b06f90012c0044004b06ff0012c17dc004b06e50012c1184004b000f0012c1c24004b00050012c17ec004b05c50012c1d3c004b05f90012c1134004b07010012c02d4004b04290012c1cc4004b07050012c1ac4004b060b0012c1b3c004b05f10012c17b4004b05e90012c186c004b046b0012c17f4004b04430012c0f6c004b03d70012c0f4c004b04690012c1bbc004b046f0012c11c4004b066b0012c057c004b04950012c1274004b04c50012c008c004b018b0012c0704004b001b0012c101c004b033d0012c1094004b066f0012c06d4004b01650012c05bc004b01a90012c180c004b06170012c197408bd002382348008e0e0a0023822b8008e08aa002382258008e0d66002382ef8008e0c22002382f18008e0c32002382f38008e0bd6002382f78008e0d62002383848008e0c16002382368008e08d6002382fe8008e02fe002383c88008e02ca0602800dc17dc003705fb000dc1cc4003706f7000dc11b4003706e9000dc1b3c003705f1000dc17b4003705e9000dc115c00370455000dc112c003706b3000dc177c00370611000dc178c0037044d000dc1e4c0037059d000dc15ec0c39001182fb800460dca0011823080046001e001182368004608ae0011838480046000a001182fd800460b8a001183a780046089a0011838080046016a00118214800460e62) (ReplayFast.packedGroup 0 0x12c11b4004b))))
def a15 : List (Nat × Nat) := [(0,0xb604800d8032010), (1,0x4001f20e106f03441700b6050024006c010), (2,0x3fc1c20c105b024006c010), (3,0xaa80ce04201e40e206e02c015c0a004f024810405e004), (7,0x3fc1c20d905b024006c010), (8,0x7f83841ac0c805b024006c010), (13,0xa003b81800b604802000e203c01c00d8040010), (17,0x170078033c16c09004001f40f206e034014006c010), (18,0x8083fc1c20c805b024006c010)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d8338800b60ec2017e800fc17dc003f0011000fc161c003f0463000fc0014003f05f9000fc0424003f0457000fc1154003f044b000fc1acc003f05df000fc1844003f05e3000fc1864003f05e7000fc17ac003f05ef000fc1ac4003f046d000fc11ac003f05fd000fc1c14003f066b000fc1094003f0027000fc003c003f0709000fc17ec003f05c5000fc1d3c003f044d000fc1c04003f00b5000fc10a4003f0441000fc0004003f044f000fc1cc4003f06fd000fc1be4003f06f7000fc1ba4003f06cf000fc17c4003f05ed000fc17a4003f061b000fc1794003f0613000fc1784003f0605000fc17d4003f0445000fc11bc003f0503000fc0f5c003f0337000fc101c003f0249000fc093c003f0453000fc1144003f0639000fc126c003f002d000fc171c003f0423000fc1474003f06c5000fc0f24003f03cd000fc04f4003f0417000fc0e0c003f060d000fc02e4003f002f000fc0a7c003f0615000fc007c006306870018c0094006300fd0018c037401f1002f822b800be08aa002f8225800be0d66002f82ef800be0c22002f82f1800be0c32002f82f3800be0bd6002f82f7800be0d62002f8236800be08d6002f82fe800be0e0a002f82fb800be0bf2002f8335800be0e62002f83c281172005b03d70016c14fc005b05bf0016c0e140735002780078009e0bee002780028009e0bf6002783a78009e08da002782268009e0e020027805a8009e0852002780008009e089e002783988009e08860027819f8009e004e002d80f5800b603ce002d8237800b608e2002d8281800b60a7e002d82df800b6070a039a8013c1cc4004f00010013c113c004f000f0013c11b4004f044d0013c1c04004f00b50013c17dc004f00050013c17ec004f074f0013c10a4004f04430013c0cdc004f024f0013c1144004f049b0013c17e4004f06f70013c112c004f04550013c115c004f06e90013c1b3c004f05f10013c17b4004f05e90013c186c004f05e50013c184c004f05e10013c1814004f06fd0013c0924004f04530013c18e4004f033f0013c1094004f04070013c0044004f05870013c118c004f07090013c1714004f04410013c1acc004f05df0013c1844004f05e30013c1864004f05e70013c17ac004f05ef0013c1be4004f06070013c11a4004f00270016c1254005b01e50016c11c4005b031b0016c1c4c005b06090016c105c005b01390016c0084005b003b0016c0094005b00ab0016c002c005b00a30016c185c005b041302d74009e08d2002783988009e0002002782278009e001e002782368009e089a002783808009e016a002782fb8009e000a002782fd8009e0e9e002782148009e08860027819b8009e049e002782288009e0936002782fc8009e0dee002782258009e08aa0027822b8009e0dd2002783678009e0be2002782f68009e0bd20027830d8009e0bca002783098009e0bc2002783028009e0dfa002781248009e08a60027831c8009e067e002782128009e080e002780088009e0b0e002782318009e0e12002782e28009e0df2002783598009e0bbe002783088009e0bc60027830c8009e0bce002782f58009e0bde002782f98009e08de002782818009e069e002781bd8009e072a002781cb8009e0702002782778009e09ce0027829f8009e0706002781c28009e0e8a002783a38009e04ea002782e38009e0a4a002783078009e07860027822d8009e0a3e0027829a8009e027a002780058009e004a0027800f8009e0516045e8012c00ec004b003f001840046001e001182368004608ae00118384800460bee00118002800460bf6001182e2800460e9e001182fc80046089a0011838080046016a001182148004608820011800080046089e00118398800460dfa0011837c800460dee001182258004608aa00118374800460d9e001182f8800460bda001182f4800460c36001182f2800460c26001182f0800460c0a00118359800460bbe00118308800460bc60011830c800460bce001182f5800460bde00118223800460dca00118008800960dfe002580128009e066e0027819f8009e080e002781248009e049e002781908009e05ca002782298009e08a2002782388009e0c720027809c8009e0936002780108009e004e002d80f2800b603ce002d8237800b608d2002d81c0800b606a2002d831a800b6011e002d822c800b60826002d801d800b60922002d80558028a004f07310013c0004004f044f0013c003c004f046d0013c1134004f07010013c02d4004f05f70013c0014004f05fb0013c1d3c004f04290013c0094004f03370013c093c004f04510013c126c004f06e50013c0cfc004f03210013c11c4004f04470013c0b94004f04070013c1184004f04570013c1c24004f05c50013c1104004f002d0013c10ec004f00270017c11a4005f03810017c0534005f05230017c14a4005f05a50017c0f34005f029500bd400b608da002d8374800b608ae002d822a800b60896002d8359800b60bbe002d8308800b60bc6002d830c800b60bce002d82f5800b60bde002d837c800b60022002d837f800b60002002d8227800b6001e002d8226800b60e02002d805a800b60bee002d8002800b60bf6002d83a7800b60852002d8012800b6066e002d8124800b608a6002d8127800b608a2002d8010800b60e62002d824d800b60bf2002d809c800b60dee002d8367800b60be2002d82f6800b60bd2002d830d800b60bca002d8309800b60bc2002d8302800b60dfa002d831c800b60dca002d819f800b60642002d8238800b6084a002d8203800b60882002d8384800b608de002d8281800b6028e002d81c2800b60736002d821e800b6072e002d821b800b6036a002d8047800b60376003a8013c17dc004f05f90013c0434004f04570013c1154004f044b0013c1acc004f05df0013c1844004f05e30013c1864004f05e70013c17ac004f05ef0013c1ac4004f046d0013c11ac004f05fd0013c1c14004f066b0013c10d4004f05fb0013c1cc4004f04950013c057c004f001b0013c062c0045) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5eb0015c17bc005706f90015c181c005706f70015c1ba4005706cf0015c17c4005705ed0015c0a7c005706af0015c18540057051b0015c125c005706090015c006c005701390015c00ac005f01af0310400b60e62002d824a800b60bee002d8008800b60b0e002d8231800b6000a002d82fc800b60212002d822b800b608aa002d8225800b60d66002d82ef800b60c22002d82f1800b60c32002d82f3800b60bd6002d82f7800b60d62002d8236800b608d6002d82fe800b60e0a002d8335800b6086a002d8013800b60e12002d82fd800b60b8a002d8374800b60d9e002d82f8800b60bda002d82fa800b60a4a002d8306800b602b2002d8017800b6053e002d830a800b6092e002d800d800b60316) (ReplayFast.packedGroup 2 0x15c17dc005700050015c17e4005700110015c161c005704630015c034c005707310015c007c005704950015c1094005700270015c11b4005704570015c1c24005705fb0015c17140057074f0015c1134005707010015c02d4005704550015c112c005706b30015c177c005706110015c178c005706190015c179c0057))))
def a16 : List (Nat × Nat) := [(8,0x3fc1c20c805b024006c010), (15,0xff070837416c09003c01c406c010), (18,0x4f02700bc05c01f00f004001f00e806801c00c), (19,0x3fc1c20b6048020406c010), (21,0x1fe0e106e831817e0b605782400e206b01b008003e010), (22,0xff073038417e0b604801e40e203e01b008002000e)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f82f38007e0bd6001f82f78007e08da001f83748007e0be6001f82268007e0bee001f80078007e07b2001f82378007e092a001f82628007e0022001f82308007e0b0e001f82318007e02da001f82ec8007e0cde001f83548007e037e001f82328007e0b36001f82e28007e0c1e001f83628007e0576001f809a8007e05de001f83618114a0023011b0008c18ac002301a1009f4003e0e62000f82388003e093a000f80028003e08ce000f83d18003e03de000f83828003e08ae000f822a8003e0896000f83598003e0bbe000f83088003e0bc6000f830c8003e0bce000f82f58003e0bde000f83588003e0e12000f83058003e0e02000f837c8003e08da000f83748003e08d6000f82fe8003e0bee000f82fc8003e0bf6000f83548003e0cd6000f82e28003e0ad6000f80a88003e031e000f80df8003e0036000f82428003e0bb2000f80d88003e08c6000f80b28003e0b0e000f83368003e0c06000f82308003e02b6000f83b0815b2000b00010002c113c000b07310002c1c24000b07010002c115c000b044d0002c11b4000b05f70002c10a4000b00b50002c0014001f05fb0007c1d3c001f05c50007c003c00230011000fc161c003f0463000fc009c003f001f0016c0cfc005b033d0016c0f6c005b03d70016c0f4c005b04070016c093c005b04690016c11bc005b04710016c1144005b04950016c1314005b049d0016c04cc005b016d0016c06c4005b01bd000d4007e004e001f80078007e0bee001f80028007e0bf6001f83a78007e0bf2001f82368007e089a001f83808007e016a001f82148007e0882001f80008007e089e001f83988007e08ae001f822a8007e0896001f83598007e0bbe001f83088007e0bc6001f830c8007e0bce001f82f58007e0bde001f837c8007e0c0e001f837e8007e0dee001f83748007e0d9e001f82f88007e0bda001f82f48007e0c36001f82f28007e0c26001f82f08007e0c0a001f82128007e003e002d8234800b607b6002d819b800b6080e002d8124800b6049e002d8229800b608a2002d831c800b60936002d8016800be0636002f8389800be0c12002f820b800be0272002f8010800be0076002f801f800be0156002f8019800be090600a08016c1cc4005b00010016c113c005b000f0016c11b4005b044d0016c1c04005b00b50016c17dc005b00050016c17ec005b074f0016c10a4005b001f0016c11a4005b03db0016c0cdc005b024f0016c1144005b049b0016c101c005b04250016c009c005b00110016c161c005b04630016c115c005b07090016c1714005b04410016c11c4005b05c70016c1444005b051d0016c0f24005b03cd0016c105c005b002b0016c0dec005b03810016c104c005b04310016c09d4005b009f0016c116c005b00a90016c06f4005b073f0016c123c0cdd002b821c800ae069e002b81a280e22003f0425000fc009c003f05f7000fc0044003f0587000fc118c003f041b000fc003c003f0005000fc17ec003f074f000fc17e4003f046d000fc1134003f0701000fc02d4003f0429000fc0004003f044f000fc1cc4003f0709000fc1c14003f0457000fc1154003f044b000fc1acc003f05df000fc1844003f05e3000fc1864003f05e7000fc17ac003f05ef000fc1ac4003f046b000fc17f4003f0435000fc19ac003f0109000fc007c0057002b0016c101c005b03370016c0f4c005b04710016c1274005b016d0016c1314005b01b10016c0704005b017f0016c1534005b07910016c10b4005b00550016c1494005b04590016c0af4005b01f70166400ae0bee002b8002800ae0bf2002b837e800ae0dee002b8225800ae089a002b822a800ae08ae002b8236800ae0dd2002b8367800ae0be2002b82f6800ae0bd2002b830d800ae0bca002b8309800ae0bc2002b8302800ae005a002b831c800aa005b04250016c009c005b05f70016c0044005b05870016c003c005b046d0016c115c005b07090016c0014005b05fb0016c1714005b074f0016c1134005b07010016c02d4005b04290016c0004005b044f0016c1bdc005b04530016c1b0c005b02490016c1e54005b03370016c1e5c005b03d30016c1b7c005b07410016c147c064d002b800f800ae0bee002b8008800ae0b0e002b8231800ae000a002b82fc800ae0212002b822b800ae08aa002b8225800ae0d66002b82ef800ae0c22002b82f1800ae0c32002b82f3800ae0bd6002b82f7800ae0d62002b8236800ae08d6002b82fe800ae0e0a002b8335800ae086a002b8212800ae004e002b8384800ae0bf6002b82e2800ae0e62002b837b800ae0dd2002b8367800ae0be2002b82f6800ae0bd2002b8226800ae0056002d820b800b60106002d830e800b60af6002d83bd800b6005a002f8238800be093a002f80b6800be098a002f83c0800be038201b08016c17dc005b00050016c17ec005b04410016c0f4c0e25002b8013800ae0bee002b8008800ae0b0e002b8231800ae08da002b822b800ae0e12002b8002800ae0bf6002b82e2800ae0882002b8015800b6005a002f80b6800be08e2002f81e981c4a005b05f70016c17e4005b01090016c115c005b04550016c112c005b06b30016c177c005b06110016c178c005b06190016c179c005b05eb0016c17bc005b06b10016c11b4005b046b0016c17f4005b07050016c19ac005b05fb0016c1cc4005b06f70016c1ba4005b06cf0016c17c4005b05ed0016c17a4005b044d0016c1114005b002d0017c1874005f057b0017c1dec005f059f0017c062c0a99002d8038800b60db6002d80c58167a0057001f0015c17dc005700110015c161c005704630015c0014005705f90015c0424005700270015c17ec005707310015c1c14005704570015c11540057044b0015c1acc005705df0015c1844005705e30015c1864005705e70015c17ac005705ef0015c1ac4005707090015c182c0057046d0015c11ac005705fd0015c11140057002d0015c148c005702bd0015c180c005701670015c00ac005f045d0017c01c4005f06db0017c062c0b3d) (ReplayFast.packedGroup 3 0x3181fe800c6041e0031801e800c607e20031823c81a6a005f05030017c10ec005f04dd0017c0fcc005f01f30017c0334005f05470017c10b4005f01fd0017c0894005f03990017c13bc0461002d826e800b60426002d810c800b603e6002d81fe800b60a8e002d8107800b60452002d80fe808ca004f00010013c113c004f04dd0013c0014004f07310013c1c04004f06f70013c115c004f044d0013c0adc004f04fb0013c0f64004f06f50013c0c4c004f05470013c16d4004f04cb010c4007e0e62001f82388007e093a001f80028007e08ce001f83d18007e03de001f83848007e0e02001f837c8007e0dee001f822b8007e08aa001f82258007e0d66001f82ef8007e0c22001f82f18007e0c32))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2d82f1800b60c32002d82f3800b60bd6002d82f7800b60e02002d837c800b60bee002d82fc800b60d52002d82c3800b608c2002d8367800b60be2002d82f6800b60bd2002d830d800b60bca002d8376800b60dfa002d837b800b6089a002d8309800b60bc2002d8302800b6005a002f8122800be08a6002f831c800be01f2002f8017800c60ad2) (ReplayFast.packedGroup 1 0x2d8000800b6089e002d8281800b608da002d8374800b608ce002d822b800b608aa002d8225800b60d66002d82ef800b60c22))))
def a17 : List (Nat × Nat) := [(2,0x1fe0e105b024006c010), (7,0x1fe0fc06002d812007102e00d8040010), (8,0x7c038010007d03c81c40c205c0280124070020), (15,0x8083fc1f80de06802d812007102e00d8040010), (19,0x4041fe0d6064030416c09d048016006c010), (21,0x3dc1e40f107483581920b6), (22,0x53829011e07c83d81c00dc06d83601ac0cd06002d815209003701600a004601b0080038010)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x358238800d6006e0035827d800d607b20035837a800d6012e00358237800d6006a003d82a3800f6098a003d80d1800f6040e003d8018800f60d1e0460801bc115c006f046d001bc1ba4006f06cf001bc17c4006f05ed001bc17a4006f061b001bc1794006f044b001bc1acc006f0005001bc119c006f0731001bc0124006f06ed001bc0114006f0453001bc101c006f07a3001bc07bc006f0435001bc1c24006f0705001bc1c04006f06fd001bc1bdc006f044d001bc1154006f0613001bc1784006f0605001bc177c006f0611001bc178c006f0619001bc179c006f05eb001bc17bc006f06b1001bc11ac006f05fd001bc17dc006f05f9001bc17ec006f066b001bc1714006f06c3001bc1d04006f0795001bc105c006f02a1001bc0a8c006f0615001bc1174006f065b001bc1c74006f0189001bc05e4006f056d001bc1b34006f0165001bc118c006f066d001bc161c006f015b0230400d608e20035822b800d608da00358374800d60d9e003582f8800d60bda003582f4800d60c36003582f2800d6089600358359800d608ce00358398800d6009200358376800d6008a00358229800d6080e003583d1800d603de0035821a800d60e1200358382800d60e020035837b800d608aa003582ef800d60c22003582f1800d60c32003582f3800d60bd6003582f7800d60d6200358235800d60bfa00358226800d608de003581f7800d6055a0035804c800d60e82003583c0800d60cd604648017c115c005f046d0017c1ba4005f06cf0017c17c4005f05ed0017c17a4005f061b0017c1794005f044b0017c1acc005f00050017c119c005f07310017c0124005f06ed0017c0114005f04530017c101c005f01ef0017c1c24005f07010017c1bdc005f04550017c177c005f06110017c178c005f06190017c1134005f05f70017c0f3c005f03d50017c11bc005f05fb0017c1254005f05c50017c1b0c005f07410017c1e54005f04170017c0a84005f0677030a4007e000a001f82338007e0f46001f83988007e03de001f83848007e0e02001f837c8007e0dee001f82368007e0dd2001f83678007e0be2001f82f68007e0bd2001f830d8007e0bca001f822b8007e08aa001f82258007e0d66001f82ef8007e0c22001f82f18007e0c32001f82f38007e0bd6001f82f78007e089a001f82fb8007e005e001f82128007e003e003581e7800d607aa003581d8800d6075a003581d9800d608de003582fc800d60bf60035824a800d60d52003582e2800d60ad6003580a8800d603420035800d800d609120035824b800d609320035824d800d6006a0037822f800de0c2e00378376800de0a8e003780fd800de044600378134800de0d56003782c880a32005f00050017c119c005f07a30017c1cc4005f01ef0017c1c24005f07010017c1be4005f04570017c1154005f044b0017c1acc005f05df0017c1844005f05e30017c1864005f05e70017c17ac005f05ef0017c11b4005f06e90017c17dc005f002f001bc0f3c006f03d5001bc11bc006f05f9001bc17ec006f06a9001bc1714006f0037001ec154c007b0143001ec0444007b011b001ec1b14007b0461001ec048c007b05870231400de0e6200378237800de092a003782fb800de0bf6003780f7800de000200378227800de0dee00378236800de0dd200378367800de0be2003782f6800de0bd20037830d800de0bca0037822b800de08aa00378225800de0d66003782ef800de0c2200378226800de02a2003780d0800de00360037820a800de09120037824b800de09320037824d800de08be0037830b800de0dda0037826e800de006a003782a3800de03f600378111808c2006b0731001ac07bc006b046f001ac1254006b0031001ac1184006b0001001ac113c006b0701001ac1be4006b0457001ac1154006b044b001ac1acc006b05df001ac1844006b05e3001ac1864006b05e7001ac17ac006b05ef001ac11b4006b06e9001ac17cc006b01f5001ac0afc006b0033001ac1084006b0111001ac0b34006b060f001ac10b4006b020b001ac0664006b04390181400ce0e6200338237800ce092a00338384800ce0e0a0033822b800ce08aa00338225800ce0d66003382ef800ce0c22003382f1800ce0c32003382f3800ce0bd6003382f7800ce0d6200338236800ce08d6003382fe800ce0bea003382ac800ce032a0033821c800ce085a003380ac800ce02c200338306800ce08b20033812c80d020063011b0018c057c0329002f8002800be08ce002f83d1800be0e62002f80f7800be086a002f8000800be089e002f8384800be0e0a002f822b800be08aa002f8225800be0d66002f82ef800be0c22002f82f1800be0c32002f82f3800be0bd6002f82f7800be0df2002f8380800be0c0e002f837b800be0d62002f8236800be0dd2002f8367800be0be2002f82f6800be0bd2002f830d800be0bca002f8235800be0bfa002f8226800be0bee002f8238800be093a002f800f800be0262002f8092800be025a002f8376800be0dfe002f8362800be0c12002f8231800be0b0e002f8230800be021e002f8013800be0bf2002f82fd800be07de002f8354800be0cd6002f8058800be0b8a002f8167800be0a06002f80a0800be02a2002f80c7800be02ae002f80df800be0036002f8316800be090a002f8018800be0a8e002f8371800ba006301fd0018c0894006302e70018c0c5c006304310018c10f4036d002f8236800be0dd2002f822b800be08aa002f8225800be0d66002f82ef800be0c22002f82f1800be0c32002f82f3800be0bd6002f82f7800be0e02002f837c800be0d52002f83d1800be0002002f8227800be0e62002f8382800be0dfa002f837b800be089a002f8367800be0be2002f82f6800be0bd2002f830d800be0bca002f8309800be0bc2002f8302800be0d62002f8235800be0bfa002f81f8800be0d36002f8017800c608a6003181038176a005f066b0017c07bc005f06390017c03e4005f00d70017c11e4005f066d0017c16f4005f015b0017c02340ad9) (ReplayFast.packedGroup 3 0x61b0017c1794005f06130017c1784005f06050017c1acc005f05df0017c1844005f05e30017c1864005f05e70017c17ac005f05ef0017c1ac4005f046b0017c17f4005f05f70017c101c005f00450017c0124005f04530017c1bb4005f00350017c0f54005f002f001ec17e4007b05fb001ec02b4007b066b001ec1714007b06c3001ec1d04007b0795001ec105c007b02a1001ec0a8c007b0615001ec1174007b065b038e400d608ae00358236800d60dd200358367800d60be2003582f6800d60bd20035830d800d60bca00358225800d60d6600358002800d608ce00358398800d6009200358376800d6008a00358229800d603de00358000800d6089e0035837b800d6089a003582fb800d6088e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3581ea800d607b200358238800d608de0035824e800d6092a00358262800d60bb200358231800d60b0e00358230800d60236003580af8150a005f00050017c119c005f07310017c1c24005f07050017c1c04005f06fd0017c1bdc005f044b0017c1134005f04550017c115c005f046d0017c1ba4005f06cf0017c17c4005f05ed0017c17a4005f) (ReplayFast.packedGroup 1 0xd6005e00358002800d608ce003583d1800d60e62003580f7800d60e0200358226800d608da003582fb800d6084e003582db800d60bf6))))
def a18 : List (Nat × Nat) := [(15,0x2020ff06f034016c09003880d8040010), (23,0x8083fc16c09003880d8042010), (24,0x17807c02000f20740388184092038), (25,0x17807c03b818c0b6048021c100074038816006c010), (26,0x8083fc1be0b604801c406c010), (27,0xff06002d812007d03880d8042010)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x270017c11bc005f04950017c00bc006704710019c1c4c0067029d0019c1e94006704530019c038c006701430019c166c006701350362400be0e62002f824a800be08da002f822b800be0e12002f82e2800be089a002f8380800be0b6e002f82fb800be003e002f82fc800be0f42002f800d800be000a002f8233800be0f46002f80f7800be0882002f8382800be0df2002f822a800be0896002f8359800be0bbe002f8308800be0bc6002f830c800be0bce002f82f5800be0bde002f8358800be0dd2002f82f9800be08d6002f82fe800be0bea002f8096800be02da002f8262800be0b36002f83d2800be0cde002f8307800be0e1e002f80e1800be070e002f838d800be02b2060c8013c17dc004f05870013c118c004f046d0013c115c004f07090013c1714004f044d0013c1c04004f05b70013c006c004f00050013c119c004f07a30013c1cc4004f01ef0013c10d4004f04410013c0004004f044f0013c1c14004f06fd0013c112c004f04550013c1ba4004f06cf0013c17c4004f05ed0013c17a4004f061b0013c1794004f06130013c1784004f06050013c1acc004f05df0013c1844004f05e30013c1864004f05e70013c17ac004f05ef0013c1ac4004f046b0013c17f4004f064d0013c0c3c004f04170013c0a6c004f029d0013c0a5c004f045d0013c114c004f06150013c19d4004f000d0013c01c4004f071d0013c0624004f00170013c05e4004f042d0013c05b4004f073902384007e0036001f80028007e08ce001f83d18007e0e62001f80f78007e08ae001f822a8007e0896001f83598007e0bbe001f83088007e0bc6001f830c8007e0bce001f82f58007e0bde001f837c8007e0e02001f83038007e08da001f83748007e0d9e001f82f88007e0bda001f82f48007e0c36001f82f28007e0d52001f83648007e0ad6001f82a98007e0dda001f82128007e025a001f80918007e08e2001f83628007e0c12001f82878007e0222001f81cf8007e08de001f829f80eea00370005000dc119c003707a3000dc1cc4003701ef000dc10d400370709000dc1c04003706f9000dc115c00370455000dc112c003706b3000dc177c00370611000dc178c00370619000dc179c003705eb000dc17bc0037046d000dc1ba4003705f7000dc00bc00370035000dc007c0037003d000dc171400370027000dc0f3c003703d5000dc11bc003705f9000dc1aa40037002d000dc118400370587000dc118c0037001b0019c15ac006705530019c048c0067011103624006e0bee001b82238006e005e001b801a8006e003e001b80028006e08da001b822b8006e0e12001b821a8006e08ce001b83d18006e007a001b82e28006e004e001b81e78006e07aa001b80168006e08c2001b81618006e058e001b82fc8006e05d2001b81768006e05d6001b83988006e08de001b824a8006e0756001b80f78006e0002001b82278006e0e02001b837c8006e0dee001b83748006e0d9e001b82f88006e0bda001b82f48006e0c36001b82f28006e08aa001b82258006e0d66001b82ef8006e0c22001b82f18006e0c32001b82f38006e0bd6001b82f78006e0be6001b82268006e02a2001b80d08006e00360033820a800ce09120033824b800ce09320033824d800ce08be0033830b800ce0dda0033826e800ce0082003382a3800ce07e2003380198010e0222004383078010e04160043810b8010e0ace004381818010e09c20043827f8010e0812004381e08010e070e004381488010e04ba0043813381492008303f50020c07ec008302230020c09a403f1002d8236800b60dd2002d8233800b608ae002d822a800b60896002d8359800b60bbe002d8308800b60bc6002d830c800b60bce002d82f5800b60bde002d8380800b60df2002d82fb800b60bf2002d8354800b60e62002d8237800b6092a002d83d1800b603de002d808d800b602be002d82aa800b60a86002d80a8800b60912001a8013c11b4004f04570013c1c24004f05f70013c0014004f04350013c119c004f07a30013c00bc004f00350013c007c004f003d0013c1714004f07310013c07bc004f00010013c113c004f07050013c1154004f044b0013c1acc004f05df0013c1844004f05e30013c1864004f05e70013c17ac004f05ef0013c1be4004f07010013c181c004f06b10013c1ba4004f06cf0013c17c4004f05ed0013c17a4004f061b0013c1794004f046b0013c17f4004f044d0013c111c004f04710013c1274004f00270016c17e4005b03ef0016c003c005b06a90016c19ac005b05030016c0e34005b04250016c04c4005b01250016c04b4005b06ed0016c1bfc005b06c50016c1824005b04630016c1374005b05870016c0b8c005b04610016c043c005b00b10016c0504005b01510016c052c005b018f0016c054c005b01570016c006c005b062d0016c11fc005b04590016c00b4008303910020c00fc008306170020c142c008304df0020c08c4008304f70020c089c050d003f803a8197a004f04710013c00bc004f00350013c007c004f00050013c119c004f07a30013c1cc4004f01ef0013c1be4004f046d0013c1ba4004f06cf0013c17c4004f05ed0013c17a4004f061b0013c1794004f04570013c1154004f044b0013c1acc004f05df0013c1844004f05e30013c1864004f05e70013c17ac004f05ef0013c0adc004f03d90013c11bc004f04950013c1314004f003f0013c1184004f011b0013c0044004f01310013c0494004f06ed0013c1bfc004d003f8000800fe089e003f827d800fe0e62003f8238800fe093a003f8233800fe0f46003f80f7800fe0e02003f837c800fe08ae003f822a800fe0896003f8359800fe0bbe003f8308800fe0bc6003f830c800fe0bce003f82f5800fe0bde003f8236800fe0dd2003f82fb800fe088e003f82c3800fe058e003f8161800fe08c6003f82da800fe0426003f8096800fe02da003f82ec800fe08a2003f81fd800fe0cde003f80dc800fe037e003f8339800fe0b36003f825881b12007b0301001ec161c05fd) (ReplayFast.packedGroup 3 0x3382fe800ce0bee00338222800ce080e00338022800ce009200338229800ce0dda00338361800ce0f2a003383a0800ce082e0033814e800ce054200338151800ce0bf20033830a800ce08ba00338354800ce0cd60033832d800ce0e3a003380c4800ce0206003382a6800ce0ae60033806d800ce02ce0033807c800ce0966066c8017c17dc005f05870017c118c005f046d0017c115c005f07090017c1714005f044d0017c1c04005f05b70017c006c005f00050017c119c005f07a30017c1cc4005f01ef0017c1104005f06f90017c1154005f044b0017c1acc005f05df0017c1844005f05e30017c1864005f05e70017c17ac005f05ef0017c1ba4005f04450017c007c005f05f90017c1e84005f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x338233800ce0f4600338398800ce03de00338382800ce0e020033837e800ce0df20033837b800ce089600338226800ce08aa00338374800ce0d9e003382f8800ce0bda003382f4800ce0c36003382f2800ce0c26003382f0800ce0c0a00338359800ce0bbe00338308800ce0bc60033830c800ce0bce003382f5800ce0bde00338358800ce08d6) (ReplayFast.packedGroup 0 0xce08da0033822b800ce0e12003382e2800ce000a))))
def a19 : List (Nat × Nat) := [(13,0x4041fe0b604801c406c010), (15,0x2c00ff05b02400e204f02680d8040010), (19,0x1fe0f906783241820b604801c406c010), (22,0x3e01dc0e006002d812007102480d8040010), (23,0x2c00ff067832416c09003880d8040010), (25,0xff06782d812007102680d8042010), (31,0x1d58e0617007202000e206e028012408202d), (32,0x1940bb056827411c08b)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x27825081b1200370457000dc11540037044b000dc1acc003705df000dc1844003705e3000dc1864003705e7000dc17ac003705ef000dc1ac40037046d000dc11ac003705fd000dc1c140037000f000dc11940037066b000dc1ba400370005000dc119c00370701000dc1be4003706a9000dc17dc003705fb000dc1e8c00370731000dc07bc00370435000dc1bf4003706f7000dc1134003706cf000dc17c4003705ed000dc17a40037061b000dc179400370613000dc178400370605000dc105c0037029d000dc0a5c0037029b000dc114c00370615000dc117400370639000dc01c40037071d000dc06240037010300604003e0036000f80028003e08ce000f83d18003e0e62000f80f78003e0002000f82278003e0e12000f83828003e0e02000f837b8003e08ae000f822a8003e0896000f83598003e0bbe000f83088003e0bc6000f830c8003e0bce000f82f58003e0bde000f83588003e08da000f83748003e0d9e000f82f88003e0bda000f82358003e0bfa000f82268003e0bee000f82db8003e0b8a000f80138003e08c2000f83728003e005e000f82fc8003e0cd6000f80198003e082e000f8007800b6006e002d8237800b6005a003d824a800f602be003d8022800f608a6003d8361800f60542003d83ca800f60c2a003d833b800f60316056e801bc10fc006f0441001bc00dc007b03cd001ec0e14007b0383001ec144c007b0525001ec0c7c007b0369006c400de0a7e00378281800de0876003781cf800de078600378289800de0612039a8007c00cc001f04170007c115c001f04550007c112c001f06b30007c177c001f06110007c178c001f06190007c179c001f05eb0007c17bc001f06b10007c11b4001f046b0007c17f4001f07050007c17dc001f002f0007c17e4001f066b0007c1ba4001f00050007c119c001f07010007c1be4001f06a90007c009c001f06e50007c1184001f07a30007c1cc4001f01ef0007c0004001f044f0007c1c24001f06fd0007c1bdc001f044d0007c1b3c001f05f10007c17b4001f05e90007c186c001f05e50007c184c001f05e10007c1814001f04710007c1274001f00370007c003c007b0425001ec04c4007b0125001ec1bb4007b06c5001ec1374007b010f001ec154c007b0151001ec052c007b018f001ec027c007b003f001ec01c4007b0617001ec1874007b01ff001ec142c007b02a3001ec08c4007b0453001ec1004007b0639001d400ce005e00338013800ce08c200338236800ce08ae00338384800ce0b8a00338226800ce0e02003382db800ce003600338002800ce088200338389800ce0e1e003381e4800ce08e20033801b800ce005a003381c1800ce011605248017c009c005f04610017c11b4005f04570017c1c24005f05c50017c1134005f07010017c16dc005f001b0017c0014005f04670017c1e8c005f07310017c07bc005f04350017c1104005f07050017c1154005f044b0017c1acc005f05df0017c1844005f05e30017c1864005f05e70017c17ac005f05ef0017c1ac4005f060b0017c1be4005f06070017c1ba4005f046b0017c17f4005f07a10017c00cc005f06610017c1c4c005f070f0017c0f24005f002f001ec11bc007b0471001ec10e4007b043d001ec068c007b01c3001ec1254007b011b001ec057c007b04c5001ec1924007b01b5001ec008c007b04bd001ec0494007b0603001ec0e940c1100338236800ce08ae00338384800ce0b8a00338226800ce0e02003382db800ce0f4200338000800ce089e0033827d800ce0bee00338013800ce0dca00338230800ce000a00338233800ce0f4600338398800ce03de00338382800ce08aa00338225800ce0d66003382ef800ce0c22003382f1800ce0c32003382f3800ce0bd6003382f7800ce0d6200338305800ce0dfa00338374800ce0d9e003382f8800ce0bda003382f4800ce0c36003382f2800ce0c26003382f0800ce0c0a00338235800ce0bfa00338223800ce082e0033814e800ce052e0033814d800ce08a60033830a800ce08ba00338022800ce0cea00338006800ce00e20033838e800ce015a003380c4800ce0ba20033801f800ce0e3e04588017c009c005f04610017c11b4005f04570017c1c24005f05c50017c006c005f00050017c119c005f07310017c07bc005f04410017c1c04005f044d0017c1984005f046f0017c1254005f015f038d4009e08da0027822b8009e0e12002782e28009e089a002783808009e0b6e0027800d8009e000a002782338009e0f46002783988009e03de002782208009e0e0a0027822a8009e0896002783598009e0bbe002783088009e0bc60027830c8009e0bce002782f58009e0bde002783588009e0dd2002783678009e0be2002782f68009e0bd2002782358009e0bfa002782fb8009e0b0e002782318009e0066002780178009e02a2002780c78009e037e0027801e8009e0f42002780138010e08de004380218011e0cea0047830e8011e0536004783898011e0792004782388011e087a004780968011e098a01b48021c17dc008705870021c118c008704350021c1c24008704570021c11540087044b0021c1acc008705df0021c1844008705e30021c1864008705e70021c17ac008705ef0021c1ac40087046d0021c11ac008705fd0021c005c008700350021c198c0087016700bc400f60bee003d82c3800f608c6003d8398800f60e0a003d822b800f608aa003d8225800f60d66003d82ef800f60c22003d82f1800f60c32003d82f3800f60bd6003d82f7800f60d62003d8236800f608d6003d82fe800f60bf2003d8335800f6006a003d82cf800f60d9a003d820b800f60e260470801ac10d4006b0001001ac113c006b0731001ac1c24006b046d001ac1ba4006b06cf001ac17c4006b05ed001ac17a4006b061b001ac115c006b0455001ac112c006b06b3001ac177c006b0611001ac104c006b0077001ac01d4006b0459001ac185c006b04ff001ac07dc006b04df001ac194c006b025f001ac1494006b042d001ac1d8402fd) (ReplayFast.packedGroup 3 0x44b0016c1acc005b05df0016c1844005b05e30016c1864005b05e70016c17ac005b05ef0016c1c04005b06f90016c003c005b04650016c1aa4005b07a30016c1cc4005b01ef0016c17dc005b04450016c007c005b01410016c118c005b00c90016c161c08c1002780ab8009e01fa002782368009e0dd2002782338009e08ae0027822a8009e0896002783598009e0bbe002783088009e0bc60027830c8009e0bce002782f58009e0bde002783808009e0df2002783548009e0e620027837e8009e0dee002782268009e0d9e002782f88009e0bda002782f48009e0c36002782f28009e0c26002782f08009e0c0a002782298009e008a0027831c8009e0076002782b58009e02820027801c8009e095e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x46d0017c1ba4005f06cf0017c17c4005f05ed0017c17a4005f061b0017c1794005f04570017c1134005f044b0017c1acc005f00490017c1bb4005f06f50017c151c005f002f0019c011408a5002f827d800be080a002f8373800be0b76002f8103800be0ac2002f8264808f2005b046d0016c1ba4005b00050016c119c005b04570016c1154005b) (ReplayFast.packedGroup 1 0x17c006c005f05f70017c003c005f05fb0017c0014005f04670017c0004005f044f0017c1cc4005f07010017c1bdc005f))))
def a20 : List (Nat × Nat) := [(7,0x3fc19e0b604801c406c010), (13,0x3fc17e0b604801c406c010), (19,0x53c1c00b604f024010005002780f806c010), (22,0x16007f82d812007103480d8040010), (23,0x3fc16c09003880d8042010), (26,0xb8033c1920b604802000e206e02800d8062010), (27,0x2000ff07e83e41e40ee07203781a80cd05f8288132092)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d82478163a007305f7001cc161c00730463001cc00bc00730441001cc11ac0073046d001cc1c1400730457001cc11540073044b001cc1acc007305df001cc1844007305e3001cc1864007305e7001cc17ac007305ef001cc1ac400730709001cc182c00730475001cc003c00730651001cc11a4007305b9001cc001400730467001cc00040073044f001cc1cc400730701001cc1be4007306e9001cc111c007302c5001cc0d3c007302cb001cc0d14007302c9001cc0df40073046f001cc1494007305b5001cc0d9c00730363001cc11440073045b001cc11c400730049001cc126c0d4d002f8220800be08d6002f8236800be0e0a002f822b800be08aa002f8225800be0d66002f82ef800be0c22002f82f1800be0c32002f82f3800be0bd6002f82f7800be0d62002f8384800be0c16002f823a800be001e002f8328800be08d2002f82dc800be0e02002f837b800be089a002f82fb800be088e002f8232800be0b6e002f8356800be005e0039801c800f606fa003d81bd800f60582003d81a2800f605ea003d829981492007305f7001cc00bc00730587001cc1c0400730709001cc111c007306f7001cc003c00730469001cc1194007306ad001cc11b40073044d001cc16dc00730001001cc113c007304fb001cc11040073046b001cc1c1400730457001cc11540073044b001cc1acc007305df001cc1844007305e3001cc1864007305e7001cc17ac007305ef001cc1ac40073060b001cc11d400730651001cc16e400730731001cc1bac007302a9001cc0a0c007303c7001cc1c8c00730381001cc0b2c007302c9001cc00ac00730519010a400be08ae002f8384800be08da002f8007800be08d2002f82dc800be089a002f8380800be08ca002f82db800be0f42002f82fb800be088e002f837b800be0d5a002f801c800be0882002f8235800be0e0a002f822a800be0896002f8359800be0bbe002f8308800be0bc6002f830c800be0bce002f82f5800be0bde002f8358800be0c16002f823a800be0ca2002f8398800be08c2002f8372800be007a002f8142800be0552002f822c800be0c9a002f81e3800be0792002f80178010e0922004382378010e05ae0043821c8010e087a004382388010e098a004380b18010e0702004380cc8010e0862004380e1806da007b05b9001ec0df4007b037b001ec0d94007b02d7001ec0d0c0a49003b8233800ee0066003b8236800ee0dd2003b822b800ee08aa003b8225800ee0d66003b82ef800ee0c22003b82f1800ee0c32003b82f3800ee0bd6003b82f7800ee0e02003b837c800ee0d52003b8398800ee03d2002c8010c104c0043000f0010c11a4004300050010c119c004300010010c113c004307310010c1c04004306f70010c11b4004306e90010c1b3c004305f10010c17b4004305e90010c186c004305e50010c115c004304550010c112c004306b30010c177c004306110010c1134004305f70010c101c004300450010c0124004300990010c114c004306ed0010c17ec004307410010c0a8c0043045d0010c01bc0043006d0010c1164004306170010c13fc0043063b0010c1b94004301f702b2400760e12001d8382800760e02001d837e800760dee001d822580076089a001d822a8007608ae001d8236800760dd2001d8367800760be2001d82f6800760bd2001d830d800760bca001d8309800760bc2001d8302800760d66001d82ef800760c22001d82f1800760c32001d82f3800760bd6001d82f7800760d62001d8235800760bfa001d82fb800760bf2001d82fd800760e82001d820b800760542001d8151800760c2a001d822e800760c7a001d832d8007600d6001d838a8007600be066c800ac0084002b001d000ac1b14002b0015034d400e6000a00398233800e60e62003980f6800e608de00398221800e608ae00398384800e608da00398007800e608d2003982dc800e6088200398380800e60dee00398226800e60bee00398223800e60bf200398232800e604f600398330800e60d5a00398372800e60552003981a780dea006705f70019c041c0067010b0019c118c006705870230400b608ce002d82b5800b6005a01408017c003c005f04690017c1104005f03d10389400b60e02002d837c800b608ae002d822a800b60896002d8359800b60bbe002d8308800b60bc6002d830c800b60bce002d82f5800b60bde002d8236800b60dd2002d82fb800b6025a002d8092800b608c6002d8362800b60b0e002d808781182003f05b9000fc1104003f03c7000fc0f24003f037d000fc0dec003f0531000fc14a40a49001b827d8006e049a001b828380ae2001f00050007c119c001f07310007c1c14001f07010007c1be4001f04570007c1154001f044b0007c1acc001f05df0007c1844001f05e30007c1864001f05e70007c17ac001f05ef0007c1ac4001f046d0007c1ba4001f046b0007c17f4001f05f70007c1114001f01ef0007c1e8c001f000f000dc1194003706a9000dc19ac0037002f000dc006c003f002d000fc0634003f018f000fc007c0067056b0019c0504006704630019c161c006704610019c043c006700bf0019c1b14006704ad007b4006e003600338000800ce089e003382fb800ce001e003382fd800ce09f600338398800ce0e120033837b800ce08da00338374800ce0d9e003382f8800ce0bda003382f4800ce0c360033822b800ce08aa00338225800ce0d66003382ef800ce0c22003382f1800ce089a00338209800ce00e20033803b800ce00ea0033830e800ce08b20033830b800ce0db2003383a1800ce0a0a0033826f800ce0c66003382a3800ce09aa06dc8016c00bc005b04570016c1154005b044b0016c1acc005b05df0016c1844005b05e30016c1864005b05e70016c17ac005b05ef0016c1ac4005b046d0016c11ac005b05fd0016c1c14005b000f0016c1194005b066b0016c1ba4005b00050016c119c005b07010016c1be4005b06a90016c1e8c005b07310016c07bc005b04350016c0304005b056d0016c055c0059) (ReplayFast.packedGroup 4 0x2e0bee000b82c38002e08c6000b80178002e0002000b82278002e09f6000b82208002e08d6000b82368002e0e0a000b822b8002e08aa000b82258002e0d66000b82ef8002e0c22000b82f18002e0c32000b82f38002e0bd6000b82f78002e0d62000b83848002e0c16000b823a8002e001e000b83288002e08d2000b82dc8002e000a000b82338002e0e62000b82238002e0072000b81bd8002e06fe000b81638002e0586000b82188002e0b6a000b82288002e0092000b824d8002e025e000b801e8002e0016004381b68010e08e2004380f48010e0076004380df8010e03620043821b8010e098a004381ca811ba001704630005c11b40017046b0005c17f4001707050005c115c001704550005c112c001706b30005c177c001706110005c178c001706190005c179c001705eb0005c17bc001706b10005c1c240017060b0005c180c001700d30005c04bc001707310005c0124001704310005c00cc001707010005c1be4001706e90005c116c001703730005c002c008707390021c039c0087046f0021c0554008701ed0364400f60e62003d824d800f6000a003d8233800f60092003d8019800f608da003d8374800f608ae003d822a800f60896003d8359800f60bbe003d8308800f60bc6003d830c800f60bce003d82f5800f60bde003d8380800f60df2003d8354800f6001e003d8234800f606ce003d81b1800f608b6003d8238800f60016003d80f4800f60076003d82b8800f6037e))
def a21 : List (Nat × Nat) := [(5,0x7f83241820b6058024006c010), (7,0x1fe0b604801c406c010), (10,0xe086b12aa03500a801f00e806c02e004), (13,0x2000c105f02c013a099), (14,0x4b81fe0c005b028013e09d04800d8060010), (15,0x4001fe0f207883901bc0d005f02c0144070), (16,0x3fc16c09001b00c4042010), (22,0x5801c00b604802000fa05e02800d8040010), (23,0x3fc1820b6048013806c010), (25,0x2d8120061028813c06c010), (29,0x16007002d812007d02780d8040010), (30,0x1fe0ed07582d812004f02680d803a010)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x449001ec0014007b0467001ec00cc007b0701001ec1be4007b06a9001ec1104007b060b001ec11d4007b000f001ec1944007b0469001ec16e4007b0001001ec113c007b066d001ec180c007b00b3001ec0d94007b00f3001ec0df4007b0157001ec040c007b02df001ec1c64007b001b001ec1144007b0049001ec00ec007b0471001ec0e7401b100398005800e608c200398398800e60bee00398223800e6088a00398017800e6089200398002800e608ce00398019800e608da00398374800e608ae0039822a800e6089600398359800e60bbe00398308800e60bc60039830c800e60bce003982f5800e60bde00398380800e60df200398354800e6001e00398234800e60e1200398382800e60dfa0039837b800e6089a00398367800e60be2003982f6800e60bd20039830d800e60bca00398309800e60bc200398302800e60d6200398235800e60bfa00398209800e6050a0039813f800e605060039822c800e608ba0039822d800e609220039823e800e60c7a0039832d800e60072003d8336800f60166003d80ae800f6009e003d8079800f601fe0052801cc1cc40073000f001cc11a400730283001cc116c00730499001cc1bdc007306fd001cc00bc0073044b001cc113400730455001cc115c0073046d001cc1ba4007306cf001cc17c4007305ed001cc17a40073061b001cc179400730613001cc178400730605001cc09fc0073045d001cc196c00730705001cc1acc007305df001cc1844007305e3001cc1864007305e7001cc17ac007305ef001cc1ac400730709001cc11ac007305fd001cc18f400730285001cc11640073047d001cc124400730413001cc002c00730461001cc17dc00730447001cc111400730449001cc001400730467001cc00cc00730701001cc1be4007306a9001cc16e400730441001cc017400730039001ec018c007b016b001ec1304007b0471001ec03d4007b0103001ec01ac007b0083001ec01fc007b0453001ec117c007b05bb0388400e600ce00398080800e60c520039807a800e6009a0039806b81a6a001707310005c17dc001704470005c11140017002f0005c1124001700050005c119c001700330005c11b4001706e90005c115c001704550005c112c001706b30005c177c001706110005c178c001706190005c179c001705eb0005c17bc001707010005c1be4001706a90005c1c240017000f0005c11a4001705b90005c00040017044f0005c1c14001706b10005c182c001706fd0005c1bdc0017044d0005c1b3c001705f10005c17b4001705e90005c186c001705e50005c184c001705e10005c18140017046b0005c17f40017041b0005c161c001704630005c002c00730413001cc0a14007302a9001cc09fc00730283001cc0abc00730459001cc11740073045b001cc11f40073063d001cc196c00730499001cc1cd400730689001cc103400730059001cc01740073005b001cc117c00730603001cc1804007303a7001cc1bd400730737001cc00f408a1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5f1001ec17b4007b05e9001ec186c007b05e5001ec184c007b05e1001ec1814007b045d001ec196c007b0705001ec1acc007b05df001ec1844007b05e3001ec1864007b05e7001ec17ac007b05ef001ec1ac4007b0709001ec11ac007b05fd001ec18f4007b0039001ec17dc007b000b001ec1b94007b0461001ec1cc4007b0447001ec1114007b) (ReplayFast.packedGroup 1 0x7b002f001ec112c007b044d001ec1154007b0457001ec11b4007b06e9001ec1b3c007b))))
def a22 : List (Nat × Nat) := [(5,0x3fc1920c105b024006c010), (28,0x3fc1820b6058824006c010), (30,0x7f830416c0ae04802100d403601800b4020004)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<981 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<981 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<981 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<981 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<981 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<981 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<981 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 16, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<981 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<464) : outRef i%2≠0 → outRef i/2<981 ∧ newAt (outRef i/2)=i := by
  by_cases he0_4 : i<256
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<464 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<464 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<464 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<464 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<464 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<464 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<464 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<464 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<464 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<464 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<464 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<464 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<464 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<464 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<464 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 21, newAt (960+i.val)<464 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<981) : newAt i<464 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_8 : i<512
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
        · have h := newPg7 ⟨i-448,by omega⟩
          rw [show 448+(i-448)=i by omega] at h
          exact h
  · by_cases he8_12 : i<768
    · by_cases he8_10 : i<640
      · by_cases he8_9 : i<576
        · have h := newPg8 ⟨i-512,by omega⟩
          rw [show 512+(i-512)=i by omega] at h
          exact h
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
    · by_cases he12_14 : i<896
      · by_cases he12_13 : i<832
        · have h := newPg12 ⟨i-768,by omega⟩
          rw [show 768+(i-768)=i by omega] at h
          exact h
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg0 : ∀ i : Fin 64, outRef (0+i.val)%2=0 → outRef (0+i.val)/2<6998 ∧ wantedMask (0+i.val)=rootMask (outRef (0+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg1 : ∀ i : Fin 64, outRef (64+i.val)%2=0 → outRef (64+i.val)/2<6998 ∧ wantedMask (64+i.val)=rootMask (outRef (64+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg2 : ∀ i : Fin 64, outRef (128+i.val)%2=0 → outRef (128+i.val)/2<6998 ∧ wantedMask (128+i.val)=rootMask (outRef (128+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg3 : ∀ i : Fin 64, outRef (192+i.val)%2=0 → outRef (192+i.val)/2<6998 ∧ wantedMask (192+i.val)=rootMask (outRef (192+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg4 : ∀ i : Fin 64, outRef (256+i.val)%2=0 → outRef (256+i.val)/2<6998 ∧ wantedMask (256+i.val)=rootMask (outRef (256+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg5 : ∀ i : Fin 64, outRef (320+i.val)%2=0 → outRef (320+i.val)/2<6998 ∧ wantedMask (320+i.val)=rootMask (outRef (320+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg6 : ∀ i : Fin 64, outRef (384+i.val)%2=0 → outRef (384+i.val)/2<6998 ∧ wantedMask (384+i.val)=rootMask (outRef (384+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg7 : ∀ i : Fin 16, outRef (448+i.val)%2=0 → outRef (448+i.val)/2<6998 ∧ wantedMask (448+i.val)=rootMask (outRef (448+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldEq (i : Nat) (hi : i<464) : outRef i%2=0 → outRef i/2<6998 ∧ wantedMask i=rootMask (outRef i/2) := by
  by_cases he0_4 : i<256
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.H2 := by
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
