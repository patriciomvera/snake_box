import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2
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
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x10f472626784411cb089509d05b409ec2c615a021908145a0067079b075c797075479404e855a04f059904505f104445e8043c5e4112412b07d013504c416e05c416b032010304081ca0b042bb0ae80ff03f81c700f024e027023f08e823902641bc060c17405cc091023808d03dc0f3 else 0x11b046b44c446d44d51ec0bb42606b3dac76ae9aaf6a65a7d69bda5868ecde51e94c551e805bd17f4b4d17d8451344c4552ff0dbc11684502ff845434242952c642a00a6c2970b602db0b5421b2b8c21d0948c4e0788c4831101522b58155036cb470468b400460b3d112c73a10bc8a7) else (if page < 3 then 0x35c8dd03734dd9376d17e3498d2846b4d2c46c4d2434ad1b034a9a1f4434c113060c144519adc2818a042808a0048a522a48b09c547e09c8271126a47dc9c64a508bc22f88b923088bb46a88bd49511a91d347551d311401d4474a1d407531d2d13f1d4926744f90f311bc46911a113a else 0x58716fd2624879221c87b5c2c7011c0d53110415235469598544d5ee57582b30ad15ec57755d957615b256955a05679534547c162058c16454c952654855206ccdae03f6cfd53f4db326b7cfb43ec0faf3eb4f8b3e3cf926b79acc3bd4ef23b3ced13b4ced03b48ed46b74dfc68851c0)) else (if page < 6 then (if page < 5 then 0x467119b46695c364e91254499543642d8f5621576d61417233e7cf9b3e756d63b70ee13b6cedf58d563a600162f600d63060d96385ff8da736c0dac36a4cfb33ad82260758192f8cbec2f98be92fa153654e17c954d57c85f957e0283ca0d282ca0a586561f5c0561458917075859745 else 0x4fd93f34fd53f466859a267d988f62453ab4ea13a34e953a465ed97967599e2616d86167799e3657984465659c765719dc4d31810605d81360598154ca531465c92b55de977f66b529c5d4d752655927a49d52795c717215c6d92f65e164e5921929592d950648d64d649994c4781951) else (if page < 7 then 0xf303910e043560d143300c6945a50e54074ff93da4f453b74de936c4d693494cd53254b052ad4a2523646c914a43c8e27377cd2d3168c192d48b0e28dc9ca230c75715504710bc0262066145f66f19bd67ad9be67019ec67b545451419e850c542f66b99b266c59f862d58b462d93f7 else (if page < 8 then 0x3350ccf3324cbd32c8ca93270c672b40ace2b2cac62af8ab12aa8a8029c897c25dc97325bc9692584955252894124288f9235487021b4869219485f215c84d211083820107f31f407be1be86f71bc86ee1ba06e01b4c6ca1b0468319d064d18e8620101c40410003fa0fc83e80f7c3d6 else 0x2c00a65295ca56029c59c029859a07301c906f81ba041010103e40f202281dd6e2db876ddd4084f8d3dd4f153c34efd3904e1d3814b8d2dd4b592d24b311d6474d1cf47151bc4651191463518945ed16e448111e446d117444910b440cda2367cd9a3658d90361cd7a35b8d653370cd9)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x5abd6ae5ab50a862ad74d60ed8825c518095ae17d863057d45f457cd5f2d69f59a5661598167755a94e752b925a4c8d3224f3d3c14ef13bb4d553532d413322d3d32d2c3131f2b053334cc07a91ea1291180526b1801268499926f49a5258493cf7e3ae05a92c345a202dcb062c080b4 else 0x59c9608278160c1c3c710158d67f5a0189858409fd04305b21d916ac583960f074551b4a0814110896b43b305b75728d1759917da2b94f81035820716d4be218f421c2c689882629426280cfd63bc0ba408696d358459cb67299f760a994760b1946677d82b67459c85ead9cf67196b3) else (if page < 12 then 0x6db9b6c6dadb6a6da1b676d99b626d8428a3b08fcf15a855810fc88037c0f830334eec07c95cf5334ae605113eb54357ac1dd1609542c878052020d04205ad5a8d6a457416a05ac96ab54251e154205f728b5502583413d630d6b1566966d4e9d42911c16a75a3150a33c424304bcbeb else 0x2930a48290ca3f005449d123c48e00ac02a00a401e00705d3161058036c8cfe33f48c42948a514a293014c0d26048ed23a498d1ea22347144c4132c4c5d3164a4124c467800a10813ae4d4003044b912d4fed3b94ee98a73dc187f3ab94580001b8c6e11b796de1b756dcdb726dc1b6f)) else (if page < 15 then (if page < 14 then 0x343cde12694f7a2954e035f9197f1c2c224159cfae02a8ec84c3cc2016e4a39171c7200330be55418ce61d713761098156343141a4fb566c58c930d15bcf7b3285424342cece02c80a35c3c0a408501f305618651cd921027309ef1cd4eea2b508995d0cd20555198d66d8488005ca4e else 0x894bf4223c71629508c618947480514f71601043b2b9167459a958d29d0d191729072574d5ce2838b1d1588eb42288c2134380af07700421620eb53dd48b23acc89e03f4130657d1de34097db110cde21190ee33af89953b009af16e05ae3b147371d8827f49348912c6015a0104e3d) else (if page < 16 then 0x273566e51ad69c5a856885a5166f0a7158c0ff5685581061c599569b5a4966262b82405aa16a91ca169160496051114446117c8843450a28056cc255a9951c4e5540d22e17c559e158e11e50774e2c8a8510d43a5a954124e582bf5c8998066042f2073cbf13fb530e566cadd43581c5 else (if page < 17 then 0xe5cc225a24c9336f50902614db459f0f7c0ee02a336bd34e5a68fb30d696865a1d68a0cd03950e5039d5a5d6982b70ae15f1c8a65828eb626907632b7d6b54e70dd55e9cde94e857a8379056c0a7d7a54a6c8a10a419ee3bd828f5e995ab10a10791de8eaf1f0872307e4a2b22a4a16 else 0x6e3c31e306cc1a0dcca15)))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 2 then (if page < 1 then 0x7a00fc016801502fe29f000988b2114c11143ff8027023e0014028883e0ef81de83bc07760ee81dc83b8073a0e701cd8398006d0e581c2037206e20dc01b7835906b00d200acc09082bf024e02dc2a301650a04134808b80b9043e014c12a020a0156087400380f801d8033004b0092012002b401b800b else 0x3538008c0279a2400426820d0301993320026400080393088058cc1b18343034000c0228123005605a408d80312b8456f0adc015d285402c402080f1002203ec03c932e26144c18981130024a806b40a49138026a01ac0e180730296072403e80811d983b180cb805d002e002400c80bd01a638680068047) else (if page < 3 then 0x51c0a23943f283a01fa053540927de4e849d0139c27264e349a7132625ea4bcc97812e925ce4b8896d92da258e492091c912a07f7004a10cd090211e0052007507120e0415c7ee8fdc1f883ecc7d48f7c00633b8876e8ec71d6c37a46f18dd51b9637246de820b9b6836bc0fa411a818900666c30021801b else (if page < 4 then 0x6360c06018b81195f1cbe117b92f6e5ed8bda17b12f4e5e0cba517252df25b5002bd6b72d6a02f61bdc12cad345a60b4b803480bf005eb48168a00b30146b44817c8667097eb438419ad0c023ab3e001dacf20142019c31d80f5593c05040c781e90342016c38e8065024a04dc04780b5044aa6f948c28e8 else 0x3204)))
  (v >>> (15*(i%64))) &&& 32767
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x40404d040405d04041010140101040402401480e503480c80250101040404803281010404101003803101f41010404101010006d020406100f803f03540740004101020c068038c03d01ac09f00d00a301f807b040409e0200045011c03c00e405f04040410000046002403201b8075 else 0x4040bb017810104040d004040600404101040410104041010404101040410104041010404101010c10104041010404101040410104041010390044040401000580c4038006203b8002002c1010404101037c0d30404101040407604041010404101031410104041010404101040404c) else (if page < 3 then 0xec10103ac101040410104041010404101040406a040401401c8101040406404041010404101040410104040ba013c055040410104040ce040410104041010318053040410104041010404101005c0c701b001900cc0d701a40fc004410104041010404101040410104041010404101 else 0x404101040410104041010404101040410104040cc0404101040410104041010404101040410104041010404101040404e04041010144101040410104041010404101040410104040560404101040410104040cb04041010404078012410104041010334101040408404041010404101)) else (if page < 6 then (if page < 5 then 0x4041010404101040410104041010404101040410104041010404101040410104040e904041010404101040410104041010404101040410104041010404101040408504041010404101040410104040c30404101003c00a0404101040410104041010404101040410104041010404101 else 0x40410104040dd040410104041010404101040410104041010404101040410104041010404101040410104041010404101040410104041010060101040410104041010068101040410104041010404101040410104041010404101040410104041010404101040410104041010404101) else (if page < 7 then 0x404101040410104041010404101040410104041010404101040410104041010404101040410104041010404101040410104041010404101040410104041010404101040410104041010404101040410104041010404101040410103f410104041010404101040410104041010404101 else (if page < 8 then 0x4041010404101040410104041010404101040408604041010404101040410104041010404101040410104041010404101040410104041010404101040410104041010404101040410104041010404101040410104041010404101040410104041010404101040410104041010404101 else 0x4041010404101040410104041010404101040410104041010404101040410104041010404101040410104041010404101040403604041010404101040410104041010288101040410104041010404101040410104041010404101022410104041010404101040410104041010404101)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x404101040410104041010404101040410104041010404101040410104041010404101040410104041010404101040410104041010404101036c101040410104041010404101040410104041010404101040410104041010404101040410104041010404101040410104041010404101 else 0x4041010404101040410104041010404101040410104041010404101040410104041010404101040410104041010404101040410104041010404101040410104041010404101040410104041010404101040410104041010404101040410104041010404101040410104041010404101) else (if page < 12 then 0x4041010404101040410104041010404101040410104041010404101040410104041010404101040410104041010404101040410104041010404101040410104041010404101040410104041010404101040410104041010404101040410104041010404101040410104041010404101 else 0x4041010404101040410104041010404101040410103701010404101040410104041010404101040410104041010404101040410104041010404101034410104041010404101040410104041010404101040410104041010404101040410104041010404101040410104041010404101)) else (if page < 15 then (if page < 14 then 0x404101040410103a810104041010404101040410104041010404101040410104041010404101040410104041010404101040410104041010404101040410104041010404101040410104041010404101040410104041010404101040410104041010404101040410104041010404101 else 0x4041010404101040410104041010404101040410104041010404101040410104041010404101040410104041010404101040410104041010404101040410104041010404101040410104041010404101040410104040c90404101040410104041010404101040410104041010404101) else (if page < 16 then 0xd41010404101029010104041010404101040410104041010404101040410104041010404101040410104041010404101040410104041010404101040410104041010404101040410104041010404101040410104041010404101040410104041010404101040410104041010404101 else (if page < 17 then 0x4041010404101040410104041010404101040410104041010404101040410104041010404101040410104041010404101040410104041010404101040410104041010364101040410104041010404101040410104041010404101040410104041010404101040410104041010404101 else 0x40410104041010404101)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0x4101080740230404201d00ce1020808403f0404201f008c1010807c0330404201f00ec7813c03e010007c03401600747813c05e01f008003e01a00b47813c05e01f008003e0160077c036017007c7013805c01e008003a01a00a47013805c01e008003a01a00647013805c01e008003a0140065d010807402b1a04d016803c01c00d80480156c07601f00df601f00d802ed80ec03a01bec03a01b005f601f00e806e3009801c008003201600a00223009802c00e004001900b00523009802c00e004001900a0022c806402e015ae03700b801eb80dc03e017dc03e017003d701b806402fb806402e007dc03e01900bc101880840231004800c004001100700300111004801400600200088038019100480140060020008803801110048014006002000880300114402200d004d1008803c013100780340130e047013805c010007802800d3c03e00f003de01f007801ef00f803c0173c05e011007cf00f804401f7807c02200fbc02200f003fc02200f003de011007802e1808c026007002000d0050012680b403a00db403a00d002cd016804401b3403a011006da01d0088036d008803400b6804401a00b9202900c802648064022009a4032011004d201900480169008802400b9008802400b48064012007c8044012007,0xec30e950e670e390e0b0ddd0daf0d4b0ce70c830c570bf30b8f0b2b0afd0a990a6b0a3e0a1009e309b6095208ee088a085c082e080007d307a50778074b071d06b9065505f1058d055f0531050504a104730446041903eb03bd039003630337030a02a60278024b021d01ef01c201950168013a010c00df00b200850059002c0000) else (0x38814409a011c205102680470814409a049c205102780470814409e049c205f028813f7817c09e00fda05102680368213ba084de8212fa084b682129a0847e8211da0846682111a0030010004101f00f0070030bb03d80ec0377607b01d80aeec07602b00dcd80ec03e01c00dc06402600b5b81dc06e017b703b80dc04f6e037013805e080c4052011e204101880b6080c405a0118203101680a78810406202f820310178047101780a40230406202f014e202f0168046080c405e02d9702b807c03001780a804c00e9702b80dc03e01800bc0540269702b80dc03e01800bc05400e9702b80dc03e01800bc04c00e9702b80dc03e01780a804c00ede02f013803f780bc05600fbc056027007cb015803c01800b40540240064b015806c01e00c005a02a0124b015806c01e00b40540240066d016809401bac07602f015f602f015802f580ec05a02bec05e02d015ca015003801800a404c0240044a015006801c00c00520260124a015006801c00c005202400449814c06601700a004e0220036701b80bc04fb80bc04e007ce037014809f7014809c00fb80bc052027c20410108047081040420198202100c80470810404201d,0xd9a0d6c0d3e0d100ce20cb40c860c580c2a0c140bfe0be80bd20bbc0ba60b900b7a0b640b000ad10aa20a730a0f09e009b109820954092608f808ca089c086e0841081307e607b8075406f0068c062805c405960568053b04d70473040f03e103b303860358032b02c7026301ff019b016d0140011200e500b8008a005c002e0000)) else (if page < 3 then (0xb703b80e006f035019809c02efe06f02780bf7819c09e02ffe06f03380bff81bc0d602fb603b00f807003681a80c804cfa06d02680b7e81b40ca02dfa06d0328137e81c40da02dfa0710368137681ac09a02dfa06d03580b7e81b40d604de206d03580b6d210db403a00f007003481980c8048e206902480a7c81c40d2029f206903280a7881a40ce049b08506c00e004001840bc05c02c0082c00e004001840bc05c0280082c00e004001840bc0580280082c00e004001840b80580280083081740b2051c205f02c81470817c0ba051fe05f02b807ff817c0ae04ffe06102f807f0817c0ae01ffe06102f815f0817c0ae04fc205f02d807ff81840be05bfa05d0268077e81740aa01dba0550268077e81840ba01dc205d0268077e81840ba04dc205d02a8077e81840ba055fa05d02d8137c8164092019f206102c806708164092019f206102c8127c81640aa019b20550248067081640aa019f205902b8066c815c092019f205902b8127081640ae019f206102c815f081640ae049a803400e00600288138098048e2061028804788144092011c20510248047881840a2049,0xd000c9c0c6e0c400c120be40b800b520b240af60ac80a9a0a6c0a3e0a1009e209cc0968093a090c08de08b0089a083607d2076e070a06dc06ae06800652062405f605c8059a056c053e051004e204b404860458042a03fc03ce03a003720344031602e802ba028c025e0230020201d401a60178014a011c00b8008a005c002e0000) else (0x28413e09d048d0827c13a099de05f027c134096047007af014009d04d025011801cdc05e028013a09a04a00737017809d04d025011801ce106c8284133700a004c825812808800c6c02e013209604a0220031b20a104c8227401400910470230110010d10508244113a209104782274412208f046c8823c11a089df067827c11f4209f048823eb813c090047822810c00ece057024011e08a043003b3c15e09f047e782bc12208fcf04f824411f5e09f048823f3415a09d046e682b412208dcd04e824411b5a09d048823764192099044d08264122089a804c02401120860420023201300900448218108008c80540240112086042002324152099044e482a4122089c904c8244113520990488226fe179bf8506fc0fe04001fc0f407603700fafc0fe04001fc0f407602f00fafc0fe04001fc0f406e02f00fafa179be8506f80fc04001f40f407403600f2f80fc04001f40f407402e00f2f80fc04001f40f406c02e00f2f80fc04001f40e806c02e00f3e81ec0b603bfa07b03580eff81f40f603bbc8506f2137bc03e010007903b01d00d0038bc03e010007903b01d00b0038ee06702b80dff81dc0ae037fe07703380dfc81dc0ae037f207703380dff81e40ee037b88506e00f004001c40dc06c03400c2de10db703b80fc07003781a80cc04e,0xf0a0edb0eac0e560e000daa0d540d250ccf0c790c4a0bf40bc50b960b670b380b090ada0a840a2e09ff09d009a109720943091408e508b608870858080207ac0756072706f806c9069a0684066e060a05a60542052c051604b2044e03ea03860358032a02fc02e602d0026c020801da01ac017e0150012200f400de007a00640000))) else (if page < 6 then (if page < 5 then (0x3b01b80d0066832818804cec06e034019a0ca0460133b01b80d0066831011804cdd066832c11bd60cf066832fa01b00c90630310110048e806c03401920c40440123641920c7044e8833c1920c7e5066832418bfe0bf05d82defc1760b704fdf82ec16e0affa05f02f01760b2055026bec17e0bb01ddf82ec15603bbf05e82ec077ec0be05c02dc1640a604b7b82dc14e037f705f82dc06f7e0b705380defc1720b701bf882c4152091f105882b4123e20b105682a6c415a0a9048f882c415e0a9b105782a4123e20b105782b6c415e0ad048d882bc15a0a9be05802bc1540a604700bbb817c0b005782a814c02eee05f02c015e0aa04700bbb817c0af055029811c02eec05e02c015a0aa05200b3b01780b0056829011802ceb05d82bc157d60bb05682aeec15e0ad055dc02c01520a60520220051d00b805802a414c0a40147402e01520a60520220051d00b805802a414c0880147402e01600a90520220051620a90528226c41520a7044f482a414e0a5a90538294113620a905382979c16e0a9053db82bc1520a7e0060028413c09c04c0083801800a104f0270120020e0060028413c0980480083801800a104e0260120020e10508264123c20a104e82478414209d04cd08274132091e1050827c123c20a104f82668413e099048f0828413e09d,0xf1a0ec40e6e0e180de90dba0d640d0e0cdf0cb00c810c520c230bf40b9e0b6f0b400b110abb0a8c0a5d0a2e09ff09d009a109720943091408e508b608870858080207ac0756070006aa0654062505f605c70571051b04c5046f041903ea03bb038c035d032e02ff02d0027a022401ce01780149011a00eb00bc008d005e002f0000) else (0x2000f907b03d01b00b803c7c83d81e80e806c02e00f10007c83d81d00d805c01e2000f907a03a01b00b803c4041f20f506cc041f20f706cc041f20f707afc83dc1ce0b7ff07c83dc16f0007883b81d80e806801c2000f107703b01d00b00387883b81d80e806802c00e10007883b81d00d005801c2000f107603a01a00b00384041e20e9068f883b41d20d18083c41de0e98083c41de0edff077833c15ffe0f107782bffc1e20ef075c041fa0f1076fe83c41da0cdf1076839415be20ed0728337f41e20ed072f883b41d60cdfd07883b41d7f40ee07603ac1940aa0357883a41920a9f907883a4153e20e907282a7e41d20e7054f883a41ce0a9f607703a01ce0c6053019bd01d80e80728310148064e106e83641a3fc0e006f83681ac09e02f7f837c19e09fff070837c13f0107e83841bbc00dd06d035019809c02e7e837419a09de106e833413bfa0e106e8337e01c00d906b0350190058e006c83581a80c804c0163e01c00d906b0350130058f906c8324133f20e106c8267841b20c904cfc83841b20c98083c41c20d1f10708344123e20d10648247c41c20d1064f8834419a091f1070834419be20d10668327c41a20cf048f8834419e0c9f1068833c19bdc0de068033c19408e0277883b41a20cd,0xe8e0e370de10d8a0d330d030cd30ca30c740c450bee0b970b410aea0a930a630a340a0409d409a509760947091708e808b9088a085b082c07fd07a707780749071a06eb06bc0666061005e1058b055c052d04fd04a704780449041a03c4036e031802e902ba028b025c022c01fd01ce019f01700141011200e300b40085002f0000)) else (if page < 7 then (0x19009304801200215c09304800b80215809304800b00212609001180427812609000f00427012609000e00426012609000c0043fc0fffa07dfb03dfc81e7dc0efea075f1038f781bfb40dbd606be9034f3819f940cbbe05fdd02eec8167440a39a04dc9024e3811ec40635e02fad016d580aea40534e027a5012d080867c03f3a01d9900cc9804e440231e00f8d006c48026020fe07e03e01c00c00404041f20f1070c041fa0f1070c041fa0f9078c041fe0f1070c041fe0f9070c041fe0f9078c041fe0fd078c001fe0fa07b03b817c07eff07d03d81dc0de05f01fbfc1f60f7077c001fa0fa076037017807cfd07d03d01d80dc05e01f3f41ea0ed06ec041fa0f506efe83ec1ea0dd8083f41f60f5ff07d83ac177fa0fb07582effc1fa0fb05dc001f20f607a03a0170078,0x95d092108e508a9087a083e080207c607b1079c07870772075d07480733071e070906f406df06ca06b506a0068b06760661064c06370622060d05f805e305ce05b905a4058f057a05650550053b0526051104fc04e704d2047b044b041b03eb03bb038b035b032b02d4027e024f01f801a201730143011400e400b5008600570000) else (if page < 8 then (0x7c02b012607801656024c0e602cf0056024c0e002ce0056024c0c002cce056024c09c02ccc056024c09802cc8056024c09002cae056024c05c02cfe04981f8047f809303e008fe0126078011f8024c0e0023e0049818004798093026008f20126048011d7024c05c023ac04980b0047fc09e04981f803df809e04981f003df009e04981e003d3c093039807bc013c093038007b8013c093030007b3813c093027007b3013c093026007b2013c093024007ab813c093017007ab013c093016007a7812602300f7f027012607e00e7e027012607c00e7c027012607800e4e024c0e601cf004e024c0e001ce004e024c0c001cce04e024c09c01ccc04e024c09801cc804e024c09001cae04e024c05c01cac04e024c05801c9c049808c0393c09c0498078039fc09804981f8031f809804981f0031f009804981e0031300930398063c01300930380063801300930300063381300930270063301300930260063201300930240062b81300930170062b013009301600626012602300c4f026012601e00c4e026012601c00c7f024c12007e0087e024c12007c0087c024c1200780084982400e6010f004982400e0010e004982400c0010ce049824009c010cc0498240098010,0xe230de70db80d7c0d400d040cc80c8c0c500c210bf20bc30b940b650b360b070ad80aa90a6d0a3109f509c6098a094e091208d6089a085e082207f307b7077b073f071006d40698065c062005e405a8056c053d050104c50489044d041e03e203a6036a032e02f202b6027a024b020f01d30197015b011f00f000b40078003c0000) else (0x1680a404b5808e7011ca023e805400b54032015c805400bd00c8056b007802f600f005ec01a00bf006802e7007801ee00f003ce009003f802400fa009002c600be8072de2c703d30685fe07e024c0fc07cfe07c024c0fc078fc07c024c0f8078fe04981f80e7f809303e01cfe0126078039ff03c012607e0387c03c012607803878024c0e6070fe070024c0fc060fc070024c0f8060f8070024c0f0060e004981cc0c1e00e004981c00c1fc0ce04981f809df80ce04981f009df00ce04981e009de00ce04981c009dc00ce049818009dfc0cc04981f8099f80cc04981f0099f00cc04981e0099980930398133801980930300133381980930270133f819009303f0123f019009303e0123e019009303c01232012607302478032012607002470032012606002467032012604e0247f02b812607e0177e02b812607c0177c02b812607801757024c0e602ef0057024c0e002ee0057024c0c002ece057024c09c02ecc057024c09802ec8057024c09002efe056024c0fc02cfc056024c0f802c,0xbf50bd50bc20baf0b9c0b7d0b5c0b3d0b1e0afe0adf0ac00aa20a820a630a430a250a0709f409dc09c409ac0970093408f808c9089a086b082f07f307c40788074c071006e106a50669062d05f105b50579053d050104c50496045a041e03e203a6036a033b02ff02c30287024b020f01d301a40168012c00f000b40078003c0000))))) else (if page < 13 then (if page < 11 then (if page < 10 then (0x36c127ae093d5049f203501900c50420113f417a0bbbd05d8276f41760adf905c82dee416e099b905b82a7d01780b80590290129ea0a5f505ede82979415a0a5e50548296b41520a5b3049cd824e5c1272a093a3049c9822e4c10f26085fa07502afd03a8197c81d40cbf40f2075f6073ee073ea073f606d035ef03681af7819c04fdc0de067d2067013ef034819f6819404bd40da065ce023e6067d6067be05b00ddd02d806ef81740b77c0ae017ee05f02bd902b805fb81640af7c0b2057e6057b6057e6055ae0558203d01dc101c80dfa8057a8096500ae50128017280b404b94052025a404a005,0x7460731071c070706be069c067a06580636061405f205a90594057f056a05480526050404ef04da04c504b0049b04860471045c043b041a03f903d803c403b0039c037b035a0339031802f702d602b502940280026c02580237021601f501d401b3019201710150013c01280114010000df00be00aa009600830062004100200000) else (0x1fe0cf057827c1277c0af04f8264126091e006002000c205e02e014008203e01800837017809d0498247601700990498244031f20e105c026412609100c4600c205701c00dc04001900a4001fe0f6073039017c0bb054029c1270007f83d81c20cf05f02a014e0938003e41ec0f107282e38419e09f0498246c00e004001840b805702800825c04101f00dc05e02a008801e3c04f01f008003e01a00b4780b205701f008003e01af1077839019e093cf05d82dc14009f04982478419e0a004f824c1231c04e017007802000e8050017900a80498240113b68d5e09303c81840b31804c016004001900b00220008203e01e00e005a02000e8068028011aa8093c105b810406f1e02f016c07c03b010007c02d7c0a004f824c11d7c07e02000fa074030813407802dd805c0280132093f507402c01520a69601c40d803c01d80bc05a024bf03f80fe07d03b017808203e01dc580ac01e00c005c0240068e01f40c203c010007402800c8f017807c02000f806802de40ea05f02dc1640b0054829814409604400a3801b00c005c027813209604802200400189600f006002d01500900192e03700f806002f015009bfc19e0be04f826812c08e00f7082f813e09a04b023803d0007e83d01d80dc05d81f2c008003081780b00500105f810007f03d01d80bc03ebc02000f207603401600716803801a40cc06402400a2b010004101e00ec07003001780b40480200066f02f814009f04d025aa414009904b0250123fa0f5072fc83d41cbfa0f907af5832c157f60eb065f783ac157de0eb065fd83bc1d7da0eb055fb83bc1cfea0ed072f903a81cc0e405175839fac1cbe6093,0x12ed12b1126811de11a211591103109f10210fb00f660f2a0ec60e620e0b0db40d780d220cd90c750c390bed0b960b0c0af40ac50a610a2509b40978093c08d80867081007ac075506be063405dd0586052304cd0476041f03c80371031a0283023a01f101cf01ad018b016901470125010300e100bf009d007b003f002a00150000)) else (if page < 12 then (0xcb4633c6c5fbc685f9c645f7bf45d3bf05d1bec5cfb50581b4c57fb705702780bc04101b80c005e02000f803afc08003f81f40dc05e01d80defc08003f81e80ec04f01f47013805c01e00ec04001f00e80523009802480e004001900b00525804101e00b405402400e80478419a0bc050027413409100e5c01e008003881b00d004f0185f810007f03e81b80bc03e01df202d015804401d00a8048014006bc03e010007903a017c0ae0388801c409a02f010004401c00cee05d82c015e0a60477303581900c704350417608003e81d00d803c01d80c005a0248c02600b004101c00740320088003e41e20e806c03401700b005101e2e01600a90530290111fe0f207883bc1c80a29d01e807c03c01d80a8035b00b704c824c123ca0bc05c02a414c0930447e033017809d04982300392808c02dc15006801c00dc06002901000640111c030813408202000e80640191801c00dc04001900a004400f8008003c81d80b004101f00f007002000c805b9418a0bc05c024fa41ca0bc05c024fb817c0b0057829811dd20e705f02e016e093fe07e03ec1d4093fc0700374198093f806402e01320930447f03b81c00d0067832818c0930277082dc13209304456027813009301b80b002f3c09c04c024c082021d0058028012208c0447e838417809d04982470013004101f00e006002000e806402c0088003fc1ec0e7070833c17df80f807a83901275809c049824011bb80bc05002741270007b83c41d80e705801c2000fd07a03c41d60bb03e7003201260710288047e41da0e505e024fa815c0ac055824f841700990498223c41ca0bc05682a8148091016708330178093016804401b80090028010407c03c01c00c00400110060022a0126028,0x13cc13b4139c1384136c1354133c1324130c12f4126a120611af113e10da107610130faf0f4b0edc0e780e140dcb0d8f0d040ca00c220bd90b900b390afd0aa70a5109b9095508f1085a081e07e207990750071406d8068f061f05e3058d054404fb04b2042803d103950359031d02c6026f022601ea01ae0172010f00b900220000) else (0x5a40e406a03301900455103901a80cc06401149c0e406a03301900450f03901a80cc0640117202d01580a8022009002800c004b681c80b405602a004a3607202d01580a80128b81c80b405602a004ade022009002800c004b6808802400a0030012d2022009002800c00493808802400a003001236022009002800c004a083580ec05e02c015c08c016bc81d007803801900900294103a00f007003201200531b17e415c02ebf45d105600b2fc173c15802cba45a7051027804401eba45a9051008ae8169c144022e086d907003680c005ae086db0700183811bb41c0060dd86c106d03580b4056db86b106b03500ac054db46af06b03500ac054db46b106b015b571a6419c04eb5057f04e0072d415fc130018e5c70307303900cc064e58717073019b961c0c1c8064e2c6ed0720193821b6c1b405adb46b106a0153581a1c19804cb00090045021810801000500180095f8aaa0900087563a083c00e1d00e2e0ea03557e045021810800a0030013441974190048d0c65b0640123b583e00f1da8e820f203975707901cb880bae200eb880b6e200dbb583f80fddac1f807ceac72fe086ddd60689d5c687d1065fd0c65dd0865bcbc637cb8635,0xdcf0d850d3b0cf10ca70c380bee0ba40b5a0b100ac60a7c0a3209e80984092d08d608a40872084007f407c207900744071206e00694064805fc05ca05980566053404e804b604840452042003ee03bc0349031702e502b3025a022801f601d1019f017a0164014e0138012200fd00d800c000a80090007800600048003000180000))) else (if page < 15 then (if page < 14 then (0xbe04b010007d03881bc0d603c01800b6800c0040010407c03b01c00c3880e005702000fc07103000c005e01fbe02000fa07903601ac07803bdd80ff079037c1a80cf0117803a01800b805702b01520a605200c3c81d40e405b82a414fbb0d320da06b0353a01b00b8054829813209604400625806c01e00c005a02a00647013804d01e008003a01a00a5f010007d03a01b00b803ca804c00e00600290130080032016002df810007f03d01c40ce03e01bf5638181a80cc064be04b010007d03d01c407803001680aa6c07e03901bc0d406402700f807003701900b8044016fc07203781a80cc06402700b804536037819c07c03801b80c802dc408f017808201f00d0067901680ac02200c805402400a0037c83241700a90530290110028b805682a414c0a40488223b01780ad054824411802ce204d823c05701c009804001f00d75638b83940fe071037ca02300a804c00e00600290130080032016008ca015003701800b40520260044b00e206501d80bc05b0007e839419a0bc04e81f2000ff07c83941700b705481e3341780a004e824f941920b805802a4123d58e060e403501980c93808003e81d00b603b01000740297c04001f40e807103580f00776c03801b40d406402600b2000fd07d03e419a0bb03e5f025808003e81e80e203c01d80bc05b7804001f40f205f02b80de580ac01e00c005a02a00e80163809c01e008003a01a0088017880f906482e01600a904ccb015803c01800b4054011002cb02380ac01e00c005a02a010007403400c880240092030010004401c00c9402a00d00300148098011f20f107703b01a00b0a083e016e09804001e40d005801c00dc040019e2033c17604fc005601b008203b01c00bc05a0240105001800bb0400104076020bc04601f00b704c02000f206802c00e006e02000cde01f008003c81d80e804901c4a015004901c00c00520260124e80fe07d01f00f007602f016807c03bf80e006e83681a809cb803c010007d03881a00a0041016f5036819c0cb0457f03e01ee0e606b7e03ec1de0dfe406a03301900b405602a0088025c80d4066032008802400a0030012de07203501980c8022,0x18a4182617c2174416e01687160a15c11582151214bb145714001383131f12e0126211b0114110dd108610170fb40f5e0f080e970e4b0db30d4f0d050cae0c4a0c0e0bc50b790b090aa50a4e09f70979092208be085a0803079f071406b0065906100578054804cb047403cf036b03070289024001cf01930157012800b9004a0000) else (0x4b015806c01800b405400c9701b807c03701800bc054029b4c09c00e5a604c0062e7028804574014409e011007ad4027013001c00c70030010006102f01700a004101f00f00331804c01e40c204100e80640110007f03e81d80d805c02780f807803bf107682dc15e0a9c005602000d804101f00b404802000e8046580fc056027012609003e010407802a0127083741a20be04f824f8419a0bc04f8274127b80bc04e824c1192c05601b0078030016808ef80fc04001f40f406501e00b78817e09b03f810007f03d019c082016e205f81fc07f03e81640ae041ee05f02c015e0aa0477702f815e0aa053023b801bc0c005f027c13809a04c0258041c409b017c0ae04101346013005802b80e006e02000c8053b585e01f008003e81600ae03801bd801c008003e81840bc0580100076f812c04001f40f407102080f005a02ae2050410007d0360194078030016d0413807d01e00e0064030016808003a005a080f0076030016808003a00be405a02a00dc04401900b80280094103e819407803801900b40297807c02000fa079030815c070037be03f010007d03a01840b603c01ddf01f808003e81e80aa03c00ede01f008003e81e40b005701c00def811c04e02000fa05b01e00ec04001d9700f806e03001780a801c007e2013c0820300100044018008fe070037c1b40d606777037819e0cd063023809dc409701c40ce03e01800bc05b9e0be05802bc1540a6c005b82b813c05e02080f807803701780a803e011f006002000e206e036014008203e01e00e00614006002ec10004101f00ec070011fe07c01fc0fa07903b01780b004101f00ec071fc0f803f81f40f205e0248104076037bf04781fc0bb05b82000fe04f01d80dc04e02000fff03e81e409e04d01d80defc0fe04001fc0f405701f00dc03f1e03f816c07c03b010007c02d7c08c026010007d03d0154078038010006402d0007f03e81e80f205c02780f8078037e004001f40f406102a814007802000cc001fc0f405701f00dc04001f00d47813c05e02080dc04001f00c803b6003500a9fc0b704f02000fe07d03080ec06e02000f80765c0ae02780f806002f015009a500a801b80c005e02d0148023901a80c8037017809c044012005001388033,0x198f193818d418af188a1865182617e7175d16f9167c164015b6152b14e21499145d140613a2132412c01277122e11b1116710f6108310120f940f230e980e340dc50d610cf00c7f0c1b0baa0b2c0ac80a640a1b09c509610918087407dd076c06d5065805b3055e04ed048903f1037402f70287021601f1015a00f6009200160000)) else (if page < 16 then (0xc685cf06002b815806c02080ec0700240107e83841980ac04e824f88093040c001f20f1073834017c0b805b82c01270007c83d01ce0be05c02dc127c408003fc1f20bc054824e000f107283401780b805802b4127c20cd05e02b413a0939700f806e03001780a805200efc06602f013a0930467102000e406c02a012609003f01e0021c408003fc1f20e406c02e0150093e105b82a01400990498243841780b7056826412609103c0070031f20e105c0280132093f907382f816e0af049f101fc0fc07c83a81c80be05e02b0127f20e105c02741320938003f41e80f10708334177fa0e005e024c0c002d0088036000fe07e83d41e20e807203841b00d00648310127c4072033018a093c003a010407c03c01c00c806002400e8067f81f80ea05f02f01760ae056024e000f107703b01a00a9ff06f82f815c0a004f824c121c407802b813809303800c005a01f008f101f00ae04e024c0f0030016807c023c407e02b815809e04e024c0f8030008fe03c41c20d105e02b013a09300e57024c12004101880b7e013c09304801e0082021e203e019c09c04982400f004101800b4011c407e02b813c09304801f00bc04101780abbc1d60be05e02ec127f20e106c824c120089e204001f20f207883841520a404881c3880fc07082b813e09d04982400f9c407e038415c0ac04982400fe07c038010403be20e805b82bc1520a4fd07c82ec1700a4049fe838417809d04982338810007883401600ac03901c009a04101780b404402000e804b8810007f03f41f00f107082b01520a404981f80f8070020f102000fd07883901c20cd054824c0f8070fe054824c0fc04101080778810007f83d81c80bc054824c0fdc407f02b815809e04e024c12007eed07582f81780bb049f102000fd07c83dc1e80e405e024c0f90007883ac1d00e105482440e1c407d02b01540a504980b002200fe203e81540a504f826b811abc1b40d606a6d835783581a95f81200120086b0066028812004c008002fc41ce0b705682a4051c402080ffa01bb40d40660326602b0126090046ca015007103380dc06002901271018a045e2047807c02000f806401c00b,0x188c17ff17b61793171516b1165a15e915a0153c14f31475140413ae133112e8129f122111d81181111e1079103c0fb20f420ef80e950e170d990d1b0cab0c620c0c0b810af60aad0a6409e6097508dd0894084b08020736067705ec0596052504b4046b03ed0389031802ce028f025d022b01d201890166012700eb008700640000) else (if page < 17 then (0x7102820f9078039015209303f810405e010e806ed0a082dc10007f03200f807603701800bc055c407e83ec1f20e4054824f8817e08f038015809e04e024c0fe06e02080b3c015809302080c405fc40a0839015a0a90498107880de04f824c11c01ea083f816e08003f81b80d603e01d80dc06002fe203fc1ce0b8053024ef80fc04001fc0fa07403600f0077c40a0839015209304801f0082010a083f81760b705702000fe06e01f00ec06e030017803b1a02b812602ee8070307301ab880ff07582b4127cb8e0617c07903c01cc0e404001f40f406601e7101fc0ec07583981c80bc05702a41260900208098021c407f83901780af054824f880f605782a4127c407f83f41f20a9049eda0e205041fc0fc04982400b204100e80438817e0be04b01f20f707882f01700ac054824c12004101800bc021c40bf04b01fc0f907883981580a9052824c12007602080c005e010e203dc1e20ad049824006e010fe07b83a81cc0bc05c02b4127f00f707582f81760ad049f5638185040da06401f00dc06002f01500a40492c02680f006002d0150093c41d60bb05802b4149c00a904982440c00410108077f01e20bc05802b415209d0498246f008003f81e40e806801c00df8814107f02b810007f03380f807003701780a803f1e04f01fc0ae03e01b808003e01ad006002c0158091047022010004101c00c005e02d0150093601700a004c82581290007903c41dc0e406803341600a905101c3a01bb40e206f03200be000f907903c41dc0e406803341600a2fe07e030010007f03e81e80dc05e02e010407c0308003c41dc0e806802b40e1fe0f807903bc1d20e4064028bf818008003f81d80dc05e02080f807803801847013807d02680f005a02000e80530015c080037010407c03c01c00c005e02a0077903c41de0e4057828af80fc04001f40f406c02e5801c007d03881840b005001000770015c080037010407c030017809804000ee0a0f2bc02000fa07903b01a00718004101f00f007003001780a804c0200077f83c81de0e4057828bf01c00da05e02dc13e09d04d026411b1e04f018409e03e010007c02c011eac7030e205041f007d03d01e40e2041eac7030a082000fa07a03a01a40cc03e01e00ec035d58e0614107c02000fa079038819007803b01c00df801b80c005d8274130094048023004001c8e02700b804101d808003e01d00ce002400a004101f00f0070029010006402200c9c04c024c120041010cc024c1200410108076b01380980498104058021,0x1c9b1c101b691b121a7a1a3119da199018f818ae183d17cc171a16e816b6167915df152d14d61499144f13c212e9121011ac114910f3105910020fb90f560ee60e820ddd0d6c0cae0c650bda0b8e0b100a6c0a1509b2091b08aa081307ca07730702067806600609057f053604b9044803c80321027a01f0017f00e8009f00560000) else (0xed66342e783f01800ae05601c80e206a033010407603801780b404402000f804801fc40a083e41e00e4054824c0e00410178080034010e204b01f20f005602a412607e03280f006002f01680ab8814107c83c01c80a904981f808202f01600ab8814107c83c01c80a9049810405e02b0085602a41380930488104058021,0x3ec02dd0238018600ee00630000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1094 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<7055 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6MidBank) i else 0x8000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000001000050000000000000060440000000020900a00580048000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<7056 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<7056 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<7056 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<7056 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<7056 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<7056 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<7056 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<7056 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<7056 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<7056 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<7056 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<7056 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<7056 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<7056 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<7056 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<7056 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<7056 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 6, refAt (1088+i.val)<7056 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1094) : refAt i<7056 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<7056, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1094) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<7056, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1094
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x33b0222c2014088b07e301dd40fa6058603e9830e80fa60c3203e9813380fa6043203e983d880fa60fc203e9812580fa609c20234818bc186c062f0491018bc1e2c062f0617018bc123c062f07fb018bc1864062f054f018bc0374062f0433018bc0b0c062f061d018bc0c5c07d303e90222c099c088b02190222c1ec4088b07e10222c092c088b04e1011ac1404046b04d5011ac2094046b0507011ac08d4047d03e9830d80fa6092203e983c580fa60c2e03e9824780fa60ff603e9830c80fa60a9e03e9806e80fa6086603e9818b80fa601d203e9819d80fa607e203e981be80fa607d20445822280eca097f0359025fc1384097f05b7025fc1634097f051b015c410ce0c3204338276810ce0c3a0433826e810ce09ae04338279810ce09be0433843a810ce0a3604ea818bc0cec062f02c3018bc0d94062f00e9018bc186c062f0491018bc0d1c062f061d018bc1864062f04d9018bc135c062f04db018bc0c5c086703370219c13d4086706c10219c07e4086703e90219c1e1c0867051f0219c0e5c086700850219c01dc086703f90219c0f24086703270219c167c086702690219c1e6c086707f503e840c5e06760317807480c5e0c3a0317830c80c5e09b20317826b80c5e09b60317822d80c5e06ea0317828f80c5e0722031782d180c5e010a0317813480c5e0a42031781dd80c5e05620317821980c5a08b7033b022dc186408b704ed022dc020408b70445022dc0e1408b707e304024111601020445819d811160586044581b2811160c3204458276811160c3a044582808111609b20445826b8111609aa04458129811160a3e04458422811160b460445819381116052a04458134811160f36044583fc811160f6e044582708141a0867033b0219c0d1c0867078b0219c1fec0867061d0219c186c086706190219c185c086704d90219c135c086703750219c147c086705a30219c09a40867054b0219c157c0867032f0219c0ee40867017d043440fa606ca03e9830c80fa609da03e9830e80fa60a0203e9826b80fa609b603e9819b80fa609ea03e980fb80fa60d8203e980fc80fa6065a03e983c380fa60a6a03e9819e80fa60f5e03e982d680fa6064e07b6818bc0cec062f0365018bc186c062f0491018bc1874062f0501018bc1364062f04d7018bc100c062f038f018bc1e94062f00bb018bc147c062f03c5018bc0eac062f04f5018bc1b04062f0085018bc10bc062f0443018bc2124062f0327018bc0cf40f6d006d843a801b601d6006d8074801b60c36006d8248801b60f16006d830c801b609da006d830e801b609ae006d826d801b610ee006d843f801b61106006d8442801b6110e006d803680c5e06760317815980c5e0e560317818b80fa602c603e983d280fa602da03e981e280fa60dda03e9827a80fa6065a01f8818bc0cec062f0347018bc1e2c062f0619018bc13b4062f07fb018bc1874062f0501018bc1374062f04d9018bc09ac062f02ef018bc0974062f033f018bc1bcc062f00b7018bc02e4062f0307018bc0d8c062f032f018bc0c64062f054b018bc0c7c062f02bf018bc01ec0df502bf819d80afe09b202bf826b80afe06ee02bf81e980afe0a3e02bf804280e4a0567033b0159c0d1c0567078b0159c1864056704ed0159c1874056704dd0159c1364056704d70159c136c056704490159c0e1c0567026b0159c0bbc0567051f0159c0974056703a30159c0cfc056700850159c01dc056700b90159c10ec056703d50159c0cbc0a5d006d830d801b60922006d8074801b610ea006d843b801b610fe006d8441801b6110a006d8443801b6068e006d8076801b601d6006d830b801b6091e006d83c5801b60c32006d8276801b60e02006d830e801b60a02006d826e801b609b2006d827d801b6057e006d806d801b608b6006d8224801b6088a006d81f4801b604d6006d8177801b60c3e006d812e801b60c5a006d819f801b60de6006d805b801b60172006d8383801b606be006d8183801b606c6006d8219801b6062e006d8159801b60dee006d81ea801b60f12006d803681b6a08b70875022dc06ac08b700eb022dc03a408b7061b022dc124408b7078b022dc186408b704ed022dc1fec08b7061d022dc140408b704dd022dc136408b7072b022dc1d2408b70163022dc09ac08b70859022dc0bbc08b7044d022dc097408b70835022dc0c1c0de5016382808058e09fe0163827e8058e09f60163826a8058e089e016381f78058e0c2a0163822a8058e0eee016383108058e0f5e016382f98058e067a016382fc8058e014e016382ff8058e02c6045b83028116e0f12045b83788115a057f061b015fc1244057f00e9015fc21d4057f0877015fc21fc057f0883015fc2214057f0887015fc0d1c057f00ef015fc03ac057f0619015fc185c057f054f015fc123c057f078b015fc13b4057f0501015fc13fc057f04fd015fc13ec057f04d5015fc171c057f04c5015fc0db4057f0889015fc1cac057f0835015fc0fbc057f0615015fc1ddc057f0621015fc17cc057f045b015fc17e4057f063b015fc17fc057f0795015fc1814057f060b015fc115c057f0607015fc1bc4057f0601015fc18e4057f0789015fc18f4057f04bf015fc086c057f02bf03ffc1ffc1117033d037a420d60f1608358075820d60e5608358280820d60c3e08358308820d6068e0835843a820d601d20835830d820d609220835830c820d60c2e083582a7820d6091e08358276820d60c3a0835827f820d609fa0835826e820d609b20835827d820d604d60835842c820d605de0835812e820d6067e0835810d820d60de60835805b820d6017208358383820d60c7e083581af820d606c6083583ca820d6062e0835841a8222e0ebe088b80b680fb2106b060b041ac181c106b0601041ac17ec106b05f5041ac0d1c106b0501041ac13fc106b04fd041ac0ccc106b04fb041ac1354106b0777041ac17cc106b05f9041ac17fc106b0605041ac115c106b06f1041ac1914106b08350445c0acc111706210445c222c0ee9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x63d81f4818f60732063d8042818f600ee063d8205818f60796063d8193818f60b3e063d8134818f60f36063d83fa81f7a0c77033b031dc13640c7704d7031dc18740c7704f5031dc1b040c770337031dc136c0c7701f9031dc1e1c0c77051f031dc18640c7704ed031dc0b0c0c7704bf031dc0d940c770397031dc02140c770077031dc0fe40c7703c9031dc0c9c0c77059f031dc09a40c77079b031dc1fd40fbd0317819d80c5e0c360317824880c5e0c320317830b80c5e0a9e0317824780c5e0f160317827680c5e0ff60317830e80c5e09ae0317826d80c5e01ba0317821980c5e062e063b8198818ee00fe063b8222818ee09ea063b8360818ee0f0e01f88222c01fc088b00870222c0cc4088b) (ReplayFast.packedGroup 2 0x870043031ec18f40def045b037bc0ec40def00bb037bc0fa40765063d819d818f60586063d81b2818f60c32063d8276818f60c3a063d826c818f609ae063d826d818f6066e063d827a818f60d82063d80fc818f6097e063d83c3818f60a3e063d831d818f60176))))
def a0 : List (Nat × Nat) := [(33,0x1c407c83c41580a90498104062021), (54,0x38814107c83c01c80a9049810405e010), (177,0x9603f81f20bb05c02b012607e03e01c40cc06401e00c005a02a), (282,0x1e20e607202f81760b0057829812602e), (345,0x38812e07c83c015209303f01c008203001780a8042010), (351,0x7002a413c093020808403c010), (395,0x1c407c83c415209302080c0054021), (500,0x7101f20f105782a412602e), (537,0x7102820f905682a4126041), (546,0x3e417009c0498104042011), (557,0x3880f907882a4138093020808403a010), (607,0x3e41d00e505e02e0152093), (797,0x3880f907882b015209d0498104058021)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa382488028e068200a381938028e064600a381098028e0f3200a382748028e06ce00a381158028e065600a380df8028e0af600a381c48028e07f200a382218028e088200a381e98028e070a00a3820b8028e10da00a380138028e0146004081c4c18740713061901c4c185c0713054f01c4c186c071307fb01c4c1a64071301ab01c4c03bc071300eb01c4c03a4071300df01c4c12440713078b01c4c0ccc071304db01c4c0e24084703c90211c0f74084703db0211c0ddc084703c70211c0f340847009b0211c1cec0847019d0211c040c084705670211c1aa4084705c70211c00f40847046d0211c199c00c50389830e80e260c320389830b80e260a9e0389830d80e260ff60389834c80e2601be038981c48108e071e04238211820ce004e08338081800f20713061d01c4c18640713061701c4c153c0713061b01c4c1fec0713069901c4c06d4071301ab01c4c12440713048f01c4c1e2c0713033301c4c0504071305ed01c4c009c071303890419c0de41067037b0419c21ac1067009b0419c1cec1067019d0419c21b41067083f0419c069c1067075d0419c1c64106701670419c049c0d09057b830e815ee0c32057b830b815ee0a9e057b830d815ee0ff6057b834c815ee036a057b80d5815ee0922057b83c5815ee0a02057b840e815ee09fe057b827e815ee09f6057b820a815ee10ce057b8205815ee0796057b8209815ee0af6083380ce820ce0c020833839d820ce024e0833838c820ce0c0e0833831b820ce0c92060a83ccc18740f3304f503ccc0cdc0f33061903ccc185c0f33054f03ccc186c0f3307fb03ccc1a640f33015503ccc037c0f33036b03ccc12440f33048f03ccc13740f3304d703ccc136c0f3304eb03ccc0bf40f33033d03ccc0d4c0f33029f03ccc1fe40f33035503ccc07d40f33032d03ccc1e64106705230419c0df4106704150419c0f2c106704050419c102c0fff014103ffc040c0a55079981bd81e6607e6079983cc81a920ff3061d03fcc18640ff3061703fcc153c0ff3061b03fcc1fec0ff3069903fcc05540ff3078b03fcc15ec0ff3041703fcc05340ff3015303fcc1fdc0ff3010303fcc0ddc0ff3014101c741fde084607f780a080f32082f01ab020bc03ac082f00e9020bc186c082f0491020bc185c082f048f020bc1e2c082f07fb020bc0ccc082f03f9020bc110c082f0441020bc10f4082f03d3020bc0e14082f03e7020bc026c082f00a9020bc029c082f019d020bc1d74082f083f020bc1aa4082f0011020bc159c082f01670341403d60ff600f5830d803d601ea041781fc8105e0136071c807ac053401eb0153007ac105c01eb00f501c141c760ff6071d830e81c760c36071d830c81c760c2e071d822181c7607a6071d821881c760e3a0706820bc0534082f0153020bc040c082f00f5020b415ee06fa057b820a815ee0816057b81e5815ee080a057b8081815ee0282057a83d7c18640f5f061d03d7c09a40f5f061703d7c09640f5f025703d7c0b0c0f5f036b03d7c13b40f5f034103d7c0c5c0f5f022903d7c15140f5f032703d7c0bf40f5f01ed0109407a60c7601e9830c807a609da01e98161807a60c3a01e9827a807a6097e01e981b5807a6068201e9830b807a609fa01e9827d807a604a601e982bc807a6041201e98106807a603d207af818e81ebe064607af837b81ebe051e07af822d81ebe045207af82a281ebe037a07af831e81ebe04b207af817e81ebe06a602a2831ec18740c7b07df031ec1e7c0c7b07bb03504116e0c32045b82768116e0586045b825f8116e0c3a045b830b8116e0a02045b812b8116e0de6045b83cf8116e0f7606a080f4c18ec03d3020d00f4c082403d3061d00f4c13d403d3057900f4c094c03d3061900f4c13b403d302c300f4c12fc03d3034100f4c140403d304d500f4c1fd403d3031700f4c116c03d304e900f4c146403d3022700f4c1f7c03d305ad00f4c07a40c7b07bb0419418ee0c32063b8276818ee0586063b830e818ee09ea063b825f818ee066e063b81b2818ee0a02063b826c818ee09ae063b826d818ee03ee063b8360818ee03f2063b837b818ee0f0e063b828f818ee08b6063b8274818ee0a32063b83db816b208b702c3022dc094c08b70317022dc0dac08b70365022dc186408b704ed022dc0d0408b70617022dc140408b704fd022dc13ec08b704d5022dc0c0408b707f7022dc0be408b7025b022dc141c08b70353022dc08a408b7079b022dc06f40545031781b580c5e0c320317827680c5e0c2e0317812b80c5e04b2031782a280c020087061d0021c010c062f04f5031d4010e0c36004382488010e0f160043830b8010e091e004383fd8010e0c32004382a78010e00860317806e80c5e08660317818b8116e0676045b82768116e0c3a045b82228116e0c7a045b822d81ebe04d207af82a581ebe06ea07af81d881ebe03a607af804d80eca0c7707af031dc186c0c770491031dc1e2c0c770617031dc123c0c7707fb031dc18640c77054f031dc010c0c7700dd031dc10cc0c770317031dc0cec0c7702c3031dc0d940c7704d9031dc135c0c7704db031dc0cdc0c7701f7031dc1b040c7701f9031dc18ec0ff306f703fcc1e1c0ff3009b03fcc1e6c0ff3051f03fcc0fa40ff3039903fcc0214081507af830c81ebe09da07af816181ebe097e07af830d81ebe092207af83c581ebe0c2e07af824781ebe0ff607af82a781ebe008607af806e81ebe086607af819d81ebe06d607af830e81ebe0a0207af826e81ebe09b207af826b81ebe09b607af826a81ebe0de607af828381ebe05e207af812e81ebe04d207af831e81ebe066e07af80fb81ebe0d8207af80fc81ebe0dee07af83c381ebe060207af8129815120def0327037bc0c8c0b59063d819d818f60c32063d8276818f609b2063d826b818f6088a063d82d1818f608b6063d828f80dd2008702c30021c1864008704ed0021c0d040087061d0021c1404008704d50021c0d2400870043031ec13cc0c7b04df031ec1e340c7b04bf031ec211c0a0d) (ReplayFast.packedGroup 3 0xf50333c1fdc0ccf03550333c07d40ccf032d0333c1a940ccf00270333c00ac07a10423830d8108e07f20423804d81c720147061d0051c1864014706170051c153c0147061b0051c1fec014700430051c1a64014704330051c07a40147063b0051c0b0c0147036b0051c13b4014703410051c095c014702590051c09a4014700a30211c0c04084702fb0211c13a40847022b0211c1ee4084701ed01094028e0c3200a3830b8028e0a9e00a380218028e0c3a00a3830d8028e0ff600a3834c8028e086600a3831d8028e03d200a383d78028e069200a381318028e04d600a381348028e04b200a381338028e04ae00a381308028e09da00a381618028e09ea00a3825f8028e066e00a380d58028e01be))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1b50333c05540ccf00eb0333c03940ccf00df0333c0d940ccf078b0333c0d040ccf04d90333c135c0ccf04db0333c1fd40ccf07df0333c14140ccf079f0333c1eec0ccf07cf0333c0bac0ccf03510333c0a140ccf028b0333c0d240ccf057b0333c108c0ccf03890333c0cac0ccf022b0333c07bc0ccf033f0333c0d4c0ccf085f0333c14ac0ccf) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x6990333c10cc0ccf01e90333c18ec0ccf02130333c0cd40ccf02c30333c13a40ccf07b10333c14640ccf03670333c028c0ccf04ed0333c13d40ccf04bf0333c0cdc0ccf) (ReplayFast.packedGroup 0 0x333c010c0ccf06190333c185c0ccf054f0333c18740ccf061b0333c1fec0ccf))))))
def a1 : List (Nat × Nat) := [(33,0x7101f20f1054824c082021), (81,0xe203e41e20bf0548274126041), (122,0xe205f82c012e08f03f81c00ce06402b815809e04982400b805801f00c005e020), (244,0xe203e41e20ac0548274126091), (395,0x7102000f907402fc1600a9), (452,0x7101fc0fc072032015c0ac054827812609003a01840820300178080038008), (523,0x7102820fe07e038015c0ac04f024c12006002080c005e024), (529,0xe205f825c11e07f038019c0ae056027812606001f00c005e020), (557,0x1c407c83c41a00bc05802a414e093), (701,0x3880fe07e03801900ae04f024c12007402080c005c020), (797,0xe203e41e20ac054828013a093), (798,0xe203f81f80f907883901a00be05e02c0158093), (819,0xe204001f20f5078838019a0a904f0274126041), (891,0x2020f90788374198093), (983,0x3880f9078830017e0b00548284120020), (1019,0x3f819009e04981840be048), (1020,0xe203f81f80e006402b815809e04982400b805802080c0048020), (1023,0x16004001fc0c2058024808003e011)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x68581fc81a1608020685843481a160ee2068580a681a160ad20685809b81a16033a0685841181a1602f20685808b81a16034e0685825881a12106b061d041ac1864106b0617041ac153c106b061b041ac1fec106b0699041ac06ac106b00eb041ac1244106b048f041ac1e2c106b0501041ac13fc106b04fd041ac134c106b04d1041ac0ccc106b04cf041ac13ec106b04d5041ac026c106b0011041ac2064106b00b5041ac18a4106b047b041ac0244106b05ef041ac19bc106b0655041ac0604106b05f5041ac17ec106b0601041ac181c106b060b041ac1e54106b0865041ac20d4107f044d041fc184c0c41083580ce820d60eba083580d3820d60982068283ccc18740f33061903ccc185c0f33054f03ccc186c0f3307fb03ccc1a640f3301b503ccc06ac0f3300eb03ccc03a40f33049103ccc123c0f33078b03ccc0ccc0f33039503ccc0e5c0f3303a503ccc0e640f3303a903ccc0eac0f33037303ccc026c0f33052303ccc06740f33075d03ccc06cc0f33056703ccc1aa40f33001103ccc05e40d05071d819c81c7609fe071d827e81c7609b2071d826981c7609a2071d826d81c760e5e071d80fd81c76065e01da8333c0c740fe90389802180e260c320389830b80e260a9e0389830e80e260c36038983fd80e260d320389821980e2603d20389831d80e2609ea0389805180e2607120667829b8199e04260667819a8199e09ba0667826b8199e09da066782758199e05860667825f8199e05f2066784198199e09b20667833381c760f32071d812d81c7605ea071d837781c76044a071d80df81c760c7a071d81a881c76050a071c83ccc13740f33061d03ccc13d40f3304d703ccc18640f3304ed03ccc0e240f3304eb03ccc0b0c0f33004303ccc20cc0f33061703ccc153c0f33061b03ccc1fec0f33069903ccc10cc0f3301e903ccc028c0f33053703ccc18ec0f33021303ccc05040f3304bf03ccc0be40f3307df03ccc1ad40f33033d03ccc0dac0f3304d903ccc09740f3302fd03ccc08740f33035303ccc0a7c0f33063d03ccc0d440f33028503cc41ad60c3a06b5830c81ad60c2e06b582a781ad60c3606b583fd81ad6008606b5834c81ad6086606b5841981ad603d206b5820b81ad6014606b5827a81ad60f3e06b5828281ad609da06b5816181ad6097e06b580da81ad601d206b5842f81ad601a20852820bc1f0c082f00c301bd402f607f200bd81c2802f6017a0416817cc187405f3036f017cc0c8c05f3087b035a405060c3a0141830c805060c2e014182a7805060c36014183fd805060d32014180da8050602aa014183c58050606fa0141820a805060816014181e580506028202f981a980be6053e02f983ff810120283036b00a0c0bf4028302f900a0c0da40283032300a0420ce068e03e8838ec028c0e3b061d038ec13d40e3b0619038ec185c0e3b054f038ec186c0e3b07fb038ec010c0e3b0699038ec10cc0e3b04ed038ec0b0c0e3b04bf038ec1f7c0e3b079f038ec14140e3b04dd038ec135c0e3b04eb038ec07a40e3b01b5038ec03a40e3b071d0419c0dec1067037d0419c217c106707c30419c034410a5071d826e81c760c3a071d827a81c7609ae071d830c81c7609da071d827581c76067a071d830b81c760a9e071d830d81c760ff6071d834c81c760866071d80aa81c7606d6071d838e820ce05fa083381a9820ce0f320833820a820ce0816083381e5820ce0ffe040483ccc18740f3304f503ccc0cdc0f33061903ccc185c0f33054f03ccc186c0f3307fb03ccc1a640f3301b503ccc05540f3300eb03ccc03940f3300df03ccc12440f33048f03ccc1e2c0f3304d703ccc136c0f3300c303ccc03d40f33035503ccc07d40f33032d03ccc00fc0f33052303ccc009c0791071d830e81c760c32071d830b81c760a9e071d830d81c760ff6071d834c81c76036a071d806f81c760f16071d827681c760682071d81b481c7604b6071d811481c760656071d80a081c760186071d801e81c76004e071d801580f420283041500a0c102c028303cb00a0c104c0283014102a04199e0c3a066780518199e09ea0667830c8199e0c2e066782a78199e0c36066783fd8199e00860667834c8199e0866066782768199e05860667825f8199e0fbe066783dd8199e0f3e066780f48199e0c76066781098199e09ba0667826b8199e09d60667819e8199e066e066780aa8199e06d6066781b28199e09b6066781808199e05f2066781758199e05da066781a98199e053e066781a48199e0496066781a88199e0ff2066781aa8199e03ea066781968199e0cce071d81be81c76082a071d820581c760796071d83ff810120ccf061d0333c18640ccf06170333c153c0ccf061b0333c1fec0ccf00430333c1a640ccf04330333c07a40ccf04f50333c06d40ccf01ab0333c03a40ccf00df0333c12440ccf048f0333c13b40ccf08550333c148c0ccf003f0333c009c07910537830c814de09da05378161814de097e0537830e814de064e05378146814de0fea053783ed814de0fbe053783cf814de0f7607ce81c4c028c0713061901c4c13b4071302c301c4c1874071304f501c4c12fc0713033701c4c185c0713054f01c4c186c071307fb01c4c010c0713069901c4c10cc0713051901c4c0e240a6f0327029bc1f140a6f07f5029bc1f7c0a6f079f029bc1eec0f9d0389816180e260c320389827480e260f620389828c80e2606ce0389805180e260c3a0389830b80e260a9e0389830d80e260ff60389802180e260d320389821980e2603d20389831d80e2609da0389827a80e26097e0389819b80e2609ba0389826c80e2604260389819a80e260cce0389818e80e2605e60389817b80e260fbe0389812e80e260a6e0389828280e260f3e0389819f80e2606560389811180e26037e0389842f80e260c7a0389814280e260712071d81f881c760192057a81c4c18740713061901c4c185c0713054f01c4c186c071307fb01c4c1a64071301b501c4c03ac071300e501c4c1e2c071300c301c4c0e240845) (ReplayFast.packedGroup 3 0x50388c00040e23071103b8c04f40ee30137033b41a1600860685830e81a160c320685830b81a160a9e0685830d81a160ff60685834c81a1608660685841981a1603d20685827a81a160cce0685827681a1605860685825f81a1605f20685805181a160fbe068581af81a160c76068581c481a1603fa068583b181a160e3a0685814281a160c7a068581a481a16067a0685826c81a1609ba0685810e81a1604ba068581b481a160f320685834e81a160f760685828281a16066e068580d581a1602aa0685806f81a1606ca0685824881a160f160685826b81a1606660685835a81a16007a0685801f81a16000a0685800081a16065a0685840581a1606aa0685841a81a1607fa068581ef81a160806))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3890342c07f40d0b07630342c1c740d0b02850342c18f40d0b03490342c0cf40d0b04d90342c13740d0b021d0342c09740d0b03690342c1e640d0b01b50342c037c0d0b04910342c1e2c0d0b03330342c1a140e23037d0388c0fc40e2304150388c103c0e23040b0388c0f840e2304130388c00f40e23003f0388c00440e23019d0388c15040e23) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x61b0342c1fec0d0b06990342c10cc0d0b08330342c07a40d0b04f50342c199c0d0b04ed0342c0b0c0d0b04bf0342c0be40d0b00a30342c1f7c0d0b035f0342c18ec0d0b) (ReplayFast.packedGroup 0 0x342c010c0d0b061d0342c18640d0b06170342c153c0d0b))))))
def a2 : List (Nat × Nat) := [(94,0x38814107f03f01c00ae0560278126090030010405e024), (160,0xe203f81f20f407883a01c00b80570278132093048010405c020), (380,0xe203f41f20f10720334152093), (452,0x3880fe07c83c419a0a904f0274126041), (523,0x2b8158093048010406202f), (667,0x7101f20f4078838419a0be05e02b0152093), (819,0x7101fe0f907882f0152093), (834,0x7101f20f106682a414a09d049814008200e), (858,0xe203f81f20f107582a414a09d049810405e010), (910,0x7f038019c0be057027c126090), (972,0x7101fc0fc05702b013009304801d80d40410180090040018), (1049,0x3880f907882bc152093), (1050,0xe203f01dc0e6057024c0e006a02e013808203001780b4040011007003400c004)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x63830e8018e0c320063830b8018e0a9e0063830d8018e0ff6006380218018e0d32006382198018e0586006381b58018e09da0063827a8018e097e006380f48018e00c600a383c38028e0ec200a383f68028e0dee00a381b78028e0a3200a383ce80c0200c7061d0031c13d400c706670031c028c00c706190031c185c00c7054f0031c186c00c707fb0031c010c00c706990031c10cc00c701e90031c18ec00c704ed0031c0b0c00c704bf0031c0cdc00c708330031c06d400c701ab0031c03a400c703650031c124400c705010031c13fc00c704fd0031c134c00c704d10031c133c00c704fb0031c135400c702f90031c1f7c00c703890031c141400c7035f0031c1eec00c703390031c07f400c707630031c1c7400c7069d0031c0a1400c7063d0031c0d2400c701090031c0cbc00c708730031c0d5c00c701370031c018c0293086b00a4c1004029303ed00a4c11340293061300a4c00840293002500a4c026c029306a900a4c18840293062900a4c2194029305ef00a4c1e540293065500a4c182c029305f500a4c181c0293060102fd4018e0c36006382488018e0c3a0063830c8018e0c2e006382a78018e0ff60063834c8018e01d2006382828018e06be006381a48018e0356006380da8018e0f760063809b8018e024e006383c58018e00c605408093c1404024f04ff0093c13f4024f04d30093c1344024f04cf0093c13ec024f04d50093c113c024f03ef0093c1854024f04030093c0e3c024f06210093c026c024f06a90093c0084024f00250093c2194024f06290093c1e54024f05ef0093c182c024f06550093c181c024f05f50093c18040bf50063830e8018e0c320063830b8018e0a9e0063830d8018e0ff60063834c8018e0356006380da8018e06be006383dd8018e026e006381a48018e0f3e006382828018e01d6006380748018e0922006383c58018e09da0063826e8018e09b20063826b8018e0666006381b48018e01a20063812e8018e10be0063810e8018e0042006380128018e09d6006381b38018e00c6012781f78049e08060127804d8049e0d520127805b8049e0cde0127825c8060200c706170031c186400c700d30031c130c00c7061d0031c153c00c7061b0031c1fec00c706990031c06d400c701ab0031c03bc00c700e10031c124400c7048f0031c1e2c00c703330031c136c00c7019d0031c17ac00c701910031c069c00c700ad0031c171c00c704a70031c018c024f06730093c049c0293071501d0404de0c3601378248804de0f16013783fd804de0c2e013781f8804de082a01378207804de07c201378209804de033a013782a0804de0bd6013783ae804de097201378340805fa021308330084c1874021306190084c185c0213054f0084c186c021307fb0084c010c021306990084c10cc021301e90084c028c021304f50084c199c021303890084c1d8c0213071d0084c0a14021304ed0084c0b0c021304bf0084c0be4021307df0084c1eec0213069d0084c09dc021305a90084c0d2c0213063d0084c0d240213079f0084c1f3c0213063b0084c07f4021305050084c06d4021301ab0084c1244021305010084c2074021304ff0084c13f4021304dd0084c1364021304d70084c13ec02130109009bc13ac026f0367009bc0bcc026f025d009bc0cfc026f085f009bc04dc0293041500a4c219c0293039900a4c102c0293041300a4c06740293060100a4c1cec029301a700a4c181c0293063700a4c049c0293060b00a4c19240293019100a4c1d640293013d00a4c01240cc90137830e804de09ea0137819b804de0c320137830b804de0a9e0137830d804de0ff60137834c804de035601378075804de01be01378248804de0f1601378280804de103a0137827f804de09fa0137826b804de09f60137826d804de09aa0137805c804de08fa0137806c804de0136013783bb804de0806013781fc804de0802013781cb804de0cb60137839d804de034e013782fd804de0c6e013781aa804de024e01378300804de03ea01378303804de065a01378305804de007e01378324804de028e013780a5804de03220137802481992021304fd0084c1874021306190084c185c0213054f0084c186c021307fb0084c010c021306990084c10cc021300a30084c13b4021302c30084c13d4021304bf0084c0be4021306670084c1f7c021305050084c1344021308330084c07a4021303890084c1d8c0213071d0084c0a14021307bb0084c1a74021302770084c16a4021305d30084c0d340213063d0084c0d240213063b0084c07f40213035f0084c0d3c021303370084c06d4021301ab0084c03ac021300e90084c0d94021304910084c123c0213078b0084c1374021304d90084c135c0213033d0084c08740213025d0084c0da4021307990084c1a14021307110084c1ad402130109009bc1004026f009b009bc148c026f0567009bc1aa4026f032d009bc20d4026f03550405404260c3a0109830c804260c2e010982a7804260c36010983fd804260d32010980d580426036a010983888042601d20109824880426091e010983c580426066601098084804de089e013781f7804de08060137804d804de0a460137834d804de02e201378354804de10320137800881c0a0213061d0084c1864021306170084c153c0213061b0084c1fec021306990084c06ac021301b50084c1c44021300e10084c12440213048f0084c1e2c021303330084c21a40213019d0084c1504021301790084c04dc021303f90084c10f4021303e70084c04240293075d033e404de033a01378248804de027a0137809b80526029204c180a381306104604c180d381306091a04c1826081336099a06758258819d600a60675833a81ade007206b7829181ada0e23061b0388c12440e23078b0388c1fec0e2305010388c20740e2304ff0388c13f40e2304fb0388c10540e2308670388c102c0e2304130388c18040e23019d0388c15040e2306070388c04f40e2301370388c051c0e23060b0388c18dc0e2301a70388c13340c91) (ReplayFast.packedGroup 3 0x149805d805260136014984148052609120848809bc1874026f0619009bc1364026f04db009bc0ce4026f02690297404260c3a0109830c804260c2e010982a7804260c36010983fd804260d32010980758042601d201098071804260922010983c58042609b2010981998042609b601098209804260802010981f680426089a010981e180426085a0109805d80426013601098357804260e860109800e80426109201098353804260efe0109824480426090a0109802c8042602d201098033804260e06010981ed80426025a0109805c8042604d20109822080426065e052e8051c0b0c0147036b0051c1864014704ed0051c18740147036f0051c13dc014703230051c1464014704bf0051c1e740601))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x14b82198052e1066014b80318052e0146014b80848052e06ca014b81998052e098a014b81b68052e033a014b80a5805fe0f42017f81f7805fe0806017f8217805fe04a6017f814a81eaa0297036b00a5c1864029704ed00a5c18740297050100a5c13540297026b00a5c0bbc029706c300a5c1724063101498248805260792014981e580526079e) (ReplayFast.packedGroup 1 0x52e064e014b80218052e0c3a014b830c8052e0c2e014b82a78052e0c36014b83fd8052e0d32))))
def a3 : List (Nat × Nat) := [(49,0x7101f20f10548274126041), (81,0x3880fd07c83c4152093), (132,0x3880fc06602b815809c04981f0082020), (147,0x12c07f039815809304801f80d403c01d80c005e00f), (155,0x1c4070827c12608e), (164,0x25811c06602b815809e04e024c0fa04101d808003c01d), (165,0xe203e41e20e106602a413c09303d810405e01d), (904,0xe205f82f80fe07e038015c09303b014408202e)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5b805a8016e06c6005b80bb8016e0c52005b802d809de0b8e027781b6809de033a02778201809de04d602778177809de063a031880bbc13ec02ef04ff00bbc13f402ef04d500bbc0f7c02ef077700bbc196c02ef05fb00bbc180402ef060700bbc182c02ef079500bbc140402ef03fd00bbc187c02ef01ab00bbc0dac02ef061b00bbc124402ef061700bbc123c02ef07fb00bbc1c0402ef061900bbc11dc02ef017f00bbc087402ef06e300bbc067c02ef0177013bc06a404ef0403013bc0d9c04ef02ef013bc0c740601021d826580876090e066080bfc12f402ff06e300bfc12cc02ff04b10330405ee09fa017b827d805ee0c6a017b82498191a02cb061d00b2c186402cb061700b2c153c02cb061b00b2c1fec02cb069900b2c06ac02cb00eb00b2c03a402cb00e300b2c124402cb048f00b2c1e2c02cb050100b2c207402cb04ff00b2c13f402cb04d300b2c134402cb04cf00b2c13ec02cb04d500b2c02ec02cb009b00b2c206402cb073300b2c11ec02cb009100b2c052c02cb073500b2c1abc02cb074300b2c18dc02cb062900b2c17bc02cb065500b2c17d402cb05fb00b2c180402cb060700b2c182c02cb079500b2c02ac02cb061f00b2c125402cb049903244052e0ff6014b82808052e09fe014b827e8052e09f6014b826a8052e077e014b83bd8052e0c3e014b832a8052e0bea014b82fd8052e0c02014b83038052e0c16014b83ca802ae0156014b80b38052e02e206e28055c02ec0157061d0055c1864015706170055c153c0157061b0055c1a64015701ab0055c12440157048f0055c1a6c015707470055c122c015706e30055c067c035100698051801a600c600698419801a60c3a0069830c801a60c2e006982a7801a60c36006983fd801a600860069834c801a60866006980d5801a601d2006981b2801a6092200698247801a60a0200698084801a600d200ab80558052e02ca014b81d88052e0766014b80a5805ee02e6017b805d805ee0136017b807d805ee064e017b8376805ee067a017b800c805ee0f6e037480b2c187402cb061900b2c185c02cb054f00b2c186c02cb07fb00b2c1a6402cb01ab00b2c03ac02cb00e300b2c124402cb078b00b2c140402cb04ff00b2c13f402cb04fb00b2c135402cb014900b2c0d8402cb016500bdc05bc02f7013500bdc05cc02f703fd00bdc0f7c02f703f100bdc187c02f7077700bdc196c02f705fb00bdc180402f7060700bdc182c02f7079500bdc1b8c02f7009100bd404d6026a017f806c805fe01ae017f80d3805fe091a06ea80bdc02e402f700b100bdc0d2402f7041700bdc0d8c02f7017b00bfc1a8402ff028901fb40526026a014984118052603460149806d80526091a06ea807dc05cc0d3500ab830e802ae0c3200ab830b802ae0a9e00ab830d802ae0ff600ab834c802ae035600ab8075802ae01c600ab8248802ae091e00ab83c5802ae0e0200ab8280802ae103a00ab827f802ae09fa00ab8269802ae09a200ab8267802ae09f600ab826a802ae07ea00ab8203802ae07ca00ab81db802ae017600ab804d802ae0e6a00ab83a1802ae0e8a00ab8399802ae0c6e00ab8314802ae0bde00ab832a802ae0bea00ab82fd802ae0c0200ab8303802ae0c6600ab831a802ae092606468034c010c00d3061d0034c186400d306170034c153c00d3061b0034c1fec00d306990034c10cc00d308330034c018c00d300a30034c042400d301ab0034c03ac00d300e90034c038c00d304910034c123c00d3078b0034c1c0400d303330034c02ac00d30069007dc0fd401f70407007dc0f9401f70429007dc109c01f703b7007dc02ec01f7009b007dc04bc01f70743007dc1d1401f7006b007dc1a6c01f705e3007dc0d8401f70167007dc05c401f70381007dc1c0c01f70253007dc02dc01f70707007dc0d8c01f70425007dc0a240d41006b8244801ae0916006b8035803ee01b601a68034c02ac00d3032f0034c010c00d3061d0034c186400d306170034c153c00d3061b0034c1fec00d306990034c10cc00d308330034c018c00d300a30034c042400d301ab0034c055400d300e90034c038c00d302c30034c124400d3014b0034c04d400d30069007dc052401f70873007dc0d5c01f700f1007dc05cc01f70829007dc1234034500f1830c803c609da00f183fd803c607f200f180a9803c602a200f181a9803c606a200f1807e803c601f600f181bd803c607e600f18129803c60d7e00f180de803c60faa02728034c04d400d3061d0034c186400d306170034c153c00d3061b0034c1fec00d306990034c06ac00d301550034c038c00d304910034c016400d300690078c179c01e308090078c005c01e3001d0078c123401e303970078c0dec01e303f90078c068c01e305c50078c03c402ff035300a64052e0c36014b82488052e0ff6014b81d88052e0766014b81dd8052e0176014b804d8052e0a92014b8245821220157032f0055c018c015708330055c1874015706190055c185c0157054f0055c186c015707fb0055c010c015706990055c10cc015700e90055c0d94015704910055c1404015703270055c04dc015700ab00a5c0eb4029703b100a5c0ecc029703b700a5c02ec0297009b00a5c009c0297084900a5c0dd40297033d03db402ae065e00ab809b802ae008600ab830e802ae0c3200ab830b802ae0a9e00ab830d802ae0ff600ab834c802ae086600ab8419802ae00c600ab8051802ae021200ab8074802ae01c600ab8248802ae029200ab802c802ae0156014b81f88052e080e014b800e8052e026a00688055c186c015700430055c1874015706190055c185c0157054f0055c1fec015706990055c038c015700e90055c10cc015708330055c018c015700a30055c04240157032f0055c04dc015701490055c0164015704910055c06ac015707350055c03bc015700ed0055c03940157048f0055c1e2c015703330055c00bc0157002d0055c052c015705c70055c11f40157009b0055c02ac02ff03fd00bfc0fd402ff06cf00bfc176c0dd5) (ReplayFast.packedGroup 3 0x5b83068016e0c12005b83018016e0bfa005b832e8016e0caa005b82f78016e09f6005b827e8016e0eee005b832d8016e0bf6005b83008016e0c0e005b83058016e0f2a005b81fe8016e0c3e005b84198016e01c2005b81618016e091e005b82768016e0682005b819f8016e019e005b805a8016e00b6017781a4805de082e01778114805de0656017780dc805de072e017782388015a016b0617005ac023c016b0091005ac186c016b0491005ac123c016b0701005ac134c016b04d1005ac133c016b009f005ac0284016b0629005ac1b8c016b0477010e4016e0c2e005b80478016e0122005b80778016e01d6005b830d8016e0922005b83c58016e0c3a005b830c8016e09a6005b82688016e099e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5b834c8016e0866005b80318016e0146005b80b28016e07be005b82808016e103a005b827f8016e01c6005b82488016e0356005b81d88016e0e6a005b831b8016e02f6) (ReplayFast.packedGroup 0 0x5b826a8016e0c3a005b830c8016e0c2e005b82a78016e0c36005b83fd8016e0086))))
def a4 : List (Nat × Nat) := [(45,0x3880f907882a412607d02080bc04e00e), (52,0x7101f20f106602a4126041), (53,0x17c08e03f017609c04001f40b803c01d809404001d), (85,0x3ab1c0c3880fc05602000fa06602080bc05a020), (120,0x38816007883a01c00cc05602a412605e02e0134058020), (125,0x30015807d026810407603801780b4048020), (154,0x17c08e03f017609c04001f409a03c01d80ac04001d), (164,0x17c08e03f017609c04001f40d804d01e00ec04001d), (165,0x1c407e02b013809303e819808202f016808804001c), (178,0x7101f80ac04e024c0fa04101780b404000e), (189,0x1b68d62093), (191,0xeac7030a081bc0da06601e00e0064014), (270,0xa081f40ca03c01c00c8028005)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b80dc8006e0036005b81d88016e0766005b81d78016e0296005b805d8016e0136005b80488016e016e005b81b18016e02f2005b81738016e063a03c4800dc187400370619000dc185c0037054f000dc186c003707fb000dc1a64003701ab000dc03b4003700eb000dc0384003700e3000dc12440037048f000dc1e2c00370701000dc14040037081d000dc13fc003704fd000dc134c003704d1000dc133c003704fb000dc135400370735000dc18dc0037017b000dc183400370609000dc180c003705fd000dc17dc0037005b000dc006c011f03970047c0e94011f07790047c0e54011f00bb0047c026c011f061f0047c1954011f06570047c1d0c011f07450047c17d4011f06410047c18a4011f05fb0047c023c016304650058c1804016300b70058c181c016306db0058c182c016300ab03ca4006e0c3a001b830c8006e0c2e001b82a78006e0c36001b83fd8006e0d32001b80718006e0922001b80d58006e0e6a001b80708006e06d6001b82478006e0666001b826a8006e08e2001b82e78006e00ae001b81a98006e01a6001b82328006e0092001b80228006e0b9a001b818e8006e064e001b80588006e025e001b829e8006e023e001b808b8006e0ab6001b820e8006e07c6001b81f98006e003606768058c1874016306190058c185c0163054f0058c186c016307fb0058c1a64016301b50058c1e2c016304d90058c136c016304430058c0f4c0163019d0058c06c4016302690058c0d5c0ea5005b827e8016e09f6005b84338016e080a005b81cc8016e0c02005b82e78016e0c0e005b80898016e0232005b83248182a008f00690023c018c008f08330023c1874008f06190023c185c008f054f0023c186c008f07fb0023c010c008f06990023c10cc008f01ab0023c0384008f00e30023c1244008f048f0023c1404008f081d0023c13fc008f04fd0023c13ec008f005b0023c0fc4008f03b30023c219c008f07350023c1804008f06370023c181c008f017b0023c182c008f060d0023c02c4008f00470059c1f0c0167028f0059c02d40167032b0059c06f4016701b90059c189c016703990059c173c016701130059c04640c91004780588011e09aa004784198011e00b6004781f08011e0a020047840e8011e09fe004780318011e00860047830e8011e0c320047830b8011e0a9e0047830d8011e0ff60047834c8011e01c6004782488011e0356004781d98011e0e6a0047831b8011e02f6004783068011e0c12004783018011e0cbe004782fa8011e0caa004782f78011e0866004781f88011e00d20047806f8011e091e004783c58011e0e02004782698011e09a2004782678011e0e86004783a28011e0c52004780598011e051e0047805a8011e0656004780dc8011e07320047802381672016b02c3005ac1864016b04ed005ac0d04016b0229005ac089c016b04e5022d402ce0bde00b3830c802ce09da00b382a8802ce0c5e00b3800a802ce008200b38352802ce000200b38202802ce0d5607788058c1354016308330058c016c016303e10058c14040163081d0058c13fc016300630058c010c0163061d0058c1864016306170058c153c0163061b0058c1fec016306990058c038c016304910058c06ac016303b30058c1cd4016306370058c05ec0163060d0058c1824016306030058c197c016305f50058c1954016305ef0058c10cc016303f10058c037c0163048f0058c13b4016307010058c1544016304d90058c134c016304d10058c135c016304cf0058c0d24016302530058c1d0c016307450058c18bc016306290058c0054016300410058c1a940163032b0058c0004016304050058c1de40163029f00f74016e0146005b80318016e1066005b830e8016e0c32005b830b8016e0a9e005b830d8016e0ff6005b80218016e0d32005b82198016e036a005b80d58016e01da005b80758016e01ca005b80718016e0922005b82478016e0f16005b82768016e0e02005b82808016e103a005b82a88016e09fe005b827e8016e09ba005b826c8016e09a6005b82688016e099e005b827d8016e09aa005b80b28016e07fa005b81ef8016e0762005b830f8016e0eee005b839a8016e0cb6005b831b8016e0bf6005b83008016e0c0e005b83058016e0f2a005b80bd8016e0c1a005b83048016e0c06005b82fe8016e0cba005b832a8016e0bde005b802d802c6016200b3805a802ce069200b38129802ce103200b38059805de0c5e0177806c805de01ae0177804f805de01420177839c805de0d5a01778324805de0c5201778367805de009e017781e4805de01aa0177836d805de04d2017781b4805de032201778371805de04ba01778201805de06b201778379805de063a0177818380c62016b0619005ac13b4016b061d005ac185c016b054f005ac186c016b07fb005ac010c016b0699005ac03ac016b00ed005ac06ac016b01b5005ac10cc016b0833005ac028c016b0063005ac0594016b03b1005ac1404016b081d005ac13fc016b00e3005ac1244016b0735005ac18dc016b005b005ac02c4016b0069005ac0b0c016b0365005ac1e2c016b00b500bbc0a3c02ef028100bbc0a1402ef041700bbc0bac02ef03f700bbc02cc02ef031d00bbc05f4080500b1826a802c607be00b183bb802c60cb600b182fd802c60c0200b18303802c60c1600b1830d802c6092200b183c5802c60ff600b1830e802c60c3200b18280802c609fa00b1827d802c606c600b18058805de01b20177839c805de0c92017783a8805de0bba01778201805de05de017782e4805de063a056c805ac13f4016b04fb005ac1354016b03df005ac1ddc016b065b005ac17ec016b0601005ac181c016b060b005ac1e4c016b00a3005ac20cc016b02c3005ac0d94016b0619005ac13b4016b0341005ac1fec016b061b005ac185c016b0501005ac2074016b04ff005ac136c016b06a1005ac0b9c016b02cf005ac0b2c016b031d005ac0c9c016b06f3005ac162c016b05af005ac100c016b0653005ac08b4016b0797005ac1c240791) (ReplayFast.packedGroup 3 0x5b830b8016e0a9e005b82478016e09da005b81a08016e0c36005b81b08016e059e005b81658016e0d36005b83798016e067a022c8015c0cbc0057061d0015c1864005706170015c153c0057061b0015c1fec005706990015c03ac0057078b0015c1364005704db0015c0ec4005703b30015c0ebc0057014b0015c0dd4005700bb0015c026c005700910015c009c0057002b002dc02dc00b703ad002dc0ee400b70179002dc09a400b7053101e24006e008e001b80348006e0146001b80318006e1066001b830e8006e0c32001b830b8006e0a9e001b830d8006e0ff6001b80218006e0d32001b82198006e01d6001b81618006e06ca001b83c58006e09da001b81478006e016a001b81958006e037a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb1826a802c6065600b180e1802c6011e00b18167802c6059600b18379802c60a0e00b182a2802c606b600b18178802c6060200b1817e802c605ba00b1813880aea011f028b0047c0d3c011f03650047c13fc011f04d30047c13ec011f02e50047c1a84011f03270047c1a3c011f027d0047c09ec011f05110047c1a2c011f026d02b04016e0c32) (ReplayFast.packedGroup 0 0xb18161802c606d600b18276802c60a0200b18268802c6099e))))
def a5 : List (Nat × Nat) := [(13,0x1c407c83c41600a904982440fa041), (21,0xe203f015c0ac04e024c12007d020808003800f), (35,0xe203e41e20a904981f408200e), (45,0x1c407903c41da0e806682c01580a902080bc05a020), (71,0x3f01f20f107603a019a0c9058027012608c), (88,0xfc07c83c419a0b705802a41380980498240118089), (90,0xe203e41e20d005802a4126088)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbd007ac0f1c0cb100bd830e802f60c3200bd830b802f60a9e00bd830d802f60ff600bd834c802f601de00bd8248802f6091e00bd83c5802f600b200bd8348802f60aa6037c805bc0fc4016f037b005bc009c079100b1830e802c60c3200b18134802c6026e00b181088152a015b06170056c12bc015b04ad0056c1d040eb500ab8232802ae08c2059c8012c1404004b081d0012c13fc004b061d0012c1864004b06170012c153c004b061b0012c1fec004b06990012c038c004b04910012c06ac004b07350012c18dc004b017b0012c1834004b06090012c180c004b05fd0012c17dc004b048f0012c1c04004b04d30012c1344004b04cf0012c1354004b03970012c0e64004b03730012c0e54004b07430012c1d14004b00250055c195c015706410314400ee00c6003b8021800ee0c3a003b830c800ee0c2e003b82a7800ee0c36003b83fd800ee0d32003b8071800ee0922003b80d5800ee0866003b8419800ee0146003b8023800ee0036003b8129800ee0056003b839a800ee0692003b8197800ee0166003b80da800ee02aa003b8074800ee0f16003b8276800ee0a02003b827f800ee09fa003b826c800ee09ae003b827d800ee09b6003b819a800ee007600ab812b802ae043600ab8111802ae016200ab80f8802ae0b1200ab80f7802ae033a00ab810a802ae06a600ab839c802ae067200ab8385802ae03f600ab81ab802ae0a8200ab83a5802ae098600ab80c7802ae032200ab81fc802ae081600ab830f802ae015600ad832781932007700b3001dc1864007704ed001dc1374007704d9001dc00ec015b00ad005bc0bc404b900b3830c802ce05de00f48056c13f4015b04d90056c1864015b04ed0056c0b0c015b00af0056c1344015b05d30056c0cd4015b00630056c010c015b061d0056c185c015b054f0056c186c015b07fb0056c1a64015b00e30056c1244015b01ab0056c10cc015b08330056c028c015b00470056c006c015b02530056c00ac015b07350056c0d24015b032f0056c01a4015b01b50056c03a4015b078b0056c1374015b003b0056c02c4015b025d0056c0674015b03690056c1ce4015b01b30056c06c4015b05e90056c0d8c015b00ad0059c0d5c0167072d0204402be066a00af814f802be037e06ee8056c0d5c015b032f0056c03bc015b00ed0056c186c015b04910056c185c015b048f0056c1e2c015b07010056c1364015b03330056c136c015b00ad0057c02bc016705c70059c0354016707510059c0164016704650059c14fc016701fb0059c0f5c0ce100b1820a802c6080600b181c7802c6024e00b1804d802c6002a00b180b381dfa00770043001dc187400770619001dc185c0077054f001dc186c007707fb001dc1a6400770433001dc20cc00770063001dc028c00770047001dc006c00770253001dc00ac00770349001dc0b0c0077036b001dc13b400770341001dc097c00770259001dc09a4007707a1001dc00ec016304e90058c0d9c0163022b0058c06fc016300b10059c0c9c016707b9017d402c60ff600b1830e802c60c3200b1830b802c60a9e00b1830d802c60d3200b180d5802c6092200b180ce802c6034e00b18097802c601de00b183c5802c60af600b181fc802c60d2203d2801dc0cd400770253001dc0b0c0077036b001dc1374007704d9001dc135c007704eb001dc0c0400770225001dc0c9c0077021500f84006e008e001b80348006e0146001b80318006e1066001b830e8006e0c32001b830b8006e0a9e001b830d8006e0ff6001b80218006e0d32001b82198006e0586001b81b58006e09da001b81a08006e0036003b82cb800ee0056003b8058800ee0d56003b801d802ce0a8a00b38116802ce09ca00b3819e802ce0cce00b38059802de04b200b78134802de0f5e00b7817e802de0fc600b781a9802de028200b7820b802de017a00b7809781fe2016702c30059c0d04016706190059c13b40167022d0059c1394016706670059c1384016705450059c165c016700b10059c028c016708330059c0d940167061d0059c1374016704d90059c135c0167025d0059c18f4016707d10059c14dc016702810059c0a14016707bb0059c1c74016702eb0059c0854016702f5041c400ee0c32003b830b800ee0a9e003b8021800ee00c6003b8034800ee0036003b830e800ee0c36003b83fd800ee0d32003b8219800ee0b2e003b8058800ee0166003b8276800ee0d56003b8419800ee0146003b8023800ee0056003b8161800ee067e003b812b800ee04b6003b810f800ee01ea003b801d802de09ce00b7822d802de050200b78142802de051a00b6801dc0cac0077032f001dc187400770619001dc185c0077054f001dc186c007707fb001dc1a64007701b5001dc03bc007700eb001dc0394007700df001dc0dac00770491001dc1e2c00770301001dc0bf400770327001dc07b40077054b001dc1e8400770141001dc067400770417001dc045c007700ad001dc171c00770059001dc0f24007703d3001dc0f3400770377001dc040c00770015001d4045e0f160117830d8045e0a660117804d821e201eb02c3007ac0dac01eb0619007ac13b401eb031d007ac1fd401eb04e70180402de0c3a00b7830c802de0c2e00b782a7802de0c3600b783fd802de0d3200b780da802de02aa00b78075802de01ca00b783c5802de09b200b7826b802de0e3a00b7810a802de107200b781a9802de016e00f58273803d6028200f5820b803d601ea011780978108a016f0365005bc1374016f04d7005bc13ac016f07d1005bc0bdc016f07bb0175402ce066a00b38419802ce058600b3830c802ce09da00b381a0802ce0c2e00b3826c802ce09ae00b38114802ce044e00b3805a802ce03e200b382c4802ce04ae00b38272802ce050a00b3810a802ce0cce071c8058c028c016302c30058c0dac016306190058c13b4016303410058c185c016304fd0058c13ec016300b10059c08a4016702270059c02d40167025b0059c13a40167028b0059c0a34016702fd0059c0d4c0545) (ReplayFast.packedGroup 3 0x3b822b800ee0de2003b843e800ee090a003b83b3800ee0d36003b8129800ee051e003b8258800ee016a003b83e9800ee037203a88012c02cc004b00a30012c018c004b08330012c1874004b06190012c185c004b054f0012c186c004b07fb0012c010c004b06990012c10cc004b01ab0012c038c004b04910012c123c004b078b0012c1c04004b05010012c2074004b04ff0012c134c004b04d10012c133c004b04d50012c011c004b032f0012c006c004b03490012c094c004b002b0012c1cd4004b06370012c05ec004b060d0012c1824004b06030012c17f4004b05f70012c00ec004b0025005ec11c4017b00ab005ec02c4017b07a1005ec02dc017b0743005ec1d14017b0629005ec17bc017b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x258380800960c3a002582808009609fe0025827e8009609f60025826a8009600860025834c8009601d200258219800961066002580318009601460025803480096016600258012800ee08aa003b8209800ee0802003b81f6800ee089a003b8309800ee0786003b805d800ee0136003b83bb800ee0c42003b82f9800ee0bf2003b82ff800ee0c0a) (ReplayFast.packedGroup 0 0x25830d8009609220025830c800960c2e002582a780096091e002583c5800960ff6))))
def a6 : List (Nat × Nat) := [(13,0xe203e41e20b0054824c0fa041), (18,0x3880f907882a4126041), (85,0x30013004101f00e006002000e806401e007), (86,0x38817e09b03f810007f03d019c0b40540208064014004), (87,0x7c83a01920b80548298132096), (88,0x1c4060027c138098049824011c020), (89,0x3880ff07c83c4152093), (91,0x2b815809e049824005800f)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x18f83308063e06ce018f82758063e0b22018f82708063e0de6018f82838063e057a018f81148063e05ce018f81728063e0656018f82858063e06c2018f802b8063e04ba018f834d8063e008a018f813480f2a02f3032500bcc187402f304f700bcc186402f3061700bcc153c02f3061b00bcc1fec02f3069900bcc066c02f300e300bcc094c02f3002500bcc0d9402f3049100bcc123c02f304ed00bcc140402f304dd00bcc135c02f304d500bcc0cf402f3048b00bcc13ac02f3051d00bcc050402f3035d00bcc0af402f302c500bcc141c02f302c900bcc1f3c02f3011700bcc20b402f307bb00bcc0d5402f307a900bcc09a402f305e700bcc210407b101778192805de0c3a0177827b805de033601778074805de004a0177830d805de09220177830b805de091e0177830c805de09da017783fd805de0a020177827f805de09fa0177826e805de09ae0177827d805de09aa017781e0805de077e017783bd805de0766017781d7805de076e0177830f805de0caa0177805d805de013601778424805de0c22017782fa805de067a01778245805de090a017782fd805de09d601778300805de0a3a01778303805de0c16017783ca805de0282017781ae805de057a017780cb805de0316063e80a0c094c0283036500a0c13b40283034100a0c1e6c028306f3011640076066a001d830e800760c32001d830b800760a9e001d830d800760ff6001d834c800760336001d80748007601c2001d80718007604a6001d8012800760922001d8247800760f16001d8276800760282001d805d800760136001d800e805de0782017781db805de077601778090805de10920177834b805de0912017781ae805de00a601778195801a2003b061b000ec026c003b00bb000ec1874003b0619000ec185c003b054f000ec1fec003b0699000ec03b4003b00e9000ec038c003b0253000ec0094003b0365000ec1244003b048f000ec1e2c003b0701000ec0ccc003b0471000ec1d0c003b06af000ec05dc003b043f000ec0f9c003b043d000ec109c003b07ab000ec007402f306eb00bcc212402f3031b00bcc019c02f3077f00bcc017402f3048500bcc110c02f3013100bcc05a402f3074100bcc1c0c02f30189006a405de0c360177804d805de066a0177830e805de0c320177830b805de0a9e017783fd805de0d32017780cd805de01c201778071805de092201778247805de0f1601778276805de02ee01798215805e60ede01798090805e606560179834b805e606ba006880bbc00740b79014181d980506080e0141820580506003a05bc808cc00ec0233061d008cc186402330617008cc153c0233061b008cc1fec02330699008cc038c02330253008cc0a3c02330295008cc0a240233011900a0c0ecc0283040700a0c102c0283001d02de4046602120119830e804660c320119830b804660a9e0119830d804660ff60119834c8046601d2011982488046609da011981a0804660a020119805d8046601360119808c8050606c2014181668050605920141817080506014e0141837980506067a022c808cc186c0233009b008cc02ec023300f5008cc1874023304f7008cc0cd402330619008cc185c0233054f008cc1fec02330699008cc03ac023300e1008cc00940233078b008cc13b402330341008cc13fc023304fd008cc045c0233031b008cc0b8c0233072f008cc04640283031100a0c13a40283054500a0c089c0283033f00a0c0cac0283070700a0c10d4028303b900a0c1dbc08610119830d8046601360119805d804660c3a0119827b804660c320119830b804660a9e011983fd804660d32011980778046601d201198248804660f160119826e8046609b20119826b8046609b6011981b68046604c601198184804660b8e011983a98046609d60119819e804661092011981db8046600b203ce808bc1874022f04f7008bc1864022f04ed008bc186c022f0501008bc1354022f0313008bc14b4022f0263008bc0c14022f051d008bc1bcc022f0507008bc16c40a8900f5827f803d609f600f581aa80ab20077061d001dc186400770617001dc153c0077061b001dc1fec00770699001dc03a400770025001dc1244007704ff001dc1374007704fb001dc136c0077003b007ac13dc01eb005b007ac0e6401eb0391007ac02ec01eb009b007ac1d0c01eb06af007ac03d4022f026b008bc0c6c022f0303008bc0994022f058b008bc1434022f02d7008bc1f3c022f0313008bc0a3c022f0295008bc0d54055900f5830d803d6013600f5805d803d6004a00f5830e803d609ee00f5802d803d6072a00f581d2803d6074e00f5830c803d60c2e00f582a7803d60ff600f5834c803d6033600f58075803d601d200f58129803d606ca00f58248803d6091e00f583c5803d609da00f58199803d6075600f580c4803d6017a00f5807a8045e037a011781cd8045e0d2a011782458045e09920117834d8045e1092011781b08045e073a011781478045e05d2011781b18045e0a660117843881c0a01eb00bb007ac094c01eb0341007ac089c01eb0069007ac0cf401eb028f007ac2124073900bd830b802f6031200bd830e802f609ee00bd830c802f609da00bd83fd802f60a0200bd826a802f606ba00bd82da802f6057a00bd8162802f6108200bd8293802f60a0e00bd81cd802f606ce00bd8182802f6059200bd808e802f60b2200bd8188802f6055e03a08034c02ec00d303410034c08a400d302270034c0cfc00d3033d0034c206400d3032f041d4016e04a6005b81b28016e0c32005b82768016e0682005b830e8016e0c2e005b82808016e0372005b82d58016e0526005b81628016e0d7e005b81148016e04ae005b83798016e0f3e005b83dd80ba200770253001dc009400770365001dc186400770617001dc153c007704ed001dc1fec00770501001dc1364007704d7001dc135400770413001dc0424007703a9001dc0a3c0077051f001dc06e40077020f001dc16ac007702c5001dc1afc0077005b001dc0ba4007702e5001dc17240651) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x54f00c7c186c031f07fb00c7c1a64031f00e100c7c094c031f002500c7c1244031f048f00c7c1e2c031f04ed00c7c1144031f041300c7c0f0c031f009b00c7c05e4031f006900c7c0cac031f01bd00c7c173c031f01230210405e608a20179819a805e60ff60179830c805e60c2e017981ae805e6058a0179834f805e602460420808bc0b4c022f0325008bc0a9c022d001d808c800760076001d819a800760c3a001d830c800760c2e001d82a7800760c36001d83fd800760d32001d80708007604a6001d81b2800760922001d82478007609da001d81a0800760e02001d82808007609ba001d826c8007609ae001d826a800760212001d827b80076003a01798192805e602ee01798238805e602f2) (ReplayFast.packedGroup 2 0x21f83fd8087e0c32021f830b8087e032e0053819a8014e00a6021f82aa8087e091a021f80698065203db061900f6c13b403db034100f6c187403db061700f6c140403db022700f6c08a403db04e100f6c095c03db07bb03794065e02420197809181062031f011900c7c00ec031f033500c7c1874031f061900c7c185c031f))))
def a7 : List (Nat × Nat) := [(14,0x1c4078833015c0ac054827012609103e010405a020), (29,0x1c407882b81580a904e024c12207c02080b4040018), (41,0xbc04601f00b704001e40b003801b8080032008), (45,0xe203e01e20bc0548264126091), (52,0x1d00d006002e01600ac054824411008002080f807803801780b4054020), (94,0x1c40bc03f41e20e9054826012607f03e01e4070018), (122,0xe006e8330138093), (139,0x1c407e83c41c20cd05802a412607c), (140,0x1c4078834415c0ac054827012609103e010405a020), (160,0x2000f207883a01c80e105b82a4148091), (187,0x38814107e83c41c20cc05702a4138093048810405a01c), (188,0xe205041f80f807883a415209303e00e0040019), (199,0x1c407e03c415c0ac054827012609103e010405a020), (203,0x1c00c804981e40b2019), (246,0xe203bc1d00bc05802a4126088), (271,0xe205e02300f8070032012607901c0080032008)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbb00bbc026c02ef042700bbc212402ef033d00bbc122402ef04eb00bbc0c3402ef030f00bbc05dc03cb028900f2c0a4c03cb043100f2c106403cb070700f2c033c0bc9017781b2805de03ce01778172805de058a0196808fc185c023f048f008fc0094023f001d008fc045c023f061d008fc1864023f054f008fc186c023f07fb008fc1a64023f00e1008fc0554023f019b008fc04b4023f04f5008fc15e4023f0355008fc063c023f0253008fc1244023f078b008fc13b4023f011f00bbc05dc03cb045100f2c104c03cb017900f2c048403cb009b00f2c01a403cb032b0029405de0c3a0177830c805de0c2e017782a7805de0c36017783fd805de0d32017780cd805de01c201778012805de09ea0177802d805de0af2017780c7805de04a601778247805de0556017780bb80796024201e680bbc03a402ef002500bbc186c02ef049100bbc1e2c02ef061900bbc13b402ef07fb00bbc185c02ef050100bbc13fc02ef04fd00bbc137402ef04d700bbc13ec02ef04d500bbc0fac02ef044b00bbc104402ef062300bbc10ac02ef077700bbc02ec02ef009b00bbc188402ef05f300bbc212402ef05f900bbc0cf402ef048500bbc17fc02ef04eb00bbc181402ef051d00bbc0c3402ef030f00bbc115c02ef07cf00bbc1bc402ef05c900bbc21f408a5011f81a88047e0526011f80a68047e0242011f808f8107a025b061d0096c13d4025b05790096c0d54025b005b0096c094c025b07fb0096c0ffc025b04010096c0e5c025b059f0096c0fe4025b01210096c0534025b035100f34045e004a0117830e8045e003a0117827a8045e00b60117819d8045e0d820117808b804b60802012d81cb804b60ffa012d804280fe2022f001d008bc0cdc022f04d7008bc1874022f04f5008bc136c022f033b008bc07e4022f06c1008bc063c022f0253008bc186c022f0491008bc1864022f0617008bc153c022f048f008bc1e2c022f07fb008bc1364022f01170096c0214025b00770096c04b402ef059f00bbc104c02ef03db00bbc02ec02ef009b00bbc09a402ef055f00bbc152c02ef052100bbc10dc02ef032f00bbc0ac402ef082700bbc05f408a9012d819d804b60662012d830d804b60922012d830c804b60c2e012d82a7804b6091e012d83c5804b609da012d83fd804b60c3a012d8213804b60816012d815f804b60176012d804d804b604d2012d82af804b60a96012d806e804b60862012d80f1804b601d2012d8075804b60e0e012d8424804b6067e012d819e8172a022f001d008bc0cdc022f04d7008bc1874022f04f5008bc136c022f033b008bc07e4022f032d008bc1b04022f0025008bc016c022f0579008bc063c022f0331008bc186c022f0491008bc1864022f0617008bc153c022f048f008bc1e2c022f04ed008bc1fec022f0501008bc13fc022f04fd008bc1374022f04d9008bc1354022f0399008bc0ea4022f039d008bc02ec022f009b008bc1ff4022f00dd008bc0e84022f00e9008bc01ec022f0849008bc1dfc022f02bf008bc0cf4022f0361008bc09a4022f055f008bc152c022f0521008bc13ac022f01e5008bc1cbc022f051d008bc0c34022f05c903e740076031e001d830d800760922001d830c800760c2e001d82a780076091e001d83c5800760ff6001d830e8007609b2001d826b8007609b6001d800e8045e0676011784408045e0a3e011782d18045e04d2011782af8045e0a96011782908045e065e0117808b804b60732012d81cf804b60722012d805d804b60136012d8040804b6104e012d8422804b602fa012d815881e92022f018f008bc094c022f061b008bc1244022f0619008bc185c022f054f008bc123c022f078b008bc1fec022f0085008bc01f4022f03b3008bc0f0c022f03bb008bc02ec022f01170096c05dc01b9001d80c78007604a6001d8012800760c32001d830b800760a9e001d82478007609da001d83fd800760c3a001d830d800760d32001d80708007602aa001d80cd80076003a012d81ff804b60802012d81d8804b609ee012d802d804b6072e012d8096807b603ce01ed81a9807b6024201ed8091807b607f201ed81f9807b6022e01ed8162807b60d7e01ed80de807b60faa027280f3c187403cf04f700f3c0d9403cf07fb00f3c186403cf061700f3c1a5c03cf005300f3c0d7403cf032b00f3c07b403cf02e700f3c0b540449012d81a8804b6051e012d814a804b60526012d81fa804b607f2012d80cb804b6025a014c80c7c094c031f034100c7c1874031f061900c7c1404031f04dd00c7c1364031f04d500c7c0d1c031f026700c7c0864031f076b00c7c0464031f082500c7c08d4031f003b00c7c1754031f050500c7c079c0a710119827080466058207b0801dc0d1c00770365001dc1404007704d5001dc209400770235001dc0af405d1001d812980076004a001d81b2800760c32001d830b800760a9e001d8276800760c3a001d830d800760a02001d827e8007609ba001d826c8007609ae001d826a800760076001d819a800760232001d800e8063e031e0221827b8088605a60221808b808860446022181128088605820221815e80886058a022182838088606be022181828088604560221841b808860636022183448088604b20221812d80886061a02218275808860442025f812e8097e04c2025f81348097e058e025f810b8097e04f205a0812dc187404b70305012dc13dc04b7034f012dc186404b704ed012dc185c04b704dd012dc136c04b70311012dc09fc04b704e9012dc145c04b705cb012dc095c04c9025982678096609f6025983c1813e2045702c10115c1404045704d50115c0af4045705070115c1874045704f70115c1864045704ed0115c185c045702df0115c1eec045705910115c095c045704e902e54089606ca022580f680ba2044703350111c1874044706190111c185c0447054f0111c186c044707fb0111c1a640447019b0111c03840447048f0111c0cac044701bd0111c087c044703c10111c10fc0447041f0111c047c0b9d) (ReplayFast.packedGroup 4 0x76031e001d812980076004a001d830d800760922001d830c800760c2e001d82a780076091e001d8276800760ff6001d830e8007609ba001d826b80076003a0069827a801a60af20069802d801a606aa0069808b801a60d3200698070801a601d2006980aa801a6033600698096801a600d200bd81cc802f6074e00bd81d4802f6017600bd804d802f60b3e00bd8155802f6074200bd81ce802f6109200bd819e802f609d600bd828e802f6061a00bd8187802f6017a011d81a8804760526011d80a680476023a039a805ec0ea4017b0365005ec1404017b04d5005ec1f3c017b02e5005ec1724017b00bd01d5401a60c2e00698247801a6004a0069800e801a6022e0069830e801a60c32006982a7801a60c36006983fd801a60d3200698070801a602aa006980cd801a6025a0069827a801a6066e006980c7801a604a600698248801a60f1600698276801a6023e006982cf801a60f8a00698228801a60826006980bc801a6013600698034805de0656017780de805de00a60177809181082023f0617008fc123c023f0025008fc0074023f0117008fc1874023f0619008fc153c023f061b008fc1fec023f0699008fc0384023f0155008fc066c023f012d008fc03ac023f00e9008fc13d4023f005b008fc15e4023f018f008fc094c023f0491008fc1e2c023f04ed008fc1374023f04d7008fc047c02ef044100bbc102c02ef043f00bbc0aac02ef))
def a8 : List (Nat × Nat) := [(14,0xe203c41580a904982440f8041), (29,0x3c41d80e406802f81760b005782a414c093), (140,0xf107282dc15e0a9), (199,0x3880f105782a4126091), (274,0x3880f107603a01a00bc05802a4126088), (300,0x1c4072032018a093)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x109801a8042600420109801380426096a010980848045e01a6011780ca8045e0916011782648045e0a46011782928045e07be066a8084c0cbc021306170084c1864021307fb0084c1e2c0213061b0084c1244021300bd0084c18740213054f0084c1a64021300ed0084c0384021303350084c123c021307010084c1364021304db0084c0354021300550084c0624021304890084c148c021300b70084c0fdc021304030084c09a40a6100bd82a7802f6091e00bd8067802f601a205b8801cc01a400730335001cc007400730025001cc0d940073061b001cc124400730619001cc185c0073054f001cc123c0073078b001cc13b4007307fb001cc1874007304dd001cc135c00730451001cc10040073038d001cc1c8c00730083001cc0324007300e1001cc03a400730155001cc066c007300bd001cc092c00730413001cc026c00730109001cc13d400730117001cc13ac0073033d001cc148c00730849001cc0cb40073042d001cc1d8400730355001cc0aa400730441001cc04840073014d001cc00e400a50117830e8045e09ea011781c68045e08020117830d8045e0c320117830b8045e0a9e011783c58045e091e011783fd8045e0e46011780748045e0922011780648045e08260117804d8045e0d52011780758045e0ace0117827d8045e09fe0117827e8045e09aa011781f68045e0eee011782f98045e0bf2011782ff8045e0c0a0117822b8045e0de2011780cd8045e02aa011780778045e01ca011780708045e0106011782808045e089a011783098045e0c42011782288045e066a0117826e8045e06660117826d8045e06ce011782cc8045e0a06011781ac8045e0b160117843e8045e08aa011781358045e04ca011781b68045e0b8e0117808b804b6023e012d83de804b607b6012d82ec804b60952012d8013804b6008a012d83c0804b60cee012d836b804b602360054808fc1364023f04db008fc0ce4023f052f008fc07ec023f0531008fc1104023f0357008fc10dc023f0121008fc03e4029d011782098045e0c360117830c8045e0c2e011782a78045e0f160117830e8045e091e011783fd8045e071a011783918045e0336011780758045e08a2011782698045e09a2011781978045e0172011780ee8045e01a2011783da8045e032a01178090811020213038d0084c10040213061b0084c1864021306170084c153c0213078b0084c18740213048f0084c1fec021307230084c03a4021304910084c0324021304130084c026c021306a90084c03ac021305670084c0fb4021303330084c0f0c021307c70084c0424022f0767008bc1d0c022f0015008bc02c4022f034f008bc1214022f066d008bc1dfc022f032f008bc0d84022f0827008bc12f402e900bd830b802f6091e00bd8012802f60c3600bd830c802f60a9e00bd83c5802f60c3a00bd83fd802f6003a00bd81c6802f60e4600bd8041802f602f200bd8034802f6080200bd8064802f6066a00bd8248802f609da00bd81a0802f6017a011782728045e09ea011783d88045e045a011783e38045e08260117819f8045e01620117804d8045e065e0818805ec185c017b048f005ec0094017b061b005ec1864017b054f005ec1e2c017b061d005ec1fec017b001d005ec0e34017b0723005ec020c017b0179005ec03ac017b00e9005ec01a4017b0401005ec0324017b0501005ec1134017b0613005ec1884017b03ed005ec1244017b04ed005ec13fc017b04fd005ec1374017b04d3005ec1344017b04d7005ec133c017b04fb005ec1354017b00bd008bc13ac022f033d008bc1384022f0117008fc1414023f035f008fc2194023f0795008fc182c023f0607008fc1804023f05fb008fc17d4023f0655008fc17bc023f011d008fc104c023f009b008fc159c023f0523008fc1aa4023f00110314404760c3a011d830c80476068e011d81338047604320234808bc1374022f04d7008bc1864022f04ed008bc01a4022f001d008bc0e34022f0083008bc185c022f048f008bc0094022f061b008bc153c022f078b008bc1874022f07fb008bc1c8c022f0179008bc02f4022f04eb008bc1384022f033d008bc066c022f00e1008bc1144022f0335008bc0d94022f0341008bc1404022f04d1008bc133c022f04d5008bc141c022f06f3008bc08a4022f086f008bc0cac022f0455008bc070c022f0053008bc0484022f0441008bc0a44022f0117008ec099c023b076b001d4045e0802011781c68045e01920117830d8045e09220117830b8045e091e011783fd8045e0826011783d98045e0a46011781e18045e065a011782c28045e05520760805ec186c017b0619005ec185c017b054f005ec1e2c017b061d005ec123c017b07fb005ec0074017b038d005ec1c8c017b00eb005ec1004017b00c9005ec0094017b0491005ec1364017b04db005ec13a4017b0599005ec1514017b07b1005ec140c017b033f005ec095c017b0413005ec1f44017b009b005ec2064017b0707005ec0cbc017b0027005ec10dc017b053101ed401a6003a006981b2801a60c3600698248801a60c320069830b801a60a9e00698247801a60f1600698276801a60682006983fd801a60c3a00698280801a609ba0069826b801a609aa006981a2801a609e60069826f801a60f1a00698127801a6108e00698275801a60a0e00698160801a605a20069808c801a60a3a00698113801a6045a0069811c801a6046e00698209801a6071a00698195801a6067e006981a1801a6065a00698391801a6010600698061801a60b0600698075801a606a200698299801a606c602e8800ec0094003b0619000ec185c003b054f000ec123c003b04ed000ec0d04003b07fb000ec1874003b061b000ec1404003b04dd000ec135c003b04d5000ec094c003b001d0034c13cc00d304df0034c1e3400d3005b0034c211c00d304eb0034c141c00d302c10034c1afc00d3051d0034c089c00d304210034c114400d308430034c0f0c00d303a90034c0cac00d301230034c01f400d305cf0034c03840d31) (ReplayFast.packedGroup 3 0x12d8162804b60c3e012d82c5804b60a26012d80b4804b605da012d835e804b6050e012d8048804b60e0e0430808bc0cb4022f07ad03ec404260c3a0109830c804260c2e010982a7804260c36010983fd804260d32010980cd8042601d2010980708042609ee0109824880426091e010980028042607e2010980698042601520109842480426065a0109820380426055607608069c0cd401a704890069c122c01a700550069c034c03290005830b800160c32000583fd800160f160005830d8001609220005805e80016091e0005830e800160a9e0005834c8001601c2000580cd8001600a6000580068001600020005800280426066a0109834f8042601d60109819980426103201098383804260a66))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x12d8090804b6066e012d830e804b60c32012d830b804b60a9e012d830d804b60ff6012d834c804b601d6012d827b804b6066a012d81b2804b60f16012d8280804b609ba012d826b804b609b6012d80fc804b60ec2012d83d6804b60426012d8186804b60616012d8155804b60816012d80cb804b6087a012d8327804b604d2012d8132804b6084e) (ReplayFast.packedGroup 0 0x12d828e804b606c2))))
def a9 : List (Nat × Nat) := [(2,0x1c407c02b815809304801e40e005802080c005e02a0140080032011), (14,0x7101e20a904982440f8041), (28,0xe203f01e20a904981f0082019), (52,0xe203c415a0a904981f0082019), (94,0x2dc10007902c010407c03c01b809c040019), (105,0xbc04601f00b704001e40b003801b8094040019), (132,0x3880fd07c02b815809d04982400f207002c010406002a0140080032011), (139,0x7e82f013a09303000b402200d), (142,0xe203c41cc0e405802bc152093), (143,0x16007f83f017c09f049823810007c03c8080032011), (150,0xdda1c407e83d41e20ae05602a413a09304802300f206d032016408203001680a8040019)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x115001cc048c0073011b001cc1664007303f3001cc1924007302c1001cc16dc00730637001cc09cc007301a1001cc0cac007301a7001cc015c00730125001cc16940073076301fa4006607fe001982638006606de0019826a8006607be001983bb800660cb6001982fd800660c0200198303800660c160019819a800660c3600198248800660c320019830b800660a9e00198247800660ff600198380800660c3a0019828080066103a0019827f8006609fa0019827d800661002001981d8800660d32001982388006601c600198070800660336001980d5800660d7600198330800660c6e001980358006601a60019809980066022a0648800bc0094002f03ff000bc1354002f03df000bc1ddc002f065b000bc17ec002f0601000bc181c002f060b000bc0cd4002f061b000bc1244002f0619000bc185c002f054f000bc123c002f078b000bc1fec002f061d000bc1404002f081d000bc13fc002f04fd000bc13ec002f001d000bc00e4002f037b000bc0534002f00fd000bc1c8c002f0083000bc0ec4002f03f5000bc038c002f00e1000bc11c4002f0017000cc1bac00330067000cc017400330131000cc18dc00330649000cc04540e9d0005830e800160c320005830b800160a9e0005830d800160ff60005834c8001601c60005801c8001600d20005800e80016004a000581b2800160922000581a0800160a020005840e8001609fe0005827e8001609f60005826a8001600320005801f8001607fe000581ef8001607e2000581d8800160eee000580028042608e20109832d8042602420109808a804260236010982fd8042607f2010983008042601fa010983038042607ea01098305804260dd6010983248042600ba0636801fc0064007f061d001fc1864007f0617001fc153c007f061b001fc1fec007f0699001fc03a4007f00e3001fc00e4007f04f7001fc01a4007f001d001fc0094007f0365001fc1244007f04ed001fc0d04007f0501001fc13fc007f04fd001fc1374007f04d7001fc13ec007f04d5001fc1aa4007f003f0084c0c94021300fd0084c1614021305350084c1dfc0213033d0084c1224021304790084c1214021303610084c13ac021307770084c1474021305f30084c1f54021305f90084c17fc021306050084c115c021306f10084c18e4021301090094c10ac0253044b0094c188c025303c10094c05a4025306210094c019c0253062b0094c0d54025303050189404260c2e01098247804260c3a0109830c804260a9e0109830d804260ff60109834c8042601c201098244804260b760109826e8042609ee0109826b8042609da0109819e8042609d60109823c80426033601098012804260922010983c5804260666010980698042606a60109808a8042602460109808d804260212012981da804a6083a012983a1804a60aa60129802e819da0213051d0084c0c94021305010084c1354021302c50084c0a44021307d70084c17240f9d00fd8192803f606ca00fd830e803f60f4e00fd828e81f6a007f061d001fc1864007f0617001fc153c007f061b001fc1fec007f0699001fc03a4007f0491001fc1aa4007f04f7001fc00fc01fb00b9007ec005401fb07d9007ec0ecc01fb01210002402e60c3a00b9830c802e60c2e00b982a7802e60c3600b983fd802e60d3200b98074802e6092200b98354802e6033600b98070802e6091e00b9829a802e60efe00b98244802e608f200b98069802e60b7600b98090802e6022a00b9808d802e2007f061d001fc1864007f0617001fc153c007f061b001fc1fec007f0699001fc03ac007f00e1001fc038c007f0491001fc123c007f078b001fc0ccc007f03eb001fc112c007f0411001fc0f04007f043f001fc159c007f0471001fc1d0c007f0015001fc154c007f0067001fc15cc007f005d001fc04a40ced0019830e800660c320019830b800660a9e0019830d800660ff60019834c8006602aa0019806f8006600720019827b8006600d20019819a80066003a001980128006606ca001981a08006609b20019826b8006609b60019819b80066029a0019808480066025a0019820880066087e001980ba800660f0e001982158006603f2001983b08006601fa0019800c800fe0426003f81aa800fe007e017780a8805de067201778134805de065e017781ab807ea02eb04fb00bac13fc02eb04fd00bac135402eb03eb00bac1ddc02eb05f300bac17e402eb05ff00bac181402eb045700bac1bc402eb050100bac112c02eb062300bac188402eb033700bac03a402eb061d00bac13dc02eb061b00bac124402eb078b00bac1fec02eb061900bac185c02eb04d700bac136c02eb02ab00bac0b4c02eb01f500bac0cb402eb053500bac121402eb087d00bac114c02eb031b00bac0c0c0625010981ff8042607f20109809080422029b061d00a6c13dc029b036500a6c1ff4029b032500a6c1b140f4d012d81a0804b606ca012d8012804b6003a012d8034804b60072012d8084804b60236012d808a804b60242012d830e804b60c32012d830b804b60a9e012d830d804b60ff6012d834c804b601d2012d8070804b609ee012d8248804b6091e012d8276804b609fe012d827e804b609ba012d826b804b609f6012d826a804b60d52012d808b804b60a6a012d83bf804b6067a012d8244804b608f2012d8242804b609d6012d82dd804b60eee012d828e804b60be6012d82fc804b60bfe012d8302804b608ae012d8378804b6025a014d83c3805360172014d819281e9a017304fb005cc13fc017304fd005cc135401730777005cc17cc017305f9005cc17fc01730605005cc115c017306f1005cc03ac0173061b005cc124401730619005cc185c0173054f005cc123c0173078b005cc1fec01730701005cc14040173081d005cc134c017304d1005cc133c0173040b005cc10f401730651005cc193c0173061f005cc19240173060b005cc181c01730601005cc17ec017305f5005cc1954017305ef005cc18a401730021005cc209c017300b900a6c024402fd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x4c7001cc0dbc007304fb001cc13fc007304fd001cc1354007303df001cc1ddc0073065b001cc17ec00730601001cc181c0073060b001cc1e5400730501001cc0ff40073061f001cc0cd40073061b001cc124400730619001cc185c0073054f001cc123c0073078b001cc1fec0073061d001cc207400730699001cc066c007301ab001cc00e4007f0475001fc00fc00a307370028c1a7c00a301950028c192400a3018b0028c18dc00a301a10028c069c00a304a70407400fe08ea003f830e800fe0c32003f830b800fe0a9e003f830d800fe0ff6003f834c800fe0356003f8072800fe09ea003f8263800fe06de003f826a800fe07be003f83bb800fe0cb6003f82fd800fe0c02003f8303800fe0c16003f8248800fe0f16003f8280800fe103a003f827f800fe09fa003f827d800fe022a003f8028800fe0c92003f831b800fe0342003f80d3800fe06aa003f8252800fe094e003f82ca800fe0a76003f810080f220073061d001cc186400730617001cc153c0073061b001cc1fec00730699001cc06ac0073019b001cc038400730025001cc005c00730019001cc13d400730337001cc0dbc007307c5001cc0ffc007304c7001cc13b4007304d5001cc0f7c00730777001cc196c007305fb001cc180400730607001cc182c00730335001cc12440073048f001cc1c0400730501001cc2074007304ff001cc13f4007304dd001cc135c007304fb001cc19840073033d001cc034c007304eb001cc0d4c0073) (ReplayFast.packedGroup 0 0x730025001cc005c00730019001cc0ffc0073))))
def a10 : List (Nat × Nat) := [(2,0xe203c415c0a904981f00820300150080032011), (11,0x3880f107082b015209303e0104058019), (12,0x1c407c02b013809303e8104058019), (28,0x3880f107082b015209302080b0040019), (92,0x7101f00e005702b012607902080c005a02a010006402200c), (126,0xe203f41e20e106682a412607c), (166,0x1c407e83c41c20ac054827412607c)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x308030c051400c300510201401160c3a0045830c801160c2e004582a7801160c36004583fd801160d32004580da8011601ca004581e480116009a004583c5801160a76004580378011601b600458022801860e3204028022c186c008b06170022c0134008b078b0022c1874008b06190022c153c008b07fb0022c1a64008b00e50022c14ec008b00590022c0ec4008b00ed0022c1354008b03df0022c1ddc008b065b0022c17ec008b06010022c181c008b060b0022c13bc008b05010022c2074008b04ff0022c125c008b06370022c123c008b07010022c1374008b04d90022c09ac008b00450030c0d4c00c3049d0030c151c00c300d50030c082c00c3033f0030c0fe400c3025d0030c155c00c302ef01ff401160c320045830e8011604d60045830d801160c2e00458026801160f16004582a7801160ff60045834c8011601ca0045829d8011600b2004581d88011609ea00458236801160682004580cd8011602aa004580738011609aa004581ef801160a020045840e8011609fe0045824b801160c6e004580bd801160c1a00458304801160c06004582fe801160cba0045832a801160bde0045827780116091e0045826e8011609b2004582698011609a20045826780116006200458177801160fba0045812e8011607f20045819f80116029e004580a98011606aa004582bc8011606f6004580668011600460045801b801160c520045824080262006307fb0018c185c0063073701ff4002607920009830c800260c2e000982a7800260f16000983fd800260c3a0009830d80026066a0009803b80026008a0009834c80026007e000980708002601ca000980aa8002600c2000982c0800260012003180188018e00a2006381fc8018e0a76006383868018e021e006380a78018e00b2006380a98018e0aaa0063801b8018e0762006381aa8018e06f60063827a815e200c303350030c1fec00c303c90030c01dc00c306170030c123c00c3061d0030c186400c3054f0030c186c00c306990030c038400c304910030c011400c301ab0030c1c5400c300e50030c00fc00c3036f0030c135400c303df0030c1ddc00c3065b0030c17ec00c306010030c181c00c3060b0030c1e2c00c305010030c207400c304ff0030c13f400c304fb0030c13b400c300610031c192400c706370031c153400c704a50031c04e400c701a70031c0fe400c7048d0031c0d9c00c704c70031c015400c703ff0031c0d4c00c702ef0031c0c7c05fd0061830c8018609da0061830e801860c2e006182a7801860c36006183fd8018607920061803b801860d32006180cd8018601ca0061802280186007e00618247801860f1600618028801860a76006183868018600b2006181d88018609ea0061802e8018607fe006180318018605de0061842d8018607e2006180138018600da006182da812fa00bb036b002ec04540e6d0031830e800c60c320031830b800c60a9e0031830d800c60ff6003181e4800c600ee0031834c800c6033600318072800c6008a00318247800c60f16003181a0800c6001200318028800c60a7600318386800c608da003180188017607fe005d808a81cda006304d50018c0f7c006305010018c2074006304ff0018c125c006306370018c05ec0063060d0018c1824006306030018c17f40063065d0018c1954006305ef0018c1874006306190018c185c0063054f0018c186c006307fb0018c01dc006306990018c03b4006300e10018c0114006303350018c09ac0063048f0018c1e2c006307010018c1374006304d90018c134c006304d10018c133c006304f10018c0bbc0063031f0018c09740063033f0018c15bc006300d50018c0fdc0063049d0018c00c400bb0055002ec11cc0c51005180cd8014601da0051830c801460c3a00518135801460ff60051830b8014609ba0051826c801460d62005183a88014607fe0051819f8014609e20051817780972001303350004c1fec001303c90004c01dc001306170004c123c0013061d0004c18640013054f0004c186c001306990004c0384001304910004c0114001301ab0004c1c54001300ef0004c03940013036f0004c1354001303df0004c1ddc0013065b0004c17ec001306010004c181c0013060b0004c1e2c001305010004c20740013060f0004c13fc001304fd0004c134c001304d10004c133c001304fb0004c192c001306490004c1834001306370004c1824001300610004c1534001306030004c171c001300730004c1294001305fd0004c11bc001301a70004c19740013048d0004c1954001300570004c17bc001300090028c000c0c51003f830e800fe0c32003f830b800fe0a9e003f830d800fe0ff6003f834c800fe036a003f80d5800fe01ca003f8070800fe09aa003f81ef800fe0eee003f832d800fe0bf6003f8300800fe0c0e003f8305800fe066a003f8248800fe091e003f83c5800fe0a02003f840e800fe09fe003f827e800fe09f6003f8201800fe033a003f838b800fe0e32003f838a800fe0c6e0648801cc1874007304f5001cc0cdc0073036f001cc1fec0073061b001cc1864007304d9001cc136c00730339001cc09a40073052f001cc1d8c00730201001cc1484007305c1001cc0d5c007301e1001cc0ac400730787001cc0fdc00730403001cc074c0073019d001cc06bc0073017d01f8400660c3a0019827a80066066e001981b7800660c320019830b800660a9e001983c5800660ff60019830d8006609b20019826b8006609b60019819d8006601060019803b8006603ee001981bd800660792001981aa800660ad600198134800660a96001982908006607ee001980e98006606ae001981588006607e20019820180066017e001980ce8006602fa0830800bc1874002f061b000bc1864002f0617000bc1364002f04db000bc0094002f03ff000bc005c00330019001cc13d400730039001fc0cec007f0083001fc01dc007f06c1001fc0dec007f03c9001fc0fd4007f056b001fc09a4007f0521001fc0fdc007f02b1001fc1c6c0805) (ReplayFast.packedGroup 3 0x6981cb801a600aa0069823880ec200cf06190033c187400cf02690033c100c00cf06170033c153c00cf048f0033c1e2c00cf07fb0033c186c00cf04ff0033c13f400cf04d90033c135c00cf04db0033c152c00cf05210033c0d5c00cf01e10033c1cbc00cf01b10033c06d400cf06fd0033c1c8c00cf037b0033c074c00cf03f10033c02fc00cf08770033c160400cf051f0033c005c072d0063830d8018e0806006380ce8018e0c320063830b8018e0a9e006382478018e0f16006383fd8018e0c3a0063826c8018e09ae006381e48018e00120063838c8018e072e006380da8018e036e006382778018e0d32006383918018e06760063803d8018e06f60063841c8018e07f2006381a98018e0aea))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x6382018018e033a006380c88018e00c600678033801a606760069834c801a601c2006980da801a60eb2006982a0801a609460069809e801a607f200698102801a60402) (ReplayFast.packedGroup 0 0x63830c8018e0c2e006382a78018e091e006383c58018e0ff60063830e8018e0c36))))
def a11 : List (Nat × Nat) := [(4,0x1c4056027812607d03d0104058019), (11,0x1c407883841580a90498104058019), (12,0x7101c20ac04e824c0fa04101600a4042019), (24,0x38817807c02b012607d02c015c07002c), (28,0x38817e07082b013e09d04981f407c02c), (31,0x7101fc0ac04981f408202c010007c032016), (34,0xe202b013c09904981f40bc05702080b0052020), (40,0x38814107f82b012607d02f815c08202c), (46,0xbc02000fa07902b80e006e019), (48,0x388141056024c0fa05f02b810405801f), (49,0xe203f815809303e815c08202c)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f50090c0744070100c182c08030601ce00c1830c8030609de00c1819a803060c3600c18248803060c2e00c18247803060f1600c183fd8030609fe00c1827e8030609b200c1826b8030609f600c1826a80306079600c181e38030606ee00c18060804860eea012182fa804860bf601218300804860c0e01218305804860f2a0121808d80486013201218349804860656012181e680486053e01ee808dc06ac023700eb008dc0dbc0237048b008dc120c023706e3008dc067c023700a1008dc06a4023704bd03be4001e090200078003802620213061d0084c1864021306170084c153c0213061b0084c1fec021306990084c06d4021300ed0084c03940213078b0084c01e4021303cb0084c018c0213008903a8401e600f20109809f80426028a0442803cc185c00f3004d003cc1fec00f3061d003cc186c00f3006f003cc14ec00f300db003cc1c6400f3038f003cc009c08290029830e800a609e600298028800a600d20029830c800a60c2e002982a7800a60c36002983fd800a60d32002980da800a602aa00298076800a601ca00298247800a60f1600298380800a60a020029827f800a609fa0029826e800a609b60029826a800a604ce00298118800a60fc200298132800a606da00298030800a6067e002983a8800a60a0e00298431800a60f760029828a800a6056a00298031800a6009a0029838c800a600de0029806a800a60886002981c7800a6065e00298014801e6093a0079821c801e6029e007981a880a0a00d303590034c16d400d3058d0034c138c00d3051b0034c16dc0571006383c58018e0c360063830b8018e07ba006380c88150200c3061d0030c13cc00c306190030c099c00c304db0030c137400c302310030c099400c3036d0030c1f8400c306170030c153c00c3061b0030c1fec00c306990030c06d400c300e50030c1e2c00c304d90030c097400c303690030c0bbc00c3084f0030c1eec00c307550030c0cbc00c300610031c0f4c00c703dd0031c04f40a81006183fd801860c2e00618026801860e320061803780186027e04428028c187400a306190028c185c00a3054f0028c186c00a307fb0028c1a6400a3019b0028c03b400a300e50028c0dbc00a3048f0028c1e2c00a307010028c014400c3043f0030c0f4c00c303850030c1ac400c3018d0030c013400c3006f0030c035400c3032f0030c009c00c300290030c0cfc00c3040b0030c011c08610051830e801460c320051830b801460a9e0051830d801460ff60051834c801460336005180aa8014601da005180728014606de00518247801460f1600518380801460e7a005181ec8014607160051802680146027e005184098014600de0051821a80146065e00518013801460822005181338014604620051802380146067e0051806a8014603220051824e8014608a6005180a78014605b60051808380146047a005181238111a008f061d0023c13cc008f06190023c099c008f04db0023c1374008f02310023c0994008f04d90023c0974008f023b0023c2134008f02db02d7401160c3a00458279801160c32004582c08011609be0045843a80116043200458121801160b6a022c8018c0dbc006306190018c185c0063054f0018c123c0063078b0018c1fec0063061d0018c186c006300630018c011c006303c90018c0134006300510018c1a64006300e50018c066c006300610018c14ec0063006f0018c036c006300590018c0024006303b10018c0e5c006304f50018c0114006305810018c00c400d303f90034c019c00d302090034c02dc00d3085b0034c0bbc00d3073d01ff4019e0d82006782d681652006306190018c13bc006304d90018c135c006307dd0018c082c006300310033c0d4c10710051830b80146008e005181e480146009a0051827d8014609fe0051827e8014609aa005181ef801460eee0051832d801460bf600518300801460c0e00518305801460f2a005182808014609320051830f8014606de0051830d80146092200518247801460f16005183fd801460e020051830e801460c320051826c8014609ae0051826d8014606760051803a8014600ee0051803c8014600f6005181d880146072e005181bd8014607f20051827a801460bc200518277801461072005182ba801460a3e005182bc8014607ea005181a98014607fe005182c08014606aa0051801880146098e005180c6801460332005180d68014601aa005180d3801460dd20051804680146033e005180b781b8a008f06190023c1874008f00630023c09ac008f036f0023c13fc008f04d90023c135c008f04db0023c011c00a3033b0028c148400a302b10028c0fe400a300810028c021400a303b10028c0e5c00a304f50028c205403f10047830c8011e0c3a004780318011e04d60047826c8011e09b6004780238014600a2006781028019e056205208028c186400a300470028c13bc00a300630028c187400a306170028c153c00a3061b0028c1fec00a306990028c014400cf01550033c03b400cf026b0033c135400cf03df0033c1ddc00cf065b0033c17ec00cf06010033c181c00cf060b0033c140400cf081d0033c13fc00cf04970033c18dc00cf048f0033c1e2c00cf07010033c137400cf04d90033c0fe400cf00670034c127400d3049f0034c155c00d300d50034c0ffc00d3033f0034c0bbc04b9006781fc8019e0ff60067830e8019e02a6006783a58019e0256006781d88019e07ea0067827a8019e03fa06c08023c018c008f061d0023c1864008f06170023c153c008f061b0023c1fec008f06990023c0144008f01b50023c066c008f01550023c03b4008f00e10023c09ac008f048f0023c1e2c008f07010023c1374008f04d90023c0e5c008f00490023c0174008f03ff0023c13c4008f02ef0023c0974008f033f0023c0354008f049d0023c0154008f05550023c11c4008f03b10023c13d4008f00390023c0fe4008f014f0023c054c008f03550023c15e4008f037b0023c002c008f00370023c041c008f05810023c011c07f5) (ReplayFast.packedGroup 3 0x2382798008e0a020023840e8008e09fe0023824b8008e0c6e002380bd8008e0c1a002383048008e0c060023824c8008e0c3e002382488008e091e002383c58008e0e020023826e8008e09b2002382698008e09a2002382678008e09aa002380fe8008e0412002380288008e0866002382c08008e00d2002380148008e0212002381358008e10c6002381778008e0a0e0023812e8008e06b60023819f8008e0ea2002380608008e009a002383678008e00de0023806a8008e01ae002382368008e093a002380908008e019a002383938008e0046012380038048e07c20123832f8048e0c52012382fa8048e0caa05ee8090c0cdc024304d70090c136c024303850090c054c024303550090c04ac0243))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7010028c140400a304d50028c1d4400a306cf0028c035400a3006f0028c016400a3018d0028c064400a3032f0028c0ecc00a303c10028c0f1400a302670028c08c400a302450028c01a400a3081703ab4008e0c3a0023830c8008e0c2e002382a78008e0c36002383fd8008e06760023834c8008e02aa002380768008e01ce002380728008e09de) (ReplayFast.packedGroup 1 0xa306170028c013400a303390028c187400a306190028c153c00a3061b0028c1fec00a306990028c03b400a300e50028c13cc00a3048f0028c1e2c00a3))))
def a12 : List (Nat × Nat) := [(3,0x9402a00700300148098022005), (17,0x3880e0056828413a09904981f40ae041), (20,0xe203801700af056827812609003e815c082020), (24,0x71015809303e815c08202c), (34,0xe205041700af056824c082028), (35,0x7101f80f806782e015e0ad053024c11c02e), (40,0xe202e015a09c04982440ae041017009804001f), (48,0x1c407c83801700af056829813c09303e815c082020), (49,0x38817e07f027812607d02f015c08201e), (51,0x1f80e005e028013a093), (52,0x1f20e505e02e015a093), (60,0x1c40bf04781fc0e0057027812609002b80f804001f), (132,0xe203f81c00ae04f024c12007d02b8104052020), (141,0xeac7030a082000fa06601f00f007603701800bc052025), (144,0x16007002f015a09d049824010007d02f0160040010)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17980d5805e60c3a01798279805e60932017981b7805e60c3601798248805e60f16017983fd805e60c2e01798280805e609b601798219805e605de01798178805e60b02017983ac805e6109e017980ba805e6011a0179830a805e606be01798119805e6025e01798310805e604ca017983c4805e606da017982658069a02ef061900bbc187402ef026900bbc185c02ef054f00bbc186c02ef07fb00bbc1a6402ef01b500bbc066c02ef015500bbc13cc02ef048f00bbc1e2c02ef050100bbc135402ef013900bbc01a402ef016f00bbc0ecc02ef07e100bbc141c02ef086300bbc0f1402ef019100bbc04f40a81016f830c805be0c3a016f8134805be0c2e016f82a7805be0c36016f83fd805be0d32016f80da805be0356016f80aa805be01da016f81b7805be09ba016f826c805be025e016f83a5805be0ad2016f81ab805be0942016f83a8805be027a016f809d805be10e6016f819f805be04ba016f8177805be0e22016f80ec810e2027307fb009cc185c0273073d009cc0f0402730411009cc1d2c02730357009cc04ec02730873009cc0764086900a18011802860c3a00a1830c802860c2e00a182a7802860c3600a183fd80286067600a1834c80286033600a180aa8028609de00a1827980286091e00a1826e8028609ae00a18050804e6067e01398044804e60b020139826f804e608660139843a804e609d6013982da804e60b86013982a2804e60372013980df804e6049e01398096804e60e7a013981c5804e607820139820f804e6088e01398082804e6021608208096c04c4025b043f0096c0444083100a1809280286004600a1830e802860c3200a1830b802860a9e00a1830d802860ff600a1819d802860d3200a180aa8028601da00a1827780286066a00a1826c8028609ae00a183a880286025200a18050804b60776012d809c804b6025a016f8195807ba0143061d0050c1864014306170050c153c0143061b0050c1fec0143033b0050c1a64014300ed0050c05a4014300230050c0554014301250050c1d44014301290050c0854014302690050c06d40143019b0050c039c014305010050c2074014304ff0050c125c014306370050c05ec0143060d0050c1824014306030050c17f4014305f70050c1264014304910050c123c0143078b0050c1c04014304fd0050c1364014304d30050c1344014304cf0050c13ec014304db0050c13540143074b0050c053c014303af0050c1dec014303750050c03e4014301070050c040c014306570050c1954014300c30050c0ee4014303bd0050c0ed4014306430050c17d4014305fb0050c1804014306070050c182c014307950050c11640143016f0050c03540143004f0050c05d4014308630050c14c40143032f0050c20640143009f0050c028402ef062900bbc18ac02ef062100bbc1d3402ef043300bbc001c0b01017582a080f1202df061900b7c13bc02df061d00b7c13cc02df061700b7c063402df019100b7c0f0402df03c500b7c10cc02df006900b7c0a7c02df031d03f4405a60c2e01698247805a60f1601698380805a6093a0169824f80352027300ed009cc1d440273019b009cc140402730499009cc187c02730617009cc123c0273078b009cc1c0402730385009cc030c02730133009cc10fc02730131009cc06340273049f006a404ce09f60133827f804ce09fa0133826a804ce07ce013383bb804ce0be6013382fc804ce0bfe01338302804ce08ae01338378804ce0c9e013380da804ce01ce0133830e804ce09e60133830d804ce09220133830b804ce091e013383c5804ce0ff601338280804ce086601338034804ce0b020133804c804ce0d460133808d804ce06b60133825a804ce0a0e013382f5804ce10c604428098c1fec026306170098c1cdc087d012d830e804b60c32012d830b804b60a9e012d830d804b60ff6012d834c804b601da012d83a8804b60336012d80aa804b6091e012d81a9804b60e96012d81c2804b6025a013182c0804c608660131839b810fa025b04d50096c0f9c025b04fd0096c13ec025b04970096c1404025b081d0096c13fc025b06530096c1e4c025b060b0096c181c025b06010096c17ec025b05f50096c1954025b05ef0096c030c025b00ed0096c03ac025b00e70096c185c025b048f0096c1e2c025b07010096c186c025b04d30096c1344025b04cf0096c0d04025b00070096c04b4026300d50098c013c026306290098c00840263009f03f7404b60682012d827d804b609fe012d827e804b609aa012d81f3804b60eee012d82f9804b60bf2012d82ff804b60c0a012d822b804b60de2012d8327804b601ce012d8280804b60932012d830f804b60c36012d8248804b60c2e012d8247804b60f16012d83fd804b6031a012d80c9804b6087e012d808d804b6053e012d8349810620253033b0094c1fec025306190094c080c025305c50094c0eb4025303d30094c0d4c0e9501258011804960c3a0125830c804960c2e012582a7804960c36012583fd8049606760125834c8049601da012580738049601ca01258277804960a020125840e8049609fe0125824b804960c6e012580bd804960c1a01258304804960c06012582fe804960bee01258247804960f16012583808049609a60125826880496099e0125826a8049606720125802680496042a012580e3804960b8a01258028804960246012583a8804960d9e0125806a8049600de0125802c8049608da012580c680496005e012581d78049607820125832b8049608660125814f804960c86012582c080496076a0125831480496017e0125824081a4a0247033f0091c0224024705810091c137c0da50051830b80146009a0051819c801460c3a0051830c801460a9e0051830d801460ff60051834c80146033600518072801460f16005180288048e067e012380608048e0d620123809f8048e087e012380308102a018303390060c18740183061b0060c18640183006f0060c14ec0183032f0060c0164018303b30060c099c018302310060c09140481) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x18b83a88062e0276018b81338062e0462018b81228062e067e018b839480f420313061d00c4c18640313061700c4c153c0313061b00c4c1fec0313033b00c4c1a640313015500c4c03b4031304f300c4c0dbc031304dd00c4c1364031304db00c4c08540313026900c4c05dc0313010d00c4c05a40313033f00c4c09740313017900c4c0e2c031303c100c4c10440313084d00c4c04bc0313023100c4c15a40313026500c4c03e4031305af00c4c15fc08690179827d805e609fe0179827e805e609aa01798076805e602d20179823d805e60eee017982f9805e60bf2017982ff805e60c0a0179822b805e60de20179830c805e609b20179826e805e6067e0179812e805e6093a0179824d805e6036a) (ReplayFast.packedGroup 2 0xc4c136c031304dd00c4c09940313057f00c4c0764031305af00c4c1eec0475002380508008e024a00238011806260c3a0189830c806260c2e018982a7806260c36018983fd8062606760189834c8062602aa018980768062609de018980c48062e0406018b80948062e0796))))
def a13 : List (Nat × Nat) := [(17,0x3880e0056828413209303e81840ae041), (40,0x1c407002e015a09c04982440fa05702080b804001f), (80,0x3880e0056828413209303e815c08202f), (96,0x1c408f02b414c09c04982440bc03e017008003e016), (145,0x5c02b412609104400dc05e027), (146,0x3880e0056828413209303e815c08201f), (148,0x7102c00e0050827013209304881f40bc01e), (150,0x38817807c038019009303e81800ae038), (152,0x38817807c038012607d03001600ae038), (153,0x3ab07102820f907002e015a09303e81800bc04101800bc04c008), (156,0xe205e02c00f8070027c13809303e81840b005701c00b804001e), (180,0x38813602c815c082026), (183,0x7101f20e005c027c12607d03081600ae041017008003c01d), (186,0x5f81fc09c04981f40ec05e02080f807601c), (187,0x7101c00b8056827c13809303e81840b005702080b804001e), (188,0x1c40a083e417c0b8056827012607d03081640ae041), (196,0x3f019e0be05e02ec15e0aa053027c12602e)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3c70092c1dd4024b03cb0092c03b4024b01ab0092c06d4024b00450092c17d4024b02670092c08c4024b03410092c17ec024b02650092c0704024b06010092c0db4024b06070092c182c024b07950092c04940343006900d0c1f840343050700d0c218c034307bb00d0c0f740343006300d0c0644034301b300d0c1d44034304a300d0c1b6c0343033f00d0c218403430247011f4049609f60125827f8049609fa012581e38049609aa012583ba804960bea012582fd804960c0201258303804960c16012583ca804960c3a01258279804960c32012581338049609b60125826e804960462012581328049606da012580da804960336012582808049609320125830f804960c2e01258247804960ff6012581ec8049610220125826380496031a0125840d804960bb2012581ea8049606ba012580318049605b2012581238049605220125819080b9a005b00310016c008c005b06190016c13bc005b061d0016c13cc005b036f0016c1374005b04d90016c135c005b04db0016c20e4005b07e30016c0d4c005b002d0092c09a4024b05210092c0d5c024b02b10092c0194024b02310092c15f4024b02650092c1f9c024b06870092c0864024b0243011f401960c2e00658247801960f160065830d8019608220065820a80196031a07208028c186c00a306170028c0e3c00a3037f0028c1c7c0715002d830e800b60062002d8279800b606de002d830d800b60922002d830c800b60c2e002d82a7800b6091e002d83c5800b60ff6002d8380800b609ba002d826d800b60796002d81ec800b604ce002d8118800b6098e002d839b800b604ca002d80cd800b6035a002d81b6800b60dfa002d834c800b6034e002d80d4800b60692002d8032800b606c2002d811c800b6067a06628011c1864004704ef0011c0cd40047061d0011c13cc0047036f0011c185c0047054f0011c1fec0047061b0011c13f4004704d90011c135c004704fb0011c008c005b08390016c07c4005b00670016c0d4c005b01c90016c0a94005b01250016c00b400a3002f0028c020400a306990028c03b400a301550028c1d2c00a3013f0028c1d4400a301770028c0cfc00a3006101e5400be0c3a002f8279800be00d2002f81b7800be00ce002f830c800be0a02002f826a800be0766002f8133800be0fc2002f8283800be10c6002f8050800be075a002f803d800be00a200288016c0494005b04fd0016c1864005b04ef0016c135c005b04d90016c008c005b08390016c13ec005b03530016c0cd4005b01f10016c0724005b02a50016c0dbc005b061d0016c13cc005b00670016c1404005b081d0016c13fc005b04970016c18dc005b017b0016c1834005b06090016c180c005b05fd0016c17dc005b04990016c187c005b06170016c153c005b048f0016c1e2c005b07fb0016c186c005b04d30016c1344005b04cf0016c1354005b01330016c0ebc005b077b0016c0ed4005b06570016c1954005b06430016c17d4005b05fb0016c1804005b06070016c182c005b07950016c0684005b03ad0016c0134005b007b0016c04fc005b06990016c0394005b00e70016c10cc005b006f0016c1604005b002d0017c00bc035f008900d7c02fc035f069300d7c12040c5101a181a3806860c3a01a18279806860c3201a182778068609fa01a1826b8068609b201a1841c8068609f601a181a980686066a01a180f880686039201a181528068600d201a18195806860c3601a18248806860c2e01a182a780686091e01a183c5806860ff601a182808068609fe01a182698068609a201a1826d8068609aa01a18134806860a9601a1829080686065e01a180f08068603b601a18397806860a3e01a18431806860b0201a1828380686011201a1805f8068606b601a1806e80686023601a1807380262026706190099c185c0267054f0099c1fec0267061d0099c186c026700810099c1a64026700ed0099c0554026704330099c1d2c026705810099c02240ea10125830e8049609e60125830c8049609de0125827e8049609ae0125826c8049600460125841c8049609f6012581a980496066a012580f8804960392012581528049600d2012581958049606de01258033804960a020125824c804960c3e0125830d8049609220125830b804960a9e01258247804960f16012583fd8049609a6012582688049609b6012581dd80496024a01338205804ce032a013381e9804ce04d2013382a5804ce0a4201338197804ce06ae013380f0804ce03b60133828f804ce0b0201338044804ce017e0133809980372032b061900cac185c032b054f00cac123c032b07fb00cac1874032b061b00cac01d4032b005900cac1a64032b00e500cac03b4032b043300cac1b3c032b008902c0404960c3a01258279804960f16012583fd804960c360125830c804960c2e012582808049609ba0125826d8049609aa01258133804960462012583f08049604ca012582838049606da01258431804960886012580508049607a60125803a8049600b2070e8050c13fc014304fd0050c1364014304db0050c152c014305210050c07640e5d0023830c8008e09de0023830e8008e09e6002382808008e09320023830f8008e0c2e002382a78008e091e002383c58008e0ff60023830d8008e09aa0023819d8008e0d32002380768008e0336002380da8008e024a002380508008e0046019581e980656081601958134806560316019583a88065602d2019580988065600d2019583f0806560a0e01958431806560886019580c881502031704fb00c5c13fc031704fd00c5c1354031703e700c5c1ddc031705f300c5c17e4031705ff00c5c18140317045700c5c1bc40317064f00c5c1874031704f300c5c18640317026900c5c136c031704dd00c5c102c0317023100c5c09940317036d00c5c06d40317036f00c5c1e2c031707fb00c5c185c031704d900c5c0cfc031700d100c5c09740317018900c5c10c4031705e900c5c110c031702ef00c5c0c540317043f00c5c08fc0317081100c5c091c0875) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6cf00d0c01cc034306b100d0c0cfc0343032f00d0c011c0343029d00d04011e086a00478023810420343061d00d0c13cc0343006900d0c10cc0343012500d0c10540343031f03f4404960c3a01258279804960c32012582808049609ba0125826d8049609aa01258133804960462012583aa804960fc201258132804960a1e05068016c1864005b00310016c008c005b05a70016c0cac005b04ef0016c1874005b04f30016c1404005b04990016c187c005b06110016c186c005b04910016c185c005b054f0016c123c005b078b0016c1fec005b07010016c13fc005b04fd0016c1374005b04d10016c133c005b04fb0016c136c005b04d50016c00b4024b033b0092c0814024b020f0092c1a64024b) (ReplayFast.packedGroup 2 0x5b00310016c008c005b06190016c13bc005b036f0016c185c005b054f0016c123c005b078b0016c1fec005b061d0016c186c005b002d00d0c0ce40343004d00d0c01d40343005900d0c1a64034300e500d0c03b40343019b00d0c14ec0343056500d0c20f40343))))
def a14 : List (Nat × Nat) := [(17,0xe2038015a09904981f40ae041), (22,0x1c404c824c0fa05702080b805801d), (23,0x1c407c83801700ad050024c0fa06102b810405c01c), (35,0x7101f80f805c02b414c09304701e009c02e), (40,0x3880fe07c032012609003e8178082010), (50,0x7101fc0f8057024c0fa05e02c015c08202e), (80,0x3f81c00be057828013e093), (146,0xe203e41c80af056829812608e), (153,0xe203e41c00ad04981f40c205802b810405e01d), (197,0x7560e205041c00b8056827c12607d030010405c027), (202,0x1c407c82b412605702080bc03e01d)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5c50031c06ec00c705810031c0d4c00c700890031c02fc00c700dd0031c039c00c700eb0031c066c00c700990031c1a8c00c707370031c0cf400c7035d0031c107c00c704eb0031c057400c705990031c142400c704470031c0a5400c702510031c161c00c702e90031c0d0c00c703630299401460c3200518011801460b4e00518277801460c2e005182a7801460ff60051830e801460c36005180288018e0676006381028018e0416006380f98018e0d32006380768018e034200638031806b602b601ad81ec806b602d201ad8088806b6011201ad81e6806b6037e05808031c06d400c700ed0031c187400c704f30031c185c00c700690031c10cc00c705810031c022400c707510031c018c035b031f03f4406860c3a01a1830c806860c2e01a182a7806860c3601a183fd806860d3201a1807680686068e01a1803a80686086601a180ca806860b0201a181ba80686011201a1805f80686004e01a183a8817b200eb0617003ac013400eb061d003ac186400eb054f003ac186c00eb07fb003ac1a6400eb019b003ac039400eb048f003ac1e2c00eb007500d0c131c0343073700d0c17640343056300d0c01bc0343005900d0c009c06e9007581e0801d607160075802c801d6004e00728028c0d1c00a300230028c186400a304ef0028c185c00a3054f0028c123c00a3078b0028c1fec00a3061d0028c186c00a304d90028c135c00a308390028c1f8c00a303530028c019400a3015b0028c013400a30051003ac01d40343005900d0c1a64034300e500d0c066c0343007300d0c1cdc0343002701c5401460c3200518277801460046005183f18014609ae0051826c801461072005181a980146068e005180328014602b6005181b78014609ba0051830e8014609e6005183f38014609be00518275801460b320051814d801460c2e005182a780146091e005183c5801460ff60051830d8014609b6005180d0801460dfa00518391801460692005180628014606ea00518028806b6070e01ad80fb806b6035e01ad8190806b6056e07f280d0c0d1c0343006500d0c056c0343061700d0c123c034307fb00d0c135c034304db00d0c037c0343019b00d0c1cdc034303c100d0c1f040343038b00d0c107c034301f900d0c009c034300c300d0c0cb40d49015b830c8056e0c2e015b82a78056e091e015b83c58056e0ff6015b830e8056e0c36015b81ec8056e06ee015b839b8056e033607228032c187400cb06190032c136400cb04d30032c134400cb04db0032c09a400cb054b0032c148400cb032f0032c078403b5002d8018800b60046002d830c800b609de002d830e800b609e6002d81b7800b609ba002d826c800b609ae002d826d800b6005a006580d08019602b6006580db801961072006581a980196035a006580e4801960fce0065826f8019609d6006582cc801960a12006580cc801960796006580328077604d201dd81ab814820393061d00e4c13cc0393061900e4c070c039303b300e4c0eb40393026702be406b6036e01ad830e806b609e601ad830c806b604d601ad80d680726038601c981d9807260afa03ac80e1c135c038704db00e1c072c03f101b78102806de041603ac80d6c1864035b061d00d6c09ac035b04ef00d6c13cc035b04dd00d6c1364035b04d700d6c136c035b07e700d6c137c035b04eb00d6c1664035b050900d6c0664035b03cb00d6c1f340a410199826f8066609e601998118806660486023880adc00c402b7002300adc00b402b701a100adc186402b704ef00adc187402b704f300adc185c02b7054f00adc123c02b7078b00adc1fec02b7061b00adc136402b704d700adc056c033306fd00ccc1a640333072300ccc0d240333033b00ccc20e40333035300ccc0a6c0333005100ccc06bc0333019900d6c1f9c035b037d00d6c0d04035b04df00d6c0864035b085d00d6c16d4045901998018806660c3a0199827980666005a0199830d806660c320199830b806660a9e019983c580666091e019983fd8066602b601998391806660d320199819d806660046019980d08066609de0199826b8066609b20199841c8066606a60199814d8066600a2019980d78066610c60199837e8066606920199802680666066a01998380806660a020199826e8066609aa0199828f806660fca019980d680666031a019980cc806de01aa01b7819f806de10de01b78283806de09c601b78275806de0a1201b7811c806de046e01b78118806de039603b280d7c135c035f04db00d7c0f14035f038f00d7c072c03f10051801180146066a0051830e8014609e60051830b80146091e005183c5801460c360051830c8014606e2005180c880146028a00518390801460fca005080adc008c02b701a100adc185c02b7048f00adc1e2c02b707fb00adc186c02b7019b00adc06d402b701af00adc056c036f037100dbc06740e3101af830c806be09de01af83fd806be0c2e01af826c806be09ae01af8208806be076601af839b806be041601af81a9820e202b701ab00adc066c02b7061900adc008c02b705a700adc0cac02b704ef00adc187402b704f300adc0dbc02b7061b00adc124402b7061700adc123c02b707fb00adc137402b704d100adc133c02b704db00adc099c02b7023100adc011402b7026500adc0d0402b7036d00adc06b402b7020f00adc082c02b701c100adc0f0402b703c500adc131c02b7018d00adc206c02b701a900adc0d7402b7015b00d7c0d84035f03bd00d7c0b64035f024700d7c0a4405d101ad830c806b609de01ad819a806b60c3a01ad8279806b60ff601ad830b806b609b201ad826b806b6107201ad83f3806b606a601ad839b81f920343061900d0c13bc0343061d00d0c13cc0343061700d0c153c0343078b00d0c1fec0343061b00d0c1404034304dd00d0c136c034304d500d0c1f8c034307dd00d0c01a40343033b00d0c0814034303b300d0c1a64034303ad00d0c099c0343023100d0c1f84034301b500d0c09940343050700d0c0db40343086300d0c1c640789) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x227004cc072c013301e3004cc09840133054b02d14018e0c3a006380188018e09e60063830c8018e0c2e006380768018e00a2006380b48018e067e006380448018e0b02006382768018e09be006381268018e10ea006382da808b200a3019b0028c038400a300230028c187400a300310028c13cc00a306170028c123c00a307fb0028c1cdc00a303a70028c012400a3002d0028c070c0781002d803e800b608e200548011c1874004700310011c13cc0047036f0011c186c004704910011c1864004706170011c153c0047048f0011c1e2c004707fb0011c1374004704d90011c135c004703350011c13bc004700230016c169c005b032b0016c00b400a300510031c071c00c705750031c147c00c7) (ReplayFast.packedGroup 2 0xc700230031c187400c700310031c13cc00c7036f0031c186400c706170031c153c00c7048f0031c1e2c00c707fb0031c186c00c704dd0031c135c00c70063004cc1bf401330699004cc0d24013300bf004cc1604013304ed004cc137c013304eb004cc166401330509004cc16d4013306d1004cc08e40133))))
def a15 : List (Nat × Nat) := [(17,0x71013209303e815c08202c), (22,0x8c02600b004101c0074032016), (40,0x7102820f8050024c12207d02c015c08202c), (49,0x3880f8050024c12207d02b810405e02c), (50,0x3880ae050027c126090), (58,0xe203e013c09c04982400fa05702080bc04001f), (173,0x3880f804f024c12007d02c015c08201e), (204,0x1d80bb05782b415202c), (219,0x1c20a104c824c03c01c), (225,0x2f015a0a004e824c12201c), (228,0x1c4056828013209304880b803c01c)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f80d0800be00a2002f8021800be005e006381c88018e0742006380408018e0d32006380768018e036a006382198018e00c6008582c0802160732008580448021602d201328017c010c005f00310017c1874005f04f30017c1864005f00510017c13c4005f00690017c0684005f03310017c008c005f05010017c2074005f04ff0017c125c005f06370017c05ec005f060d0017c1824005f06030017c17f4005f05f70017c185c005f054f0017c123c005f078b0017c1fec005f061b0017c1374005f04d90017c134c005f04d10017c133c005f04d50017c0124005f00c10017c09ac005f08630017c0bbc005f05070017c0974005f07e10017c0cfc005f021b0017c1604005f007d0017c0eec005f002f0042c0ebc010b00850062c043c018b00bf0062c195c018b06990062c1b9c018b06430062c0384018b00eb0062c03b4018b01550062c1554018b07510062c14ac018b01530062c0cac018b00030062c0d44018b012b0062c18a4018b03b70062c027c018b01cf0062c1fbc018b032f00f5401f60c32007d830b801f60a9e007d8247801f60ff6007d830e801f60c36007d803e8031608e200c5808a803160d3200c582058031601c205728060c1864018306170060c153c0183048f0060c1fec0183061d0060c186c018300c10062c01f4018b04710062c0314032b069900cac110c032b00e102b9403060c3200c1830b803060a9e00c183c5803060ff600c1830e803060c3600c181dd80306078a00c1804280306033a00c180c880306027a00c1834c80306036a05288021c0144008700310021c1874008704f30021c0684008700230021c1864008706170021c153c0087078b0021c1fec0087061b0021c0304008700490021c010c032b015d00cac1a64032b00e100cac03b4032b01b500cac10cc032b014300cac05f4032b03c500cac0674032b019100cac17a4032b071900cac0ee4032b055d01d6405f60c2e017d8024805f60062017d830e805f609e6017d830c805f609e2017d8034805f60046017d8247805f60ff6017d8280805f609ba017d826d805f609aa017d8062805f6005a017d820a805f602d2017d8133805f60462017d83f0805f6048a017d819f805f604ca017d811f805f60a1e050680a1c1874028704f300a1c1864028704f100a1c01a40287061700a1c123c0287050100a1c13540287026b00a1c218c0287031f00a1c141c028707e900a1c1f840287035300a1c00b40765004380188010e0046004380288010e01820043830e8010e09e60043830c8010e09e2004380348010e0342004382808010e09320043830f8010e0c36004382488010e0c2e004382a78010e091e004383c58010e0ff60043827f8010e09fa0043827d8010e09aa0043808a8010e075e004383bd8010e0caa004382fa8010e0bf6004383008010e0c0e004383058010e0f2a004380218050e06e2014384318050e05de0143818f8050e0a0e014383d18050e06b6014382c08050e0fd20143805f8050e05320143806e8050e076a014380738050e02360143804481a4a0087004301e2404560c2e01158024804560c32011582a780456091e011583fd804560c3a0115830d8045600fa0115834c8045601c20115807680456086601158016804560b0201158044805a2008706190021c185c0087054f0021c1e2c008707fb0021c18740087061b0021c067400870043008ac0314022b03b9008ac1574022b05a3008ac0eb4022b0699008ac06d40e3100c5830b80316009200c5830c803160a9e00c58247803160c3a00c5830d8031600fa00c5834c8031601c200c580da803160eb2002c8021c185c008701910021c186c008704910021c18640087054f0021c123c0087078b0021c1fec0087061d0021c050c0087017d0021c17a40087082b0021c06d4008700bf0021c0314008706990021c16040087007d0021c010c077900c1830e8030609e600c180d0803060c3600c18248803060c3200c1830b803060a9e00c18247803060f1600c183fd8030609b200c1826d803060182011580ae804560b4601158134804560a42011582b58045606ae0115815880456073e011581d58045602fa011580c88045610560115805f80456018a011582c080456008603a28060c1354018303950060c1de4018306550060c17d40183061d0060c13cc018301a10060c0e44018305010060c2074018304ff0060c125c018306370060c05ec0183060d0060c1824018306030060c1864018306170060c153c0183078b0060c1fec0183061b0060c1364018304db0060c1a64018301b50060c10cc018305810060c018c0183065f0060c0654018300890060c02fc018303930060c09a40183054b0060c14840183056b0060c0cbc018302b10060c0e7c0183081f0060c05f407550063830e8018e09e60063830c8018e09e2006380348018e0ff60063830b8018e0a020063826e8018e09b60063826a8018e04ce006381188018e0fc2006381228018e04ca006382838018e06da006384318018e0f76006381d58018e0eae006380c88018e0bd2006380eb80e7a00a300310028c187400a304f30028c068400a300230028c186400a306170028c153c00a3078b0028c1fec00a3061b0028c018c00a3015d0028c1a6400a300e50028c03b400a300510060c126c0183049f0060c05a40183033f0060c0304022b01ad008ac0454035f039900d7c0e4c035f026700d7c08c4035f01d300d7c0914048101ad830e806b60c3201ad8208806b607b201ad8133806b6046201ad80e9806b6048a024080d0c135c034304db00d0c0cdc034301cb00fc405760c3a015d830c805760b46015d8134805760a96015d80e9805760732015d803e80eca01330617004cc123c013307fb004cc186c01330619004cc153c0133078b004cc1bf401330349004cc187401330699004cc13cc013304dd004cc135c01330341004cc13b4013304df004cc13ac01330599004cc1424013305b5004cc1b4401330239004cc089c013301cb004cc078c01330261004cc152c0b45) (ReplayFast.packedGroup 3 0x4380da8010e02aa004380768010e01ca004380188010e09e6004383c58010e074200438021801460ee6005182bc8014603fe005181aa8014607260051802680146027e0051829d8014602a60051806d80146093a005180868014602d20051829480146074e0051819f801460756005182788014600d2005184378014610c605068021c008c008703a10021c1874008706190021c185c0087054f0021c186c008707fb0021c0cec008706990021c0554008700310021c1364008704db0021c0cdc008702170021c09a4008707530021c0d5c0087074b0021c0434008703a70021c13c402f1002f8011800be0c3a002f8018800be09e6002f830c800be0c2e002f82a7800be0f16002f83fd800be0c36))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4383018010e0bfa004382fb8010e09aa004380118010e072a0043832b8010e0c3a0043830c8010e0c2e004382a78010e0c36004383fd8010e005e0043819d8010e0d32) (ReplayFast.packedGroup 0 0x4382808010e103a0043827f8010e092e0043831b8010e02f6004383068010e0c12))))
def a16 : List (Nat × Nat) := [(23,0xe2028012609103e815c08202c), (33,0x1c4070024c12207d02b8104058018), (62,0x7101f20e005702b413009302b810403a019), (76,0xe205001f80f805682a4140098049824408202c), (96,0x3880fe070027013009303e815c082019), (138,0x3880f9056826012605702080bc03a019), (161,0x38811807f83e41c20ad054027013009302080b8032016), (174,0x1c40500270130093048810405c021), (190,0x38813608c03f81f209304881f40ae04101700b003a019), (208,0x1780ad0500274126091), (214,0x1c407c02b414c09304881e005c01e)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6190040c1874010302690040c0ce4010306170040c1364010304db0040c0d5c010307510040c07ec010300890040c076407310051802480146001605548006c1874001b06190006c185c001b054f0006c186c001b07fb0006c0dbc001b00310006c13cc001b00230006c000c001b00850006c1a64001b019b0006c0384001b048f0006c13f4001b04fb0006c0204001b00630006c1cf4001b00510006c0e2c001b03a70006c0a84001b00490006c1554001b032b0006c00340183000b0060c107c018305810060c13b4018308750060c16d4018305b70060c09cc0183026f013a4021606760085803382012010300030040c008c010306190040c185c0103054f0040c123c010307fb0040c18740103061b0040c1a64010301550040c066c010300630040c1cf4010300510040c0e2c010304350040c04ec010300f902954018e0ff60063830b8018e07420063802e810fa00c306190030c187400c302690030c000c00c300230030c00c400c304f30030c185c00c3054f0030c123c00c307fb0030c186c00c304d90030c136c00c303370030c200c00c302110030c1d4c00c306990030c019400c300a10030c0d5c00c301550030c066c00c308630030c00bc00c300430030c014400c303a10030c0174087d005183fd801460c2e00518087801460e7a03a68021c1fec0087074b0098400be0a02002f826a800be09e2002f8034800be0fc205068001c008c0007061d0001c00c4000704f30001c1864000706170001c153c0007048f0001c1fec0007061b0001c00bc0007033b0001c1a64000700e10001c03b40007019b0001c010c000700490001c0174000700510001c000c00c303370030c11c400c3002d0030c085c00c305730030c05a400c301df0030c10fc00c3033f0030c13c400c300690030c049400f9000380288000e0c2e000383fd8000e091e0003830e8000e0c32000382a78000e0c36000380178000e06760003834c8000e0336000380218000e00ba000380aa8000e0062000382798000e00060061821f80186078200618087801860af2006180ff8018606aa006181ec80186027e01528001c0144000706170001c010c000700490001c1874000706190001c153c0007061b0001c1fec0007002f0001c0cec000706990001c0384000700230001c00c4000705010001c2074000704ff0001c125c000706370001c05ec0007060d0001c1824000706030001c17f4000705f70001c123c000704d30001c1344000704cf0001c1354000704f10001c10cc000705810001c0204000700610001c085c000703bb0001c0ebc000700630001c0ce40007010f0001c15cc000706570001c1554000701770001c11cc000706430001c000c010b009f0314401860c3a0061830c801860c2e006182a7801860c36006183fd8018606760061834c801860866006182c08018609e2006180728018609e6006182bc8018603fe006181aa8018601820061819f80186011200618030802120183061d0060c1864018306170060c153c0183061b0060c1fec018306990060c0554018300ed0060c03940183048f0060c05a4018307510060c1b3c0183015301e9402fe0c3a00bf8279802fe0c3200bf826e802fe09b600bf8133802fe046202648042c102c010b03cb0042c04fc0db10081830e802060c320081830b802060a9e0081830d802060ff6008180178020606760081834c80206006200818219802060b02008182788020600a200818021802060092008180d58020601da00818070802060046008182798020606de0081824880206091e0081806d8020601ae00818031802060af2008180ff8020606aa008180d380206091a008182b98020600aa008180b480206067e008180448020600c2040a8031c187400c706190031c185c00c7054f0031c186c00c707fb0031c00bc00c7033b0031c1a6400c700310031c10cc00c705810031c13cc00c704f10031c01a400c700510031c010c00c700eb0031c008c00c7078b0031c140400c704dd0031c136400c704db0031c135400c702170031c030400c703bb0031c0ce400c702690031c077c00c708630031c0bbc00c705310031c043c00c705070031c097400c703b90031c05dc00c707e10031c0cfc00c700bf0383401460c2e005183fd80146091e0051830e801460c32005182a7801460c36005180178014606760051834c801460336005180218014600ba0051802480146036a005180758014601c200518011801460062005183c580146041a005181038014600a2006381e08018e075a006382198018e00c60081806d8020601ae00818040802160e3203c48040c16040103061d0040c13cc010306190040c13c4010300690040c1e2c010306170040c1404010304d50040c09ac010308630040c0bbc0103031f0040c050c010305070040c166c010303470040c02fc010300890040c1c1c07710063830e8018e0c320063830b8018e0a9e0063830d8018e0ff60063834c8018e0866006382c08018e075a006380248018e01da006380728018e01c2006382478018e0f160063841e8018e0d9e006381e28018e011201428028c00bc00a302070028c185c00a307fb0028c123c00a3061d0028c186400a3054f0028c186c00a3033b0028c1a6400a3019b0028c010c00a3005d0028c012400a300e50028c038400a300230028c1e2c00a3002d0028c014400c703d90031c01640ac50051801780146041a0051830b80146008600518024801460c3a0051830c801460a9e0051830d801460ff60051819d801460d32005180768014601c2005180118014600620051821980146022a005180a1805f20087061d0021c1864008706170021c153c0087061b0021c1fec0087002f0021c0cec008706990021c066c008700ed0021c0394008700230021c123c0087078b0021c1374008704d90021c010c00a3020d0028c081c00a303910028c0e4c00a3004d0028c016400a3053b0028c20f400a306cf0028c1ac400a303ab0028c0cfc00a303a70028c09ac00a302ef0028c13c404b9) (ReplayFast.packedGroup 3 0x230040c000c010300850040c1a640103000d0040c10cc010305810040c0554010300ed0040c0384010305010040c2074010304ff0040c125c010306370040c05ec0103060d0040c1824010306030040c1544010304d90040c136c010304d50040c0204018300510060c0dd40183062f0060c0de4018301210060c17bc018303570060c1d44018306550060c07ec018300890060c17d4018301d9032f4020600c20081830e802060c320081830b802060a9e0081830d802060ff6008181b7802060062008182798020600460081800180206010a0081834c80206001a00818219802060b02008180aa8020601da008181c880206010200c180a98030606aa00c18095803060ec200c180e880e720103))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8183fd8020606de008180188020609e60081801180206000600818042802060d3200818006802060866008182c08020601da008180408030602d200c1808780306067e00c1804480306073200c1811880622010300610040c18640103061d0040c09a4010303390040c185c0103054f0040c186c010307fb0040c0dbc010300310040c13cc0103) (ReplayFast.packedGroup 0 0x81830c802060c3a00818134802060c2e008182a7802060c36))))
def a17 : List (Nat × Nat) := [(1,0x71012609103e815c08202c), (6,0xe203e01c009303e815c08202c), (23,0x7c83a817c0bc05b82bc15a093), (33,0x1c40bc05801f00e004981f40bc05802b80e004001d), (40,0x11804c01600ae0370148080032011), (48,0x1c4070027c12607d02b810405801d), (49,0x38817807c038013009303e81800ae038), (64,0x3880e0067827c12607d030815c08202c), (66,0x7e03801780980498240082021), (95,0x1c407d02bc15a093)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4781ab8011e0562004783438011e06da004781c78011e0b5e004783898011e0322004783cf8011e0716004780408011e0eda004780da8011e02d60047837e8011e070e004781a481a82000306170000c01240003000d0000c000c000300230000c1874000300310000c13cc000305010000c2074000304ff0000c125c000306370000c05ec0003060d0000c1824000306030000c17f4000305f70000c0dbc0003061b0000c1244000306190000c153c0003048f0000c1fec000304dd0000c1364000304d30000c1344000304cf0000c1354000306990000c0384000300ed0000c066c000301ab0000c0174000300010023c1d44008f049b0023c0cfc008f047b0023c1554008f00550023c00b4008f06570023c0cac008f04630023c1234008f04730023c17c4008f00290023c1604008f00510023c0224008f03750023c0e2c008f06310023c0df4008f07f10023c13c4008f078f0023c099c008f00bf0023c0974008f036d0023c2144008f01a90023c05ac070d0029830e800a609e60029830c800a609da002982e1821d2000306170000c1fec0003048f0000c1874000306190000c153c0003061b0000c1a640003019b0000c0174000301ab0000c03b4000300e10000c037c000300490000c0034000300030000c008c000300310000c13cc000304990000c0dbc000304910000c1e2c000307010000c0ccc000300290000c0cdc000307f10000c17040003032d0000c011c000305550000c01540003032b0000c1234000304730000c01f4000305810000c0184000304ed0000c137c000304330000c21d40003033f0000c08640003038b0000c0fac0003042b0000c0d64000305b50000c0354000304110000c0004010b02270042c064c010b024f0042c111c010b06b90042c175c010b00210341401f60c2e007d8024801f60c3a007d830c801f60a9e007d830d801f60ff6007d834c801f601c2007d82aa801f6036a007d8076801f609e6007d8247801f60f16007d8380801f60682007d8028801f6001e007d81c5801f606fe007d8278801f600d2007d814c801f600fa0085806a802160322008581c780216063e07ea803ec186400fb0617003ec034400fb008900404011e0c3a0047830c8011e0c2e004782a78011e0c36004783fd8011e0d32004780da8011e01da004783c58011e06a60047824e8011e02d2004780898011e067e004780308011e0112004780408011e00160047830b8011e091e0047830c8011e0a9e004783c58011e0c36004782488011e00c2004784038011e019a004781a08011e0c3a004783fd8011e0d320047806f8011e09a2004782678011e038a004780208011e065e00478023801f609e2007d812a801f60856007d8208801f601fe007d8118801f60482007d81238111a008f00610023c1874008f04f30023c186c008f04910023c1864008f06170023c153c008f048f0023c1e2c008f007d0023c1f54008d0081830e8020609e6008183fd802060c32008181c58020606fa0081813380206017e008180178020606da00818431802060a52038e8023c1e2c008f06170023c123c008f06190023c153c008f061b0023c1244008f061d0023c13cc008f007d0023c0d04008f07fb0023c1a64008f00e70023c0384008f00df0023c0334008f08070023c0104008f05bf0023c1cc4008f03510023c0cbc008f035d0023c09cc008f00470040c04940809007d82da801f60b6e007d8034801f60716007d820f801f6100e007d81a8809ca00c3061d0030c186400c306170030c153c00c3061b0030c1fec00c306990030c13cc00c304910030c123c00c3078b0030c160400c304ed0030c137c00c304330030c21d400c300450030c0e2c00c3042b0030c16d400c305c30030c104400c3022d0030c0cac00c300c30030c093c00c305830030c03fc088d0029830b800a60ff600298247800a60c3a0029830c800a60a9e0029830d800a60d32002980cd800a600ba00298076800a601c200298024800a6001a00298001800a6004600298018800a609e600298280800a6103a0029827f800a6092e0029831b800a606de002980148018608e2006180168018600ae006180b48018606560061819f8018600c2007d82c0801f609da007d82e1821d200c306170030c123c00c300e10030c00b400c303410030c002c00c300890030c0e2c00c30143042b400a60c2e002983fd800a6091e0029830e800a60c32002982a7800a60c360029834c800a603360029802e800a6036a00298073800a601c200298024800a6001a00298001800a6004600298018800a60f16002981ba800a6078200298219800a60b0200298066800a600a200298365800a6093a00298044800a6028601748006c000c001b00230006c1874001b00310006c13cc001b036f0006c1864001b06170006c153c001b07fb0006c186c001b04dd0006c1364001b00850006c1a64001b00e10006c03b4001b01550006c0034005304f10014c10cc005305810014c018400530029003ec084c00fb0109003ec019c00fb026b003ec0bbc00fb025d003ec0cfc00fb0169003ec1d4400fb0081003ec01f40183005101ba402060742008181c880206025e01528030c187400c306190030c185c00c3054f0030c186c00c307fb0030c0dbc00c300310030c13cc00c300230030c000c00c300850030c1a6400c3000d0030c10cc00c305810030c055400c300e10030c0184010300c10040c0204018b00c5007cc0dcc01f3039f007cc0e4401f3013b007cc03e4021f01510087c0d54021f012b0087c1d84021f01d101ce403160c3a00c58279803160ff600c5830b80316021e00c580288031606ea00c5809080316027603828060c1874018306190060c185c0183054f0060c186c018307fb0060c0dbc018300310060c13cc018300230060c000c018300850060c1a640183000d0060c10cc018305810060c13c4018300e70060c0384018305010060c12640183061f0060c123c018303a10060c0e14018300490060c0334018306cb0060c02240315) (ReplayFast.packedGroup 3 0x61801780186074e00618408801860e6e00618088801861036006181d1801860736006181ae8018605b200618148801860642082e8023c1874008f06190023c099c008f07fb0023c185c008f04d90023c136c008f03ab0023c1c64008f05e90023c0e4c008f039f0023c07640a5d0001800680006000600018011800060c3a000180188000609e6000181b7800060c3600018248800060c320001830b800060a9e00018247800060f16000183fd8000609b20001826b8000609b6000180008011e0676004784018011e100a0047803b8011e0106004780fb8011e0fe2004781bb8011e06aa004781c08011e04d2004782978011e00ca004780ec8011e0a42004783b28011e068e0047805f8011e0706))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x47827f8011e09fa0047826a8011e0046004780008011e072a004783bc8011e0caa004782fa8011e0bf6004783008011e0c0e004783058011e0f2a0047830d8011e0c2e004782a78011e0f16004782478011e0ff6004780018011e06e6004783918011e036a004780cd8011e001a004782798011e0a020047824c8011e0c3e004780238018610c6) (ReplayFast.packedGroup 0 0x11e00620047805f8011e06da0047830e8011e0c32004781338011e09f6))))
def a18 : List (Nat × Nat) := [(0,0x71012607d02b8104058019), (6,0x7101c009303e815c08202c), (20,0xe2050415a0a9053024c110041), (35,0xe202bc12607d03b015c08202c)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3870027c216c009f076b0027c0464009f011d0027c2094009f02190027c20cc009f02bd0027c21bc009f05930027c0ba4009f029701944011e0c32004782778011e0c2e004782a78011e091e004783c58011e0ff60047830e8011e0c36004782808011e09fa0047826c8011e09ae0047827d8011e09aa0047837e8011e0d32004783918011e0692004780638011e01960047819d8011e0b020047841c8011e03e20047828f8011e06a6004780df8011e0f86004781c38011e10b6004783b58011e02320047808e8011e104a004784198011e057a004782c98011e05d20047814b80a92001b00010006c1404001b081d0006c13fc001b04970006c18dc001b017b0006c1834001b06090006c180c001b05fd0006c17dc001b06190006c185c001b054f0006c123c001b078b0006c1fec001b061d0006c186c001b05510006c1354001b03950006c195c001b06410006c0034008f06fd0023c1c8c008f00c70023c032c008f00bb0023c18bc008f05810023c0e8c008f018f01cc400360c2e000d80068011e074e004780c68011e098e0047827d8011e09fe0047827e8011e09aa004781ca8011e0ef20047832a8011e0bea004782fd8011e0c02004783038011e0c16004783ca8011e0a020047840e8011e092e0047831b8011e02f6004783068011e0c12004783018011e0bfa004782fb8011e0cae004783208011e00020047824c8011e0c3e0047830d8011e0922004782478011e0ff60047830c8011e0aa2004780768011e0336004780d58011e0e6e0047840d8011e0d2a004780b48011e06ba0047825b8011e07360047819f8011e0046004783718011e02b2004780108011e0b02004781a48011e0192004782768011e0452004780de818ba00470167037c4008602e207468006c0004001b061b0006c1244001b06190006c185c001b054f0006c123c001b078b0006c1fec001b00210006c003401b900218063800860196002182c080086004a03a28006c0004001b061b0006c1244001b07fb0006c00340043017103a3400360c36000d8248800360002000d8074800360042000d82c08003608fe000d8018800360c32000d830e80036001a002381cc8008e04ce002383f08008e036a002380768008e01ce002382788008e09f60023827f8008e09fa0023826a8008e072a002383bc8008e0caa002382fa8008e0bf6002383008008e0c0e002383058008e0f2a002382808008e09320023830f8008e0c2e002382478008e0ff60023826e8008e09b2002380118011e0746004783718011e011a004783a88011e012e0047825a8011e0bd6004781d58011e05de0047818e8011e04ba004782b6815c2006303450018c02740063016700534008e08fe002380748008e01ce002381a28008e0c360023830b8008e02da002383c28008e014e0023804e81b8a004306190010c18740043000d0010c0e64004302670010c1f84004301b50010c13ec004304ff0010c13f4004304d50010c0e54004307790010c1954004305f50010c17ec004306010010c181c0043060b0010c1e54004304590010c0004004305010010c12640043061f0010c18440043061b0010c12440043078b0010c1fec004306170010c00940043085b0010c0e8c004303690010c0bbc0043016d0010c0eac004307470010c0674004301b30010c1b94004306cd031f400360356000d80758003601d2000d827d8003609fe000d827e8003609aa000d81ca800360ef2000d832a800360bea000d82fd800360c02000d8303800360c16000d83ca800360002000d8280800360932000d830f800360c36000d8248800360f16000d83fd800360c2e000d805d800360136000d8001800360b02000d8012800360746000d8395800360d8e000d835980036033e06e28001c03a4000703450001c11fc000700a70001c05c410950001828080006103a0001827f80006092e0001831b8000602f600018306800060c1200018301800060bfa000182fb800060c320001830b800060a9e00018247800060f16000183fd800060e020001830e800060c36000182698000609a2000182678000609aa0001801880006004600018001800060002000d83bc8003606e6000d81ca800360caa000d8391800360cae000d82fa8003601ce000d80758003601da000d832080036008e000d832f800360186000d80068008600c200218219800860b020021804480086000e0021806a80086009e002183148008600420077804f81fba00c3000d0030c140400c3081d0030c13fc00c304970030c18dc00c3017b0030c183400c306090030c180c00c304d50030c008c00c300010030c0e5400c307790030c195400c305f50030c011c00c3065f0030c13ec00c304fd0030c17ec00c306010030c181c00c3060b0030c1e5400c3061b0030c186400c306170030c153c00c3078b0030c187400c3048f0030c1fec00c300030030c0dcc00c307230030c066c00c300ed0030c00c400c304990030c187c00c304910030c0e9c00c307370030c206c00c301690030c0d7400c3033f0030c022400c305810030c13b400c304df0030c21d400c3022d0030c0d6400c3024f0030c20340745000d8001800360046000d80008003606e6000d828080036103a000d827f80036092e000d831b8003602f6000d8306800360c12000d83018003609aa000d81ca800360ef2000d832a800360bea000d8023800360cbe000d80618003609f6000d827e800360bf6000d8300800360c0e000d8305800360f2a000d830d800360c32000d830b800360a9e000d83c5800360c3a000d8247800360ff6000d83918003601ce000d8006801860062006182798018609320061830f8018609220061806880186031a006180c9801860322006181d3801860756006182788018600d20061821980186063e006182c0801860fd20061808d8018605320061834980e6a008f00010023c008c008f061d0023c00c4008f04f30023c1864008f06170023c099c008f00470030c063400c301910030c0e9c00c303ab0030c218c005d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x8380068020e008e008380768020e0f16008380728020e02aa0083826c8020e09ae0083828f8020e0c360083830e8020e0ff6008382488020e01d2008380d58020e00c20083830c8020e0b8a008380f98020e0676008381048020e04060083803b8020e00fa008380408020e0ea20083819f8020e0946008381a28020e02da008383af8020e0372008381a08020e0042008380c38020e09de0083824c8020e0c2e008382478020e0e02008381148020e045e008381ae8020e067a008382ef8020e030a008380188020e014e0083806c8020e0106008582a181b7a010707fb0041c185c0107070f0041c04f407a5008181048020606760081830c802060b8a008180f9802060c2e0081809480206009a053a803ec036c00fb00d70370401de0c360077830b801de07aa007781de801de087600778026801de027e0077802c814ea00c300010030c003400c300470030c066c00c300e50030c186400c304ef0030c0dbc00c3078b0030c186c00c306170030c136400c304d70030c0d2400c300c70030c032c00c300bb0030c160400c3004f0030c171400c3051f0030c0d4c00c301f30030c0cec00c302090030c080c00c3001b0030c0f5400c303bd0030c10ec00c3004d0030c04fc00c30059029d4006e0c2e001b82478006e0ff6001b800d80186031e0061839b81042009f00c70027c1604009f00c90027c032c009f03490027c1864009f06170027c153c009f07fb0027c1404009f04d50027c1f0c009f) (ReplayFast.packedGroup 0 0x20e0002))))
def a19 : List (Nat × Nat) := [(0,0x38809303e815c08202c), (1,0x3ab1c0c28207d01f00f006e03001780b4054029), (6,0x71013009303e815c082018), (13,0xe205e01e20b0054824c12207d02c015c08202e), (16,0xe2050410007d03280f006002d), (17,0xbe02000fa07903580f007602d), (24,0x9601f40d603c01d80c005a024), (35,0x710280099049810405a018), (39,0xe203f0170093048010406202d), (48,0x71012607d02b8104062018), (59,0x71023c0f00700278138093038015c07c020), (62,0x5f02580bb04001f40e203c01d80c005a01b), (64,0xe2058023c0a104c824c12207d02f015c07c01a), (65,0x3880f005802a412609103e815c082018)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x118247800460f160011827e8004609b20011826b8004609f600118013800461072001180f88004606a60011819580046037e0011815280046004a00118042800460022001381c38004e0836001380438004e02060013801e8004e029e001381978004e06ae0013809f8004e10e603d48008c1fec0023078b0008c185c0023048f0008c18640023054f0008c186c002304910008c1404002304990008c187c002300010008c0034002300470008c03a4002301870008c06ac002300610008c0084002300850008c0554002300ed0008c037c002303450008c13fc002304fd0008c0ccc002304fb0008c13540023016d0008c1d7c002300110009c1e440027037f0009c17bc002701010009c19540027068d0009c1c94002705f50009c055c002706ff0009c17ec002706e30009c1804002707950009c182c0c0d001181a2800460c36001182488004602da001183af8004609320011830c800460c2e001182a780046091e001183c580046010e00118083800460b060011801e80046029e00118346800460e4a001180088004e0026009f80798027e0ea2009f809e8027e0dfe009f825a8027e0e0606dc8042c13fc010b04fd0042c13ec010b04d50042c0f9c010b03850042c1064010b043b0042c1ddc010b01050042c05b4010b05f30042c1a34010b07250042c17e4010b01570042c1bfc010b05ff0042c1b8c010b06050042c193c010b06f1022b4009e00ee002780308009e0002002780068009e008e002780d58009e0336002780748009e068a0027830d8009e09220027830c8009e0c2e002782a78009e091e002783c58009e0ff60027830e8009e06760027801380216070a0085804f80216004a008580428029e087600a780fe8029e02da00a7803e8029e077600a782a98029e09120768804fc1864013f04ef004fc1364013f04d7004fc04c4013f012d004fc0d4c013f01bf00f740216004e008581e9802160676008580308021600020085800680216008e008580d58021601da008580748021601ca0085830c8021609de0085830d8021609220085830b80216091e008583c5802160ff60085830e8021609ba0085826c80216004a0085821d8021600fa0085841e802160d9e0085822180216067e008581358021605de025c8013c0cec004f00770013c0004004f000d0013c011c004f00ed0013c1864004f04ef0013c1874004f04dd0013c1364004f00850013c07f4004f009f0013c009c014f07510053c04f4014f013f0053c0cfc014f03dd0053c056c014f026b0053c0bbc04b90027804f8009e0c3a0027827a8009e00ee002780308009e0002002780068009e008e002780cd8009e02aa002780728009e01be0027830c8009e09de0027830b8009e091e002783c58009e0ff6002782808009e09b20027826b8009e09aa002780a98009e0a56002781aa8009e0ec2002781968009e0182002780538009e037e002780f78009e053e0027839b8009e07b2002781c58009e009a002780378009e020e002781978009e004e00c382238030e082200c381338030e049600c3808c8030e104a00c3810c816ca014f05010053c2074014f04ff0053c125c014f06370053c05ec014f060d0053c185c014f00a70061c0dfc018703cd0061c00dc0187004d0037403060c2e00c18247803060ff600c1808180306020200c181c380306004a00c1839b80e2a014f061d0053c1864014f05010053c1354014f037f0053c0f34014f06270053c041c014f00410053c1804014f041b0053c0cbc014f00270053c219c014f02670053c092c014f01190053c2094014f021902d94027e00c2009f80008027e001a009f80238027e0356009f80748027e01ca009f830c8027e09de009f830d8027e0922009f83c58027e0ff6009f830e8027e09b2009f826b8027e06a6009f80858027e021a009f80f78027e037e009f820f8027e079a009f80128027e0ac6009f803e8106a010b033b0042c01dc010b00010042c0034010b00470042c0554010b06190042c13bc010b06170042c153c010b07fb0042c1364010b04d70042c0854010b00830042c0214013f074b004fc04bc013f0353004fc042c013f010d004fc15a4013f01ef004fc06fc013f037f004fc107c013f058f004fc009408350085803b8021600020085800680216008e0085830c8021609de0085826c8021609ae008581ba80216010a009f81a98027e0216009f80f78027e037e03b48042c066c010b01550042c185c010b048f0042c1fec010b052b0042c041c010b03bd0042c0094010b073701e04020e0c320083830e8020e04d20083819c8020e0002008380068020e008e008380cd8020e02aa008380768020e09de008381a28020e06de0083830b8020e091e0083826e8020e09b20083826d8020e06ae008383a88020e09360083809e8020e03f60083819f8020e065e0083812e8020e02ca0083809c8020e02de0083817780f1200ef0001003bc003400ef0047003bc066c00ef0155003bc185c00ef048f003bc1fec00ef0619003bc136400ef04d7003bc171400ef051f003bc0d4c00ef01f3003bc0cec00ef0209003bc080c00ef00770041c0094010707370041c04c4010703c10041c0f640107013f03a5401de001a0077826c801de09ae0077828f801de040600778104801de06760077830c801de0b8a007780f9801de0ff60077830d801de092200778000801de008e00778030801de0042007780d5801de030e007780aa801de01da00778074801de01ca00778277801de068a0077824c801de06de0077830b801de0a9e00778247801de0f1600778380801de0c3a0077803b8020e02da008383af8020e00fa008380408020e0ea2008382518020e067e00838041802160492008580428027e0e92009f80538027e033a009f80cf8027e067a009f82458027e0dea009f80d18027e06ba009f83468027e0bbe009f80c28027e028e009f836f8027e0df603d28042c0dbc010b07fb0042c1874010b061b0042c0364010b009b0042c0694010b040b0042c04bc0765) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1380308004e0002001380068004e008e001380d58004e01da001380748004e01ca0013830c8004e09de001381a28004e0a020013840e8004e09fe0013824b8004e0c6e001380bd8004e0c1a001383048004e0c06001382fe8004e0bee0013830d8004e09220013830b8004e0a9e001382478004e0f16001383fd8004e0e020013830e8004e09a6001382688004e099e0013826a8004e0fc6001383ee8004e004a0013819d8004e040a00138009800ae02da002b803e800ae0ebe002b832b800ae0be2002b8015800f60e86003d83a2800f6004e003d8318800f606ee003d8025800f60d9e003d8233801ca0057061b0015c1874005707fb0015c1244005700010015c0034005700470015c03a4005701ab0015c01840057078b0015c0394005700770015c0044005706190015c13bc005707dd0015c0094005707e30015c0cec005702050015c004c0057007d0015c06dc005700010015c0d140057036f0015c1e2c005706190015c185c0057004d0015c20f4005700730015c0f140057002b001ec0bbc10b5002781a28009e0aa60027824481da20027061b0009c1864002706170009c0e1c002703bd0009c0f54002700590009c20f4002707cb0009c1124002702ef042d4004600ee001183fd800460c36001182488004600020011800680046008e00118030800460042001180d580046030e001180aa8004601d20011806f800460c3200118277800460a020011824c800460c3e0011830b800460a9e) (ReplayFast.packedGroup 0 0x1380088004e00ee))))
def a20 : List (Nat × Nat) := [(8,0xe2038015209303e815c082018), (9,0xe203e415209303e815c082018), (19,0x6002000d804101f00f007002d0100074034011), (59,0xe202a412609103e815c082018), (65,0xe2038013e09c04981f40c205f02b8104040018)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe7000ac0394002b0619000ac13bc002b0499000ac1e2c002b061d000ac185c002b04dd000ac1364002b00150015c169c0057020b0015c0814005701b70015c0cac005706c90015c1c140057033f0015c00cc005703b30015c0514005702670015c0f14005702ef012e4005600260015830d8005609220015800080056001a001580238005601d200158030800560022001582c08005608fe00158018800560ff6001580108005602aa001580768005601ce00158072800560a020015824c800560c3e0015830b8005609fe0015827e8005609f60015826a80056002a002b8015800de04120037801b800f60ea2003d823d800f6011a003d83bb800f60dc6003d82f9800f60f2a003d82fc800f60c16003d82ff800f60c0e003d8302800f60c02003d822b800f60bf6003d8378800f60bea003d8327800f6027e0774801bc1604006f047f001bc011c006f01b5001bc0554006f00e7001bc0394006f0619001bc13bc006f0499001bc185c006f048f001bc1e2c006f07fb001bc1364006f04d7001bc00cc006f06c9001bc1a4c006f032b001bc07bc006f029f001bc1064006f03cd001bc0dfc006f052b001bc0134006f00370037400ce0a020033830f800ce0ff60033830e800ce0c360033830c800ce0c2e0033827f800ce09fa0033826e800ce09b20033827d800ce09aa0033819f800ce08f600338067800ce01a200338046800ce0112003383bb800ce0dc6003382f9800ce0f2a003382fc800ce0c16003382ff800ce0c0e00338302800ce0c020033822b800ce0bf600338433800ce0de2003382fa800ce04ce003383c4800ce0eea0033812e800ce0c4200338038800ce05de0033806d800ce036206148015c1604005704990015c1864005706170015c153c0057048f0015c1e2c005707fb0015c186c005702150015c0eec005703af0015c0eb4005703310015c17140057004d0015c04fc005700710015c01bc0057029f0015c14ac0057005f0015c0cbc005703b50015c03dc005706930015c0234005700890015c022c0057067900194005600260015830d8005609220015800080056001a001580238005601d200158030800560022001582c08005608fe00158018800560ff6001580108005602aa00158073800560c3200158277800560a020015824c800560c3e0015830b8005609fe0015827e8005609b20015826b8005609f60015826a800560406001580fe800560776001581ba800560ef6001581d78005601060015832a800560a56001582fa800560206001582fd80056076a0015830080056053e001583038005603de00158305800560656001583ca800560d920015804681b8a0027061b0009c1244002700010009c0034002700470009c03a4002700610009c0044002705810009c11fc002700310009c1fec002700210009c066c002701550009c03b4002700e70009c1864002704ef0009c1264002706170009c123c0027078b0009c1c04002705010009c13fc002704fd0009c1364002704d70009c13ec002704d50009c004c002b074d000ac1cdc002b0621000ac0fac002b0777000ac17cc002b05f9000ac17fc002b0605000ac115c002b06f1000ac1e24002b008d000ac064c002b06c9000ac1d44002b00d5000ac0cac002b004d000ac07c4002b0589000ac0f64002b033b000ac010c002b01fd01e04004e0c36001382488004e0002001380068004e008e001380748004e00c2001380088004e0b020013823f8004e0062001383fd8004e0042001380cd8004e01da001380728004e0c32001382778004e0a020013824c8004e0c3e0013830b8004e091e001383c58004e09fe0013827e8004e09f60013826a8004e06a60013824d8004e093e001380b48004e0a8e0013823d8004e011a0013819d8004e0eee001383718004e0be6001383ca8004e0bf2001383058004e0bfe001383038004e0c0a001383008004e08ae001382fd8004e0de2001382fa8004e0f120013832a8004e0c42001383118004e0e7a001383278004e0416001381028004e0ef6001383ba8004e00b200708008c00040023000d0008c011c0023019b0008c0394002306190008c13bc002306170008c123c0023078b0008c1fec0023061b0008c0044002705a70009c06fc00270013000ac0054005703530015c126c0057049d0015c127c005705470015c0cec0057020b0015c08140057003d0015c131c005706950015c0ed4005703cd0015c016400e10015830b80056091e0015800080056001a001580238005603360015803b800560c3200158008800560b4e001580df8005600260015801580056068a001583fd800560c3a0015839b80056002a0041819d8010600fe0072800ac185c002b07fb000ac0004002b000d000ac011c002b019b000ac123c002b0013000ac1cdc002b0077000ac1864002b0011000ac169c002b01bf000ac00ac002b032b000ac0184002b00e9000ac037c002b00e3000ac0d14002b061d000ac186c002b003d000ac01cc002b00150020c012c00830041003ac016400eb032f003ac04dc02b50073826b801ce09b6007381e0801ce09ea00738360801ce0f0e01f88025c0d140097061b0025c1244009706190025c185c0097054f0025c123c0097078b0025c1fec0097061d0025c1404009704d50025c0054009700270025c1a9c009700410025c05b40097009b0025c0cbc009704470025c10440097024b0025c0464009708250025c08640ba9003d830b800f6091e003d8000800f6001a003d8023800f60336003d803b800f60c32003d8008800f60b4e003d80df800f60026003d8015800f60656003d8030800f601da003d8074800f601ca003d8071800f6068a003d830d800f60922003d83c5800f60c3a003d8105800f6040a003d81e0800f60f7e003d81ec800f600b2003d800a800f6009a003d803a800f6107a003d8367800f600e6003d83e4800f60d4e003d8229800f6067e003d8197800f604ce003d816d800f60686023a8015c1fec005706170015c0dfc0057038b0015c04440e6d) (ReplayFast.packedGroup 3 0x8d001bc022c0d05002b82c0800ae0c32002b8277800ae0a02002b824c800ae0c3e002b830e800ae0c2e002b827f800ae09fa002b826c800ae09a2002b826b800ae099e002b827d800ae09aa002b841c800ae03e2002b83f1800ae053e002b8195800ae0382002b8364800ae0e0a002b823d800ae011a002b83bb800ae0dc6002b82f9800ae0f2a002b82fc800ae0c16002b82ff800ae0c0e002b8302800ae0c02002b822b800ae0bf6002b8433800ae0de2002b82fa800ae04ce002b82be800ae0c9e002b83ba800ae027e0032800ac004c002b061b000ac1244002b0001000ac0034002b0047000ac03a4002b0061000ac0044002b0581000ac11fc002b0031000ac1fec002b0021000ac06d4002b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x15801080056036a001580aa8005601da001580738005601ca0015830c8005609de0015824c800560c2e00158247800560f16001583808005609b20015826b8005606660015801580056002a003d819b800f60e86003d83a2800f6006e003d8364800f60ea2003d8349800f60656003d80f7800f60b12003d814f800f60e960418801bc11ec006f) (ReplayFast.packedGroup 1 0x5600260015830d8005609220015800080056001a001580238005601d200158030800560022001582c08005608fe00158018800560ff6))))
def a21 : List (Nat × Nat) := [(8,0x71015209303e815c082018), (9,0x7101f009303e815c082018), (10,0xe2024c0fa05802b8104040018), (21,0x1c40bf04a023c0f9054028013209303501900ae03e01800b4040018), (25,0x7102fc11e07c82e013c09303901a80c805e01f00a404e020), (27,0x72035019006e0290138048014004), (57,0x7c02ec1580a004982400f001c)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x5ff0019c1814006704570019c1bc4006707fb0019c186c006706190019c185c0067062d0019c1e24006700910019c12ec0067040d0019c17ac0067085b0019c0bbc0891002b8008800ae0b02002b8012800ae09f6002b827f800ae09fa002b826a800ae08f6002b83bb800ae0be6002b82fc800ae0bfe002b8302800ae08ae002b8378800ae0c32002b830b800ae01a2002b830e800ae0a9e002b830d800ae0ff6002b834c800ae036a002b8074800ae01c2002b8006800ae0092002b819a800ae0002002b8280800ae0932002b830f800ae0922002b8247800ae0f16002b82aa800ae00aa002b8231800ae0912002b8009800ae0122002b825d800ae002a002b8206800ae10b6002b8177800ae0892002b80ce806ca002b048d000ac1224002b0491000ac032c002b016d02e84004e08f60013819f8004e0cf6001383c48004e0126001383168004e02da05428008c13ec002304ff0008c13f4002304d50008c11ec002307770008c17cc002305f90008c17fc002306050008c115c002306f10008c1864002306170008c03440023033f0008c1fec0023048f0008c00340023061d0008c153c0023061b0008c1a640023019b0008c0174002301b50008c0384002303350008c1404002304990008c187c0023078b0008c1374002304d90008c0ccc0023008d0008c0224002306e30008c1e24002307950008c18840023060b0008c188c002306070008c13c4002306010008c17ec002308670008c17d4002302670008c19540023025d0008c17bc002302ef0008c18540023019d0008c1d64002305e90008c1504002307190008c0144002306450008c0d5c002307750008c1e44002301d50439400360002000d81a2800360a02000d840e8003609fe000d824b800360c6e000d824c800360c3e000d81b7800360c36000d8248800360c32000d830b800360a9e000d8247800360f16000d83fd800360c3a000d826e8003609b2000d826b80036001a0011827780046008e001180728004601ce001180748004601da001180da8004600c200118010800460022001382c08004e08fe001380188004e0026001581b580056007a0015801580056002a003381a9800ce09360033824e800ce02d2003382bb800ce03de0033801980106067e0041823d80106011a004182ac801060656004181348010603fa0041833f80106069a0041804a8010604ba004181ae8010605de004180af8010602ea0041842b8010602da0768801ec1604007b0047001ec039c007b0619001ec13bc007b061d001ec185c007b04ff001ec13f4007b04d9001ec1344007b04d7001ec133c007b04fb001ec1354007b033b001ec20e4007b01f1001ec1f8c007b029f001ec0cac007b01c1001ec1b24007b0705001ec11ec007b008d001ec1ddc007b06e3001ec17cc007b0795001ec17e4007b060b001ec17fc007b0607001ec1814007b0601001ec115c007b05fb001ec219c007b06f1001ec17d4007b0267001ec15f4007b064f001ec01ec0ee9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1380cf8004e013a001380b38004e0352001382e38004e091a001382458004e00ae001380188004e0d36001380528004e08c6001380638004e01260013822f8004e08d606688008c13ec002304ff0008c13f4002304d50008c11ec002307770008c17cc002305f90008c17fc002306050008c115c002306f10008c0cfc002306170008c1fec0023048f0008c00340023061d0008c18640023054f0008c186c002306990008c066c0023005d0008c061c002300010008c1264002305010008c0044002705810009c004c006706230019c1884006707890019c0d6c006700910019c1044006702670019c00ac006704470019c092c00670119011a400ae06ca002b8065800ae02da00408009c1864002700110009c1604002704ed0009c13ec002704ff0009c13f4002704d50009c11ec002707770009c17cc002705f90009c17fc002706050009c115c002706f10009c0cfc0027061d0009c185c0027054f0009c186c002707fb0009c1a64002701b50009c061c002700e90009c03840027000d0009c0124002703350009c0004002705010009c12640027061f0009c12440027048f0009c00940027002b0009c126c002701130009c00cc002700cb0009c05b4002700150009c015c0027032b0009c118c002700410009c1b8c002700130021c1e540087033d0021c182c008706d5031240106096e0041825d80612006704fb0019c13fc006704fd0019c13540067047b0019c1ddc006705f30019c17e40067) (ReplayFast.packedGroup 3 0x43801281042002300010008c185c002307fb0008c123c0023000d0008c1874002306190008c153c0023061b0008c1a640023019b0008c0174002300410008c06ac002300ef0008c03a4002300e10008c01240023078b0008c0ccc002300130008401060c3a0041830c801060c2e004182a7801060c36004183fd801060d32004180d580106068a004181b780106092200418247801060e0200418242801060eba0041839f8010602e200418010801060d36004180ce80106002a00418063801060b020041827680106009e0041801980106004a004180c781042006706190019c111c0067040d0019c1124006702ef042d4004e08f60013819f8004e066a001381a28004e06de001382488004e0956))))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1f80e68007a006b061d001ac1864006b0617001ac153c006b061b001ac1fec006b0699001ac03ac006b00e9001ac0d14006b0491001ac123c006b078b001ac216c006b0043001ac02ec006b009b001ac03ec006b0523001ac14cc006b0031001ac2064006b0707001ac0cb4006b0363001ac11a4006b00350024c060400930183000f4010e0066) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xb80058003e001e001f804b8007e0062001f82e88007e06ba001f80b98007e02be001f80b08007e0cfe001f822e8007e08fa001f81bc8007e07ca001f81d78007e0152) (ReplayFast.packedGroup 0 0x2e0912000b82468002e08e6000b800a8002e006a000b82c08002e018e))))))
def a22 : List (Nat × Nat) := [(5,0x38814109604a01ec0bb056024c10007e03e81e00e4066032010407803b01c00b404c02000e006402a009), (6,0x38809303e815c082018), (8,0x71012607d02b810404e020), (9,0x2f813a096046018008003e81ac08203e01d80e005a027010006402c012), (10,0x14105d82000fa07102080ec05a015), (21,0xb802000fa071033810405a027), (25,0xe203c015209303f01e00e002e), (30,0x7560e203e415009904981a80c804101800b4042018), (32,0xe2024c0fa078032810405a020), (33,0x1c405702a412607e03c01c008202e)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1094 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1094 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1094 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1094 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 1, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1094 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<257) : outRef i%2≠0 → outRef i/2<1094 ∧ newAt (outRef i/2)=i := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<257 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<257 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<257 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<257 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<257 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<257 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<257 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<257 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<257 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<257 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<257 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<257 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<257 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<257 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<257 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<257 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<257 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 6, newAt (1088+i.val)<257 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1094) : newAt i<257 → wantedMask (newAt i)=get4 s23 i := by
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
theorem oldPg0 : ∀ i : Fin 64, outRef (0+i.val)%2=0 → outRef (0+i.val)/2<7056 ∧ wantedMask (0+i.val)=rootMask (outRef (0+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg1 : ∀ i : Fin 64, outRef (64+i.val)%2=0 → outRef (64+i.val)/2<7056 ∧ wantedMask (64+i.val)=rootMask (outRef (64+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg2 : ∀ i : Fin 64, outRef (128+i.val)%2=0 → outRef (128+i.val)/2<7056 ∧ wantedMask (128+i.val)=rootMask (outRef (128+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg3 : ∀ i : Fin 64, outRef (192+i.val)%2=0 → outRef (192+i.val)/2<7056 ∧ wantedMask (192+i.val)=rootMask (outRef (192+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg4 : ∀ i : Fin 1, outRef (256+i.val)%2=0 → outRef (256+i.val)/2<7056 ∧ wantedMask (256+i.val)=rootMask (outRef (256+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldEq (i : Nat) (hi : i<257) : outRef i%2=0 → outRef i/2<7056 ∧ wantedMask i=rootMask (outRef i/2) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.H2 := by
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
