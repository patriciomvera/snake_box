import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2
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
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x2ed412a2eb81282eac457119c75e114446e1da0454118c75a7181c4970b030a1fd1c4808607f608547f2084c7ef70a81b206d4629047c625068430c045011008202050be010b08042000a0c27909e00a102801f907d01f306f01a206e01ac06901a3026c09a025c096040c10203fc0fe else 0x126c49d47752454a883274649bfe4781cc472f1cb17299c9071d1c66713dc323970f4a2858e2f3d25cb02004ccb1fed01672bdca47135c30180463f2ef0638123cd721228e251224d64358dca37235c71718dc4c70bdc707189c4b70b8cc3088ccbe0884cba71bdc617129c2d07001c3) else (if page < 3 then 0x7491cd372ddcac7255c7a71513253d80f653d99cd272d9cab7251c79714dc374b492d34f25d0b7418e4539412aa39492ac3910e534ab4e4f4f00e514aad3db3628d86363d255362525036353d97454c8a3244c883234c8c323cc8e28a0a304a74a324a7dc242469c231e787a31e94498 else 0x65f97165ca99ed6609717671572465ed9ee672998a621d6f862d16fe621186961918605ff9709590158f5635693564d63758d96355a456a15a39642594564458fd63d5671d2974a1d267355cb972b9c9771f1c6e7159c3a4d59359749dcd472e1cad7259c7b71b5c5540bd03740b9039)) else (if page < 6 then (if page < 5 then 0x28d4923201c645179c4a10cb42a20741acd6ed5ace6ed9bb86e9dbef6f4dbed68e9b6d67f19d666559946c858cd6d518d16e8d89e625db446de5b40627173b5cd17376cf9b0e5ce5b526c452845ac5af644218bf67bd85a410103f40f90445fa4f6b3dc8f6a3da4f705c7171a5c99725 else 0x1ce87361cb87191c407071bd46c61adc6a719f458115fc57c15dc569158855b15485321494517141c4f6139443310c042b109c41f10304030fe43e90f2c3bc0eac3860dc43590d04f4e51e5461517144050ed4214fd53eb4f493984d7534a4cf13044b6520f3aa4e573640c922cf8aa2) else (if page < 7 then 0x43950df43650d342e10af4298e103834e08380cdfc3784dd53730dbe3548d4f3528d463500d293480d143424cde3138c4c3124c463104c2d3094c1d3038be42f449e900009e127749d726fc9b326a899a25b495b25248d523488ce23288c422c08a7226c890218885120f081b1d0873f else (if page < 8 then 0x50e54264ef0b7b2de93ab4ea53ac4ea13334c2c5e44be12f64be50172440d78405479231f8f441798b7c1770b7502fcb7102f8b6f17580b017504e713504d307c810403f40a602700937589464513144550c142a502940750093fd49ed27849a923e48ed22d473d1cd47191c146c50ea else 0x635d74d1f49b4f542c7c212515605f150fd4404b8d487107f39b0c14398d9315fb57e464a18b8647d91e6b0d5216df9b7d6fb992d64b192b64a98766e718756e697e05d2db836de1b7469a988f6731a6968c998b68c57c45f8591c645190d64317d45dd95fa55294f84c013b24bfd3b1)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0x1328027009802400605be16d85b216e904b3ab0b693860d5d31593e244609f927e08dc1d293b64eed3a4490402d51754184f591d451554235091a67402da2f3ce148951e1d617581d5f7575d5c756dd5a7565d58755dd567555d547535d4a7519d4174d5d2d74ac1423d3d079406d057 else 0x112476c420c60a3588d660b40784059c16611756230b9c79017b42ba0ba047b758caa317f8144169000603687b918005f52e287d1036400d2e1c0aa2e091fa3594256097400f02d8b5009702570968259096077b23a4d8058995d35749b7f5f31bae12e00152ae0ab52ad0013132c4c9) else (if page < 12 then 0x11887600ac193475941ff3170610447967f52a0c611650c9935b00b91710109528c140588594f3d58e5a124d8e32800e6428605ec1f002c1589c2cb0b78c6d3190b4635840456aa4ebc0b6ce6512340b43d5cc983250754035c4a939cc7d5486d0591f2c464287c607061415a1f1cc97 else (if page < 13 then 0x944b4e3d8cb580618e35325411b114cc9e3d84b5738c0c70083172331a4b55385ce1b40791bb38b8b8300d9055082c11907dc21c407c5dd011845f1ff0d7735b4b5602b079105c010e28d88f2404c2e62d44f42648c7c129e1749396d07a0ae4f8c10e02d962e50801d6023d0b74a3a else 0x6a016765f0950c5fb1b610571aba67a5a8f54296c955ed57a6b616ca65bd6cc58d1a4f692da4d061d31b556d95009a58e46379587557955a556555c63758df693149a5afd67859ed5796c2d4996cd562964dd4a752a59c30b8c1480aed70323dd100238c58a1e210fc1128c9f40a5117))) else (if page < 16 then (if page < 15 then 0x2924260055c44528dc7524060469161cf893e0ce673e08116244421e083910f41f815503480d337609b5467c3eb46c9084416d0560b700052d14b53098418305fc26504f507c41f42b70af02c739d0e6d39b82b50b8814904ec25e0558589055024416702490505561638910c69f99d3 else 0x2d3421a17e8d79247475c35a04652e3018a2e14b86058459b3144e58061103502b40bc2d080ab1d3cf3b08dc1e903d45c507ac59f1695024081199151d970169c9b466358d6b3e280b755890325c5171f43d955f057d6f34435ac658958566e595c4530cf7605d077c166845a059013f) else (if page < 17 then 0x11096c408441b610fc5e10748c6517947311e2822964a4c6e2e381515c2845b43f943164c04a75f0d472281191759f07664b70e3e17099134c198b71d912e2038430f243991664d95774f39a7964bcf3f25c090d64b90fa41dd7e6093c44f378ce403df42a458742100afd14f17a8c62 else (if page < 18 then 0x56417c1d9c7ac0540787053c7ab0549815114845006213f005b46c85b0cea82908ea7646991239d52dd4e988dd1d2d243357cc584a3911a38691d600206651cc04410694f8605349d05c398b606f591506e59215f581a65bc4c7131cd91939d946f10f588a59e4959087c16b5c3c168 else 0x75c816e)))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x2e805b80ad0156004604900910120023c047008d0118022c045008100fe01f803e807c00f601e803c807800ee01d803a807400de01b8036806c00d601a8034806800ce0198032806200be017802e805b00ae0150027004a0084010001f803e007a00f001d0039006e00ea06441c38010001400200020041 else (if page < 2 then 0x9120a6804a829405240a40147028c050c022402a828204fc09e813c027604e409c012e0238046c08d0118022c044c087810801f803ec07d00f901f003dc07b00f501e803cc07900f101e003b807600eb01d403a407400e70079039807280e401c6038407000df01b6035006980d201a2034006180c20178 else 0x520c6818c031606280c381860308060c0c1018102fe05f80be814382f605e80bc817802ee05d00b9817202e202f20b7807f82da05b00b5816a02d005900b18162041f05840b0015f018d0272097c15e02b805600ab8156005b05540aa002882a2035a03040188033012e0a8014f017502e6027c0c1814b)) else (if page < 5 then (if page < 4 then 0x432035401f80af05ce076c20a040804960fb01f103e007bc0f701ed03d807ac0f501e903d0079c0f301e503be07780ee81dc03b607680ec81d803ae07580ea81d403a406f4124c1bb048f06e4018c248836c008a0d681a8034e06980d2824a821506680cf407e833206580ca8194032606480c8018f000f else 0xb2416382c5006d00be00e42c305800afc15f02bc05760adc15b02b505660abc009400e85480a28139027104e009b8136826a04d209a0133826504c4098012f825e04a40944127824b049409241238246048a09081208240047e08f811c0237046208a4114021f043c087410d001081dd0844108020f041c) else (if page < 6 then 0x56122c45508a6091a05840c5889e112c2250448088c11142210441088010fc0e2c43d086e10b420b83fa07e20fbc1f683ec07d60f301d7001381e3023e138439e07380e6c1cd038a071003361ba036406be0d741ad8347068a0d101a1832e05fa0bb417582e505c60b8817082dc05b00b5c16b02cf0598 else 0x17142e185aa0b5216a004345a70b4c16942d185a00b3e16702cd859a0b32165c2cb05950b2616482c8858a0b12161c2c204b7096a12d025984b2096212c025784ae095a129c018400d8944127c246048b01771210240847d000b11d0238046c08d611a8234846508c2002a22f045c08b6090200b445a08b2))) else (if page < 10 then (if page < 8 then 0x1d203a3074400191c6c37e86fc0df61bc036b86d60d241a0434006790cca196c32986480c8c190001fc0d08c5c188030f861e0c3a187030d861a0c32186030b86160c2a185030986120c22182001245fd0bf817ec00dc5fa0bf017dc2fb05ef0bdc17a82f485d70b9c17342e605cb0b9417242e405c70b8c else (if page < 9 then 0x1ea83d487a60f401e683cb87940f2600063c7878e00351e34125c00b800500e63c507890f101e043c0077d0ef80012015c77a0ef2051a3bc07770eec00f6023c0098ee61dc43b8076f0ed41d9c3b307650ec81d8c019c762006500e2013c03480431d743ae075b004d1d643ab80458eaa1d4c3a9074f0e96 else 0x23c447808ef11dc23b447508e411c6238447008df11ba22f845e08b9117022c844f889e113a222043a887410e421944320130909a2108003403b907a011a07348190fda1fa43f407e70fcc1f943f207e30fc41f843f007df0fbc1f743ee07db0fb21f583e607c30f7e1ef83de07b60f6a1ec43d807af0f5c)) else (if page < 12 then (if page < 11 then 0x28b45160a24144628780f5ca1b141c003e5028a0413fe27f84fe09fb13e827cc4f889cf139c27044e009ba136c26d44d0099f133c26744ce0998029125c4056c97012de25844af095d12b200fa4928922123a245c48a8911121e2438486890b121424204830904120223f047d88fa11f223e047b88f411e6 else 0x2d905b18b6216c22d805af8b5e16ba2d705ad8b5a16b22d605aa0b53169c2d345a58b4516882d0c5a10b41167e2cf459e0b0c15bc2a945508a8f151c29d853a8a7414e429bc5368a6c14d629a85338a6614ca29885308a6014be297452d8a5a14a629485268a491488290c5200a3f147c28f451d8a38146e) else (if page < 13 then 0x31f063d0c7918f031d86390c7118d831986328c6318c4317c62d8c5918b0315c62a0c5218a230ec0834c17182c30540494bf817ee2fd85fa0be701592f545ea0bc2174a2e905d18ba217422e805cf8b9e173a2e705cd8b9a17322e605cb8b96172a2e405c78b8e17182e205c30b8517022df85b38b6616ca else 0x385870a8e041bfa37d86fa8de51bc8378c6ed0dd91bb037046d28da41b4636806cf0d921b1836206c18d7e1af235d06b58d6a1ad235a06af8d5e1ab034e068c8d1819fc33c06700cca196832cc6590cb1196032bc6570cad195832ac6550ca91950329c6530ca4193e327864e0c96192a0ae26438c831904)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x3c8078f0f031e043c0077e0ef61dea3ba07608eb81d663aa07538ea61d4a3a8c7510ea11d2c3a547498e911d1a3a2c7450e831cee39d873a8e741ce439c47380e6e1cd6399c7330e601cbe397472c0e56013d39347240e401c7e38f471d8e391c6a38d07198e301c5a38b07158e281c4c389070e8e1a1c32 else (if page < 16 then 0x408080e101a2032025280c100e201a4028804900720083fe87fc8fdc1fa43f447e80fbc1f623ec07d78f9c1f323e607cb8f8b1f143e247c40f861f0a3e107c18f821f023e007be8f7c1ef63de87ba8f631ec43d847aa8f541ea63d1c7a08f401e7e3cec79c81319e6e3cd879a0f2f1e5c3c987928f231e42 else 0x4438886910c22144424882910021fc43f087c90f821ec43cc87910f121e043bc87690e9219c433086310bf217c42f485e10bb213442288449084210441f883e907c20f041dc83b1075035b41c88388040a0b6416082b105320a44144827904e207440d481a1033206440c0816102b205440a481410272048)) else (if page < 19 then (if page < 18 then 0x4b9097192e225c24b8096f12dd25b84b6c96c12d125a04b0896092c025684a8494d129925304a5c94b128e251a4a0c932126324ae490c9211240244e487890d121923e047588ea91d223a246c88d1119f231245488a8114f227e44f489d913a226444b889211232234446488b911622264448014d111221e else 0x51a4a33946028b65164a2c145728a65144a23144328625054a099411281e4fc006fd3ce276e4ed49d31397271e4e349c61387270c4dc49b1936126c04d789ae1355269e4d3899e9332265e4cb8996932c263e4c6c98b9312261c4c20983930625e64bc097792ee25da4bb097592ea25d24ba097392e625ca) else (if page < 20 then 0x5488a8e951c2a365468a8c95182a2e5450a8995122a225434a86150a2a125420a8395062a0a53f8a7b14f429e453c4a7814ef29d25398a7294db299c5324a6314c5298652b4a5514a9294e5294a5214a029365268a4c9493291c0002a44148629085208a40947f022351d8a3a947428e451c4a38146d28d4 else 0x5750ae715cd2b965728ae495c72b8a5710ae195c22b8056f8ac415872b0a5610ac195822b025600abf957e2afa55f0abd957a2af255e0abb95762aea55d0ab995722ae255c0ab7956e2ad855acab515692ad0559cab195622ac200d6aaf955e2aba5570075555b2ab45564aa595492a90551caa3153d2a46))) else (if page < 25 then (if page < 23 then (if page < 22 then 0x5aecb5d16962d165a20b4316842d0659f8b3e802eacf859ecb3d16792cf059dcb3b16752ce859ccb3916702cd459a4b3416672ccc591cb1a16332c6458c4b18162f2c5c58b4b16162b2c5458a4b141625006f5880b0f161d2c38586cb0d16192c2c5854b0a16132c245834b0516092bdc57b4af615eb2baa else 0x5c4cb880017ae1e5c38b86170b2e145c14b8197012e005bfc0164023adf65be4021d6f52de85bccb7896ed2dd6007602d4059adce5b98b7216e12dbe5b78b6e96db2db45b64b6c16d72dac5b48b6896d02d9e5b38b6696cc2d965b28b6496c8004b000eb6380cead8a5b10b61801ead845b04b6016bf2d78) else (if page < 24 then 0x603cc0598042fde5fb8bf617eb2fd45fa0bf397e62fc65f78beb17d52f965f20be197c22f7c5ea4bd417a52f485e80bcb978e2f125e18bc297842f045e04bbf177b2ee85dccbb7176d2ed85dacbb5175e2eba5d6cbad17582eac5d50ba997512e905d14ba0973f2e5a5cb0b9397212e405c7cb8f171d2e28 else 0x62b4c5618ab314a628cc5118a13140627cc49189131206234c46188b3112002209a587f30fc61f4c3e187930f061c4c2f185d30b8616cc2c985830ac6154c2a1849308a610cc1f983e307860dcc1b1835306660c8c17982e305860a8c1418273042607cc0f181d30366068c0c9818302e6058c0a808db020)) else (if page < 27 then (if page < 26 then 0x6678cce999c3322663ccc7198532fe65f0cbd197732ec65d4cba196f32aa6550ca99950329864e8c9c9937326c64c8c98192f325c64a4c93992432446484c90191b32346464c8b991632266448c889910321e6414c7298e431c46384c7018df31bc6374c6d18d931ac6350055d8ca319262dcc5b18b1315e else 0x6998d329a6434c66988d2e9a5634a66944d279a4d3498692cd24810980856920d231a43348268f4d1c1a2e345a68b0d159a263420683cd071a0d34166828d049a08340c6810cfc99f833ee67a8cf499e633ca6790cf199e233c26764cec19d333a4673cce719cb338e670ccdf19bd337866e4cda19a0333e) else (if page < 28 then 0x6e3cdc51b7336e26d88db09b5b36b46d18d9d9b39366a6cccd859b0936106bb0d6c1ad635946b1cd631ac2357a6aecd5d1ab935706adcd5b1aa735486a88d509aa0353c6a70d499a90351e6a38d461a8b35126a1cd421a8335026a00d3f9a7e34f269e0d3b9a7634ea69d0d399a7234e269c0d379a6e34d6 else 0x75aceb41bb437566ea8dd09b97372c)))))
  (v >>> (15*(i%64))) &&& 32767
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x7a8297087c050098400708bc20f155013c143c20d0848210035819a04ec57502405b20898075110808d083820816301d616c40d3083000003f4585169c13a0748234022008916f418205fc0bf058412e00ec1050adc12d06641fc08c4187087462f03002620640227162c23008dc4cf else 0x2940c91c207081c207081c207081c207081c207081c207081c207081c207081c207081c200fe1c207081c207081c207081c207081c2008a1c207081c207081c205a6169470803f07081c207081c207081c2070802087081c20708021c07d1c20708087825f081407616b86b01c20415) else (if page < 3 then 0x1c207081c200a70650084020c7081c207081c207081c207081c2017a1c207080a7832019187081c207081c2070802007081c207081c207081c203941c200971c207081c207081c207081c203fb1c203261c20708057c70818047081c207081c207081c201ba1c207081c207081c20708 else 0x1c207081c207081c207081c207081c207081c207081c2070805807081c2010403e87081c2050a1c207081c2025e1c207081c207081c2070812b87081c207081c207081c207081c2008b1c207081c207081c201e91c20589055c7081c207081c200061c2009805e47081c207080204708)) else (if page < 6 then (if page < 5 then 0x1c207081c207081c207081c207081c207081c2062e1c207080f2426502587081c207081c207081c207081c2070803dc7081c207081c207081c207081c207081c207081c207081c207081c207081c2070813207081c207081c200ff1c200cc1ac47081c2032a1c207081c207081c20708 else 0x1c207081c207081c207081c207081c207081c2070803ec7081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c202a01c202231c2070802c47081c20708) else (if page < 7 then 0x1c207081c207081c207081c207081c207081c207081c207081c207081c2070810607081c207081c207081c207081c207081c207081c207081c200ca1c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c20708 else (if page < 8 then 0x1c207081c207081c207081c207081c207081c207081c207081c207081c207081c207080ae87081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c2070805b870800147081c20708 else 0x1c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c2070802707081c207081c207081c207081c207081c207081c207081c20708)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0x1c207081c207081c207081c207081c207081c207081c207081c2015e1c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c2070808c80cd03680d5036017b05f807f1c207081c20183 else 0x1c207081c207081c207081c203431c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c20708) else (if page < 12 then 0x1c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c20708 else (if page < 13 then 0x1c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c20708 else 0x1c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c20708))) else (if page < 16 then (if page < 15 then 0x1c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c20708 else 0x1c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c20708) else (if page < 17 then 0x1c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c20708 else (if page < 18 then 0x1c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c207081c20708 else 0x1c20708)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0x6701b80bc04fb80bc04e007ce037014809f7014809c00fb80bc0520278202100c80460808403a0118202100e8066100e80640230404201f008c1010807c0330807c0320118403e01d008c201f00e80663e11d8f84663e111be02100f803ef808403e01b8e8466d80ec03600bb603b00f806fb00f806c0176c07601d00df601d00d802fb00f807403719088d900c805401364032017004d701b806402fb806402e007dc03e01900bd1008803c0133c05e01f007cf017803c00f7807c01e0079e02f007802ef00f803c0177807c02200fbc02200f003de011007802fe011007802e8813402200d9a01d0088036d00e804401b6804401a005e804401a005b403a00d005da011006802fa011006802ec812403200984032011004c9014806401324052011004c900c804401348064022009920190048016900c802400b48044012005c804401200592019004801e900c802400f48044012007c8044012007,0xae30ab50a880a5a0a2d0a0009d209a409760949091b08ed08c0089308660850083a082407f607c807b207840756072906fb06ce06a1068b065d062f060105d405a70579054b051d04f004c204950468043b040e03e203b403860359032c030002d302a6027a024c021f01f101c301950168013a010d00e000b400860059002c0000) else (0x38814409a011e205102780478814409e049e20510278137f81bc0be04fbe051027803ef814409e047a58427481640a2049a084ee82137a084be8212da084a68211fa0847682119a08446800c0040010407c03c01c00c3f80fc076037fc07603700ffe03b01b80be080fc0760379d84beec0f603b00ddd81ec07602bbb01d80ac0377607b01e80ee6e12f9b84b66e1199b84466c07601f00e006e032013005adc0ee03700bdb81dc06e027b701b809c02fc4082031008f102080c405bc406202f008f102080c405f0406202f008f101880bc05b0406202f016cbc25b2f094cbc23f2f08ecbc2332f088cb423f2d08ecb42332d088eb01d80bc057d80bc05600bd603b01680afb01680ac017d80bc05a02b94847e5211d94846652111d20290128027480a404e009,0x936090808da08ac087e0850082207f407de07b0079a0784076e07580742072c0716070006ea06860658062b05fe05d005ba058b055c052d04fe04e804d204bc04a60442041303e403b503870359032b02fd02cf02a10273025d02470231021b020501ef01d901c301ad01970169013c010e00e100b4009e00880072005c002e0000)) else (if page < 3 then (0xbc85c6f2141bc84bef212dbc84a6f211fbc8467c81d40d2059fe07702b80dff81dc0ce037fe07903b80dee2141b884bee212db884a6e211fb88466e2111e206d0348147881bc0d2051e206f03681a6de159b78547f81bc09e02ffe06f03380bff81bc0ce04ffe06f03580bff81bc0d604fe206f02780bff81c40de02ffe071037813f881bc0ce02ffe071037819f881bc0d602fe206f035813ff81c40de06bfa06d03280b7881b409a02dfa07103680b7e81c40da04de206d03280b7881b40ca04de206d03580b7e81c40da06bb4857f881a4092029f207103480a748194092029f206903280a7881a40ca029f206903380a7881a40ce029fe05f027807ff817c0ae01ffe05f02b813ff817c0b601ffe05f02d813eba10ffa05d0268076b210ff20590248067c81640aa019f205902b806788144092011,0x9b809a2098c09760960094a0934091e08f008c2089408660850083a0824080e07f807e207cc079e07700742072c071606e806ba068c065e0630060205d405a60578054a051c04ee04c0049204640436040803da03ac037e0350033a030c02de02b002820254022601f801ca019c016e0140011200fc00ce00b8008a005c002e0000) else (0x7882c415a0a9b105682a4123e20b10578247c41820b1057f882c415e0a9b105782a4123e20b105782b6c415e0ad048d882bc15a0a9f107782c415fe20ed05882b7c41d20b1054f0830414209de10508274123c20c1050827f8414209f048f0828413e09ddb05d827c137b60bb04e826eec13e09d04deb82dc13e097e10688284123620a104882374412208d044d0824411a089d1058824411fa209104782274412208f046d8824411e08da1048823c11b620af048823f3c15e09f047e7827c12208fb1056824411b9a0ad04e82373415a091046e6827412208dad04e824411b620a90488226fe17dbf85e6fe171bf8506fe12fbf84b6fe129bf847efe11dbf8466fe111fe077037817ff81ec0ee05fbe85e6fa141be84befa12dbe84a6fa11fbe8476fa119fe07b02d80eff81ec0d603bfa07b02d80eff81f40f603b,0x9df09b009810952092308f408c5089608670838080907da07ab077c074d071e06ef06c0069106620633060405d505a605770548051904ea04bb048c045d042e03ff03d003a103720343031402e502b602a0028a0274025e02480232021c020601f001da01c4019601680152013c0126011000fa00e400ce00b8008a005c002e0000))) else (if page < 6 then (if page < 5 then (0x9f00fce80766c0372e0179500ac880463c01f1a00d89004c041f20e1060c041f20f1070c041fa0e1060c041fa0f1070c041fa0f9070fe83ec1ea0dd8083f41f60f58083e41ee0e98083e41ee0f5f907b835c16fe20ef0768347c41de0cf057f883b419a0adf90748324153e20e906482a7e41e20e9064f0837c19e09fe106f835c19fc20df06d827e020fd0708377f41c20dd04ef0837419a09dfd070837419bfa0e106e8357841ba0d5066f083741b609df10708344123c20d10648247841a20cd048f883841a20cde10688334193c20d10678247c41c20d1067f0834419e0c9ee06f034019e0ca047013b7c19e0c7047eb833c1920c780030417c0bc05c02800817e0bb05b827efc1760b7057fd02f81780bb05902a8135f60bb04d80eefc17609b01dde82ec13603bbf05e82ec077ec0be05c02dc1640a604b7b82dc12e037f705f82dc06f7e0b704b80dee416e09701bdf82e416e037f105882a4123820b10548247c41620ad048e082c415a091,0xb7c0b670b520b3d0b280b130afe0ae90ad40abf0a8f0a5f0a2f09ff09cf09a009700940091008e108b208830854082507f607c707980769073a070a06db06ac067d064e061f05f005c1059205630534050504d604a70478042203f303c4036d033e030f02b9028a025b022c01fd01a701780149011a00eb00bc008d005e002f0000) else (0x3e014609803c00628c13007300c78028c13007000c67028c13004e00c66028c13004c00c64028c13004800c60028c13004000c57028c13002e00c56028c13002c00c54028c13002800c51827813001e00c7f028c0fc013fc05181f0027f00a303c004fc0146070009e7028c09c013cc0518130027900a3024004f00146040009d7028c05c013ac05180b0027500a3014004e8c13c01e009d18270038013a304c0060027fc0a304801f8021f80a304801f0021f00a304801e0021460900398043c01460900380043381460900270043301460900260043201460900240043001460900200042b81460900170042b01460900160042a014609001400428c13c09000f00428c13809000e00428c13009000c00428c1200130086782ec16e04f01d80dff40fbf607bf903cfb81dfd40ebe2071ef037f681b7a40d3c2061df02fee81776c0b7aa055d1028e5812ec40635e02fad016d480a68c04742021,0xad60a9a0a6b0a2f09f309b7097b093f090308c7088b084f082007f107c2079307640735070606d706a80679064a061b05ec05bd05810545050904da049e0462042603ea03ae0372033602fa02be02820246021701ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000)) else (if page < 7 then (0x3f01800a303e0103e01800a303c01030014607302078030014607002067030014604e02066030014604c0206403001460480207f02b814607e0177e02b814607c0177c02b814607801757028c0e602ef0057028c0e002ece057028c09c02ecc057028c09802ec8057028c09002ec0057028c08002efe056028c0fc02cfc056028c0f802cf8056028c0f002cac05181cc059e00ac05181c00599c0ac0518138059980ac0518130059900ac0518120059800ac05181000595c0ac05180b8059fc0a805181f8051f80a805181f0051f00a805181e0051500a303980a3c01500a303800a3381500a302700a3301500a302600a3201500a302400a3001500a302000a2b81500a301700a2b01500a301600a3f814609e03f007bf014609e03e007be014609e03c007a8c13c07300f78028c13c07000f67028c13c04e00f66028c13c04c00f64028c13c04800f60028c13c04000f57028c13c02e00f56028c13c02c00f54028c13c02800f7f028c13807e00e7e028c13807c00e7c028c13807800e5182700e601cf005182700e001cce051827009c01ccc051827009801cc8051827009001cc0051827008001cae051827005c01cac051827005801ca8051827005001ca304f027003c01cfe05182600fc018fc05182600f8018,0xeb20e760e3a0e0b0dcf0d930d570d1b0cdf0ca30c670c380bfc0bc00b840b480b0c0ad00a940a580a2909ed09b10975093908fd08c108850849080d07de07a20766072a06ee06b20676063a05fe05c205860557051b04df04a30467042b03ef03b30377033b02ff02c302940258021c01e001a40168012c00f000b40078003c0000) else (if page < 8 then (0x3e81e40ebdc0e7bc0d2067da065012e90328097a81a40cbb40d2065d6065ce065be05d02ddf02c815ee815402bd40b2055ba05902adb02afd01e80efd01d8077d01d80b6080f4077c80dc033c80dc05304072037ea015ea0259402b9405a025b404a005ca029012d2025002da029012d500c80572015002f4032015d804ee013a804fc01a00b9c012007f004801e50068016500480174012005d846affe07e028c0fc07cfe07c028c0fc078fc07c028c0f8078fe05181f80e7f00a303c01cff81e00a303f01c3f01e00a303e01c3e01e00a303c01c3c01460730387f033814607e0277e033814607c0277803381460700277f033014607e0267e033014607c0267803301460700267f032014607e0247e032014607c02464028c0e6048f0064028c0e0048ce064028c09c048fe060028c0fc040,0x99a0979096509440923090208e108c008ac0898087708560835081407f307df07be079e077e075d073d071d06fc06e806d406c106a00680065f063f061f05fe05df05c005ae059c058a056c054c052e050e04ee04d004b8047c0440040403d503a6036a032e02f202c30287024b020f01d30197015b011f00e300b40078003c0000) else (0xfe07e03c01c20de06e03401800a0fd07903841ba0d60494e80f403e01e00ec05401afe07803bc1d40e606767027812008f045021a3c05902b80f804001f00d6002000e206c034013408203e01e00e0023c20cd0580274122088f406082ec16e0a404a4001c20c105f02ec17009d0204001c20c105f02f017009f0204b80dc03e01800bc054026f807803a81900c005d02d0132fc08003f81e80ec05e01f5c010007103601a00a0030b401c00d206603201200517004001c40dc06c0278134061d00e2e0a3d60518278130097de05f028013e09a04b7e03e01ea0d4051f0837c1a80a304fea83141780b8051ef835c17c0b805b828f841bc0dc06c0340183cc0d6067031c10dfa0f506afc83d41abfa0f907af9828fac147ce0a3e5051ef836c137f60df06dee836c137f60dd06dee835412be40da06b0350125b60d7db06aeb8357f417a0bbbd05d8276f41760adc105e82efe41720b7b905b82a7041720b7f405e02e01640a404a7a8256cc147560a3a7051d2828f5413a095a3049d1822e8c10f46085fa07502afd03a8197c81d40abe40ea065,0xca40c340beb0b940b4b0b020aab0a2109d8098f092b08c70870080e07b70760070906a50680064405fb05bf0583054704fe04b5047904570435041303fe03e903d403bf039d037b03590337031502d902c402af029a027802560234021201f001ce01ac0163014e01390124010f00fa00d800c300ae009900840063004200210000))))) else (if page < 14 then (if page < 11 then (if page < 10 then (0x5740e405a02b015002569011004801400600257c044012005001800959011004801400600243c04401200500180097903a00f007003201200525a07401e00e006402400a4640e803c01c00c8048014a081d00780380190090029e70e8c17c0bc01f00f3a21bb82e016403801969c32505200931b17e415c02ebf45d105600b2fd174415002898049707601b32f18d4180040ba45a904f007ae8169c13c01eb5057f04e0072d415fc130018e8071507503980d4066e58717073019b8b1bb41c8064d606870660132c0024811408604200480140060024c108003e810007aeac74107801c3ab1cb41d406ad1065d0640123b583e00f1da8e820f203975707901cb880bae200eb880b6e200dbb583f80fddac1f807cd60689d5c687d1065fd0c65dcbc637cb8635c6c5fbc685f9bf45d3bf05d1ba05a9b50581b4c57f92c45b8b44338643f7fd879fbb0d3f2417edf82d5b501180880060022fc08003f81f40dc05e01d80defc08003f81e80ec04f01f5f810007f03e81b80bc03e01ddf00fe07d03d01e40b803c,0xc2f0be50b9b0b510b070abd0a660a0f09b80961091608cb089a08680836080407d207a0076e073c070a06d8068c065a062805f605830544051204e004ae048904570432041c040603f003da03b5039003780360034803300318030002e802d002b802a002880270025802400228021001f901e201cb01b40176011200bb00570000) else (0x94046015009801c00c0052026010006402c011e204d80fe067017807c0337e04001fc0e606e01f71026c07f03380f807002f00b71010007f03e81c407c03001780b65807103280ec05e02d9702b80dc03701800bc05201f0075f41f00a804001e40e806801e00c806002901200678817d05401a00700300148080032008e2047c15006801c00c005202000c8023e010007d03c81c40d804901c00c0032011d506682f014009d0465d82b810007d03a01c40dc06c03400f8076030017803a000fa07903881b80a00490180066300f907b03a017009803c01d407002000c805a320bb05702780dc03e01d80c005e02000f805801d5c08003e81d00e206b01f00ec06002f0075402000e206e02480c0052026008eec357f803901a80d20660320120050022a803b01a007c03701900c0052026012005aa012003801800b4052026010007402200e0044e02000fa07402d80ec04001d00a4c0160088024010006802800c004e406a03300b404a022009002800dc4057027810007f02780ec05e02000f806a000fe07a03b01b807c03801b80c804c016fe06e01d80e006e03001780a804c02000f807402d7809403e015008003c81d80e203801800a404d0007f03d01d80dc03e01e00ec05401ae406a03300a404a022009002800dc80e206a03480a40440120050018009f00a804001e40ec06501c00c0052026a804800e0060029013008003a0110070016a010007d03d01c40ca03c01c00c0052026a501a80b404e026012ef812c04001f40f407101e00ec05e02dac03d00f807603001680a804001d00d0032fe0ac01e00c005a02a010007403400c9602b00e4071035019807803001680a804401200500180095803c01800b405402000e806800bf00ac04001e40ec07103280f007003001680a80497905600f006002d015008003a01a0065602700ea03c01800b405402000e80680192f05600f006002d015008003a01a0064b02380ac01e00c005a02a010007403400c8f82b013803c01800b405402000e80680194107c02dc13008003c81a00b003801b80800333a03f81f407c03c01d80bc05a01f00edc01e008003e81c40d005002080b7f419a0ad0518233a81b40ce065822ba81b40cc065822bf81f00f7073035b7414609b04c0257f01f60ef06ff203501980c805a02b0150044012e406a033019004401200500180096903901a80cc0640115640e406a03301900455103901a80cc0640117202d01580a8022009002800c004af81c80b405602a004ab207202d01580a8012,0x1cb41c1c1bc51b7b1b171aa61a5c19eb194618c8184a17c0177716c6165615be1519148f141f14071398130e1277120711981129109e10140f710ed90e5c0ded0d710cf40c6a0be00b960b180a8e0a10095108e1083d07bf073506b7062c05a10509048b041a03de03a20366032a02ee02bf025001e10197014d01030094004a0000)) else (if page < 12 then (0xac03d00f807603001680a804001f00e8047000e804101f00f0070032018009003a019e204d01e00c005e02d015008002200ef107402dc15e0a9052702358f1023c03e010007c03200e005cb80dc03e01b80c005e02a014f102fc13607f02000fe07a033810402dc40bf03f80fe07d02c815c083dc0be05782a814c08ecc04e024011a08a0427d03881a007603801b80bc05a0298c02600b005701c00dc04001900a5f025808003e81e80e204101e00b4055c40a082000fa06c03280f006002da082700fa03c01c00c806002d010007400b4103e819407803801900b40292e01f00dc06002f015003800fa00cc050027012208e0450220109c402781040600200088030011b80bc050027413408ccf05f02c015e0aa0535f81fc07f03c81c40dc05e01f00dfc018008003881b80d805002080f80780380185001800bb040010407c03b01c0047c41c20de06e03601417e08f03f81760b704001fc0e204f01d80dc04001fb802000fe071036013c09a030bf03f810007f03d015c07c03700fdf023009804001f40f405501e00e004001900b4001fc0f405701f00dc04001f00d47813c05e02080dc04001f00c803af01600ad05502901191e04f017807c03b010007c03a00eae05401a007c03b01c00dc06002f01680a401d760a804001fc0f207101d80dc05e029b883401580a8050024411c06c03400f007003001680a6520ac03580f807803001780b40540260124001e40e206e03280ec06002f016f2035019006e02f013808802400a0027101820bfe200ceb810007103701b00a003e01800bc04c00eb802000e206e03401340617004001c40d006502680c00235009801c00c0052026010006402c005bf02000fe07a038819c07c037be04b010007d03d01c407803001680aa5807103280f006002d01571023c05e020807c034019e405a02b0088032015009002800dc80c005d02d01580a804c00e004ae008003a81c40dc0650185b82000fe06e03580f807803b01b80c005e01aae01f00c005d02d01500997c04001f40f407103280f2dc10007f03d01b807c03c01d80dc06002f015006b880ae04e00c005e02d00f80740237e04001fc0fa06e02f00ec03f0007f03d01b80ce03e01b80c80520168c82a010007d03d01b007803801800a404c008bf826010007d03d01b0078038010006402c008f406c01f00ec06002d01500900357f04001f40f406c01e00c005a02a,0x1b6c1ae21a5819dc1993197b191718b3183517d11788173f16d0165f15e1157014e51481141d13ad1349130012b7124611af113e10f510500fec0f7b0ee30e730e020db90d480cb10c340b820af70a870a0b09e809d2094808f1088d081007ac072e06d70680061105a2054b04b4045d0406036202f1028d0210017800e000710000) else (if page < 13 then (0x47007601f00e80640195008003e81e40ce03701800a40497804001e40e807103380de000fa07403580ec06002d0125402000f207603a01a007003001480980117e07f02000fe07d03b01ac07c03b017cb015807d03280f006002d0154b807c03701800bc054011003f1015c07601800bc05202000f80640232e05701c40ce03e01b80c005e02abc02000f2071033816006f2907f02000fe07603580f80760300168092fc0fe04001fc0f406701f00dc05f7809402dc10007903280e006e030014cb815c03e01d80c005e026008802f880f106782bc154091e204b80e206b01f00c005e0299601c40d603c01d80c005a024f107702f81760af056829805dfc0b704001fc0d604101f00ec06e030017df81fc08003f81d80dc06b01f00eed007803801a40cc0640245f810007f03e819c07c03b01b80bef812805402000fa07a03280f0070030014809a50072035019006e03001680a402400a0040012f808003e81cc0b803c9600f0076030016809002200b8f00f806e02000f80680220078f027807c02000f805801a00b9d04b00f403e01e00ec06002d012002efc0fe04001fc0fa07603700f80774105d82000fa07102080ec05a015e406a03200dc052027009002800980080036010407c03c01c00b404001d00d0046f812c05d82000fa07101e00ec06002d00ddf010007d03c81ac07803b016f1028208003e8194078030016cb00fa06b01e00ec06002d0124a015003801800a404c011002de010007d03c815c07003700cde02300f805b82000f205801c00dc04001900460026008203e01c00c004001d00c803c00f800ac03e813408203b01c00bc05a0240105f02380fc05d827010007d02e00f00760250100076f80fc04001fc0fa07403600f00774107f02ec16e0ae04001fc0dc03e01d80dc06002f0074b009a03c01800b4054024bc02000fe07903a01a0070037fd07d03e41c20d605d828e3c09e03f815c07c037010007c0350007083781b00d006002781300900107903841be0d4067824bf818008003f81d80dc05e02080f80780380184001fc0f407103701b00d005e02800fab813c06e02f00f806002f013008003e0160075e010007d03c81d80d0038e1067827412208e0460220021800ae04001b808203e01e00e006002f013003bc419e0be05782a814c09fbf04001fc0fd07c83701b00bb05c02000fe05e01f47013805c02080ec04001f00e80670012005002080f807803801480800320110064b807c03701800bc0540290077102000f106802b015004101780b4052020,0x1ce31c991c291bd21b6f1ae51a671a03199f192118b0185917ce175d16df166e162415c0155c14f9146f13fe13a71336129e120611bc115810f4109010120fa10f300ec10e2a0d9f0d3b0cd70c730c0f0bab0b130a8909ff095a08e9083707e0077c072606b5063705ee055704da044303ec038902f2029c01f7018600ef008b0000) else (0x4001fa0fa07a0370177c20be04f826812c08edc05e028013a09a04a6702b812008f045021bd81bc0d806b831812d0007083781b80d80684600b002000c80580110107f03f01f00f00607f03c01de0ea07302ba000fd07a03b01b80bcae04f024011e08a0437802c415c0ac0540243a01700a90530290111d00b00548298148088ec06e034019a0ca0627803001620ac0540243c01800b105702b0151e00c005882b8158090ec06e034019a0ca0464001f20f607a0360171f20f607a03a01b00b88003e41ec0e806c02e25006801800a404c008bc02000f20760340163401600910470230111dc0be05802bc1540a69601b006002d0150032000e106f03701b00a08003841b80d80680283a01b00d00648318111a00b0050024411c088d0050024411c08c04458028012208e0460223401600a00488230111c20de06e03601a00a08003841bc0d80680282000f907a03a01b00b8c804c024011208604260028413c09c04c02437817c0a004f825811dbc0be050027c13408eb805802a414c0a40447c03c01d20e60720322a01300900448218109f80f007683a81c80ccec05e02b41540a40467602f01600ad0550292b01380900468228109980ac0480234114084fc07803b41d40e40567c02dc15c0ac04001e40e206c03280f807803b01b80c005e02d007440120050016808002200e00447813c05e01d808003e0160074001e20e106e0360140091bf82ec13808003e815407602000efc83841820be05e02e013e0408003e81e80aa03b010007c03b3807f03e816c07c03b010007c03a01600a7e02000fa07a03601540780380190090033f20e106082f81760b804e81023e0b704c02000fe07a02f00f806e0300148080032016008ff02000fe07a03380f806e03001780aaf80fc04001fc0fa07a03a0134077c40708304160040,0x14df1495144c140313ba1371132712dd1293124a120011b7116e112510dc1093104a10010fb80f6f0f250edc0e920e480dfe0db50d6c0d220cd80c8e0c450bfc0bb30b6a0b210ad80a8e0a4409fb09b20969092008d7088e084507fc07b3076a072106d8068f05b7055304ef0498042703c4036102d7024d01ea012b00ae003d0000)))) else (if page < 16 then (if page < 15 then (0x10007f03d01b80bc04101f00f007003001056020008203b01c00c005e02d01200800198009802080f806002000e806402c0088002080f80780380168074034014008e001b008203b01c00bc05a0240104780bc03e01b808003e01a00cdf80fe076037016c09e03e01dcb008202d015009003a0118c012407002000c80580297804001e40ec07103280e2f008003c81d00be05701c5c010007103601a009e030bc02000f207602e81540711801b8080032014008801ef808003e81d00b603b00ecb80dc03e01800bc04c00b8e017007802000e8050017c20c105f02e015e0ad0205f80fe07a03b01c40bc03e8c016007001900b00500110e027007802000f005001a1c04e017004001e00a0035b80e006f035019809c02eaf01800be05a02b013803d5003801800a204e0260122a006002881380980480085600f006002c81580a8048bf02000fe07a03b01b807d7c04001f40f407403600f2f808003e81e80e805c01e4b80dc03e01800bc04c00e84012005001800480180092803400e006002901300925806c01e00c005a02a0124b007803001680a804800c9401a007003001480900112801c00c005202601200225806c01e00c005a0240064400a00300088038018008bf02000fe076037017807d7e04001fc0f406e02f00fa3c05e01f007c0340160074780bc03e010007c02c00e8f017807c02000f806801d7004001c40dc06c03400c2e008003881b80d00500185c010007103701b00a00308f00f804001f00d005801d2e03700f806002f015003a20050018008002200e00444006002000880380180088e017007802000e80680191802c00e004001900a00223005801c008003201600a46007002000c80580280088e00f004001d00d00500191c02e00f004001d00d00523805c01e008003a0140064400a00300100044018008b705782a41480910444001f60e106d8360141c20c105f02b41520408003f41e80ec06e02ee000fd07a037019a0ad,0x166115d7154d14d0145313e3137f131b12c4126d121611bf1168111110ba1063100c0fb50f5f0f080eb10e5a0e030dac0d550cfe0ca70c500bf90ba20b4b0af40a9d0a4609ef0998094108ea0893083c07e5078e073706e00689063205db0584052d04d6047f042803d1037a032302cc0275021e01c70170012700dd0094004a0000) else (0x128038819c06e03001480928203b01800b404001d005c780fe05b01d808003e016be02000fa07a03280f005b7c07e02000fa07a02a80763009802c00dc03e01d00cf1025c07103380f805e02de202b805e02d00f80740232e02780f806002f015009a5003701800bc05a0290044a00d006501c00c00520269401c40ca03801800a404d1802c00dc04001f00c80223804d01e008003a01a00a7c83241520a6052022005140060020008203b01b80c25003701800b40520260045f010007d03a01c40d603b9600f006002d015004400b2c01e00c005a02a00e80165004901c00c005202601247007802000e80680220058e02700b804100e80680337803f81f40f204901c00de20049018008002200e0064bc09402a00d003801800b97811804c016007002000f1903a01700b005502200528204a015006801c00c005c700b803b010007c03a0148e01f40b603b01000740297e03f81f40ec05e02080ee38025010007401e00b8003e41e80d806482a7f41f40f107083340f9e20be057828c13e091fd07a03c41c20cd05dfe83c41dc0e807083378810006082f01700a0e201fc0fa07101780b6f008003c81cc0d00388e00b404001d00d0016e015a0a905302441117c03f81f40e206501de682f015a0aa0548247c419a0bc05682a8123c4080030417009102078833415a0910470222300580208074032008e106682f013a09a048f083041760af0548103f41f20e806c0307b01780ad0518233f41aa0a004e826bf81f80fb075036b6813c09c04d822b5013809804a8212820fe07e03e00fe07d03d01e40ec07101f00f00718009804001e40d005802080f807803801000640117808c02dc13008003c81a00b003801b80800330007f02e0104070037018008003a01a00a6002a008203e01e00c005202601200640232808c02dc15006801b80c005202000c8023000a004101f00f00700300100044018008,0x15c5156e151714c01469141213bb1364130d12b6125f120811b1115a110310ad10560fff0fa80f510efa0ea30e4c0df50d9e0d470cf00c990c420beb0b940b3d0ae60a9c0a520a0909c00977092e08e4089a0850080607bd0773072a06e10697064e060405bb0572053604fa04be04820446040a036502c10229019f0115008a0000)) else (if page < 17 then (0x3a007102220ae05181c406002f0168048023f20b805802a414609804871006002f014808003e019005f1027412e08e03f814609f03f00f807803001780a4040019004d800e204b825011805702a014609801f00c005e0290100064024011e205041fc0f905c02bc1520a304001f80e204100ad800e204a02300a805180c005202000c805002401100574038a871025812805181c407803001680a78817c07f03e41700a304001f80e206b00af101720ae051826010007f03880628206502c80f007003201800a404c0199d01ac0b603e01e00ec017c406c828fab1bb43880fe05182000fe07d03d010405e029e205f825c0fe04001fc0ce03e01800bc04dc407c02000f20580208064022008e805c02a4146091e204a023005802080a4032011e204001c20c104e810357828c0e7c0c147bb038814105181fc0b004100f8064025fa0f905d82e0146094e820fc05181f38817e08f02000fe057010007ff41e20bc05802b4147c405802bc14608e8c01600aa037010007c033c08d5e05a02b0153880fc07c83001600a905181fc08002feac6ed0e2046414607d03880f007002d0148053e41e20b805802a4147c08d860d502d015bf41b60be05d828c13fc4054828c13008003c816008201d00cf02357835c0b40548e03f41800a302000f004001d00d005000df00ce057028c0f001f007f1025c11e07e033815c0a304f01f00dc0410180077f01e00bb05802b4147f80f007503901780b005682a8149f00c805c02a4146088bf00b805182200f2071034c001fa0f4070836c177d00dda0a3e2c17807202000f206802d0160070037e203e01500a304f02000fe071017807b880fe05702b014609e04801f806002f00ed7e051ef037019c0c105f02f01700ae051827c13a09a02075638b85f81d40e604001fc0ec05e02780fb880f606082e01460968e00f004001d00d0064019c4060010407c03000f8074032011d600ce057013805d7004001fc0e206c034010405f7804001e40ec05502280e23c03e01b807c034019008803b8417809d04d02501191c02680f007602000e8064017c408f010404001f00d006401dc406081063009802c010403a01900b4a015006801b80bc05a029,0x191a188d183717d31707162c158714d3144613bb134a12cc1275125211b8112d10bc1080101c0fd20fad0f950f150ecc0e9a0e360ded0db00d590d1a0c9c0c020bb90b7a0b310ab30a7409e9099308ee08a5083507ec07930749072406a40626059b058304df0452040803b103400301029d024601e20199013500d100ae00570000) else (if page < 18 then (0x3880f8051827010007f03880c005a029010006402c008e203f81f00f0070830415e0a304001fc05801900471023c07f02d808003e019e203f81f20f006082bc1460980400067880f0051827813807001680800320110047102520fc051827010007f03a01c405a02400cf101580a304f027007c02c0100064022008e203f81e00e106082b01500a3048022010007e00cf102300fe07c83841820a303f0064022008e203f81c00a304c75638b87101fc0ae056028c10007f03b01c406002f0168074032011e202000fe07603701b006002d015008003a019008f101fa0f906b03041700a304001c40dc0300148098011d58e2e0a303f81c40dfc405401fc0fa07103280c005202000c8023880fe078028c1300410188063c41700b0054828c130090e203f81f00f006002e0146031e205f02380fc06602b814609c04001b007802e01078030015c0a805180c7880fe07802c015e0a3f807802e01600a9051eae0b803381900ae04001c40d0030dd805a02b01538a03900c960413801cb0209800c6ae0660132fc02b00597e0150028d5c0ce02765c06001031a02b805da1819004892048022810c084009004001400600257f04e0260038018e203f81820a8051826012208003f81e40e2018b0017f054028c0dc03e01c00c005e02901300480237e01e20b8054828c032011004f101f808003f81f40f206c02c00e2c0044014605001800bc05a0200090044011f00be057828c0fe07803881bc03dfa0cd056828c123f20d705f02e016e0a304fdf8054028c120019004c041e20be05d82bc15a0a3c80518240052019004f102000f907403681700a38003f41e80ec06b02f01760a304ae8607c82a41460190088027f81f60bc056828c14009d04d0247880fc05702b014607f03e01c4070030014f560e203f81800af051824410007f03d01c40bc04001800a7f81e00be05802bc1478d03880ae05602000fe07d03880c3b59d043880f906a03041700a304c01f2c0028c120010e203f41f20f7074835014609de203e41bc0d405f02e014609f04b023ad4871015e0a304880b003d2e03f81c407c03701800bc05200be204a023005801800a40400190047f03c01820be05b82bc146091e203e015008003c81a00b00300148080032008,0x19b61904185f1808178a16ff166715dc153714ac146f139412ef123d11f11166110210ac10480fa30f5a0f100ec70e540e220dfd0dd80db30d8e0d690d440d1f0cfa0cd50cb00c330bf40b5c0ab50a4f09de095108e108a5084f080307ac0763070c069b064205d205470486043d03ca034a031802b4023601dd016c00fb00980000) else (0x3f01f00a8051827810007f03880f007603201800b405202400f0067880fe07c03c01c20c1057828c10007f0148080032008,0x18a00b20000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1154 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<7538 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank) i else 0x1100000000000000000001084000000180020000000000001805221042000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<7539 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<7539 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<7539 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<7539 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<7539 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<7539 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<7539 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<7539 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<7539 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<7539 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<7539 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<7539 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<7539 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<7539 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<7539 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<7539 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<7539 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<7539 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 2, refAt (1152+i.val)<7539 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1154) : refAt i<7539 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<7539, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1154) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<7539, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1154
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x489817e81226097e048984028122611da04898340812260516048982d78122609720489820f81226097a048982128122608860489822081226087e0489820c81226082e0489820681226034a048980bb812260cd204898310812260c22048983b681226098e04898151812260602048982688122609a604898134812260b46048982368122608d604898414812260552048983c88087202af044500abc021402af02fd00abc207c02af04d700abc127402af049f00abc128c02af04a700abc12ac02af04af00abc156c02af082700abc130402af03ab00abc12ec02af04b900abc107c02af05af00abc201402af08ed00abc1d7402af02ef00abc0f7402af04b700abc0c0c02af00d900abc220c02af02b100abc12f402af079b00abc0bb402af08cb00abc0b3c02af068100abc0a2c02af042500abc215c02af040f00abc103402af040b00abc102402af068900abc1a4402af08b900abc0bac02af002700abc013402af006700abc055c091300030244c002c091304cd0244c023c091305ff0244c14cc091305230244c0604091301870244c213c0913083f04484055e103e015780428055e09720157820f8055e11da0157825e8055e100a015782d78055e0d120157845c8055e1106015781588055e084a015783488055e05d6015780338055e0976015780268055e0eba015781778055e004e015782048055e081a015783508055e04da0157826b8055e093a0157824f8055e0946015782538055e0956015782578055e0f36015781768055e078a015781ee8055e096e015781eb8055e06060157806c8055e05f6015782058055e0d52015783408055e0516015782d68055e10ae015782218055e087e0157820c8055e0826015782448055e0916015782468055e09d2015782478055e09d6015782768055e0922015782498055e092a0157824b8055e0112015781808055e0d3a015780c08055e0266015783478055e0b86015782708055e108e015782658055e052607928044c12dc011303d70044c12e40113041f0044c219c011304bd0044c214c011307990044c09dc0113029b0044c1c4401130089039c402160972008582d7802161106008582048021608160085825e8021611da00858402802160f360085835480216083e008583ae80216084a0085825d80216096e0085842b802160bee0085825880216095a0085825480216094a0085840f8021609320085822280216081e008582068021607b2008584788021601b20085847c80216010a015784538055e0946015782538055e0956015782578055e0ab60157842c8055e104e0157825f8055e0982015782648055e0986015780b58055e02ae07b3816a81ece09c607b3815b81ece066e07b3808f81ece093a07b3800081ece001207b3813481ece093607b3826681ece08da07b3823581ece003e07b3826c81ece09b607b3833f81ece009a07b3801681ece00c6080c80abc12dc02af016b00abc12ec02af00d900abc0f6402af080500abc1a0402af028b00abc16bc02af04b900abc107c02af04bd00abc109402af043f00abc103c02af040d00abc102c02af040900abc004402af000d00abc001402af012300abc0abc02af02b900abc22ec02af03dd00abc0f1402af008f00abc14b402af04d100abc239402af057100abc0b2c02af026900abc088c02af028100ab415c607ba057180c0815c60266057182c08190a02af02b900abc12ec02af008f00abc0f7402af080500abc1a0402af028b00abc16bc02af04b900abc107c02af04bd00abc109402af04b700abc11b402af046b00abc0acc02af02b500abc013402af002100abc14a402af052b03104021609760085825b8021601b2008581ec802160972008582d78021611060085825e80216100a008583cd80216083e008582128021610ae008582fb802160962008582568021609520085825280216103e0085847e80216010a015781a38055e09c60157815b8055e0686015780b58055e023e015781348055e0446015781408025a023f08c5008fc128c023f04a7008fc12ac023f04af008fc156c023f0445008fc0d14023f04bf008fc0f74023f043f008fc0d24023f03ff008fc04cc023f0627008fc06c4023f0197008fc190c023f076d008fc239409a10097824e8025e0976009781ee8025e096e009781ec8025e100a009782d78025e09720097820f8025e097a009782128025e0932009782368025e08d60097826c8025e09b6009781df8025e004e009780268025e0082009783898025e00b208168042c12ec010b08fd0042c0f74010b04b90042c16bc010b08830042c12f4010b08050042c1e6c010b06810042c0a2c010b041f0042c1094010b05ad0042c12dc010b04450042c110c010b04410042c10fc010b03c50042c2404010b02810042c1ecc010b02690042c0214012f039b004bc0e64012f039d004bc12fc012f0181004bc0ffc012f067d004bc1324012f0679004bc1354012f08cf004bc047c012f057103fc4021609720085820f80216097a00858212802160502008583d98021604d2008581e2802160976008581ee80216100a00858340802160516008582d680216010a009781648025e0596009780918025e07fe009780998025e0ae206268042c12e4010b041f0042c12f4010b04250042c0a04010b07b30042c09a4010b03c50042c12dc010b03d90042c2014010b06810042c0a2c010b00690042c01bc010b09030042c0214012f0319004bc0c6c012f0123004bc0ffc012f08f5039c4021609720085820f80216097a00858212802160f660085813480216078a0085825d8021607ba0085825b8021601b200858402802160d0200858145802160b5e008584338021608860085820c80216082e008580ec80216043a00858154802160f260085821d80216086e0085835d802160d5e008582eb80216051e008581398021604e20085839980216033a008580428025e012e015783ef8055e0e720157839a8055e0176015780ab81d22120703c50481c12ec120703dd0481c16b41205) (ReplayFast.packedGroup 3 0x4410042c10fc010b040f0042c1034010b040b0042c1024010b079b0042c1d74010b08830042c021402af02cf00abc0bf402af04d700abc232c02af030300abc0bec02af02ed00abc0bbc02af02b100abc12fc02af049d00abc036402af03d700abc0f7402af03c500abc127c02af04a300abc129c02af04ab00abc12bc02af055b00abc055c091302ff0244c05ac091301230244c1224091707ff0245c1ce4091700030245c002c091704cd0245c023c0917064b0245c14b4091701a70245c1344091708e50245c134c09170657026341226096e048981818122602d60489840f8122609ae0489824e81226093e0489825181226094e0489825581226095e048982ad8122609760489806c81226088a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x15781368055e0f460157825e8055e084a015782d78055e0d22015783448055e09760157825b8055e059a015781b88055e063a0157819a8055e11de0157806a8055e009a015780198055e00c2080c8042c2014010b08ed0042c1a04010b028b0042c16bc010b04b90042c107c010b04bd0042c12ec010b04b70042c207c010b04450042c110c010b) (ReplayFast.packedGroup 0 0x55e100a0157825c8055e083e))))
def a0 : List (Nat × Nat) := [(66,0xe203f81e00c1057828c130080), (68,0x3880fd07c830414603c01800a404802000e8068018008), (75,0x1740afe1c4080038418202d0100064022008), (143,0x1fc0fc054028c10007f03c81d80e203e01d80e005a028), (171,0x3880fe07c83841820ae05181f8032008), (696,0x7f02000fe07d03b01c40dc03e01d80c005a02a)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x177821f805de00ee01778091805de0da6017780bb8125e092e04cb84128132e020a04cb808182342092f018f024bc022c092f0805024bc16bc092f04b9024bc107c092f04bd024bc1094092f04bb024bc110c092f0419024bc105c092f0293024bc122c092f0335024bc11ac092f0269024bc0ea4092f0793024bc0ffc092f021d024bc1d8c092f01d9018e4122e0976048b825b8122e01aa048b80198122e00aa080c80abc12dc02af03d900abc021402af080500abc23b402af068100abc0a2c02af05af00abc12e402af041f00abc12f402af042500abc12ec02af041500abc104c02af040f00abc103402af040b00abc102402af068900abc1a4402af026d00abc088c02af07a300abc0a0402af048b00abc0a1c02af03dd00abc1ba402af028500abc055c092f026f024bc1f8c092f0493024bc0364092f0495024bc0abc092f02c5024bc0aec092f02b3024bc0ad4092f02bf024bc0234092f0145024bc0efc092f004d024bc14bc092f0041024bc001c092f076f024bc22ec092f003502b0412560026049581b181256064e049583f880c3a092702cd0249c004c07150157825d8055e0916015781ee8055e050e015784028055e09720157820f8055e0b5e0157825e8055e084a015784768055e04da015781118055e0502015783d18055e0d22015783448055e096e015781ec8055e010a015783408055e0516015781418055e02ae0493806c8124e09260495816381256055e049581628125605760495815981256056a0495804681256028a049581df81256009a04958297812560082049582ca812560e26049582a4812560132049582b08125600fa0495803f81256006a05308249c12ec092704b70249c0364092708050249c12e40927041f0249c16bc092704bd0249c10940927026d0249c088c092702810249c1a44092706890249c1a040927028b0249c219c092708570249c17dc092704b10249c12b4092704a90249c207c092704450249c025c092708f70249c127c092704a30249c139c092704a70249c1ec4092701450249c12ac092704af0249c156c092708590249c209c092704c10249c2144092708910249c111c092708530249c1e640927042d0249c1b640927029b0249c227c0927061f0249c0a940927029d0249c0aa4092707490249c06b40e4d048b84028122e0972048b820f8122e0b5e048b825e8122e084a048b84768122e04da048b81118122e0502048b83d18122e0d22048b83448122e010a048b83408122e0516048b825d8122e096e048b820a8122e0826048b82458124e04de049382478124e01b2049380318124e050a049383828124e0fc60493815c8124e002603508031c12ec00c704b70031c215c00c705f70031c12c400c704ad0031c12a400c704a50031c103c00c7040d0031c102c00c704090031c229c00c704e70031c124400c702d50031c138c00c702b70031c0c1c00c7031f0031c127400c700010031c002400c700330031c013400c7049b0031c203400c704cd0031c018c0927001d033f41246081e04918206812460816049182048124600220491800681246000a0491815781246056a0491843d822ea091f035f0247c0b34091f07050247c00440695048b84028122e0972048b820f8122e0b5e048b825e8122e084a048b84768122e04da048b81118122e0502048b83d18122e0d22048b83448122e010a048b825d8122e096e048b80ab8122e01b2048b82458123e11e602b88245c12ec091704b70245c0364091708050245c12e40917041f0245c16bc091704bd0245c10940917026d0245c088c091702810245c1e8c091706910245c1a24091703d90245c1a040917028b0245c1c140917048b0247c0ce4091f02b70247c0d0c091f03070247c0c7c091f01450247c00cc091f03bf0247c0104091f056103894122e100a048b82d78122e0e0a048b825d8122e096e048b806c8122e0972048b820f8122e097a048b82128122e04da048b81118122e0502048b83d18122e0d22048b83448122e07b2048b83408122e0516048b82078122e081a048b82058122e0812048b82458123e055e048f81628123e0576048f81598123e056a048f803b8123e028a048f843d8123e077e048f80208123e0b4a048f83898123e1176048f801c81582091704bb0245c12dc091700d90245c2014091704b90245c107c091705af0245c12f4091704250245c09b4091702230245c0a04091706910245c1a24091703d90245c122c091f03690247c0c54091f032d0247c00cc091f03bf0247c0134091f00410247c2034091f006103894122e100a048b82d78122e0e0a048b825d8122e096e048b806c8122e0972048b820f8122e097a048b82128122e04da048b81118122e0502048b83488122e0d12048b81ec8122e0d02048b81458122e10ce048b842b8122e0bee048b82588122e095a048b82548122e094a048b82508122e0916048f82478124606460491826e8124605a6049181828124606660491803b81246028a0491824d81246077e049180c081246116a049183a481246054a0491805e812460daa049183898124605360491804381b4a091f04bb0247c12dc091f00d90247c215c091f00410247c1234091f08bf0247c0c2c091f036f0247c129c091f03bf0247c0134091f01810247c12ac091f068d0247c170c091f068f0247c211c095d048d825b812360082048d825d8123601b2048d81ec81236097a048d803b81236028a048d8019812360ae6048d82b081236014e057e8245c2014091704b90245c107c091705af0245c12f4091704250245c09b4091702230245c0a04091706910245c1a24091706810245c0a2c091708670245c12ec091704090245c111c091708530245c1b64091702770245c1e3c091702a50245c096c0917023f0245c1c040917048b0246c0c2c091b03230246c0f7c0911048b825c8122e083e048b825b8122e00ee048b80a28239a091304b70244c0f64091304bb0244c01040913066f0244c1c4c0913030b0244c0d94091300590244c01340fc9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x4b7007ec0f6401fb0805007ec1a0401fb028b007ec16bc01fb04b9007ec107c01fb04bd007ec109401fb05ad007ec12ec01fb0283007ec111401fb03a3007ec0ba401fb04b5007ec0e7c01fb0371007ec0e9c01fb04c1007ec035401fb0177007ec0d2c01fb0705007ec0d7c01fb03dd007ec023401fb087f007ec03f4092f046b024bc09a4092f03a9024bc0ffc092f0133024bc15ac092f038b024bc1174092f031d024bc0efc092f006f024bc009c092f06cb024bc1c6c092f00a9024bc0644092f04f3024bc00c4092f002f024bc1fcc092f063902a741176097a045d8212811760972045d820f811760b5e045d84028117608d6045d81348117603c6045d8433811760886045d820c81176082e045d80ec81176043a045d83c9811760876045d821b81176103a045d811581aea01fb0805007ec1a0401fb028b007ec0ba401fb0445007ec0e8c01fb04b5007ec130401fb0371007ec0d7c01fb087f007ec12ec01fb008d007ec0f7401fb0827007ec156c01fb04af007ec12ac01fb04a7007ec128c01fb049f007ec127401fb049b007ec09d401fb04bd007ec109401fb0867007ec103c01fb0335007ec208401fb0069007ec00cc01fb031d007ec22bc01fb05fb007ec1c6c01fb01e7007ec0a3c01fb00fd022ec0e4408bb0271022ec0e5c08bb0243022ec15a408bb0619035d405de088a017781d1805de096a01778260805de104e0177822e805de096e017781ec805de100a01778340805de0516) (ReplayFast.packedGroup 0 0x1fb))))
def a1 : List (Nat × Nat) := [(49,0xe202b81500a304f027012003e0180080032009), (126,0x1c407f03e01e00e106082b814608003f0064022008), (171,0x1c407f03e41e00c10518260100019), (558,0x1c407f03841920c1057028c13e09d), (580,0x7101980ae05182700ec03c01800a404001f00c8050022008), (581,0x71023c05b017807c032011), (582,0x3880ae054027813007f03880c005e029010007c032011), (583,0x3f81c20c105f028c12007e02000b0032009), (584,0x3880a304f024006002f0148080032009), (585,0x3f81900a304801f8032009), (586,0x3880c8057028c13c09c0168064022009)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8500bbc1a0402ef028b00bbc219c02ef044300bbc110402ef043f00bbc106402ef041700bbc105402ef041300bbc102c02ef040900bbc076402ef045d00bbc087402ef06ab00bbc1ad402ef079300bbc10ec02ef043700bbc1b9c02ef06bb00bbc0d1c02ef033900bbc0d2402ef033d00bbc0a3c02ef014502b24017e012a005f825d8017e096e005f84768017e010a005f80ab8017e01fa005f806c8017e100a005f82d78017e0972005f820f8017e097a005f82128017e10ce005f820c8017e082e005f82098017e081a005f82048017e0236005f82168017e0862005f82288017e00be017783c7805de0f2201778237805de043a0177822b805de055201778130805de04c601778111805de0dea01778140805de051e017780bb806760686019d847b806760e0a08f280bbc030402ef080500bbc12e402ef041f00bbc16bc02ef04bd00bbc109402ef022300bbc0a0402ef04bb00bbc12dc02ef00d900bbc1a0402ef028b00bbc207c02ef044500bbc10fc02ef014500bbc05dc033b070500cec23cc033b03dd00cec0234033b009700cec163c033b049f00cec0ef4033b04a300cec129c033b04ab00cec12bc033b055b00cec2164033b082700cec12fc033b04c100cec130c033b016b00cec16cc033b074900cec1344033b019d0265c23ac099708cd0457405de060e0177818f805de077e014a8060c2014018304b90060c107c018305af0060c12f4018304250060c088c018302810060c215c018305f70060c12c4018304ad0060c12a40183081f0060c139c018303390060c127c018307050060c025c0699005f825c8017e083e005f82d78017e02ae005f808d8017e08a2005f82188017e085a005f804a8017e0976005f825b8017e11da005f80428017e01fa005f806c8017e04ea005f84028017e097a005f82128017e10ce005f82218017e0832005f820b8017e0826005f842d8017e03ce005f81348017e08ae005f83c98017e08de005f810e8017e0a26005f813d8017e0d76005f81478017e0182005f81a18017e06d2005f81968017e0e0a005f80348017e0066005f84068017e06ae005f802f81a62018304b90060c104c018304bd0060c046c0183042d0060c115c0183046f0060c09dc018304bb0060c12dc018300d90060c2014018308ed0060c1a040183028b0060c16bc0183009f0060c0514018300c100bbc1c1402ef015b00bbc01a40295015b81908056e0f62033280a5c12dc029703d900a5c12f4029704bb00a5c01040297003300a5c15840e25011b825c8046e083e011b82208046e0a2a011b822d82062018301450060c12ec018304b70060c0364018303d90060c0d1c0183031f0060c0d240183016b0060c0104018300690060c00cc018303e10060c0604018306430060c0674018301af0060c16140183071d0060c056c0c21009f825b8027e07b2009f84028027e0b5e009f825d8027e10ae009f81b68027e117e009f819c8027e0646009f81b78027e094e009f83828027e0082009f80348027e07c2009f81ff8027e0956009f81a68027e095e009f80998027e1162009f83138027e020a009f80818027e031a009f83fd8211a012b04bb004ac12dc012b08ed004ac0214012b0157004ac03f4012b00d9004ac0f64012b0805004ac1a04012b028b004ac16bc012b04b9004ac107c012b04bd004ac1094012b0445004ac110c012b0441004ac10fc012b0285004ac05dc012b046b004ac09a4012b009f004ac0304012b039b004ac0e64012b0369004ac0e74012b016b004ac12fc012b0077004ac0ffc012b053f004ac1324012b0677004ac233c012b011b004ac1354012b014b004ac19d4012b00950265c06a40be500c1814280306097600c1825b8030601b200c181ec80306097a00c1825c80306088a00c1822180306088200c1821f80306018204cb803b8132e028a04cb82dc8132e05ca04cb81d08132e098604cb81d28132e063204cb82608132e07c204cb80c08132e0a7604cb81df8132e00de04cb84138132e119e04cb82ad8132e095e04cb82558132e094e04cb82518132e093e04cb824e8132e093604cb845a8132e0b4604cb83218132e09aa04cb805e8132e0cbe04cb805081c4a018302850060c12dc018303d90060c12ec018302830060c0db4018302d90060c0dac0183030b0060c0dbc0183016b0060c048c018303bf0060c01bc018301810060c0ffc018308e30060c15bc018308810060c19dc018305530060c1f74018307f70060c040c0183007b02874027e097a009f82128027e0972009f820f8027e0b5e009f84028027e08d6009f81348027e03c6009f825d8027e096e009f806c8027e07b2009f83408027e0516009f84338027e0b5a009f82218027e0832009f820b8027e03b2009f822e8027e043a009f83c98027e0876009f821b8027e0d5e009f822c8027e0bae009f837d8027e0d76009f81398027e04f2009f81388027e04ee009f81478027e0e66009f80258027e013e00c180608132e0eb204cb824b8132e00ee04cb83a18132e017e04cb80a28132e02d6039a824bc0db4092f010701b1405de050a01778402805de0d0201778145805de0902017780bb8125e092e04cb80348132e10460322824bc0a14092f04970265c12341045049781428125e09760497825b8125e01b2049781ec8125e10ae049781b68125e117e049781858125e0646049780918125e094e049780268125e0082049782b68125e1102049782558125e0c3a049783fd8125e020a04978423812ba02ef080500bbc1a0402ef028b00bbc0a6402ef027d00bbc216c02ef026900bb41206096e048181cd8120606d2048181968120602d604818034819ba02ef028500bbc05dc090300690240c208c064501778142805de02ee048182468208a02ef028500bbc12dc02ef03d900bbc12ec02ef036d00bbc0b6402ef036b00bbc0c8c02ef036f00bbc048c02ef004100bbc0f8402ef018100bbc0ffc02ef056f00bbc15b402ef088100bbc120402ef068300bbc1fec02ef010500bbc040c0b31) (ReplayFast.packedGroup 3 0x261825b8098601b20261818d809860aee03088111c12ec044704b70111c0364044703d90111c12f4044708570111c2314044703470111c0c1c044703490111c128c0447016b0111c0efc0447006f0111c0ffc044704a70111c190c044705530111c12ac044701af0111c1a4c044704af0111c18c4108d019d825b8067607b2019d8402806760b5e019d825d8067610ae019d81b680676117e019d819c806760616019d81b780676094e019d838280676077e019d80378067607fe019d825580676069a019d82a980676095e019d8099806761162019d8082806760206084680bbc23b402ef04bd00bbc109402ef04b900bbc107c02ef05af00bbc201402ef046b00bbc09a402ef01e300bbc055c02ef))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4cb80138132e11d204cb84288132e119e04cb80958132e09aa04cb83368132e0d0a04cb80678149a067b04b7019ec05ac067b03bf019ec12ec067b00d9019ec0f64067b04bd019ec0a0c067b0359019ec0b5c067b035d019ec0ffc067b0643019ec154c067b01af019ec06c4067b0693019ec18c4067b076d019ec19ec067b07dd0287409860976) (ReplayFast.packedGroup 1 0xcf60976033d813080cf607be033d80a280cf6096e033d806c80cf6097a033d822180cf60882033d821f80cf602d6033d819e8132e011a04cb83d88132e0b66))))
def a2 : List (Nat × Nat) := [(47,0x7101fc0f0060828c13c0980400064022008), (74,0x7101fc0f0060828c1300800148064022008), (79,0x7101f80f8070830415c0a304f02000fe07101700a0032011), (96,0x7102000e106082b814602e0140064022008), (141,0xe203f81f00d6060828c13c098), (165,0x1c405702780dc03e01800bc04001f00c8050022008), (173,0x1c407e02b014609e03f81c405e01e), (187,0x3880fe078030414609f04e826012008003f81c4050019), (206,0x7101f80f8070830415c0a304e02000fe07101700a0032011), (273,0x1c407f03f01f00a8051827010007f03700a0032011), (304,0x7101f80ac051827010007f03880c005e01c), (414,0xe203f81f80ae056028c13808003f81e40e20300178080032011), (576,0xe203e01e00ae05182780fe07001800a4032011), (587,0x3e01900ae051816405c019)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x86700b0c110c02c3041900b0c105c02c3017700b0c051402c3011b00b0c10b402c3043100b0c114402c301ad00b0c132c02c3033d00b0c115c02c3079300b0c056c02c301e700b0c11bc02c3021d00b0c010402c3003300b0c144c02c3027b00b0c1aec02c3072100b0c0a3c02c301610392406b6028a01ad825d806b6096e01ad806c806b6100a01ad8340806b6051601ad82d7806b6097201ad820f806b6097a01ad8212806b610ce01ad820c806b6082e01ad8209806b6081a01ad8204806b604d201ad8236806b60f1e01ad83c8806b608de01ad810e806b6054601ad8154806b604c601ad8227806b6051e01ad8115806b60e4a01ad80d6813ae02ce04eb80bf813ae0e9204eb8310813ae017604eb8198813ae106a07428143c027c050f04bb0143c12dc050f08ed0143c0214050f01570143c017c050f00d50143c0364050f00190143c0024050f00010143c0044050f08050143c1a04050f028b0143c215c050f05f70143c12c4050f04ad0143c12a4050f04a50143c103c050f040d0143c102c050f04090143c0b54050f04e30143c0d0c050f049d0143c05dc050f01450143c126c050f031f0143c1334050f00330143c024c050f05f50143c02940e3d009f825d8027e096e009f84768027e010a009f80ab8027e00be009f806a8027e01b2009f800c8027e0012009f80008027e0022009f84028027e0d02009f81458027e0b5e009f825c8027e083e009f825e8027e10ae009f82fb8027e0962009f82568027e0952009f82078027e081a009f82058027e0812009f81b48027e05b2009f82738027e0672009f80bb8027e093e009f83828027e013e0287819180a1e093a028781a680a1e04d20287824d80a1e07ba0287823680a1e099a0287818580a1e003e0287804780a1e005a0287802980a1e0a4605f4806ac002401ab0001006ac004401ab0275006ac09bc01ab0805006ac1a0401ab028b006ac16bc01ab04b9006ac107c01ab04bd006ac12ec01ab04b7006ac111401ab0443006ac110401ab043f006ac105401ab0413006ac103c01ab040d006ac102c01ab0409006ac0e8c01ab02e9006ac12d401ab039f006ac0dc401ab048f006ac0e9c01ab034b006ac130401ab00d50143c0a1c09d703dd0275c1b9c09d708270275c0a6c09d7055b0275c12bc09d704ab0275c129c09d704a30275c127c09d7049d0275c126c09d704cd0275c00bc09d702230275c09a409d703a90275c0ffc09d701330275c157c09d705670275c1a6c09d701410275c1354119d022381b88088e100a022383408088e0516022382d78088e09720223820f8088e097a022382128088e08da022382358088e1042031c802fc055c00bf04b7002fc0f6400bf0085002fc201400bf08ed002fc1a0400bf005f0111c088c09d704e10275c13a409d703430275c0814058904e9825d813a6096e04e98402813a611da04e98340813a608ba04e9806c813a6051604e982d7813a6097204e9820f813a6097a04e98212813a6083204e9820b813a6081a04e980a2813a6023e04e98382813a6040a04e9815c813a607ba04e98046813a60f6204e98165813a604d204e98236813a608d604e98159813a6023604e9815a813a6086204e98026813a60f2204e982c7813a60552021c808fc12ec023f04b7008fc2014023f0681008fc1174023f00d9008fc12e4023f041f008fc0d1c023f02b7008fc05ac023f07a3008fc0804023f0269008fc047c066d04e1819c81386040a02ba822ec0b3408bb020501a54088e00be022380ab8088e096e022381ec8088e010a022384028088e11da022383408088e05160223825c8088e083e0223825d8088e088a022382218088e08820223821f8088e050a0223804a8088e01b20223807e8088e0736022381cc8088e058a022381b48088e02d60223825f8088e0f46022381008088e00ee022382648088e04d2022381ab8088e0a7e022383ef8088e073a022381ee8088e011a022381e28088e119e022382da8088e0302022383428135201fb0285007ec12dc01fb03d9007ec201401fb08ed007ec1a0401fb028b007ec16bc01fb04b9007ec107c01fb04bd007ec109401fb04bb007ec111401fb0443007ec106401fb0417007ec088c01fb07a3007ec080401fb0269007ec226401fb01e3007ec224c01fb042d007ec10bc01fb04a7007ec046c01fb0793007ec12ac01fb021d007ec12bc01fb01d9007ec156c01fb0859007ec209c01fb04c1007ec130c01fb05b9007ec0c2c01fb03bf007e4088e050a0223825e8088e09760223825b8088e0592022382dc80aea03c7028500f1c12f403c704bb00f1c12e403c704b700f1c104c03c7045700f1c11bc03c7027700f1c03f403c705b900f1c0b2403c702010265403f60b5a00fd825d803f6096e00fd81b6803f6057600fd81b7803f602d600fd8091803f6040200fd81f0803f607fe00fd8308803f6069a00fd81e2813d2012b0805004ac1a04012b04b9004ac107c012b04bb004ac12dc012b039f004ac0b34012b0371004ac0e9c012b07a3004ac0804012b0123004ac09a4012b035f004ac17a40751005f80ab8017e010a005f84028017e11da005f83408017e0516005f82d78017e0972005f820f8017e097a005f82128017e10ce005f825d8017e096e005f82218017e0832005f820b8017e081a005f82058017e04ea005f807e8017e01b2005f804a8017e00be01e382358078e03c6022381348088e02ee022381a18088e06d2022381ce8088e0e0a022380c08088e06ae022380468088e033a0223822e8088e062a022380378088e004e0223829a8088e04f60223810e8088e0f260223821d8088e086e022383578088e0d760223811581be2033b040b00cec1024033b06b50416405de11da0177825e805de084a0177825c805de083e017782d7805de100a01778235805de04d20177813a805de02ae01778042805de0d0201778145805de02ee019d80ce8088e028a02238111813860e0a04e1813081386099604e1803780cf20997035b0265c1ec40749) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6e700b0c0a6c02c3016100bcc0e6c02f3039900bcc0d5c02f3016b00bcc12fc02f303dd00bcc023402f304c900bcc05dc02f3026900bcc0e7402f3018100bcc184402f3068500bcc06bc02f3017900d6c19d4035b067300d6c1354119d01778402805de0d0201778145805de0b5e0177825c805de083e0177825e805de084a01778236805de08d60177818a805de0b1a032c80b0c104c02c3005f00b0c09bc02c3041500b0c12e402c3041f00b0c0a1c02c306e700b0c0a6c02c3015700b0c09d402c3019d00b0c23b402c3080500b0c16bc02c3070500b0c027c02c304bb00b0c12dc02c3008500b0c035402c300d900b0c006402c3001100b0c0f6402c3068100b0c0a2c02c304bd00b0c109402c3) (ReplayFast.packedGroup 2 0x2fc017c013f026f004fc055c013f04b7004fc0f64013f0085004fc2014013f08ed004fc1a04013f028b004fc16bc013f04b9004fc107c013f04bb004fc1114013f0443004fc1104013f043f004fc1054013f0413004fc0354013f00d9004fc027c02c3028700b0c1c1402c3))))
def a3 : List (Nat × Nat) := [(47,0x1c407f03c01820a304c0200032011), (74,0xe203f81f00f0070830415c0a303f00e0052010), (126,0x1c407f03e01820ae051826010007f03880a4032010), (143,0xe203f81f00e106082a014608003880e0050010), (187,0x7102000f0070830415c0a303800bc05a011), (206,0x3e01900b8054828c130090), (241,0x3880fc07c03501820b1057028c10007f03880e0052010), (273,0x38810007f03841820ae056028c12007e), (558,0x3f81820b105181f8050010), (624,0x3041620ae05180b8050010), (628,0xe203f81f00c1051826010007101c00bc050010)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9f806e8027e07b6009f825c8027e0846009f813a8027e10ce009f820c8027e082e009f835b8027e0daa009f84508027e0836009f82248027e054a009f81088027e013e016180ab805860d66016180ee8058604920161844580586043a0161813980586086e0161838e80586051e06f480abc219c02af04bd00abc106402af041700abc1c1c02af021d00abc10f402af043903644027e0832009f820b8027e03b6009f810e8027e1016009f81548027e04e2009f83a48027e02b207808042c111c010b0265035b4019e05160067825c8019e097a0067810f8019e04ea0067825b8019e07b2006784768019e0976006782228019e0746006781748019e096a006781c08019e0982006780698019e07b6006782e78019e00ea006784138019e01be006780718019e01ce006780be8019e032a006782ad8019e095e006782558019e094e006782518019e093e0067824e8019e093600678033802160696008582108021603de008581af80216010a009f80ce8027e074e009f806a8027e01fa009f83178027e013e015780828055e0206015781d48055e11a2015781ff8055e0266015780c181d1a01fb040f007ec103401fb040b007ec102401fb0001007ec00240999009f81d38027e06be009f82228027e0746009f825a8027e0982009f84138027e0ab6009f82578027e0956009f82538027e0946009f824f8027e093a009f824d8027e00ea009f825d8027e07b6009f825b8027e01a6009f81748027e04ea009f81ec8027e0972009f83178027e013e00fd8082803f6020600fd8123803f611a200fd804a803f6066a00fd807e8055e063a015781df8055e00a20778807ec12f401fb042b007ec219c01fb040d007ec102401fb01d9007ec077c01fb05d7007ec1e5401fb069f007ec115401fb0231035d40356097600d5825b80356088600d5822080356087e00d5800f80356011e00d58325803560b3e00d583658035607a200d5846780356025600d5833d81352013f03a7004fc0d7c013f0445004fc0e8c013f04b5004fc1304013f0827004fc156c013f04af004fc12ac013f04a7004fc128c013f049f004fc1274013f049b004fc01d4013f04bb004fc0f6c013f04b7004fc034c013f02e9004fc09d4013f03d9004fc12e4013f062f004fc0414013f0103004fc2344013f0095004fc0cd4013f009f006ac0c7401ab03bf006ac01440ef1009f825e8027e0856009f84338027e081a009f82048027e03b2009f81228027e03be009f82eb8027e0d8e009f811881a7a012b04b7004ac0f64012b04bb004ac103c012b040d004ac102c012b0409004ac0104012b0055004ac1c4c012b080d004ac1924012b03c1004ac00b409990085825c80216097a0085810f8021600ce008581a5802160842008582228021607460085825a80216098200858413802160ab60085825780216096e0085825d802160702008580698021607b2008582e780216032a008580b48021601ce0085806f8021600ea008581ed8021608860085820c80216082e0085820a80216113a0085843a802160e260085813c8021600820085810980216066a0085812d80216010a009581d48025602660095831d802560c7a0095818e802560852009580ec8025603be0095810e8025608b20095821d81e4a010b04b90042c1084010b08670042c12f4010b042b0042c111c010b02650042c214c010b089f0042c1ef4010b06b70042c0a74010b038b0042c0a6c010b010102314019e088a006781d18019e096a006782608019e104e006782ad8019e095e006782558019e094e006782518019e093e0067824e8019e09360067825e8019e096e0067825d8019e0702006780698019e07b2006782e78019e032a006780768019e01ca0067806f8019e00ea006781ed8019e05d20067825c8019e0886006782208019e087e0067820c8019e082a006782078019e050a006780088019e0f060067808c8019e02460067808e8019e074e006784678019e08460067826a8019e10de006783898019e10e60067813c8019e0172006780208019e008a006784348019e0426006783c28019e066a006784688019e04b6006781e88019e0522006782198019e0fba0067841e80ea200bf08ed002fc12e400bf0443002fc110400bf041f002fc201400bf0681002fc021400bf06ef002fc017c00cf03030033c0bec00cf0067004ac0ac4012b07a3004ac0814012b026d004ac22dc05fd006781788019e100a006783408019e0516006782d78019e09720067820f8019e097a006782128019e103e006780338025605da009583828025605de009583d8802560602009581348025608da00958235802561172009582c680baa00cf02750033c0bc400cf01450033c12ec00cf04b70033c036400cf08cb0033c0b3c00cf08050033c1a0400cf028b0033c16bc00cf04b90033c107c00cf04bd0033c109400cf081f0033c103c00cf040d0033c102c00cf04090033c0a1400cf03d70033c01dc00cf05b90033c157400cf02ff0033c0bd400cf06890033c1a4400cf08b90033c0bac00cf06eb0033c013400cf0067004ac00cc012b054d004ac15cc012b053d004ac0be4012b00a5004ac08ac012b0649004ac16f4012b04cd004ac0a5c012b0093004ac0074012b07cd004ac0a340451005f84028017e11da005f83408017e096e005f81ec8017e02ae005f802f80256013e0095804a8035609d200d581a180356040a02c4804ac23b4012b0085004ac12dc012b03d9004ac055c012b005f004ac025401ab009f006ac201401ab0681006ac0a2c01ab04b9006ac107c01ab04bb006ac111401ab0443006ac110401ab043f006ac0a1401ab0077006ac03f401ab039b006ac0e6401ab02c5006ac05ac01ab04bf006ac1e8c01ab0201006ac14fc01ab04c9006ac09a401ab0357006ac233c01ab039d006ac0f1401ab03ff006ac19f401ab0679026a40256100a0095834080256012a045c804fc017c013f0157004fc0214013f0805004fc23b4013f0681004fc0dc4013f0369004fc03f409c1) (ReplayFast.packedGroup 3 0x60480b0c004402c304b700b0c0f6402c3004100b0c0584030703b90389405e610ce01798476805e6097201798211805e6010a01798153805e609760179825b805e601b2017981ec805e6103e0179824c805e6088a01798221805e608820179821f805e609b601798197805e606660179824f805e6097e01798251805e6094e01798255805e6095e017982ad805e609a201798269805e611ca01798263805e60c86017983ee805e6054a0179805e8158a02c3001100b0c12ec02c304b700b0c036402c303d900b0c010402c3084f00b0c15fc02c3071300b0c01e402c303c300b0c0f0402c3074b00b0c13e402c3002d02fa4027e0536009f825e8027e0976009f825b8027e01b2009f82e78027e0356))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x41300d6c1024035b042f00d6c0a4c035b078f00d6c1074035b02a300d6c0974035b021300d6c09e4035b077b00d6c1c4c035b031700d6c0c6c035b03c300d6c17bc035b07dd02874060e00ea0183813a8060e08860183820c8060e082e018380ec8060e03be0183810e8060e0f260183821d8060e086e0183823f8060e0bae018381478060e04e2) (ReplayFast.packedGroup 1 0xd6c12e4035b042300d6c12ec035b04b700d6c0364035b03d900d6c0a0c035b041900d6c1054035b))))
def a4 : List (Nat × Nat) := [(47,0x7101fc0f0060828c130080), (51,0xe203f81800b1057828c13008003f01c4032011), (66,0x1fa0f907403841b00b8), (74,0x5800e204782300a302d80f804001f00c8048022008), (79,0x7102000f9070830017c0bc051826010007f03881a40820380180080022008), (106,0x7400e205e02580a304001e40e203c01800b402200b), (126,0x16001460190090044014009), (171,0xe204001c20db05f02f01460a0), (176,0xe205f825011e08c02a013008003f81e00c005902400c0052022010007c032011), (188,0x38817e0be04601fc0f9074028c13c09804001fc0e2066032008003c019), (193,0x1fc0fc07803841800be05e02ec14609f04e810407c03c01c00a4032011), (214,0x7102fc17c08c04041fc0fc07c836c1800be05e028c13809804001fc0e206603201640820300100064024008)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2318206808c6081602318204808c6119a02318168808c6061202318320808c60266023182f2808c60eca02318313808c6011e023181e8808c6099a0231801281cd2040304bb0100c0604040304b70100c0364040304b90100c12f40403021f0100c215c040304170100c1054040303bf0100c1e7c0403077b0100c1f0c040307f70100c17bc040300bd0100c211c040306430100c12140403029f0100c230c040301c102f64079e097a01e7825d8079e096e01e7806c8079e07b201e782e78079e035601e780718079e01be01e7803a8079e11da01e7840f8079e093201e784288079e06ba01e784138079e0ab601e782578079e095601e782538079e094601e7824f8079e093a01e780c18079e09b201e780dd8079e09b601e780208079e11f601e784278079e0e2601e781e1823420377042900ddc077c037701d900ddc110c0377041900ddc105c0377021d00ddc1e4c0377043b00ddc10dc0377045900ddc1bec0377027900ddc09dc0e250183825e8060e09760183825b8060e07b2018382e78060e01be018380708060e00ea018381ed8060e077e018383cf8060e0ef6018380138060e0ef2018380228060e0e1a018380288060e07ca08d0807fc12f401ff04bb007fc12dc01ff00d9007fc0f6401ff05cf007fc06ac01ff0075007fc0f6c01ff04b9007fc0efc01ff077b007fc009c01ff0779007fc02f401ff0781007fc033c01ff015903a4400a6097200298211800a6097a0029810f800a6112a00298145800a604ea0029802f800a611da00298433800a6088a00298207800a60dc200298213800a603060029819d800a6002200298094800a6088e00298132800a610a600298042800a60db200298414800a605360029812d800a608660029823e800a6113e00298208800a60e020029814e800a6061a002981ba800a600de0029807f800a6005201bb8231806ee02ba070a8094c017c025308c10094c12ac025304af0094c156c0253033b0094c0044025304450094c0dec025304bf0094c12f4025302750094c12e40253021f0094c2254025306e10094c109c025300670094c0a2c025308ed0094c110c025304190094c105c0253037f0094c04a40377028100ddc01a40377006f00ddc0c940377030d00ddc07640377021d00ddc1e4c0377043b00ddc10dc0377047f00ddc1abc037705d700ddc0a3c0377027300ddc07040377027100ddc06ec03cf037700f3c1ccc03cf037500f3c057403cf013102e4404a60976012980c0804a607c201298008804a6096e0129806c804a607b20129825c804a6088601298220804a6087e01298471804a609a201298472804a603ce012980cf804a60b4601298321804a609a60129805d804a6098e012980948161a03cf043f00f3c004403cf08e300f3c134403cf04bb00f3c060403cf03e100f3c12dc03cf03d900f3c12e403cf044300f3c110403cf01e70100c0694040301b10100c1e0c040301190100c134c040304c70100c1f74040301290100c0f44040305850100c02e40e6d01e7821f8079e002201e784718079e09a201e784728079e097601e7825b8079e01b201e781ec8079e097201e780ee8079e0c8601e780c78079e017601e7805e815fa0307005f00c1c09d4030704b900c1c12f40307021f00c1c2254030706e100c1c108c030704bb00c1c12dc0307006700c1c03640307028b00c1c0f64030708ed00c1c219c0307085700c1c17dc030704b100c1c12b4030704a900c1c12940307044500c1c0f6c030705cf00c1c03b40307019500c1c06ac0307018300f3c138c03cf08c500f3c0b5403cf034500f3c127403cf04a300f3c12fc03cf049b00f3c129c03cf04ab00f3c12bc03cf020100f3c03f403cf020500f3c0d2403cf044700f3c099403cf085300f3c021403cf06d900f3c0a6c03cf025b00f3408160ab60205825d80816096e0205806c8081610ae020582218081608820205821f808160302020583d4808160b46020582688081609a60205847280816098e02058321808160fba020584348081602de020582038211a040308c50100c128c040304a70100c12ac040304af0100c156c040304450100c0d14040304bf0100c12f4040304bb0100c12dc040300d90100c0f64040305cf0100c06ac040301950100c037c040300750100c0f6c040304270100c12e4040304230100c23b4040308670100c0774040303490100c111c040302650100c214c0403009f0100c1b640403025b00f3c109c03cf044500f3c103c03cf047d00f3c227c03cf070100f3c0a7403cf0473019f40776097601dd825b8077601b201dd81ec80776097201dd822180776088201dd821f80776030201dd83d4807760b4601dd82688077609a601dd847280776098e01dd8321807760fba01dd805e8077607a6071280c1c12f4030704bb00c1c12dc0307005f00c1c12e40307021f00c1c22540307006700c1c0364030703d900c1c173c030701ab00c1c0654030700e500c1c038c030700df00c1c01d4030703db00c1c09d4030706e100c1c109c0307042300c1c0a9c0307028b00c1c23b40307029900c1c219c0307028300c1c00440307085d00c1c1e0c0307029b00c1c04640307012500c1c04740307008500c1c05840307017900c1c060c03bb01ad00eec0eec03bb077b0168406b6097201ad8211806b600ea01ad825e806b6097601ad825b806b601b201ad81ec806b60b9e01ad806f806b6032a01ad80d5806b601ca01ad8008806b60f0601ad814d806b6023201ad808e806b6050601ad8476806b6053201ad8153806b601c601ad842e806b6024a01ad80b0806b602f201ad8454806b6013e01ad8433806b6010a01ad8070806b607b601ad8222806b6088601ad820c806b6082e01ad8209806b6081e01ad80d6807760f2601dd821980776043a01dd814880776089201dd813d80776083a01dd813b807760e2601dd83b280776017201dd8022807760f0a01dd8319807760e9601dd81e88077609f201dd80ed80776062e01dd818d807760fba050880edc00740e21) (ReplayFast.packedGroup 3 0x3d3012fc190404bf05ef012fc1f7404bf0359012fc0c8404bf08fb0287405e6096e0179825d805e601b2017980c0805e60b46017983d4805e6097201798211805e600be01798476805e610ce0179820c805e6082a0179813c805e6017a01798020805e60426017983e0805e60642017980bc8097e052e025f814d8097e04be0263830d8098e051e051c812ec12e404bb04bd012ec087c04bb01e7012ec12ec04bb04b7012ec036404bb03d9012ec173c04bb01ab012ec065404bb00e7012ec037c04bb00e1012ec01d404bb03db012ec0efc04bb0815012ec080404bb0321012ec18ec0ef10231825d808c60302023180ca808c601ce0231806f808c600ea023181ed808c6097a0231825b808c6081e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4b900bcc087c02f3089500bcc019c02f300d900bcc0f6402f305cf00bcc06ac02f3019500bcc05a402f300e300bcc037c02f3007500bcc0f6c02f3002900bcc07bc02f3028b00bcc09d402f308ed00bcc0a0c02f301e700bcc060402f307a900bcc168c02f3025d00bcc08c402f301bb00bcc05e404bf0713012fc1bcc04bf05c5012fc0ee404bf) (ReplayFast.packedGroup 0 0x2f304bd00bcc12ec02f304b700bcc017c02f3))))
def a5 : List (Nat × Nat) := [(20,0xe203f81f20f005782a014609804001c4032011), (127,0x3880c004c02000fe071034810406002d00e8064022008), (148,0x1c407f03f01e00af054028c1300800388100032011), (188,0x3880fe07e03e41e00af05182601000710208064022008), (193,0x6ec0e2030013008002080f806002d00e8064022008), (214,0x7101fc0f906002f81780a8051827013008003f81c40820300148064024011), (221,0x11807f03f01c20be05d828c13e09d01c0080032008), (237,0x8e00f004001d00d005002200b), (238,0x1d58dda1c40bf05f02300fe05182000fe07d0388080032008), (243,0xe203f81f80c005f02b014609804001fc0f80410180064022008), (256,0x1c40bf05f023811807f03f01800af051827c13008003f81f40820300100074032008), (258,0xeac6af0e205f82f813a07f028c10007f03e81c407800b), (280,0x7102820fc056028c13808003f81f40e20410180070032011), (302,0x1c407f03f01800af056028c13008003f81c408203000e8064022008)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xff8082803fe0eda00ff8310803fe01fe026d8463809b606b2026d8251809b6097e026d8253809b60956026d8257809b60ab6026d8423809b609a2026d80c3809b611ca0748812ec111404bb03a1012ec130c04bb035b012ec130404bb082700c140496097a0125825d80496096e0125806c8049607b2012582e7804960356012580be8049601ca012580718049601be0125803a8049609720125810f8049611da0125814c8049610ae0125812e8049604be0125813480496024a026d8462809b6068e026d818f809b60946026d8317809b60206026d8082809b611f6026d8253809b6108e026d8257812aa04d304bd0134c12e404d304450134c103c04d3083d0134c076404d301df0134c1e5404d304330134c115404d301d7022c40976097a025d825d80976096e025d806c8097607b2025d82e7809760356025d80be8097601be025d803a8097607b6025d825c8097610ae025d822280976087e025d840a809760f3e025d83bd80976017a025d805c80976008a025d811880976118a025d81a380976068a025d825180976020a025d83b680976097e025d8253809760956025d8257809760ab6025d84238097609a2025d80c38097611ca07488118c06ac0463017d0118c0394046300df0118c12ec046304b70118c0364046304b90118c12f40463021f0118c0f64046305ad0118c1114046304430118c11040463043f0118c1e0c0463086b0118c151c046301190118c233c046303a10118c130c046308ad0118c130404630657026a40646097a0191825d80646096e019180338064601b2019181ec806460b9e0191806f8064600ea019181ed8064605160191825c80646043e01918476806460322023180f7808c603ce0231812e808c6030202318118809a6037602698131809a60662026981ad809a600820269832081c4a04c7016b03c640646097a0191825d80646096e0191806c8064607b2019182e7806460356019180728064601c60191806f8064600ea019181ed8064609720191810f8064611da0191814c8064602f2019180c08064603220263812f8098e0376026380928098e068e026380b581e32024b00750092c12e4024b04b70092c0a0c024b07830092c2174024b01230092c049404c7016101984097e0972025f825b8097e060e025f818c8097e0246078280c8c01d4032304bd00c8c12ec032304b700c8c0364032303d900c8c173c032300df00c8c03940323017900c8c06ac0323019500c8c05f4032300e100c8c12e40323081500c8c1dec0323020100c8c02f4032300b900c8c0c7c032305470198405e609720179825b805e6074a017981a4805e6024607828014c017c005304150014c104c0053002900bcc0a1402f3017900c8c064404bf026f012fc004c04bf07e301b94064600be0191825c80646097a0191810f80646112a019180148064603de019180bc80646069e01918211806460516019184768064610ce0191822280646081e019180c88097e0856025f82238097e04ca025f84298097e010a025f83de8097e0db2025f84148097e0536025f81b98097e04b6025f82198097e0202025f844f8097e0822025f814e8097e061a025f82318097e00de025f80138097e02ba070a80c8c017c032304b900c8c12f40323021f00c8c22540323002900c8c07bc0323017900c8c0d3c0323042300c8c019c0323028b00c8c23b40323086700c8c12dc0323044300c8c10640323041700c8c0dfc0323013300c8c06340323028100c8c01a40323006f00c8c0c940323030d00c8c10a4032301d900c8c08740323079300c8c10ec0323043700c8c11640323047f00c8c1abc032306fb00c8c175c0323021100c8c0a3c0323027300c8c07040323041b00c8c09c40323073300c8c0ddc032306d700c8c05740323029b03b44063606fe018d8099806360976018d80c08063610ae018d82fb806360962018d82568063609be018d825180636093e018d824e806360936018d81ee8063605b6018d825b8063607b2018d847680636081e018d8206806360816018d820480636031a019180d3806460362019182c0806460b0a0191831380646011e019180218064607a20191826680646004a073480c6c12ec031b037f00c6c0604031b08c100c6c12ac031b04af00c6c156c031b03dd00c6c1114031b037b00c6c12fc031b04b700c6c0364031b044300c6c1104031b043f00c6c168c031b018d00c8c02640323018900c8c1684032307a900c8c0244032304d100c8c131c09a5018d81bf806360266018d8460806360956018d8257806360ab6018d82228063606f6018d825f80636096e018d81ec80636097a018d842b8063603ba018d80c680646031601918186806460376019181928064600820191847d80646109e01918389806460786084680c5c06440317018b012fc12ec04bf03dd012fc12f404bf03bf012fc009c04bf0711012fc032c0d950179825c805e6097a0179810f805e6112a01798014805e603de01798142805e609760179825b805e600be01798033805e601b201798145805e607b201798476805e610ae017982fb805e609620179840f805e6088a0179820a805e60826017981ed805e60b9e0179803a805e601ce01798076805e6032a017980d5805e602f2025f81378097e0026025f844e8097e0fc6025f81a88097e098a025f81c38097e05ba025f82578097e094e025f825f8097e0ab6025f82518097e104e025f824f8097e093a025f824d8097e01fa025f800f8097e011e025f83fe8097e040a025f83658097e09b2025f84288097e053a025f82148097e048a025f82238097e04ca06ec80bcc12f402f304bb00bcc12dc02f3005f00bcc12e402f3021f00bcc225402f3006700bcc036402f303d900bcc173c02f301ab00bcc05a402f3007500bcc108c02f3028b00bcc23b402f3086700bcc111402f3040f00bcc05e404bf042b012fc111c04bf0265012fc214c04bf009f012fc1b6404bf025b012fc11f404bf089f012fc182404bf029d012fc0a5c04bf0463012fc0a3c0de9) (ReplayFast.packedGroup 3 0x287838980a1e078608d08136c12ec04db04b70136c036404db03d90136c12e404db08570136c207c04db04450136c10fc04db03190136c136404db03170136c05ac04db062f0136c040c04db01050136c1db404db049d0136c12fc04db049f0136c128c04db04a70136c12ac04db04af0136c156c04db08470136c134404db01870136c23940e9100ff825e803fe097600ff825b803fe01b200ff81ec803fe0b9e00ff80d5803fe02fa00ff806f803fe00ea00ff825c803fe10ae00ff8222803fe088200ff821f803fe083200ff820a803fe082600ff8204803fe04fa00ff83cf803fe0ef600ff813c803fe017a00ff8022803fe042600ff828a803fe085a00ff83c7803fe083a00ff8151803fe04ba))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x291819780a46093e0291825f80a4609460291825380a4609560291825780a460ab60291842380a4609a2029180c380a4611ca07488146c215c051b08c70146c0c84051b04a30146c23ec051b04a70146c211c051b04af025540a1e096e028781ec80a1e088a028781d080a1e09860287819880a1e09820287802080a1e11f60287842780a1e104e) (ReplayFast.packedGroup 0 0x291842b80a46103e0291824c80a46088a0291821f80a4609b6))))
def a6 : List (Nat × Nat) := [(20,0x7101fc0f907802bc14609804001c4032011), (127,0x7101fc0f806002f81780b8056028c13008003f81c408203000e8064022008), (146,0x1c407f03f41f00c005782a014609804001fc0e20410180064022008), (188,0x1c409404601f80f8054028c0f80710180080032008), (197,0x1c40be81b006002d0100074032011), (198,0x1c407f03f01800be051826010007f038810006002d0100064022008), (200,0x7101fc0fc07c03001620af05182601000710208064022008), (280,0xe205041fc0f805782a014608003f81d80e205901e00c00520260100078032008), (302,0x7101f00c0056028c13008003c010407c03000e8064022008), (303,0x1c409404601f00a805182700e20300100070032008), (305,0x14107f03f01f007f03e81e80f207101f00f0070037), (308,0x7101fa0e105f028c13e09d), (310,0x38817e0bc04601f00a304e02000fe0710100070032008), (323,0x1c40bf04782300f8051827810007f03c0080032008), (326,0x71023c0ac05182780fe05602a00b0040019), (328,0x17e051827810007f03b01c40c805602a00f807601e)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x470094c0e940253037d0094c2254025300670094c0a2c0253012900c6c0634084b01ef01a740e96097a03a5822180e96083203a5820b80e96050203a5803480e9600de03a5819280e96061a03a5821480e9604d203a580ec80e960de203a5810e80e9602ae079280c6c2304031b04ab00c6c12bc031b04b900c6c12f4031b021f00c6c23b4031b04b700c6c215c031b018d01d2c0e94084b030d0212c09a4084b03250212c05cc084b019f0212c068c084b08fb020f405ce096e017380b5805ce09760173806c805ce07b2017381eb805ce083e01738030805ce02e60425842781096108e04258082810960806042581e181096101e042583b381f22083f0041020fc0f64083f0713020fc1f9c083f03c3020fc040c108d03d780c380f5e0222075a81d2c12ec074b03dd01d2c215c074b05f701d2c12c4074b04ad01d2c137c074b04a301d2c127c074b049d01d2c126c074b02db01d2c12f4074b04b701d2c103c074b040d01d2c102c074b040901d2c0efc074b002701d2c0e9407af01a101ebc067c07af01a701ebc0b9c07af071101ebc1d9407af00cb01ebc1f64099903a581df80e96096e03a580b580e96097603a5806c80e96097203a5825e80e96043e03a581d280f5e00b203d7838880f5e0cfe03d7806780f5e06b6032481d2c2304074b04ab01d2c12bc074b04b701d2c05ac074b04bb01d2c0364074b04b901d2c12f4074b021f01d2c0f64074b085701d2c1c4c074b071701d2c0104074b004501d2c0414074b032501d2c211c074b018701ad40e2e004e038b81df80e2e0976038b81ee80e2e097a038b825b80e2e081e038b820680e2e0816038b820480e2e01c2038b806f80e2e01ce038b83fe80e2e0e22038b83b280e2e099a038b806581f6a025308570094c17dc025304b10094c12b40253005f0094c011c025304df0094c128c025300290094c0df4025304b90094c12f40253021f0094c2254025300670094c0a2c025308ed0094c23140253012901c5c048c0717038b01d2c01a4074b006f01d2c0c94074b0269018640e2e10ae038b82fb80e2e0962038b825680e2e09be038b825180e2e118a038b846080e2e0956038b825780e2e096e038b81be80e2e02d6038b825d80e2e01b2038b825c80e2e097a038b810f80e2e07b2038b82b680e2e1102038b808180e2e020a038b842380e2e030e038b847d80e2e064a038b81ad80e2e033e038b80d281e0a06b7041701adc105406b7048501adc1d2406b7037701adc0a7c06b701c102f6403fe097200ff825b803fe01be00ff807281e0a008f00290023c12ec008f04b70023c017c008f04b90023c12f4008f021f0023c2254008f00670023c0364008f028b0023c09d4008f03d90023c23b4008f02830023c1114008f043f0023c1054008f04130023c0f6c008f05cf0023c01d4008f00e10023c037c008f00e30023c039c008f01690023c05f4008f01ab0023c03fc008f026f0023c0044008f00010023c0024008f004701adc056406b7042101adc07bc06b706e701adc0a6c06b7019101adc05ac06b7076d01adc1ebc06b7078901adc188406b704bf01adc012406b7010301adc041406b703d101adc0d6406b7035b01c5c192c0717038701c5c09a40717029101c5c23ec071708d101c5c1414071704d101c5c0ef4071708e501c5c20340717003f039240e1e081e0387820680e1e08160387820480e1e119a038781688133206b7028d01adc09a406110359803a80d660976035981ed80d66096e035981ec80d66097a0359817380d66067a035983b880d6601960778819ec215c067b05f7019ec12c4067b04ad019ec12a4067b04a5019ec0b5c067b04e5019ec03f4067b049d024d40b9e009e01da80c8c038c032304bb00c8c207c0323049900c8c11140323040f00c8c10340323040b00c8c1024032302e500c8c0e84032304c300c8c0d6c032304c100c8c209c0323055b00c8c12bc032304ab00c8c129c032304a300c8c127c0323049d00c8c126c032304cd00c8c1ff4032304d900c8c09a4032304db00c8c00b40be90159825d80566096e0159806c8056607b20159842b80566088a015982218056608820159821f80566114e015981a380566068a015982518056602d6015983b680566097e0159825380566095601598257805660ab6015982688056611ca015983a4805660cae015980c380566098e01598269805660cd60159808180566020a08468023c017c008f04b90023c12f4008f021f0023c2254008f00290023c03fc008f00090023c0004008f00110023c09bc008f04bb0023c12dc008f00670023c0364008f03d90023c173c008f01ab0023c0654008f017d0023c05a4008f00eb0023c039c008f00e30023c037c008f00750023c0f6c008f028b0023c0a0c008f04150023c104c008f01250023c1084008f01ef0023c1b9c008f029b0023c0564008f016b0023c1db4008f06110023c1e24008f06210023c1ebc008f08510023c0b9c008f035d0023c011c0323010300c8c0414032303d100c8c209c032300d500c8c1974032308d100c8c14340323018702f8405660976015981ed80566096e0159806c8056609720159825e80566043e015981d28056606b6015980ac806460a3a0191831d80646007e080c80acc0e9402b308ad00acc0d6c02b3013303934049609760125825b8049601b2012581a480496068e012580c08049602d6078c807fc12f401ff04bb007fc12dc01ff0067007fc036401ff03d9007fc173c01ff01ab007fc05f401ff00e7007fc038c01ff00df007fc037401ff0075007fc0f6c01ff028b007fc12e401ff021f007fc23b401ff0283007fc105c01ff0415007fc064401ff042b007fc049401ff0421007fc07bc01ff00ff00acc09b402b3026900acc0a1c02b3016b00acc18bc02b3010300acc041402b3076d00acc0a3402b3029100acc010402b308fb00acc1c4c02b303b900acc0f3c02b303d300acc197402b3062100acc19ec02b3050f00acc15ec02b3029f00acc0564067b05ed019ec09cc0e39) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x6782118019e0052006782228019e07320067825f8019e0992006784138019e0ab6006782578019e0956006782538019e09460067824f8019e093a0067824d8019e097a0067825d8019e096e006781cf8019e01b20067802f8019e07b2006781bc8019e0b9e006780d58019e032a006780728019e01c60067806f8019e01c20067803a8019e07b6006781718019e043e0067844a8019e0516006784768019e10ce006781a18019e01fe0067842e8019e0536006780428019e073a006780c08019e0bde006780238019e062a006780dd8019e065a006780208019e11f6006782e282342008f04bb0023c0efc008f02e70439400a609720029825e800a6043e0029844a800a605160029813a800a6096e002981ec800a600be00298476800a609760029842b800a60bee00298258800a6095a00298033800a601b2002980148011e008e0129826f804a605b6012981be804a60946012980b5804a6093e0129824e804a60936012981d2804a6025201758137805d6114e0175807e805d60842017580f7805d61056017581a7805d607ba0175800f805d6031a01758186805d6084a01758134805d6064a01758016805d60bea0175804e805d602ea042d8325810b607a206208212c0f74084b037f0212c0ffc084b01330212c1844084b01970313406360976018d80478063607ba018d825b8063604fa018d8027806360a56018d829481882025308ed0094c017c025304b90094c12f40253021f0094c00a40253) (ReplayFast.packedGroup 0 0x19e0972))))
def a7 : List (Nat × Nat) := [(20,0x3880fe07802bc14609804001c4032011), (35,0x160038812808e04601500a301e00c005202000e8064024011), (51,0xe203f81f20f005782a01460980400064022008), (127,0x1c40a082a00d00300148080032008), (146,0xe205041fc0fc07c02a014607f03880f0070028), (172,0x38817e0bc03f81f00a8051824010007f03880a0032009), (185,0x3811abc38817e04001fc0f2071010007c032008), (200,0xe205041fa0f807082f81580a303c00f806002000c804400c004), (371,0x8e00f007602000e805002200b), (414,0x2b014602c00c8044014009), (428,0x38812c08e02b014608002080f804801d00c8050022009), (429,0xbf030017c0af051827c10007f03d01d808003e), (451,0x14609c00e002800c004), (453,0x160038814105180c005a02000e8064024011), (466,0xe203f81f00f0070830017c0a30200084032011), (491,0xbf01fc0ec07102d80f807601f), (527,0xe046af08c01e40b4037010007c032008)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ad80dd80f8a031b04b700c6c12ec031b00d300c6c12f4031b04b900c6c1dec031b006700c6c02e4031b084700c6c12bc031b04ab00c6c129c031b08bf00c6c0514031b046900c6c03340e91017580d5805d601d20175806f805d6096e017581ec805d6097a0175825d805d6097201758222805d6081e01758206805d6081601758204805d606da01758261805d605ca017581d0805d6028a01758260805d60c4a01758413805d6006201758017805d60ab601758257805d6095601758253805d609460175824f805d6093a0175824d805d6099a017581e0805d60e260175805e805d60172017583a4805d6019a0468804fc02dc013f04bd004fc12dc013f04bb004fc034c013f005f004fc0f64013f05cf004fc03a4013f00df004fc01d4013f0029004fc09d4013f08ed004fc12e4013f0423004fc0634013f06dd004fc21f4013f0175004fc06b4013f042b004fc0994013f0853004fc027c042702770109c03fc042707130109c0ce4042703370109c02e4042701450109c023408d101ad805b806b600ea01ad825e806b6096e01ad825d806b601a601ad81ec806b60b9e01ad8212806b60852043080bac12e402eb042300bac02dc02eb04bd00bac12dc02eb04bb00bac034c02eb03d900bac173c02eb01ab00bac065402eb016900bac037c02eb00e100bac01d402eb08ed00bac106402eb041500bac09f402eb079f00bac1dec02eb03bb00bac09e402eb00bd00bac011402eb021300bac05d4035b025b00d6c10ac035b044700d6c0994035b085300d6c227c035b01ad021ec027c087b029d021ec20440671018d825c806360846018d805b8063600ea018d825d8063607b6018d825b8063601a6018d81ec8063611da018d843380636097a018d822280636081e018d821380636031a043d8218810f6088e043d8132810f610a6043d8414810f6013e043d836c810f604b6043d823e810f6113e043d8219810f60e02043d814e810f60822043d823980c42086300b70218c12f4086304b70218c12ec086300d30218c0f64086305cf0218c06ac086301950218c038c086300df0218c01d4086303db0218c23b4086304b90218c1114086304430218c1064086304170218c1054086304250218c06ec0863042d0218c10bc086303e30218c0ff4086302a50218c02ec086300bd0218c12fc086302130218c1c4c0863045b0218c0ee4086303c10218c10c4087b0793021ec0874087b027b021ec10f4089f08d10227c209c089f01dd0428410f6016e043d825e810f6096e043d825d810f601a6043d81ec810f60b9e043d8076810f601c6043d803a810f607b6043d842b810f60bee043d8258810f6095a043d8254810f6094a043d8250810f6081e043d8206810f60816043d8204810f6030e043d847d810f608f6043d826e810f60646043d8049810f60936043d80a2810f60c1a043d801881332085f04b70217c0114085f084f0217c1bcc085f05ef019940f8e097603e381f1804a2085b04b70216c0f64085b04bb0216c0f0c085b07130216c1c5c085b00410216c0f9c085b03e50216c0ccc085b018103a240f8e097603e381f1810b611f6042d8148810b60f5203328212c06ac084b00df0212c12dc084b03d90212c12f4084b04bb0212c12e4084b030b0212c0c6c084b01450212c190c084b06250212c02f4084b00310212c00bc084b07130212c0f04070d018d825e80636084e018d825c806360846018d805b80636096e018d825d8063601a6018d81ec806360b9e018d80d580636032a018d80b48063601be018d80708063600ea018d81ed8063611da018d8222806360832018d820a80636081e018d83cf806360ef6018d813c80636017a018d8022806360426018d812d8063602ea018d82238063604ca018d84298063608fa018d844f806360e02018d804f80636053a018d8239806361022036480bac12ec02eb04b700bac034c02eb006700bac0efc02eb027d00bac0f6c02eb03d900bac16b402eb04bd00bac04a402eb03e700bac0f9402eb05fd00bac1e1c02eb062900bac033c02eb036f00bac05140e910129842b804a6108e01298468804a6095e01298413804a6095601298428804a6094e01298321804a6028a08be8033c09f400cf01870033c014400cf075b0033c0fb40fa50029813a800a6096e002981ec800a600be0029825e800a609760029825c800a6088a0029820a800a608260029810f800a6112a00298145800a60052006781cf8019e06f2006781cc8019e05c60067806c8019e07b6006782e78019e097e006780738019e02fa006782648019e104e006782ad8019e095e006782558019e094e006782518019e093e0067824e8019e093600678033804a604de01298453804a601fa01298210804a603de0129844e804a60dce012981ab804a607360129814d804a60c96012981e88188200cf00290033c111400cf03990033c12fc00cf04c90033c209c00cf04bd0033c12ec00cf04b70033c0e7c00cf00d90033c017c00cf03d90033c0de400cf05cf0033c06ac00cf00e30033c01d400cf04b90033c087c00cf04170033c105400cf00670094c0e6c025308610094c05ac025301030094c0414025308d10094c061c025308fb0094c1214025307490094c0cb4025303930094c0a7c025301c102f64019e0052006782228019e07320067825f8019e0992006784138019e097a0067825d8019e096e006781cf8019e01b20067802f8019e07b2006781bc8019e0b9e006780d58019e032a006780718019e01be0067803a8019e09720067810f8019e112a006781458019e11da006784338019e084600678033804a603de012981ab804a603060129818a804a6025201758223805d604ca01758429805d6010a0175836c805d60822088c8094c1114025303990094c12fc025304c90094c209c025304bb0094c017c025303790094c0f6c025304b70094c0e7c025300d90094c0f64025308ed0094c12f40253039d0094c06ec025301810094c0cb4025305c70094c0104025308fb0094c171411a1) (ReplayFast.packedGroup 3 0x1ad82e7806b6035601ad8074806b600ea01ad825c806b6102a01ad83bd806b6064601ad805e806b6017201ad80a2806b608d201ad806681d22013f00b7004fc12f4013f04b7004fc12ec013f00d3004fc017c013f03d9004fc173c013f01ab004fc0654013f017d004fc03a4013f00e3004fc037c013f00e1004fc01d4013f0029004fc23b4013f04b9004fc215c013f0283004fc027c035b017500d6c2184035b016b00d6c1db4035b010300d6c0414035b018d00d6c09b4035b01ad0109c09a4042702910109c0104042701730109c23ec042707130109c12bc042703b90109c0f4c042704ab0109c19ec042704a70109c22fc042706590109c05140427057b0287406b6096e01ad81ec806b6097a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x42f00bac0f8c02eb03fd00bac02f402eb016b00bac1c4c02eb06f300bac05d4042703b90109c09dc0427041d0109c202c042704490109c09c4042705d90109c1e04042701010109c1d2c042705010109c0a4c042708fb0109c10cc0427032b0109c0c9c0427024b0109c08940ded01ad805b806b6097a01ad825b806b6097601ad8069806b607b2) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5cf00bac06ac02eb019500bac038c02eb00df00bac01d402eb03db00bac0a6402eb086700bac12e402eb044500bac106402eb041300bac103c02eb042500bac10b402eb) (ReplayFast.packedGroup 0 0x2eb00b700bac12f402eb04b700bac12ec02eb00d300bac0f6402eb))))))
def a8 : List (Nat × Nat) := [(20,0x1c407f03c015e0a304c0200032011), (51,0x5f823807f03b01c40b604101f00ec03a019), (79,0x1c407f03c017c0a304c02000fe0710208064022008), (148,0x2fc0fe07e02b814608003f81d80e205a02b015007c03b), (186,0x1c407f03f01ec0e106002f01700ae051827813409604001fc0e204100e0064022008), (198,0x38107102fc12e08e030015c09804001fc0ec07102b01500820300100074032008), (214,0x3880c0057028c13c09804001fc0e204100e8064022008), (534,0x1c40be04601f80a304f02000fe05501e0080032008), (535,0x7102fc11e08c03f81f80a304f02000fe0570208080032008)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4090018c0f7c006303bf0018c02dc006300590018c0284006300c30018c067c006302e70018c0684006302250018c02ec006304690018c1d0c006300cb0018c00c4049707d50266408960976022581ef80896096e022581c08089601b2022582d680896097a0225805f808960c86022583a48089600fa022581bf80896019e083680d0c067c034300a100d0c12ec034304b700d0c0364034304bd00d0c12e4034300bd00d0c02e40343074900d0c033408d100b781df802de097600b7825b802de01b200b781ec802de097a00b7825c802de10ae00b78207802de081a00b78205802de081200b783b2802de0e2600b7838b802de017a00b7805c802de008a00b78057802de099a00b78011802de014600b780d0802de08d200b7806681d2200470023005bc0f7c016f07d5005bc1c34016f0051005bc0f94108d00af81ef802be007e00af80518198a00ff01ab003fc03a400ff04bb003fc12dc00ff00d9003fc12f400ff04b9003fc02f400ff00b9003fc1d2400ff00cd02344000600520001813a80006096e000181ec8000600be0001825e8000609760001825c80006088a000182218000608820001821f80006082a000182098000601a6000182e78000601c20001806e8000601be000180718000601d2000180be800060002007f81cf801fe0732007f8171801fe06d2007f825f801fe015e007f832c801fe0992007f8413801fe0ab6007f8257801fe0956007f8253801fe0946007f824f801fe093a007f824d801fe016e007f8137801fe114e007f807e801fe0842007f8373801fe113a007f8331801fe0536007f81cd801fe00fe022583108089609aa022582008233a016f00af005bc01d4016f04b7005bc0f64016f08ed005bc12f4016f04b9005bc027c016f0315005bc05d4016f032d005bc0884016f026900dd4027e088a009f81cc8027e097e009f82648027e104e009f82ad8027e095e009f82558027e094e009f82518027e093e009f824e8027e0936009f81718027e00ea009f825d8027e07b6009f825b8027e01a6009f825e8027e0972009f82078027e081a009f82058027e0812009f81df8027e102a009f83bd8027e05ce009f83b28027e065a009f813c8027e099a009f81108027e0faa009f80118027e04f6009f838d8027e04e606fc8000c12f4000304b70000c12ec000300d30000c017c000303d90000c173c000300ed0000c038c000300e10000c01d4000303db0000c00a4000302750000c12e4000304450000c1064000304170000c1054000304130000c02dc0003009f0000c09bc000300110000c0004044b03a30112c0ba4044b04b50112c0dc4044b04930112c0d2c044b04c10112c1084044b06ad0112c1b9c044b07e30112c209c044b06dd0112c0a6c044b03a70112c156c044b04270112c1484044b04af0112c040c044b01050112c12ac044b08d10112c129c044b048b0112c128c044b03350112c127c044b02210112c1274044b049b0112c03f4044b003f0112c024c044b00570112c0c74044b047b0112c0764044b02a9010e400060026000180088000604de000180d58000602fa0001825b8000607b20001825d8000609720001842b80006088a0001821f80006082a000182098000600020225810c8089606d60225845f808960672022580ac80896097e02258253808960842022583738089606da02258255808960536022580b5808960eda02258310808960a420225825780896080602258081808960ab6022584238089609a2022580c38089611ca0748810cc12f4043304bb010cc12e4043304b7010cc05140433002f031240566082a015982098056606c6015983f180ce2007f03bf017340006001200018000800fe0022003f8137800fe0356003f80be800fe04ea003f825c800fe10ae003f82fb800fe0962003f8256800fe0952003f820a800fe0826003f8207800fe081a003f8205800fe0812003f810a800fe02b2003f8210800fe0dce003f814d800fe007e0219816c8086609ce0219826680866093e0219824e8126a007f0169001fc12f4007f04bb001fc12e4007f04b7001fc0514007f0625001fc00fc0e49021580098085600220215813780856082a0215820980856041a0215824e8085609360215807e8085605ba021583f180b52041b08570106c17dc041b04b10106c12b4041b04a90106c1294041b04150106c104c041b049f0106c138c041b04a30106c1f8c041b04c502534027e016e009f825e8027e096e009f825d8027e01a6009f802f8027e07b2009f82e78027e01c6009f806f8027e01ba009f80708027e0052009f84768027e0972009f804f8083606e2020d80d6808360442020d819a80836102a020d80ba80c72035b007500d6c12dc035b03d900d6c23b4035b04bd00d6c05cc035b031d00d6c05d4035b033500d6c09a403750175825e805d608520175803a805d6096e017581ec805d6008201758019805d60e2601758403805d60e360175813b805d604f6017581388202a02e7044500b9c0e8c02e704b500b9c130402e7082700b9c156c02e704af00b9c12ac02e704a700b9c128c02e7049f00b9c127402e7049b00b9c0ba402e7007500b9c12ec02e703db00b9c12dc02e700d300b9c23b402e7040f00b9c103402e7040b00b9c102402e703bf00b9c205402e7077b00b9c1d9402e702e700b9c0cd402e7027900b9c133402e707d500b9c008c02e7027b00b9c1c6c02e70273037e4027e016e009f825e8027e096e009f825d8027e01a6009f802f8027e07b2009f82e78027e0356009f80be8027e01c6009f806f8027e01ba009f803a8027e0052009f84768027e10ce009f825c8027e10ae009f804f805ce044201738106805ce041e01738104805ce042a0173810c805ce035a017380ba805ce042601738143805ce04da017380b5805ce0eda01738430805ce020601738082805ce052201738020805ce02e60225838980896095e0225813b8089609560225840580896094e0225813880896117e0225801981c6a042704470109c09940db1) (ReplayFast.packedGroup 3 0x338251800ce093e0033824e800ce093600338460800ce095600338257800ce09760033825b800ce01b2003381b0800ce05b600338207800ce081a00338205800ce081200338192800ce008200338019809de0296027781e1809de078202778125809de099a0277803e809de0c2602778088809de022a08468125c12ec049700930125c17d4049700a5038f402de096e00b781ec802de097a00b7825c802de044200b78134806ea006308570018c17dc006304b10018c12b4006304df0018c128c0063049f0018c12740063049b0018c2304006304ab0018c12bc006304bb0018c12dc006303810018c0364006303610018c0b6c006303d90018c12f4006304b90018c103c0063040d0018c102c0063))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3810018c0364006303610018c12f4006304b90018c110c006304190018c105c00630031013bc0c3404ef0429013bc00cc04ef0221013bc076404ef01df013bc02dc04ef0269013bc087404ef00a1013bc067c04ef037f013bc1e4c04ef043b013bc190c04ef06af013bc02ec04ef027303a1400ce10ae003382fb800ce096200338256800ce09be) (ReplayFast.packedGroup 0 0x6304bb0018c12dc0063))))
def a9 : List (Nat × Nat) := [(0,0x1c407f03c01460980400104032011), (17,0x1c08d5e11c02c815807602000e8050022005), (24,0x3880fe070830015c0a304001b80800300100064022008), (25,0x1c406002b814609e03f81b80800300100064022008), (31,0x8e00f007602000e806402200b), (63,0xe2050410007f03700c005e017), (79,0xe2047023011007803841800a304c01c008203000e8064022008), (87,0x2b807c03b01800bc04c02000e806402200b), (91,0x38811807f038414609f04e8080032008), (172,0x3e415c0a3044012005c028), (185,0xe2047023011007f030017c0a304c01f808203000e8064022008), (186,0x1c408f04602200e104e810406002f00f8064022008), (208,0xe2046410007f03700c005e017), (214,0x1c408f047023011007f030017c0a304c01f80820300178064022008), (262,0xba20f90518220090028), (265,0x1fa0f907b03841b00b8), (266,0x1f20a300c8044014009), (268,0xe205041fc0ae04001fc0e203e01800bc02200b), (274,0x1c40bf04d82380fe060028c100076037010007002f010007402c014), (293,0x38806e01f00c005e02000f806401c00b)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7390091c02ec0247007b0091c195c024707490091c1354024700cd0091c233c024703f3039e400a609720029825e800a6043e0029844a800a600020029825b800a607b20029802f800a611da00298221800a608820029820b800a6082a002980148048e0502012380358048e00e201238091804e6059a0139819a804e6063a013980e1804e603b2013982f6804e60d5e01398126811e2024704b70091c12ec024704b90091c12f40247021f0091c22540247028b0091c1f84024701690091c0394024708570091c17dc024704b10091c12b4024704a90091c12940247081f0091c1264024700190091c048c027302a5009cc02ec0273013900cdc00bc0337015d00cdc0ad4033704db00cdc1f7c033701f10272400be097a002f8214800be0972002f810f800be112a002f8145800be10ce002f825b800be0886002f820c800be082e002f80ec800be04d2002f810e800be0f26002f821d800be086e002f8383800be005e019b837d8066e0d76019b83788066e0416019b820d8066e051e019b836b8066e05360724809cc0a2c027304b7009cc207c027302b3009cc13640273013f009cc1f7c11110123825c8048e097a0123810f8048e112a0123800c8048e096e0123825d8048e0516012383f08048e0356012380728048e07b6012380698048e10ce012382218048e08820123820b8048e082a0123830b8048e0c86012383a48048e052e012381548048e02460139815a804e6060a01398199804e6038601398122804e60bda0139835d804e6045e04788091c12e4024704bd0091c087c024704190091c105c0247002f0091c048c02730429009cc076404390123825c8048e096e012381058048e0422012381458048e10ce0123840f8048e05660123826c8048e027e0123818d8048e1112012381098048e078a0123818c8048e024607388017c1ac4005f04590017c070c005f01d90159400a6096e0029825d800a60516002983f0800a601ce00298072800a607b600298222800a6087e00298014800be0746002f825a800be059a002f8260800be03ea002f80f8800be0696002f81af800be01fe002f8438800be023a08ce8014c12dc005304bb0014c0a2c005307e10014c06ac005301950014c03ac005300e70014c0394005300e30014c037c005304b90014c12f40053021f0014c034c005303d90014c23b4005308670014c1114005300290017c00bc0273057b009cc12fc0273013900cdc1c4c033706f300cdc0f3c033703c300cdc02cc033702a500cdc02ec0337016b00cdc05bc0337073700cdc04fc033700b700cdc0a1c0337042300cdc084c0337015d00cdc23ec033708d100cdc209c033701dd042840576056a015d80fa80c7a027f02b3009fc07d4060d00b3825b802ce097600b383f0802ce035600b380be802ce01c600b3806f802ce07b600b38069802ce07b200b38433802ce097a00b3825c802ce10ae00b3840f802ce093200b3830b802ce0c8600b383a4802ce052e00b381f5802ce055200b380c3802ce0166013f8468804fe108e013f8413804fe095e013f8428804fe0956013f8253804fe0946013f824f804fe093a013f826d804fe0936013f826c804fe0b96013f8447804fe048a013f8461804fe03ca013f811781aea027304b7009cc12ec0273028b009cc1f84027300df009cc038c027300e7009cc03ac027301ab009cc00bc0273017d009cc0394027304b9009cc12f40273021f009cc0f6c027300d3009cc0f6402730867009cc02f4027300b9009cc010402730617009cc190c02730749009cc0a5c027302a9009cc02cc027302b5009cc0c1402730333009cc0794027301f5009cc0914027306c9009cc0c7c02730265009cc08c4110900b3825e802ce097200b3805b802ce063600b38136802ce0c3e00b38211822a2005f028b0017c12e4005f04bd0017c087c005f04bb0017c0f6c005f04b70017c034c005f03d90017c16b4005f08570017c17dc005f04b10017c12b4005f04a90017c1294005f02830017c105c005f04150017c0a7c005f01390017c04fc005f00190017c17b4005f027f0017c0104005f08fb0017c213c005f02730017c070c005f05c10017c1c84005f07130017c17d4005f02c70017c0abc005f088f0017c066c005f00cb0017c0f0c005f059b0017c126c005f00bf0017c143c005f049d0017c01e4005f059f0017c138c005f01ef0272400a6096e0029825d800a60516002983f0800a603560029806f800a601c20029825c800a6097a0029810f800a607b600298069800a611da0029814c800a604fa002981df800a60f3e002983bd800a607760029805e800a6008200298022800a600ce0029800c800a60af600298321800a60e9200298067800a60fa6002983f2800a607ca0029827f8164a00330417000cc10540033029f000cc050c003305ed000cc070c003302b5000cc070405850001825b8000607b20001802f8000611da0001825d8000609720001842b800060bee0001825880006095a0001820a8000608260001813a80006005200018000800660702001984608006609be0019816d8006606f2001981b08006601b2001982558006609460019805980066028a0019825780066093e0019824e800660936001980ae8006604de001980088006600260019800c800be114e002f807e800be06e6002f8210800be0dce002f8017809de0126027783f1809de05360277838f809de06fa02778050809de0352027780bd809de02d6027783c4809de020a02778081809de0e92027780c38211a02bb038100aec0de402bb036100aec051402bb00b300aec219c02bb04bd00aec12e402bb04b700aec110c02bb041900aec105c02bb003100aec0a0402bb006900aec01bc02bb032500aec0c3402bb022100aec076402bb042900aec09a402bb03a500aec087402bb042300aec1e4c02bb043b00aec10dc02bb045900aec1abc02bb06fb00aec1aec02bb05d700aec084402bb027300aec106c02bb028f00aec09c402bb06d700aec1ccc02bb029b00aec05740e49) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4582d680116097a0045825c8011610ae0045814180116077e004583cf801160ef6004581dd80116017a0045802080116008a012380218048e00ce012380c68048e07ce012381f28048e0bfa012383c38048e0ebe012383868048e0762012380678048e09f6012382328048e090a07508014c12ec005303db0014c12dc005300d30014c0004005303d90014c017c005304bd0014c12e4005304450014c110c005304410014c10fc005304170014c10540053021f0014c22540053028b0014c1f84005300e50014c039c005301ab0014c00a40247039f0091c0e64024702c50091c12fc024701f50091c07c4024701c30091c1324024703430091c0d5c024705ed0091c0f14024707df0091c0a7c0247) (ReplayFast.packedGroup 2 0x24701ab0091c038c024700df0091c12dc024703d90091c215c024708bf0091c0c2c024704a70091c02dc024704ab0091c0c8c024704af0091c0104024708fb0091c213c024708470091c0f0c0e250045825b801160976004583f0801160356004580748011601be004580708011607b6004580698011607b2))))
def a10 : List (Nat × Nat) := [(0,0xe203f81e00a304c0200032011), (12,0xbe05882bc14607f03881bc03c010), (20,0x3880fe07802bc1460980400104032008), (23,0x1c40b803f81ec0f0070830015e0a3050027c13a08003881b8038010), (34,0x7101800ae051826010007f03881800820300100074032008), (89,0xe203f81c20c005f028c10007f03b01c40dc05902a010406002000e0064020008), (145,0x1c40a083f81c20ae05182000fe02e0100070032008), (159,0x2c415e0a304e00a0038010), (174,0x2c415e0a304f00a003c010)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb50055c0a2c015708d90055c02ac041f04210107c0d5c041f08dd0107c1ab4041f04270107c20bc041f05bf0107c084c041f02650107c073c041f01d10107c096c041f047d0363402d6008a00b58222802d6073200b5825f802d6099200b58014802d606d200b58000802d6058a00b581cf802d6097600b581ed802d6096e00b58069802d607b200b5802f802d611da00b5825e802d6097200b58221802d6088200b5821f802d6083200b5820b802d60fc200b5832c802d601d600b58058802d60af200b5826a802d6119e00b5805a8083e0502020f80358083e00e2020f81968083e062a020f81108083e0852020f80ec8083e04d2020f810e8083e073a020f844d8083e0c6e0356805ac23b4016b0045005ac0e7c016b0001005ac0b14016b0029005ac0da4016b04b7005ac017c016b04bb005ac1f84016b00b1005ac06ac016b00e3005ac037c016b0445005ac0e64016b04bf005ac1324016b0827005ac034c016b03d9005ac1dec016b0713005ac0c54016b03c3005ac02dc016b032d005ac23ec016b084f0468402c6097a00b1825c802c6096e00b1813c802c6008200b1803f802c6065a00b180a8802c6044200b1805980e4a008b00290022c0004008b005f0022c23b4008b08670022c12f4008b04b90022c1114008b04430022c10fc008b04170022c1054008b04130022c103c008b00450058c0a2c016300b1005ac02d4041f08d90107c0aec041f034d0107c1084041f07ab0107c109c041f082f0107c16fc041f08dd0107c073c041f01d10107c084c041f02650107c096c041f047d03634011608820045822180116005200458377801160976004581ed8011600020045825b8011607b20045802f8011611da0045825e8011609720045820c80116082e004583f08011601ce004580ca80116008a020f81408083e00d6020f80388083e0412020f81668083e06e2020f819a8083e063a020f81108083e0852020f80ec8083e04d2020f810e8083e0752020f81548083e1136020f829b80d7a041301950104c05a4041300eb0104c039c041304b70104c12ec041300d30104c12f4041304b90104c207c041304990104c1114041304430104c11040413043f0104c105c041304130104c0724041303230104c0cbc041304db0104c0c14041302b50104c1964041301450104c12fc0413049f0104c10a4041304c70104c01fc041304a30104c15e4041304a70104c134c041304ab0104c12bc0413055b0104c1344041307a90104c15d4041303330104c0c84041308ab0104c06d4041303290104c16fc041305a90104c0474033501c9825b80726097601c980698072610ce01c9825e80726097201c9822180726083201c9820b80726044201c9809680726085201c980ec8072604d201c9810e807260f2601c9821d80726086e01c98357807260d7601c982eb8072604e601c980e4808260576020980a281892025b04b90096c12f4025b02210096c0654025b01690096c03ac025b00e70096c12dc025b04bb0096c034c025b081f0096c1114025b04430096c1104025b043f0096c1034025b02b30096c0c2c025b04d90096c0c5c025b06590096c0514025b049d0096c12fc025b04c70096c1894025b007f0096c127c025b02730096c15e4025b04a30096c134c025b04a70096c12ac025b04af0096c156c025b08270096c1344025b04c10096c1ea4025b05750096c12cc025b03090096c20f4025b08ab0096c145c025b03110096c04b4041307230104c17240413028f0104c0c4c0413024d011440116096e0045802f801160976004583f08011601d2004580728011601c60045806f8011601c2004580148011601a6004580008011607b20045847680116097a0045822280116081e004582068011608160045820480116008a020981d18082605d20209825a80826059a020981b880826098202098413808260ab602098257808260956020982538082609460209824f80826093a0209824d8082602720209818e80826016e0209819a80826008202098389808260782020980ee80826099a0209801c808260bba020980658201a03bb003502fa404e6088a013981d1804e6096a01398260804e6104e013982ad804e6095e01398255804e6094e01398251804e6093e0139824e804e6093601398174804e60976013981ed804e6096e01398069804e607b201398476804e6097a0139825c804e6103e0139824c804e6082e01398207804e6081a01398205804e60812013981df804e60ef60139813c804e6017201398020804e600860139826d804e6044201398059804e6072e013980a3804e60fde013983b0804e6019601398046804e6099a0139840b804e60fca013981af804e60762013981c8804e6084e0139839b804e60f4e034a8059c0784016701bf0059c09340d610045825b8011600be0045825d801160fc2004580d58011602fa004580758011601c60045806f801160052004581ed8011601a6004580008011607b2004584768011605320045843380116097a0045825c80116050600458022802ce024600b3832c802ce028a00b382bd802ce0c4a00b3803f802ce0e2600b38379802ce077200b381e1802ce027200b3830b802ce0e9200b382bc802ce016601dd81f580776030e01dd811080776041e01dd8104807760a1e01dd8094807760eda01dd810980a1a027300df009cc12dc027303d9009cc05140273007f009cc1c4c027303c3009cc0f3c027303b9009cc06ac0273057b009cc03a4027300e5009cc038c02730867009cc12f4027304bb009cc12e402730283009cc110c0273043f009cc105c02730413009cc0a94027300bb009cc05ac0273016f009cc1d8402730469009cc023402730737009cc04e403bb042900eec02dc03bb028700eec0a3403bb042300eec084c03bb082f00eec066c03bb08fb00eec00e40b35019b815a8066e03fa031e809cc06ac0273017d009cc037c02730867009cc12f4027304b9009cc0acc0273026d009cc0c2402730307009cc108c027301fd009cc084c1061) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1ab0055c0654015700e10055c12ec015708570055c2144015701810055c1f0c015707f70055c17bc108d004584478011609360045824e80116093e0045825180116094e0045825580116095e004582ad80116104e0045815780116077e004580d58011601c20045825e8011609760045825c80116096e0045820780116081a004582058011608120045805e80116008600458321801160e920045842880116019e0045840b801160fca0045813880116075a004581608011611760045828d801160ffa02b88014c00040053005f0014c23b4005308670014c12f4005304b90014c1114005304430014c10fc005304170014c1054005304130014c103c005300290022c0114015702c50055c0da40157) (ReplayFast.packedGroup 2 0x2d6111e00b5824d802d6093a00b58157802d610ae00b582fb802d6096200b58256802d6095200b58252802d6081e00b58206802d6081600b58204802d603de00b58271802d6001a00b58002802d6117600b58404802d6009e00b58160802d6102e00b581388146a0157055b0055c209c0157))))
def a11 : List (Nat × Nat) := [(20,0x1c407f03c01460980400104032008), (34,0x1c40a083f814609004001fc0dc03e01e00c004001d00c805c020009), (85,0x6af0e205041fc0fc05182000fe059020808003a014), (88,0x1c40a083c01c20a304882000fe07001800bc032017), (89,0x1c20cf05f027c12c091), (90,0x2380fd05882bc15a0a304800f007602000e8064020009), (150,0x1c40a083f81dc0e1057028c13e09c04001fc0e204101c00c0038010), (156,0x38812e09404701fc0c0051826012207e038810406002f0100074032008), (205,0x2c415a0a304f00a003c010), (228,0x1c40a083f81dc0e1057028c14009f04001fc0e204101c00c0038010), (238,0xe2047807c02f010007c03200b), (260,0x1c40a083f81dc0e1057028c14008003f81c40820380180078038010)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ab00e6c03ac039b00e100e6c09bc039b03db00e6c034c039b028300e6c12bc039b04ab00e6c22f4039b04a700e6c08dc039b04a300e6c22fc039b014500e6c1964039b057900e6c15ec039b062500e6c09cc039b03b300e6c02d4039b06c100e6c230c039b027100e6c06f4039b003700e6c1c44039b08c700e6c0ef4039b054f03be404fe0972013f825e804fe0442013f825b804fe0976013f83f0804fe01c2013f81ed804fe01a6013f8433804fe04f2013f805e804fe0166013f8086804fe052e013f830b804fe0286013f80a280d9a021b01e10086c1ac4021b04590086c0734021b027b0086c1aec021b0295038740116096e0045825d801160fc2004580b48011601d6004580708011607b6004580698011607b2004582d680116097a0045825c80116088a004582218011608820045821f80116081e004582068011608160045820480116058e004581578011605760045844780116097e004580a2801160cb20045824d801160c4a0045803f80116098e0045824e801160766004582bc8011609a60045824f8011609460045825380116095600458257801160ab600458268801160b2e004582fe80116075e004583df822ea005f04b70017c017c005f04bb0017c1f84005f01ab0017c039c005f00e30017c00a4005f03db0017c034c005f00010017c23b4005f08670017c12f4005f04b90017c110c005f04410017c105c005f04150017c087c005f08950017c0114005f002f0086c07c4021b01c30086c17b4021b029f0086c11e4021b022f0086c02d4021b01090086c0104021b010d009fc04fc03af01e500ebc091403af06bb00ebc0a5c03af072f00ebc033c0b39013f809f8075e061201d780068075e000a01d781e28075e070e01d783238075e011e073a8086c038c021b01ab0086c12ec021b00e70086c0424021b084f0086c12dc021b00410086c104c021b04b90086c09bc021b07090086c070c021b01f10086c0654021b00ed0086c043403af060f00ebc06dc03af027100ebc057403af01d70105c04cc041706270105c0f440e6901d781a48075e071e01d781e28075e026a073480aec065402bb00e300aec037c02bb04b700aec0f6402bb04bb00aec0a3402bb035d00aec06040b89010d809f804360612010d818d80436001a010d800280436078a010d80c0804360c8a03868084c070c021301f10084c09bc021308570084c17dc021304b10084c12b4021304a90084c1294021304a10084c103c0213040d0084c102c021304090084c0574021303050084c0b4c021304dd0084c0c840213000d0084c00140213060f0084c126c021303c50084c1334021302710084c023c0e7500b58476802d6045e00b58433802d6097a00b5825d802d6097200b5825b802d6088a00b5820c802d6082600b58207802d603c200b58126802d6016600b5835d802d60d7200b58357802d6041600b580eb802d6087200b58123802d60de200b5810b802d60a2600b58219802d60892041c8017c06ac005f01950017c03b4005f00e30017c037c005f00290017c09bc005f04bb0017c0f6c005f04b70017c034c005f00010017c0f64005f005f0017c23b4005f08670017c16b4005f04bd0017c12e4005f08570017c1114005f040f0017c1034005f040b0017c1024005f02c70017c0abc005f088f0017c12fc005f049b0017c1274005f049f0017c128c005f04a70017c12ac005f04af0017c0eac005f055b0017c209c005f04c10017c0064005f02b50017c0104005f08fb0017c172c005f084f0017c0b0c005f08470017c20fc005f03c30017c2124005f06190017c1dbc005f01050017c0f9c005f02bf0017c130c005f04ef0017c08ac005f020d0017c0ebc005f061b0017c0014005f02650017c22ec005f0205042840066111e0019824d80066093a0019824f8006609460019825380066095600198257800660ab6001984138006605660019825c80066097a0019810f80066112a001980d58006602d20019825d8006604fe001980ef8006604d20019800c800be10a2002f8017802d6054a06428022c12e4008b04bd0022c087c008b08950022c0a24008b04b70022c017c008b04bb0022c1f84008b01ab0022c038c008b00df0022c0384008b00290022c0f6c008b00d30022c0004008b03d90022c23b4008b02990022c110c008b04410022c105c008b04150022c09f4008b03bf0022c02d4008b00450084c07c4021301c30084c17b40213029f0084c11e4021302ad0084c083c021300410084c181c021307f50084c01340213067f0084c23ec0213084f0084c1dbc021303e50084c1f94021307210084c191c021303b30084c1d540213010d0084c0424045305930114c1d2c0453016b03214083e10ae020f82fb8083e0962020f82568083e0952020f82528083e0942020f82078083e081a020f82058083e0812020f80ae8083e05a6020f826e8083e0642020f80068083e000a020f824d8083e0ffa04cc8022c12e4008b04bd0022c087c008b04b70022c12ec008b07e10022c038c008b00d30022c105c008b04150022c0ad4008b00450107c0104041f004d0107c0a7c041f07210107c09cc0bd900b5813e802d6097200b5825e802d6043e00b5844a802d604de00b58433802d6088a00b58221802d6088200b5820b802d6082a00b58207802d6081a00b58204802d604fe00b5800c802d6008a00b580e1802d603c200b582f6802d608f200b58117802d6049a00b58059802d60bb600b5835d802d60d5e00b580eb802d6087200b5811e810ca008b03bf0022c12e4008b04bd0022c087c008b08950022c12dc008b04bb0022c1f84008b01ab0022c037c008b00e10022c09bc008b03db0022c034c008b03d90022c215c008b05f70022c12c4008b04150022c104c008b088f0022c126c008b049d0022c127c008b04a30022c129c008b04ab0022c12bc008b0045005ac1c54016b076f005ac1314016b00ab005ac02d4041f06e10107c0a14041f07e30107c0b24041f016b0107c0414041f01030107c019c108d) (ReplayFast.packedGroup 3 0x1c7814d8071e0e4a01c782d48071e0e4e01c781478071e053a01c780e38082e0bb6020b81208082e0d76020b83718082e08a6045480e3c12f4038f04bb00e3c12e4038f04b700e3c09cc038f01c70105c1894041703650105c09040db501d7825e8075e085601d780df8075e02d201d7825d8075e097201d7825b8075e10ae01d782fb8075e082e01d782098075e081a01d782048075e115601d780de8075e0d4a01d7814e8075e0e4601d781478075e0bb601d781398075e0c4a01d784098075e0b92036480dfc050c037f014501b3402d6097200b5825e802d6044200b580df802d2039b08ed00e6c017c039b013f00e6c0784039b04b900e6c12f4039b022100e6c12dc039b04bb00e6c1f84039b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x13f80df804fe11da013f80f0804fe0972013f825e804fe0442013f81df804fe04fa013f825b804fe0976013f83f0804fe02d2013f806f804fe04de013f8069804fe07b2013f8433804fe0886013f8206804fe0812013f809f8071e100601c783b78071e039a01c780558071e085601c7841e8071e0a3201c780eb8071e0dbe01c782108071e10be) (ReplayFast.packedGroup 0 0x13f8017804fe00be013f8000804fe0052013f8022804fe016a))))
def a12 : List (Nat × Nat) := [(12,0xe205041fc0f0070830015e0a304f824010007f03880f8038010), (23,0x1c407f03c015e0a304c02000fe07102080c0040019), (34,0xe203f81800ae051824010007f038810406002000e8064020009), (90,0x1c407f03c019e0c0051827c130091), (132,0x96038419e0b1057828c13c09101e00ec06001e00e0064020009), (134,0x11c07083781b00be058827c12c09101e008003a014), (159,0x7101fc0f0058828c13e09804001fc0e2041018008003a019), (174,0x7102820fc056028c13c09804001fc0ac03c0160080032016), (223,0x19c0ae05181fc0e206f), (235,0x38814107f03f419c0b105702b41460a004e024411008003f81c407c030)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdf00e9c12ec03a703db00e9c12f403a704b900e9c215c03a701cd00e9c079403a7020900e9c23ec03a705cb00e9c213c03a7039500e9c230c03a7018100e9c1714108d01cd80d58073601c601cd825e80736097601cd825c80736096e01cd8182807360b9603128041c0724010701ab0041c05a4010700e30041c037c0107026f0041c12dc010703d90041c219c010705ad0041c12f4010704bb0041c12e4010708570041c11140107040f0041c22fc010703230041c0c2c010704a70041c0104010708fb0041c172c0107084f0041c0794010704ab0041c0d9c010704af0041c08bc010703ab0041c211c0107083f0041c0f0c010708490041c0414010703e70041c18640107076f0041c0db4010704ef0041c1aec010701590041c090c0107008300e6c16a406c901c980d580726032a01c980718072601be01c9843380726097601c9825b8072610ae01c9822280726087e01c9820780726028a01c980df8072606d601c9845f80726064601c9818580726045e01c9825f80726094e01c9847d80726109e01c980f28072611ca01c9825580726095e01c981d5807260ab601c9842380726107e01c984138072609a201c9842480726020a01c9830c80726098201c983d48072606da01c9835c8072604ca04b2809fc06ac027f0169009fc03ac027f00e3009fc037c027f026f009fc12ec027f03db009fc12dc027f00d3009fc0f64027f05ad009fc12f4027f04b9009fc0a0c027f0415009fc104c027f040f009fc1034027f040b009fc1024027f02c7009fc0abc027f02bb009fc0ad4027f0491009fc0514027f0659009fc01fc027f0579009fc1894027f08fb009fc172c027f084f009fc0774027f02b7009fc0ecc027f059b009fc22ec027f0421009fc1b9c027f076f009fc0ebc027f029b009fc13bc027f0725009fc16a4027f0597009fc141c0e99012d8096804fe03be01c88022c00bc008b04b70022c017c008b04bb0022c1f84008b01ab0022c03ac008b00e90022c037c008b00e10022c00a4008b026f0022c0f6c008b00d30022c0004008b03d90022c23b4008b04bd0022c12e4008b04450022c110c008b04410022c10fc008b03bf0022c0114027f013f00e6c071c039b014500e6c1964039b007f00e6c15e4039b062500e6c15ec039b080300e6c09cc039b04bf00e6c131c039b04d300e6c073403a701d700e9c074c041701d50105c09c4041707110105c033c041700cb0105c1d24041700bb0234407560d7e01d580ea81b3a03a704b700e9c12ec03a707e100e9c037c03a703bf00e9c0f6403a7014500e9c01fc03a7076f00e9c034c03a701ab00e9c15ec03a704bd00e9c12e403a7062500e9c03ac03a7057900e9c196403a7004500e9c05a403a700e900e9c038403a7026f00e9c0f6c03a7029900e9c16b403a7028300e9c105403a7041300e9c074c041702ad0105c082c041f06df0107c1084041f06e70107c0a6c041f07250107c16a4041f07270107c1d34041f05070107c165c041f03f902fe4082e097a020b82158082e0766020b81df8082e0506020b820b8082e0826020b84558082e037a020b80fe8082e0d4a020b814e8082e0e4e020b81058083e102e020f83f28083e075a020f81db8083e067e020f816f81502041704bd0105c12ec041704b70105c032c0417004d0105c17cc033501d7813e8075e035601d780718075e01c201d7825d8075e066601d784288075e0c0e01d7847d8075e109e01d784138075e07ca08d080e9c110403a704b700e9c12ec03a707e100e9c03ac03a703d900e9c034c03a7014500e9c01fc03a7057900e9c12e403a7065900e9c110c03a7044500e9c06ac03a7057b00e9c12fc03a704c700e9c134c03a704bd00e9c189403a7027300e9c0efc03a7016900e9c03a403a700e300e9c0f6c03a705ad00e9c10fc03a7041500e9c104c03a7083300e9c10ac03a701d700e9c074c0417020b0107c1b7c041f04210107c1b9c041f029b0107c1c9c041f020f010bc156c042f04d1010bc165c042f03f902fe4083e028a020f83928083e050a020f820a8083e0826020f84618083e11a6020f801e8083e01ea020f83f18083e0ba603308105c10fc041704170105c104c041708ab0105c1a940417029d0105c1c9c0417020b0107c156c041f04d10107c165c041f03f702fe4082e1186020b82e48232203af027d00ebc06ac03af016900ebc038403af086700ebc12f403af04bb00ebc12e403af041500ebc104c03af040d00ebc102403af01d70105c1b7c041704210105c1b9c0417029b0105c1c940417028f0105c176c041706c10105c0904041702710105c1aec041707110105c0a5c041700cf03974073601be01cd840180736077e01cd80d580736032a01cd807080736097601cd81ed80736096e01cd81ec80736030201cd83e1807360f5201cd82f7807360b8a01cd826882342038f027d00e3c06ac038f00e300e3c037c038f00e100e3c12ec038f04b700e3c215c038f08bf00e3c0c8c038f04a700e3c181c038f07f500e3c23ec038f084f00e3c12ac038f03e500e3c211c095d013f802f804fe0002013f8014804fe005e013f8022804fe077e013f825b804fe0976013f83f0804fe01be013f8070804fe04de013f81ed804fe01a6013f81ec804fe11da013f8433804fe097a013f842b804fe0bee013f820b804fe0826013f80f0804fe016a013f80df804fe027e01c780e380736100601cd83b780736039a020b82578082e0156020b82158082e0416020f81478083e046a020f811b8083e0ba2020f82678083e053a020f809a8083e0d4603508105c0f6c041706bd0105c09c4041707110105c1c34041700cf0105c0a540417077f0105c0a5c0d7501cd825e80736097601cd825c80736096e01cd825580736117a01cd825380736046e01cd845f807360d8601cd813981892038f03bf00e3c06ac038f00e100e3c12f4038f04bb00e3c12e4038f04b700e3c02f4038f007f00e3c1d24038f00cf00e3c205c038f07e500e3c09c4038f036500e3c08d40d79) (ReplayFast.packedGroup 3 0x44100e9c110c03a706ef00e9c04b403a7029900e9c04fc03a7008300e9c082c03a701dd00e9c06ac03a7084f00e9c072403a704bd00e9c12e403a7062500e9c0ecc03a7027300e9c01fc03a7026f00e9c074c041f022f0107c083c042f06c3010bc20c4042f01e501304083e04de020f842b8083e0bee020f82588083e095a020f82548083e094a020f840f8083e041e021783078085e09b2021781308085e070e0217824e8085e03fa021780068138a041f00e70107c12ec041f02710107c06f4041f02610107c0574041f01b70107c0234041f07b10107c1b2c041f013501c74082e025a020b81828082e03ca020880e9c23b403a704b700e9c0f6403a7012d00e9c06ac03a7019500e9c038c03a7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x20f82228083e039a020f81708083e1186020f80f28083e048a020f82cd8083e0ab6020f84238083e0e2a020f83b78083e104e020f80828083e0706020f82608083e0986020f811b8083e04ca06c680e9c12dc03a704bb00e9c034c03a7005f00e9c1f8403a700e300e9c23b403a703db00e9c00a403a7002f00e9c011403a703d900e9c000403a7) (ReplayFast.packedGroup 0 0x20f806f8083e096e020f81ec8083e10ce020f842b8083e0506))))
def a13 : List (Nat × Nat) := [(34,0x1c407f03c014609804001fc0e2041018008003a019), (65,0x38814107f038415c0a304f024410007f03880f006002e0100070032009), (150,0xe205041fc0ee07082b814609f04001fc0e204101c00c0038010), (159,0x1c40a083f815c0a304f024010007f03881800820300100064020009), (227,0x1c40a082b814609e04c02000fe041017008003a019), (228,0x38814107082b814609e04882000fe0710378080038019), (230,0xe205041fc0ce051827813808003f81c404001c), (233,0x1c407f03f01e00a304c02000fe07102080c0040019), (234,0x1c20b00488238118088), (235,0x1c40a083f014609e04001fc0f8059020808003a019), (261,0x1c40a083f81dc0e1057028c12208003f81c40820380180078038010), (263,0x38814107f03f41c20ce051827812208003f81c80e205a02b013804001c00c8058014006)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4c90041c209c0107039f0041c12dc0107005f0041c12ec010707e10041c06ac010700e30041c037c010700e10041c09f4010700710041c020c0163032d0058c181c016307f50058c23ec0163084f0058c0f9411a1008380388020e077e0083813e8020e0032008382228020e07320083825f8020e0992008384138020e0ab6008382578020e0956008382538020e09460083824f8020e093a0083824d8020e0002008381628020e05c6008381cf8020e096e0083802f8020e0976008383f08020e01be008380148020e04de008380698020e07b2008384768020e097a0083825c8020e0886008382208020e081e008382068020e0816008382048020e0442008380f08020e016a008381c98020e08f2008380178020e06d2008380588020e02a2008383b78020e0c4a008381c28020e04e6008381d98020e006e0083811b8020e099a008382ed8020e0d82008381d68020e075e008380dc8020e0efa03568017c105c005f04150017c2254005f01c302f640066096e0019802f800660976001983f080066032a001980b48006607b60019800080066005e001980358006600e20019800c8020e059a0083819a8020e025a031c800cc00bc00330071000cc01ac00330281000cc12dc0033005f000cc12ec003307e1000cc039c00330029000cc0f6c003300d3000cc0004003303d9000cc23b4003304bd000cc12e400330443000cc110400330417000cc105400330083000cc087c00330895000cc0064021301c30084c17b4021304790084c02d402110019800c80ad2010704430041c1104010706ef0104400be096e002f802f800be0976002f83f0800be032a002f80b4800be01d2002f8073800be01ca002f8071800be0052002f8137800be07b6002f8069800be0002002f81ec800be11da002f8141800be088a002f821f800be082a002f8209800be005e008381d18020e05d20083825a8020e059a008382608020e01060131818e804c6025a0131819a804c60262013b81b8804ee03ba013b809d804fe119e013f809e804fe027e01418238805060722014182d4805060536014183728050606960141832f80506001a0141800281502027f0445009fc0e8c027f04b5009fc1304027f0371009fc04f4027f026f009fc12e4027f0443009fc1104027f0415009fc104c027f013f00a0c0d7c028306df00a0c1fcc0283042100a0c1b9c028304d500a0c0a6c0283012b0393404fe097a013f8214804fe05d2013f81d1804fe0506013f820b804fe0826013f80da804fe0d4a013f80fe804fe053a013f81a5804fe0e4e013f832f804fe001a013f800281502027b0443009ec1104027b013d009fc050409a9013b825e804ee0852013b825d804ee096e013b820b804ee0826013b82ba804ee06be013b80da804ee0b7e013b80fe804ee0696013b803b81fa2026304450098c0e8c026304b50098c1304026308270098c156c026304af0098c12ac026304a70098c128c0263049f0098c12740263049b0098c0ba40263026f0098c12f4026304bb0098c12e40263043f0098c104c0263040f0098c10340263040b0098c10240263021f0098c2254026301f10098c1c240263035f0098c0d2c0263000d0098c0014026308710098c1334026308cf0098c023c0b3d012d825e804b60852012d8222804b60746012d825a804b60982012d802f804b611da012d825c804b60886012d8220804b6087e012d820c804b6082e012d8110804b6016a012d8134804b603b2012d81cb804b60752012d83ce804b6043a012d81c8804b60552012d8098804b60b22012d83b4804b608be012d8467804b60276012d81fd81352010704450041c00bc010703a30041c12d4010704c10041c209c010704b70041c017c010704bb0041c1f84010700e30041c037c010700e10041c034c0107027d0041c020c025b03350096c181c025b07f50096c0134025b04750096c0f94025b059d0096c0fb411a1008380178020e00520083825b8020e00be0083825d8020e0fc2008380008020e059a008380228020e06e2008381748020e0746008380b48020e01da008380748020e01ce008380708020e04de008381ed8020e01a60083825c8020e05060083820a8020e08260083805a8020e10f2008381cb8020e0696008380a38020e0842008383738020e0f560083814d8020e06be008383938020e011a008382ba8020e0ffa008380958020e08d2008383ec816c2008b04450022c0e8c008b04b50022c1304008b08270022c156c008b04af0022c12ac008b04a70022c128c008b049f0022c1274008b049b0022c0ba4008b026f0022c12f4008b04bb0022c12e4008b04130022c103c008b040d0022c102c008b04090022c087c008b08950022c07c4008b07090022c0d7c008b034b0022c1ff4008b000d0022c00140999002f825b800be00be002f825d800be0fc2002f80d5800be02d2002f8075800be01c6002f806f800be0052002f8137800be07b6002f8069800be0002002f81ec800be11da002f814c800be0b5a002f825e800be0972002f840f800be0506002f8221800be0882002f8017801160dde004580228020e025a0083809f8020e0392008382bd8020e01060171832c805c600fe017182bc805c60c4a01718139805c6076601718105805c611f601718427805c603ba017180e9805c60b9601718107805c6045e01718114805c603aa01718361805c604e2017180f2805c6042e0171826c805c605a2017181c3805c611560171824e805c60b3601718007805c6075e01718006805c6062201718106805c60e2a01718277805c60b52017180b880c620453026f0114c12dc045303d90114c12ec045302290118c183c046303870118c0eb40463000d0118c085c046301fd0183408a6096e0229825d808a60fc2022980b4808a604de0229825c808a605060229820a808a6082602298138808a6037a0229836f808a6084202298373808a60536022982d4808a6042e022980db808a606a60229816f808a60a9e077c810bc0e1c042f0309010bc0ebc0ef9) (ReplayFast.packedGroup 3 0x1b82048006e0162001b81968006e11f6001b84278006e10aa001b84688006e00360049802480416020a010981f380426070a010981cd8042609de010981d7804260212012d81b4804b603ba012d8266804b6000a012d83f180d0a021304bd0084c12e4021304130084c087c021308950084c07c4021307090084c0d5c021303c501a1402c611da00b180f2802c6097a00b18214802c6073e00b1802f802c6097600b1825c802c6088600b18220802c6083200b1820b802c6044200b1805a802c604d200b180ec802c608f200b181ce802c60f3a00b1810e802c6005e00b180c0802c6071a00b1844d802c606d200b18341802c606ae00b181e8818aa010700190041c1114010703990041c12fc0107))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1b82648006e104e001b82ad8006e095e001b82558006e094e001b82518006e093e001b824e8006e0936001b80008006e058a001b81718006e073e001b825b8006e00be001b825d8006e0fc2001b80d58006e032a001b80718006e0052001b81378006e07b6001b80698006e07b2001b82d68006e082a001b82098006e081e001b82068006e0816) (ReplayFast.packedGroup 0 0x1b800c8006e0106001b818a8006e088a001b81cc8006e097e))))
def a14 : List (Nat × Nat) := [(12,0x3880fe078028c1300800388104060019), (13,0x3880fe078028c13008002080c0040019), (23,0x3f81e00ee05f02bc146091), (34,0x1c40a083f81e00af05182440fc0300100074032009), (65,0x3880fe078028c13008002080c003a019), (158,0xe8071505181c40de02f)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3b004cc0a6c0133030d004cc0214013301d9004cc1e740d4d0083825b8020e00ee008380a28020e09760083806c8020e097a008380d28020e02c6008380538020e0e46008382f98020e0e860083807a8020e019a072e801dc105c007704bd001dc109c00770413001dc1a940077029d001dc0d84007704b7001dc01dc00770381001dc051400770857001dc17dc007704b1001dc12b4007704df001dc128c0077049f001dc12740077049b001dc2304007704ab001dc12bc0077055b001dc11140077037b001dc12fc007704bb001dc0364007702db001dc0f640077043f001dc103c0077040d001dc102c00770409001dc0f1c007703c9001dc134400770083001dc0264007704cd001dc00ec01370743004dc16ac013701a9004dc1f2c013700f9004dc03cc01370375004dc120c0137051b01bf40266028a0099825d80266096e0099806c802660972009982218026608820099844380266009e00998063802660b2a009982bc80266098e04d28041c0e04010701450041c215c010705f70041c12c4010704ad0041c137c010704a30041c127c0107049d0041c126c010708c10041c12ac010704af0041c11140107037b0041c12fc010704bb0041c12dc010700d90041c0b6c010704bd0041c12e40107040f0041c10340107040b0041c1024010700bd0041c010c010704cd0041c024c010708870041c013c010701a90041c0344010701930041c1514010702050041c0aa40107061f01bf4020609720081825e8020604420081825d8020607be008181f080206061a0081813480dfa00c304bb0030c023400c304b90030c12dc00c300b90030c0184010304690040c02a40fb10007814d8001e10ae000782fb8001e0962000782568001e09be000782518001e093e0007824e8001e09360007816d8001e07b2000782078001e081a000782058001e0812000781e88001e075e000782668001e076600078003802060e3e008181b98020602f600818129802060c42037c8010c0234004300210040c00dc0103004f0040c149c0e3d005981df8016609760059825b8016607020059806c8016607b20059825c801660e260059802c8020601420081806180206033e0081811280206017604688030c12ec00c3008d0030c12e400c304b70030c103c00c3040d0030c102c00c304090030c02e400c300430030c11a400c304cd0030c028c00c300a90030c008400c3004f02924016e096e005b81ec8016e01be005b803f81c4a0053005f0014c0064005308c10014c12ac005304af0014c156c005304450014c0dec005304bf0014c12ec005304b70014c0e04005300d90014c0004005302bd0014c0de4005303d90014c23b4005304bd0014c12e4005304430014c11040053043f0014c087c005308950014c07c4005301c30014c00bc005301f50014c0d3c0053029f0014c11e40053033b0014c0f740053022f0014c02d4005303c50014c0c94005300410014c00a400b70281002dc012400b70061002dc134400b704d3002dc131c00b70185002dc04ac00b70091002dc225c00b7005b02c140186025e0061808e801860b6e07268024c12ec009304b70024c0364009305ad0024c05b4009301190024c01ec0aad0029825b800a6064a00298020800a60676002981e2800a60976002981ee800a610ae002982fb800a6096200298256800a609be00298251800a6093e0029824e800a6093600298460800a6095600298257800a60ab600298222800a606f60029825f800a607020029806c800a6057a0029816d800a607b20029814c800a60b5a00298207800a6081a00298205800a608120029801480126061a004980248018604de0061800680186000a0061830780186099a0061813880186036e0061802980186011e006181ba801860e760061809a80186013a006180b280186018a006182c1801860eea006182d480186033200618040802fa0093033b0024c0f14009304bb0024c0f74009308c10024c12ac009304af0024c156c009304450024c0dec009304bf0024c12dc009303d90024c110c009304410024c10fc009300490030c022c00c3009d0030c15b400c307ff0030c197400c3011d0030c131c00c304d3026840126096e00498192801260082004981e2801260976004981ee8012611820049825580126095e004982ad80126088a004981bd80126097e004981c08012601b20049825e8012610ae004982218012611f600498024801860cba006182638018600c2008381e18020e108e0083830e8020e022a008380678225a00c304b70030c0f6400c305ad0030c110400c3043f0030c1c4c00c300870030c057c00c304f10030c1ffc00c305970030c134c09a10049847d80126096e004980208012607b20049804c80126034e0049838980126109e004981e18211a005303c50014c12ec005303dd0014c103c0053040d0014c102c005304090014c00a40093000d0024c0014009304cd0024c00840093008f0024c19fc0093009b039d400a6097600298026800a6077e0029813e800a6096e00298020800a6078a002981ee800a607b2002982d6800a611fe00298389800a6054e0029802c800a600c2002980af800a6108600298278800a60f8a002983f2800a611f6002982cb8119a003703bf000dc103c0037040d000dc102c00370409000dc0384003700df000dc1ff4003707ad000dc1c4c0037000502664006600be0019825c80066082a0019820980066005200198137800660032001b81458006e11ae001b846c8006e084206ac800cc12dc003304bb000cc034c00330001000cc017c003308ed000cc12f4003304b9000cc111400330443000cc11040033043f000cc1f8400330195000cc06ac00330019000dc0e7c00370399000dc0b14003704bf000dc132400370083000dc0c5400370429000dc006c0093006b0024c0cb4009302210024c02d4009302690024c0764009304790024c0e740093079d0024c00bc009301810024c0e34009303690024c199c009306830024c1964009304d50024c1014119d) (ReplayFast.packedGroup 3 0x3b824f800ee093a003b824d800ee0976003b825b800ee0702003b806c800ee06f2003b816d800ee10ce003b825e800ee082e003b8209800ee081e003b8206800ee0816003b8204800ee0dbe003b8213800ee037a003b8352800ee053a003b801d8026604de0099800680266002e009980028026606e60099826680266046e0099836280266110e0099814d8026602ce0768801dc0e0400770379001dc0d840077033b001dc105c007704bd001dc1b7c00770427001dc104c007701bd001dc1a940077029d001dc020c007704b9001dc0884007704bb001dc12dc007705b9001dc0df400770423001dc22a400770077001dc0204007703d9001dc219c00770443001dc10fc00770737001dc1b4c0077))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x83825d8020e096e0083806c8020e0106009981a780266011a009983f680266014e05f28041c12e4010704230041c12dc010700770041c219c010704bd0041c105c010704130041c109c010708310041c1a8c010700850041c0a740107029b0041c020c0da5003b819d800ee06c2003b842b800ee0bee003b8258800ee095a003b826f800ee0946) (ReplayFast.packedGroup 0 0x8381bc8020e028a))))
def a15 : List (Nat × Nat) := [(3,0xe906002a414608003f81b808003e01b80c005e02a0128064014009), (12,0xe203f81e00a304c0200082019), (13,0xb0014105180ec07003001680a404001d00d006402c012), (16,0x5601b809e03e01e00ec06002f016808003a00b), (20,0x1c407f03c015e0a304c0200060019), (29,0x1c407f03c01c20c606002c415c0a8051827c1220800278100060019), (36,0x1c405401fc0e206701800a4048016), (44,0x7101fc0c005182000dc04001800bc05402000e806402c008), (45,0x71028208003f81b806002f0100064028008), (48,0x16003880ac05181b807c03c01800bc05a02000e806402e012), (64,0x7101c20c0051827c08003d), (65,0x7101f20f007083001600a304001fc09e04001800bc052008)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5d822080176087e005d80b3801760152005d8063801760e4e005d82ba801760af2005d80958017609a2005d82638134a00b304bb002cc023400b303dd002cc12dc00b30041002cc0e0400b30145002cc215c00b305f7002cc12c400b304ad002cc137c00b304a3002cc127c00b3049d002cc126c00b308c1002cc12ac00b304af002cc156c00b30445002cc0dec00b304bf002cc036400b302db002cc110c00b30441002cc10fc00b3040f002cc103400b3040b002cc102400b307f3002cc11a400b3071f002cc01f400b3003d002cc00d400b30377002cc133400b3022f002cc0f2c00b30059002ec0df400bb05b3002ec134400bb04d3002ec131c00bb012b002ec197400bb016503934016610ce0059825e8016609720059822280166081e0059813280166088e00598429801660426005984148016604b60059823e80166086600598363801660822005981408016600b2030c801dc12e400770421001dc219c007704bd001dc105c00770415001dc104c00770409001dc109c007701fd001dc1eac007708d5001dc20c4007705bf001dc099400770853001dc073c007701d1001dc06d4007706c7001dc10d40f1d0039825b800e6064a00398020800e606c2003980a2800e610ae003982fb800e6096200398256800e609be00398251800e6093e0039824e800e609360039825d800e601b20039816d800e607b2003982d6800e6097a0039825c800e6081e00398206800e6081600398204800e606760039803b800e60b72003981be800e601060039802e800e6053a0039801c800ee001a003b8002800ee099a003b8049800ee110e003b801a800ee00a6003b8052800ee018e003b8396800ee0b1e003b80cc802fa0073033b001cc0c9400730361001cc051400730857001cc17dc007304b1001cc12b4007304df001cc128c0073049f001cc12740073049b001cc12ec007304b7001cc0364007302db001cc0f64007304bd001cc00ec00730051001cc0c3400730039004cc10a4013300a7004cc1fb40133034f004cc06d40f2d0083825c8020e08460083825d8020e096e0083806c8020e10ce008382d68020e097a008380648020e07c2008382a58020e06fe008381528084a00bb0361002ec12dc00bb033b002ec01dc00bb0325002ec010400bb0145002ec215c00bb05f7002ec12c400bb04ad002ec137c00bb04a3002ec127c00bb049d002ec126c00bb04bb002ec036400bb02db002ec0f6400bb05ad002ec12e400bb040f002ec103400bb040b002ec102400bb005d0041c0034010700050041c1334010700930041c221c010700350041c014c010700a50041c031c0107072d0041c163c01070199005f401760972005d825d8017606c2005d825e80176096e005d819d801760b72005d81be801760846005d803b80176064a005d80a28017610ae005d82fb801760962005d82568017609be005d825180176093e005d824e801760936005d806c8017605b6005d81ec8017610ce005d8028801760072005d80b380176014e005d80c9801760e4e005d839b801760536005d81e880176010a005d831380dfa007304b7001cc01dc00730145001cc12ec007300d9001cc12f40073040f001cc10340073040b001cc102400730573001cc221c007305f3001cc00e400bb005d0041c0334010704cd0041c1cbc010703c70041c06940e6d0051825b8014600ee005180208014607b20051825e8014609760051820780146081a005182058014608120051843d801460b4a00518266801460072005182b9801460ac200518053801460e26005181e781cda007704b7001dc01dc00770041001dc0f64007704bd001dc12ec0077040f001dc10340077040b001dc1024007703bf001dc019400770713001dc21ec007705a5001dc1584007700390266400de09760037825b800de01b20037825e800de007a0037808b800de0ae600378052800de035200378396800de019e072e800bc0064002f005f000bc00a4002f0361000bc0004002f02bd000bc0de4002f0381000bc23b4002f0867000bc12f4002f04bb000bc12e4002f04b7000bc1114002f0415000bc104c002f040f000bc0884002f01e1000bc02d4002f0377000bc005c006f0421001bc00dc007708d5001dc1ab400770845001dc22a400770265001dc084c0077047d001dc187c00770211001dc1b1c0077021b001dc072c0df90037825c800de08420037842f800de053600378040800de03c20037825e800de0442003781b0800de028a00378460800de095600378257800de0ab600378222800de06f60037825f800de09760037825b800de01b20037842b800de0bee00378258800de095a0037826f800de07b20037821f800de03fa003780d9800de069e00378449800de011a003781bf800de04d200378186800de006e003b81be800ee02d6003b82d9800ee09a2003b801d801460c42005183688014608060051808180146108e005180c38014600a2058e801dc051400770443001dc1104007701af001dc05fc0077017b001dc206c00770725001dc03d40e3d0037825c800de084200378142800de097a00378110800de09760037825b800de01b200378433800de088a0037820a800de082600378207800de0fc600378454800de04ca00378223800de06e60037823e800de0c3e00378364800de0e060037807d800de05520037814b800de053a0614800bc0ddc002f04b9000bc12f4002f0221000bc0e04002f0379000bc0d84002f0145000bc215c002f05f7000bc12c4002f04ad000bc137c002f04a3000bc127c002f049d000bc126c002f04bb000bc12dc002f00d9000bc0b6c002f03d9000bc219c002f0441000bc105c002f0413000bc103c002f040d000bc102c002f0409000bc0cec002f05b9000bc0df4002f0423000bc22a4002f044d000bc00ec002f0083000bc09bc002f000d000bc005c006f0005001bc0dcc006f04cd001bc08dc006f06c5001bc221c006f0037004cc0a6c01330167004cc16ec01330727004cc0d3c0133029d004cc109c0d45) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x37b0003c12fc000f04bb0003c12dc000f03810003c0364000f00010003c0af4000f03790003c0b6c000f03d90003c23b4000f02990003c16b4000f04b90003c0a0c000f040f0003c1034000f040b0003c1024000f00290003c0d84000f01450003c005c000f03250003c0104000f00390003c1084000f085f0003c0a6c000f003b0003c0d3c000f08930003c0f74000f008d0003c0dfc000f005d0003c1fcc000f04690003c1c7c000f00590003c02ec000f03b50003c00f4000f00350003c001c001f04cd0007c0f04001f03ad0007c003c00fb073b003ec069c00fb0165003ec13cc00fb0657003ec16a400fb0725003ec165c00fb050703a640176028a005d825d80176096e005d806c801760886) (ReplayFast.packedGroup 2 0x1802f8000611da000180008001e0032000781bc8001e057a000780038003e0516000f846b8003e11b2000f81b08003e0076000f805680d3a000f08570003c17dc000f04b10003c12b4000f005f0003c0064000f04df0003c128c000f049f0003c1274000f049b0003c2304000f04ab0003c12bc000f055b0003c1114000f))))
def a16 : List (Nat × Nat) := [(0,0x7101fc0f00518260100019), (27,0x71015c08003f81b809e03001780a403e016), (29,0xe203c01c20ad054828c130091), (40,0x5800e202b81500a304f02600dc03e01800bc05202000f8064024008)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4410000c10fc0003005f0000c0004000702fd0001c135c000703030001c0bcc000702fb0001c12fc0007049d0001c0364000703db0001c0f54000708e10001c127c000700db0001c128c000700eb0001c05f4000701950001c06ac000704a70001c12ac000704af0001c156c000700030003c0bc4000f086d0003c0514000f06590003c01fc000f04c70003c15e4000f04d30003c1344000f07a90003c0c04000f00190003c1d24000f076d0003c0aa4000f02ff0003c084c000f025b030f4000e00be000380008000e05e6000384708000e096e000381ea8000e0976000381818000e01b2000381ed8000e01b6000380d58000e01ce000380718000e01ba000380708000e05f6000384658000e05fa000381678000e11da0003825e8000e09720003840f8000e0506000382078000e081a000382058000e08120003810f8000e112a000380018001e050a000780fa8001e03de000784478001e05de000780038005e0016001781808005e00320017830b8005e0e920017832b8005e019a001780678005e030e0017800a8005e0fb60017845c8005e04d2001781758005e00da0017808b8005e0c92001782668005e005a0017800f8005e0e36001783e78005e0d96001783e38005e0e820017809a8005e01e20538800ac01cc002b002702924002e096e000b81ea8002e0976000b806c8002e07b6000b806d8002e0356000b80ca8002e02d2000b80738002e0302000b83d48002e0266000b83218002e0bca000b82d18002e0ba2000b83938002e02d6000b80488002e020205588003c12e4000f04bd0003c087c000f081f0003c135c000f049d0003c127c000f04a30003c129c000f04ab0003c12bc000f055b0003c12ec000f03db0003c12dc000f00d90003c1114000f02fd0003c12fc000f08cb0003c0b3c000f043f0003c103c000f040d0003c102c000f04090003c2394000f00070005c1344001702eb0005c0f340017012f0005c167c0017006d0005c192c001707350005c032c001700250005c192409990003825c8000e097a0003810f8000e112a0003840f8000e00020003826b8000e093a0003824f8000e0946000382538000e0956000382578000e0ab60003802f8000e05e6000384708000e096e000381ea8000e0976000381818000e01b2000381ed8000e01b6000380b48000e01ce000380728000e088a0003817e8000e097e0003817d8000e0886000382208000e087e000381768000e003a0003801a8000e002e000380018002e03e2000b81778002e078a000b83ff8002e0cba000b82638002e09a6000b82688002e023a000b809781c9a000700010001c0bac000702ed0001c207c000704d70001c12740007049f0001c128c000704a70001c12ac000704af0001c017c000702f30001c2384000704b70001c0f54000704bb0001c0c0c000700d90001c0f6c000700db0001c06ac000701950001c05f4000700ed0001c0394000700e30001c1114000702fd0001c12fc000702fb0001c232c000702cf0001c23b4000708670001c12f4000704b90001c103c0007040d0001c102c000704090001c223c0007006d0001c00540007000b0001c000c007305cb001cc0bd4007304cd001cc0be40073022b001cc00b400730053001cc081400730729001cc1c8400730301001cc0a5c007300bd001cc02e40073061b001cc099400730547017f400d6000200358176800d609720035825e800d6043e0035844a800d6103e0035826b800d6093a0035824f800d6094600358253800d6095600358257800d60ab60035802f800d605e600358470800d6096e003581ea800d6097600358181800d601b2003581ed800d601b6003580ca800d602fa003580b4800d601ca00358222800d605fa0035825f800d605f600358465800d611da0035821f800d6053e00358472800d6005e00358268800d6111e00358370800d6023a00358332800d60f52003582d3800d605fe00358180800d605ee00358132800d6088e0035812081c02003b04b9000ec12f4003b021f000ec0004003b02fb000ec0c0c003b005f000ec110c003b0441000ec001c003b001d001ac0ac4006b002f001ac02d408f1001d800b80076103e001d80008007609ae001d824e80076093e001d825180076094e001d825580076095e001d802f8007605e6001d847080076096e001d81ea800760976001d81818007601b2001d81ed8007601b6001d80d580076032a001d80be8007601da001d807080076088a001d817e80076097e001d817d800761196001d81678007611da001d825e8007610ae001d820780076081a001d8205800760812001d8005800760006001d826680076040a001d81808007604d2001d800c800761172001d830b800760e92001d803980076003a00358027800d605ce00358154800d6030e0035838c800d607a6003581f4800d6107200358423800d60c3e003583b580bfa002f081f000bc0004002f04d7000bc1274002f049f000bc128c002f04a7000bc12ac002f04af000bc156c002f005f000bc0bcc002f08e1000bc12dc002f03d5000bc12ec002f0303000bc0364002f03db000bc036c002f01ab000bc0654002f00eb000bc0394002f0445000bc0bf4002f04bf000bc0bec002f08ed000bc16b4002f0443000bc1104002f043f000bc003c002f0301000bc005c006b0029001ac1344006b0019001ac02fc006b0657001ac01ec006b04c702694006609720019825b8006602d60019800c800d6084602fe8014c0f240053011d039c4006610ce0019825b80066054a001980b580066042602fe800bc12ec002f04b7000bc0364002f04b9000bc110c002f0441000bc10fc002f00bd000bc02e4002f0657000bc1fa4002f06d3000bc131c002f04d1000bc046409a5000f825d8003e096e000f806c8003e0972000f82218003e0882000f821f8003e0302000f83d48003e0c86000f82d18003e09a2000f805d8003e09a6000f839b8003e098e000f81e881f72000f04170003c1054000f029f0003c050c000f05ed0003c070405f1) (ReplayFast.packedGroup 3 0x1f90001c12ec000707e10001c06ac000700e50001c17b4000701c30001c0a240007065b0001c000c000f02b90003c0b0c000f02cb0003c1f7c000f00f70003c02ec0f810003820b8000e082a000380008000e09720003825e8000e043e000383058000e096e0003814f8000e0d9a000380fc8000e0976000383f08000e0356000380ca8000e01ca0003806f8000e01ba000380708000e07b6000382f68000e04e6000381448000e0cb6000384768000e00ea000380f38000e016e000381008000e0e360003818b8000e05a2000381848000e06260003800f8000e004a0003831b8000e0292064e8000c23b4000308670000c12f4000304bb0000c12e4000304b70000c207c000304450000c110c0003))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x380738000e07b6000382f68000e0386000381448000e0cb60003806c8000e081e000382068000e0816000382048000e0006000780088001e001a000780028001e0572000781578001e05960007845d8001e078a000780c081912000704170001c1054000700010001c12e4000704bd0001c087c0007060b0001c12dc0007029f0001c1b340007) (ReplayFast.packedGroup 1 0xe096e000380008000e082e0003820a8000e09720003825e8000e043e0003814f8000e0d9a000380fc8000e0976000383f08000e01da))))
def a17 : List (Nat × Nat) := [(0,0x3880fe078028c130080), (1,0x3880fe07e02bc14609f04c02000fe06f02080c0052019), (5,0xe203f81e00c004001fc0fa07203881b808203001680a0044011), (7,0x75637687102fc17c09403f814608003f81f40e206e01c00c0052008), (10,0x4b02380ac02080f006002d0150074034011), (12,0xe203f41c20a304c01fc0ee018), (20,0x4a00e206501c00c0052008)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x29f0001c196c000705ed0001c1b34000702730001c070c000701f90001c07dc000700030003c0af4000f034f0003c0cec000f00110003c0074000f030d0003c001c004f03250013c11dc004f00410013c01a4004f02ad0013c08b4004f00270015c099c005702450015c186c005702970015c1864005706970015c112c005706870015c0aa40dfd002780348009e096e002780208009e1182002782558009e095e0027819d8009e078a0027825d8009e07ba002780088009e06f60027816d8009e01b2002781ec8009e0002002781508009e11da0027814c8009e0b5a0027825c8009e06fe002780c08009e004a002781f78009e07e20027809b8009e0ff2002783a98009e0d16002782c28009e0312002780c78009e032e002782b78009e02aa002782e38009e110a002783328009e0242074a8012c01a4004b04b70012c0104004b055b0012c0f14004b04bb0012c0f74004b00110012c1114004b04bf0012c0364004b03d90012c10fc004b04d10012c0094004f019f0013c068c004f01a50013c069c004f07130013c15fc004f05f50013c18d4004f03c1031f400960976002580c080096096e0025802080096078a002581ee8009601b2002581ec8009610ae002582e380096003e0025839b80096010e0025804580096031e002582e2800960ff60846800fc12ec003f0181000fc0f14003f04b7000fc0364003f04b9000fc215c003f0443000fc1104003f00bb000fc01ec003f0465000fc134c003f0111000fc131c003f0847000fc101c0cf10007820b8001e082a0007825c8001e097a0007810f8001e053e000783668001e03f2000784608001e0956000782578001e0ab6000782228001e06f60007825f8001e03ee0007819d8001e05120007832d8001e069e000782218001e08820007821f8001e0c16000781348001e06ee000781bf8001e0292000780a68001e000e001f82638007e09a604d0800ec0044003b04b7000ec0f64003b04b9000ec0efc003b006f000ec009c003b0555000ec1c6c003b00b9000ec012c0e250007825d8001e07ba0007825b8001e01b20007825c8001e097a0007810f8001e0302000783fc8001e0362000780c78001e06b60007805d81f7a000700010001c105c000704150001c12e4000704bd0001c087c0007029f0001c1b34000701f70001c07e4000705ed0001c070c000702730001c12ec000704b70001c0364000708ed0001c219c000708570001c17dc000704b10001c12b4000704a90001c12940007040d0001c102c000703db0001c1f84000700df0001c038c000701950001c06ac000700030003c11dc000f022d0003c001c003b02b7000ec0c7c003b02d5000ec2314003b04e3000ec01d4003b0041000ec1fec003b05f5000ec213c003b05c1000ec128c003b049d000ec0a5c003b04a7000ec126c003b061b000ec12ac003b00fd000ec099c003b04af000ec10b4108d000784768001e00020007825c8001e097a0007810f8001e082e0007820a8001e053e000782f68001e0d9a000780e18001e0816000782068001e00060007823b8001e045a0007825b8001e03f20007825d8001e0fc2000780718001e03ee000781398001e10ce000780038007604ce001d800b80076056a001d8035800760b82001d814b8186a002f040b000bc1034002f0477000bc0394002f00e3000bc037c002f00dd000bc1024002f06a9000bc09cc002f0867000bc12dc002f0075000bc0044002f085d000bc186c002f071d000bc03fc002f0297000bc089c002f029b000bc03bc002f05c1000bc1b14064d000780018001e096e000780008001e082e0007820a8001e09720007825e8001e043e0007814f8001e0d9a000780fc8001e0976000783f08001e0356000780ca8001e01d6000780738001e01c60007806f8001e07b6000782f68001e0386000781448001e0cb6000781ec8001e0506000780038005e0572001781638005e055e001781658005e056a001781e28005e03020017831b8005e0082001780358005e0ff6001784278005e0c6a001782f88005e0b8a050e8003c12dc000f04b90003c12f4000f04bb0003c087c000f04170003c1054000f029f0003c17b4000f06cd0003c070c000f040b0003c1034000f00030003c11dc000f02ad0003c0004000f01f90003c1f84000f01ab0003c0654000f00e70003c0394000f00e30003c037c000f00dd0003c0f6c000f01f70003c09cc000f02890003c196c000f02a10003c23b4000f02990003c01d4000f00110003c2174000f07830003c10bc000f042d0003c079c000f071d0003c1c6c000f00ef0003c0fec000f028d0003c00ac000f074f0003c0f14000f01530003c18d40ea50003825b8000e00020003820b8000e082a0003825c8000e097a0003810f8000e053e000383668000e03f20003825d8000e0fc2000381ed8000e03ee000382f68000e0386000381448000e0cb6000384768000e10ae000382fb8000e0962000382568000e0952000382528000e103e000382228000e0886000382208000e087e000383058000e00060007815b8001e066e0007816a8001e068a000781a08001e118a000782718001e00ea0007825f8001e0292000780a68001e09460007824e8001e098e000782538001e0936000782698001e0956000781c58001e095e0007826c8001e0ab6000781348001e09a2000781a48001e026e05e28001c12dc000700010001c105c000704150001c12e4000704bd0001c087c0007029f0001c1b34000701f90001c12ec000707e10001c07dc000705ed0001c070c000702730001c0a240007065b0001c0364000708ed0001c103c0007040d0001c102c000704090001c000c000f02690003c001c002f0011000bc0034002f0005000bc0ae4002f02af000bc0acc002f08bb000bc01c40ff9000780728001e09720007825b8001e000e0017815c8005e0566001783ef8005e00e20017805c81dea000f00dd0003c01d4000f071d0003c03fc000f071b0003c00ac000f029b0003c1ed4000f03110003c009c06a5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2b8152800ae0176002b80b5800ae0592002b8211800ae04d6002b836a800ae0536002b8127800ae114606d28013c0004004f04b90013c12f4004f021f0013c1ee4004f04b70013c2014004f04bb0013c1f84004f01ab0013c0654004f00e50013c037c004f00e10013c000c004f00d90013c0f64004f08ed0013c01d4004f00110013c06ec004f00070013c079c004f06430013c0804004f00bb0013c1f7c06110007820b8001e0826000782068001e0812000782138001e03e6000783518001e0b7e0007812a817aa000704bb0001c12dc000700d90001c12e4000704bd0001c087c000702890001c0004000708ed0001c219c000704450001c105c000704150001c103c0007040d0001c102c0007) (ReplayFast.packedGroup 2 0x5702850015c215c005705f70015c12c4005704ad0015c12a4005704a50015c0c24005702d70015c1394005700470015c12740935002780008009e09720027825e8009e043e002783dc8009e096e002784028009e0976002783f08009e0356002780728009e00060027806c8009e11da002784338009e004e002b8165800ae0c86))))
def a18 : List (Nat × Nat) := [(1,0x3880fe057828c13008003f81bc060019), (3,0x3c41760af056828c138090), (11,0x1c40a084001c20d006002a014609e04c024011e04101800a4032011), (14,0x3880a804800c005a02900e806402200e), (15,0x1d58e2e6af0e205f814608003f81f40ac03001680a404e01f), (18,0x1abc3880fe054028c13008003f81f40e406401800b405201f00c804802200e), (19,0x1c407f03f015e0a304f826010007f02080c0052019), (21,0x38812808e04601580a304e00f006002c0148080032011)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x73815b801ce063e00738116801ce00ea007382e0801ce052e061a8037c000400df08ed0037c014c00df02670037c12f400df042b0037c009c00df04b70037c201400df04bb0037c1f8400df00030037c017400df02730037c219c00df04170037c005c00df06610037c07ec00df084d0037c01bc00e702810039c01ac00e700710039c1a5400e702450182401be0472006f8133801be096e006f8402801be0976006f83f0801be01c6006f8433801be00be006f8037801ce0b8200738403801ce052e0073808b801ce009a0073835c801ce03ca03128037c0f1400df02ab0037c12dc00df08050037c12ec00df07e10037c03b400df00e70037c0f6c00df00d90037c215c00df05f70037c12c400df04ad0037c12a400df04a50037c128400df081f0037c126400df040f0037c103400df040b0037c102400df04db0037c0cac00df04dd0037c0b4c00df049f0037c126c00df04a30037c129c00df04ab0037c12bc00df006f0039c003400e700050039c133400e7008f0039c191400e706230039c0aa400e707bb0267401be096e006f8402801be0976006f83f0801be0356006f8072801be01be006f81ed801be01b2006f81ec801be0972006f83ef801be0172006f805d801be0e26006f830b801be0ee6006f81e1801be02260846802fc0d5400bf0321002fc045c0b81001781428005e01c6001784028005e04e6001784338005e096e001782068005e08160017823b8005e045a0017800b8017e056a005f80358017e0b82005f814b8186a00bb04b9002ec12f400bb021f002ec105c00bb0415002ec17b400bb01ed04254014e004e0053825b8014e100a0053825d8014e0fc2005380d58014e032a005380718014e01be005380018014e01b2005380008014e09720053820b8014e00a6005d802e8017e0cc2005f80fd8017e1096005f81398017e0072005f80358017e063e005f81998017e0842005f84208017e0c86005f80b580cc2007304bb001cc0f6c00730001001cc12e4007304b7001cc105400730413001cc00e400bf005f0037c108400df08410037c1ab400df016b0037c09bc050d005d825d8017607b6005d825b8017607b2005d825c8017610ae005d801e80176056e005d8462801760692005d818f8017600ea005d8251801760302005d8020801760ff6005d842780176094e005d82e2801760956005d8423812ba00a700270029c12ec00a704b70029c036400a700030029c201400a707e10029c06ac00a7057b0029c039c00a700e50029c0f6c00a703d90029c000400a702a10029c23b400a704b90029c0a0c00a704170029c014c00bb0661002ec07ec00bb084b002ec09cc00bb0059002ec017400df03c50037c01bc00e7006b0039c0ccc00e706430039c18dc00e706350039c02ec00e7016b0039c05b400e7050b0039c1f5c00e70655039f401be078a006f825d801be096e006f806c801be100a006f83f0801be0356006f82bd801be01ce006f8072801be01c6006f81ed801be07b2006f825c801be0506006f802f801be0176006f80b5801be02da006f83eb801be0e7e006f8036801be0c6e006f831a801be0a1606548036c0ccc00db03950036c045c0b81005f825d8017e096e005f806c8017e097a005f83218017e0e92005f81998017e019e0806802ec12ec00bb04b7002ec0d7400bb0355002ec0c8400bb011702434016603f6005984258016609720059825e80166043e005982218016608320059820b8016608260059820680166084e00598452801660b7e005980e280166036a005980ab801660f22005983c98087200a70053002cc009c00b304bb002cc12dc00b300d9002cc000c00b30805002cc1f8400b301ab002cc15ec00b30195002cc039c00b300e3002cc037c00b303db002cc0f6400b30001002cc0a0c00b3004b002cc0abc00b302cb002cc0ad400b302b9002cc060400b30643002cc010400b3006b002cc1fec00b3084f002cc0f1400b30637002cc05b400b305c5002cc18d40a1d005380138014e096e005384028014e0976005383f08014e0356005380ca8014e01ca005380718014e01be005381ed8014e00060053806c8014e09720053825e8014e043e005380008014e04ea0053803a8014e0022005382168014e085e005380258014e03ce005381468014e0c860053805d81f7a009704b90025c12f40097021f0025c0a24009704150025c10340097040b0025c196c009701f30025c095c0097047704254009e096e002784028009e0976002783f08009e0356002780ca8009e01be002781ed8009e00060027825c8009e097a0027810f8009e0002002784768009e10ae002782fb8009e0962002782568009e0952002782528009e082e0027820a8009e0f72002783058009e004e004b801e8012e056e004b816a8012e09c6004b803a8012e093a004b801c8012e0936004b81348012e000e004b81838012e07160336801ec1084007b01f7046f400e609760039825b800e601b2003981ec800e609720039842b800e6068200398462800e6069200398251800e6030200398321800e6090e00398253800e6017a003980b7800e6021e00398255800e60b8a00398423812ba006b04b9001ac12f4006b021f001ac1ee4006b0289001ac219c006b0419001ac105c006b0415001ac104c006b0427001ac196c006b08a5001ac07cc006b0007001ac1a8c006b01d9001ac077c006b0259001ac0874006b0511035c4009e00020027825c8009e097a0027810f8009e0f720027825b8009e100a0027825d8009e0fc2002780738009e01ca0027806f8009e01c2002781ed8009e01b2002781ec8009e11da002782d68009e004e00358134800d6000e00358016800d605660035815c800d6077e00358038800d6078a00358277800d60546003583db800d60582003583f2800d6019606228016c12ec005b03db0016c2014005b04b70016c0f64005b04b90016c01d4005b00110016c00ac005b03c50016c1f7c005b064b0016c02e4005b00790016c1dec005b07130016c0f04070d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8670013c12ec004f04b70013c2014004f07e10013c038c004f00270029c014c00df02670037c01bc00fb0073003ec01ec00fb0281003ec01ac00fb0071003ec1a5400fb02450182401ee00e6007b811c801ee03f6007b820b801ee0cc2007b825d801ee07b6007b8402801ee096e007b806c801ee00ba007b8139801ee07b2007b8433801ee0972007b803d801f60b82007d8403801f6052e007d808b801f6009a007d835c801f603ca0312803dc105400f70413003dc0c7c00f70421003dc210400f705f9003dc1ab400f70331003dc0a6c00f70251003dc09bc00f7078b003dc041c064d00738402801ce00ba00738139801ce10ce0073825c801ce096e00738206801ce08160073801e801ce08ee) (ReplayFast.packedGroup 2 0x6b0053001ac0cec006b04b9001ac12f4006b021f001ac1ee4006b02bd001ac0174006b0273001ac219c006b0443001ac1064006b0417001ac00d400df034f0037c007400df030d0037c10a400df01d90037c077c00df021d0037c1e4c00df023b0037c09240b99005380fc81a02004f00010013c23b4004f))))
def a19 : List (Nat × Nat) := [(11,0x38814108003c41c20a304f026012008f02080c0052019), (19,0x3880fe057828c13008003f8104060019), (22,0x71025812808e04601580a304e026008203e01800a4032011), (26,0xe203f81f80f107082bc1500a304f8100060019), (28,0xe205f82f811e08c03f81f80ce058028c13c09804001fc0dc041014008003200e), (30,0x3c416e0af054828c130090), (37,0x7101e20af056828c13c090), (41,0x3880f1070830415e040), (44,0x3880fe07e03c41c20af056828c13c091), (46,0x1c407882bc14608e), (47,0x8f03381580a304f01fc082037016008003200e), (54,0x8f03f019c0a304f01fc0f804101b808003200e), (57,0x1c408f04001e20e1057828c13c0980480104050019), (61,0x71023c100078838415e0a304f026010007f02080a0040019)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x658032801f60cb2007d803b801f610c6007d80ba801f60cc6007d82bf801f60f0a007d8197801f605a6007d80218150a00f30285003cc12dc00f30805003cc12ec00f307e1003cc03a400f300e5003cc037c00f300d3003cc215c00f305f7003cc12c400f304ad003cc12a400f304a5003cc128400f30815003cc071c00f304dd003cc0b4c00f3049b043b401be082e006f8209801be084e006f82df801be03d606a48034c000c00d308ed0034c01bc00d300750034401be0972006f825e801be0442006f825b801be100a006f825d801be0fc2006f80d5801be01d2006f8072801be07b6006f8069801be07b2006f82d6801be088a006f8221801be0882006f821f801be058e006f8447801be0576006f8013801be097e006f824d801be0cb2006f803b801be10c6006f8134801be093a006f8263801be0566006f824f801be09a6006f8251801be094e006f8255801be095e006f82ad801be09a2006f81e4801be0fd6006f81fa817f200d304b90034c12f400d302210034c12dc00d308050034c12ec00d307e10034c039c00d300e50034c037c00d300dd0034c038400d303db0034c034c00d300010034c23b400d304170034c104c00d300110034c009400d300b70034c09cc00d3002d0034c109c00d300650034c015400d302710034c16fc00d301eb03524019600220065814280196096e00658402801960976006583f08019601d2006580728019601be0065806980196000600658476801960246006584668019605a20876802ac1dec00ab0817002ac09e400ab027b037e4009e0976002782228009e058e002784478009e0576002781658009e097e0027824d8009e03020027824e8009e10ca0027824f8009e0ab6002782518009e095e002782558129a004b04b70012c12ec004b00d30012c23b4004b04bd0012c105c004b04130012c0044004b071b0012c02dc004b02710012c00b4004b04270012c16fc004b01eb03524000e0002000384768000e0006002580128009e00a603808012c12dc004b00030012c0094004f03350013c0104004f04bb0013c035c004f04450013c0e8c004f04b50013c1304004f08270013c156c004f04af0013c12ac004f04a70013c128c004f049f0013c1274004f049b0013c0ba4004f00010013c0174004f02730013c12e4004f04bd0013c087c004f08ed0013c219c004f081f0013c110c004f04190013c105c004f08050013c1f84004f006b0013c037c004f00e30013c0394004f08070013c17d4004f072b0013c09ec004f004d0013c0154004f02970013c1364004f04290013c0874004f00470013c0b34004f003d0013c009c06950047811c8011e03ca0047835c8011e0d76004781338011e086e07928013c0a14004f04b70013c0f64004f02830013c2174004f08730013c15fc004f03eb0013c01e40b3500258222800960006002581d180096096a0025826080096104e002582ad80096095e0025825580096094e0025825180096093e0025824e800960936002581748009609720025825e80096043e002580008009611da0025825d80096096e0025840f800960f720025801a80096059a0025801e80096114e002584028009607b6002583f08009600ea002581a58009601c20025806f8009601ca0025802380096016e04d88001c12e4000704bd0001c087c000700010001c23b4000704bb0001c12dc000708570001c17dc000704b10001c12b40007081f0001c1264000704170001c1054000704130001c0364000700030012c009c004b00530012c137c004b04a30012c127c004b00350012c136c004b00250032c0cec00cb04210032c07dc00cb08410032c17e400cb05d50032c0df400cb029b0032c094400cb03770032c05ac00cb03730032c045c00cb07310032c041c00cb01af036840096096e0025840f8009609320025800080096004e0025801a8009610ae002582fb800960962002582568009611da002580298009609be0025825180096093e0025826d800960082002580018009609760025806c8009600ba002581398009610ce0025825e80096082e00258012801960cc2006580fd8019606ee0065808b8019600d2006582158019604ce0065842680196069e006581e28019600de0065839580196050200658032801f60d2a007d812280c3200df04bb0037c0f7400df02ab0037c12dc00df00d90037c12f400df009d0037c068c00df072f0037c0aa400df00cd0037c1eec00df062301ba401a6103e0069824c801a610ae006982fb801a6096200698256801a600a60069826f801a609460069824f801a609b60069820b801a60cc2006981bb801a6022e00698460801a6095600698257801a60ab600698222801a606f60069825f801a609760069825b801a601b2006982d6801a6088600698220801a6087e006981bf801a600b2006981f0801a60302006982c5801a6069e006982c4801a6034e006980d8801a6078a0069831a801a60ff200698263801a609a604d08012c0a14004b04b70012c207c004b04990012c0004004b00270012c00d4004b08570012c17dc004b04b10012c12b4004b08ed0012c014c004b04df0012c128c004b049f0012c136c004b00410012c2304004b04ab0012c12bc004b037b0012c0b6c004b00030012c12ec004b00d90012c0174004b02730012c219c004b04bd0012c12e4004b04450012c103c004b040d0012c102c004b004b0012c11dc004b02bd0012c229c004b034f0012c08b4004b00690012c0074004b030d0012c009400df037f0037c099c00df02450037c186c00df02970037c186400df06970037c112c00df06870037c0aa40dfd0025825d8009607ba0025803480096050a0025825b8009600820025806c8009607b20025825c80096030200258012801be026e006f83fc801be0b0a006f80c7801be0c86006f805d81f7a006b08ed001ac014c006b005d001ac09cc006b04b9001ac12f4006b021f001ac1ee4006b003d001ac0af4006b033b001ac00d400df02690037c0c3400df00070037c0074069d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x110032c12dc00cb08050032c12ec00cb07e10032c039400cb00df0032c034c00cb00030032c23b400cb08850032c1dec00cb00ab0032c09e400cb04af0032c02cc00cb04ab0032c230c00cb04a70032c22fc00cb0151002d4004600d2001180088019600d60065803a80ad2002300690008c12dc002308050008c12ec002307e10008c0394002300df0008c000c002303d90008c004400cb02b50032c0aec00cb00410032c01dc00cb04910032c1c4c00cb03cf039b40046050a0011825b80046100a0011825d800460fc2001180d58004601d2001180728004601c60011806f8004601ba001181ed8004601a6001180018004607b200118476800460972001181418004600220065803c801960246) (ReplayFast.packedGroup 2 0x1a6096e00698402801a60976006983f0801a6032a00698074801a601c2006981ed801a601a60069825e801a6082e00698209801a6084e006983d2801a600de00698101801a604e200698351801a6102e0069814e801a60196006983018236a00cb03bf0032c12e400cb04bd0032c088400cb))))
def a20 : List (Nat × Nat) := [(1,0xe203f815e0a304c0200060019), (8,0x7101fc0a304c024010007f02080c0052019), (18,0x38812c094047023011007f03c414609f04c0104060029010006402200e), (19,0x7101fc0fc057028c12008003f8104052010), (26,0x3880fe07882bc14609f04c0100060019), (35,0xfe07d83c41d40e106f036013a091), (42,0x8e03841800be04f826011c04101f00f006002000e8064018008), (50,0x7101fc0fc051827c13008003f81040600290100074032008), (52,0xe203f01e20ae056828c1380910400104060029010007403200e), (55,0xf105d82b414608c)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4f806f8013e01c2004f825d8013e07b6004f825b8013e07b2004f84338013e10ae004f82fb8013e0962004f82568013e0952004f82528013e0886004f820c8013e082e004f82098013e081a004f82048013e084e004f80378013e04e2004f82f58013e102e004f83868013e0466004f812a8013e04f6004f81de8013e009e0065814a801960d460065810e8019603fe006583c980196118a0065815b8019609c6006581248019609460065824e801960dea00658253801960936006581358019609560065807e80196068e0065831780196015604ae8008c0efc002300df0008c12e4002308570008c17dc002304b10008c12b4002304a90008c139c002308bf0008c0aec002303390008c129c002304210008c12ac002308b30008c12bc002300ab03cf400160006000580008001611da0005843380016002200058002801960502006580358019600e20065803b8019600fa006580328022e04ce008b812281a5200ef0239003bc219c00ef00770045c099c011706b90045c1a540117023f022a401de09720077825e801de044200778433801de08860077820c801de082e00778006801de0852007780ec801de043a00778023801de049207928006c12ec001b081f0006c1114001b030b0006c1364001b03170006c0c6c001b049d0006c12fc001b01810006c127c001b08650006c128c001b055b0006c129c001b04af0255400160022000580008001611da0005843380016000a000d813380036001a00778122801de03ca06948006c0004001b08ed0006c0014001b02670006c003400ef0011003bc08e400ef04b7003bc201400ef04bb003bc1f8400ef00eb003bc038c00ef00e1003bc034c00ef0003003bc0f6400ef0867003bc16b400ef04b9003bc019400ef0041003bc020c00ef00770045c02fc011702a50045c05ac0117004d0045c0c64011704230109401360976004d830380136009a008b814a8022e0b3a008b814b81bd2010701c7018540196096e00658402801960976006583f0801960356006580748019601ca006581ed8019601a6006581ec801960b5a0065825c80196103e0065824c80196088a006582218019608820065821f8019609b6006581978019606460065818280196093e0065825f801960cb20065803b8019610c60065825180196098e006582538019609a60065825580196095e006582ad8019609a2006581e4801960fd6006581fa817f2000b000d0002c23b4000b00010002c0044000b02390002c0a14000b04b70002c2014000b04bb0002c1f84000b01ab0002c0654000b00eb0002c03a4000b00e50002c038c000b00df0002c0f6c000b00d30002c000c000b03d90002c16b4000b04bd0002c12e4000b02830002c0194000b007d0002c0104000b084f0002c23ec000b00830002c1964000b00770002c218c000b087b0002c02fc000b05a50002c0ff4000b016b0002c021c000b015d0002c0f14000b08010002c1fb4000b06010002c1ddc000b00050045c09ac011703f30045c0b940a19008780da801ba010708570041c22fc0107036f0041c129c010701810041c1714010704ab0041c211c095d007d825d801f6103e007d824c801f6088a007d826d801f6065e007d8191801f60666007d824f801f6097e007d80c0801f60946007d8432801f6094e007d82ad801f6095e04aa8032c003400cb00110032c0a1400cb04b70032c201400cb04bb0032c1f8400cb01ab0032c065400cb00e90032c039400cb00e30032c037c00cb03db0032c034c00cb00030032c0f6400cb00010032c12e400cb02830032c019400fb030b003ec0c1400fb031b003ec0c5c00fb02d1003ec196400fb0077003ec218c00fb0041003ec213c00fb08fb003ec060400fb0651003ec17140a1d0065825b80196100a0065825d801960fc2006580d58019601da006580718019601be006580708019607b6006580698019607b2006580e38019600ca007d8316801f600d2007d803c801f60082007d8427801f60fea007d80ae801f60a3e01d6803cc16b400f304bb003cc215c00f305f7003cc12c400f304ad003cc12a400f304a5003cc128400f3040f003cc103400f3040b003cc102400f304dd003cc0b4c00f30333003cc0c8400f3049b003cc1ff400f305e10266401a6077e0069825e801a609760069820b801a6084e006983d2801a600de00698138801a60cfe00698386801a606660069808580ca200cb04b70032c201400cb04bb0032c1f8400cb00e90032c038c00cb00d30032c12f400cb00690032c180c00cb00cb0032c023400cb080701904003611da000d8000800360022000d811c8003610ce000d80f080036001a00658133801960d720065834a80196047e04548006c12e4001b04bd0006c0884001b00110006c0004001b08ed0006c219c001b04430006c1064001b04170006c003400cb04290032c076400cb021d0032c011c00cb024903c9400360006000d825d80036103e000d822280036001a006581858019609b20065818d80196062e0065824e8019603020065825f80196093e00658432801960946006582ad80196094e00658257812aa001b00110006c23b4001b01e10006c09fc001b00010006c08e4001b02750006c12dc001b08050006c12ec001b07e10006c03a4001b00e10006c0f6c001b00d30006c000c001b04bd0006c0a0c001b040d0006c1024001b00650006c09bc001b000d003cc001400f30079003ec09cc00fb06c1003ec176c00fb0271003ec1e8400fb0817003ec01d400fb03bd003ec032c00fb004f003ec01dc00fb07ef003ec13dc0ead007981df801e604ea0079825b801e6100a0079825d801e60fc200798074801e601c2007981ed801e601a60079825e801e6050600798034801e600ea00798301801e6019600798046801e6012600798388801e60fca0079816b8154200eb0857003ac17dc00eb04b1003ac12b400eb04a9003ac103c00eb040d003ac102c00eb0409003ac0b6400eb04e7003ac0d3400eb049f003ac1ff400eb049d003ac126c0999) (ReplayFast.packedGroup 3 0x9801f800260eca0009803280026002600098004801ae06b2006b819e801ae079a006b83bc801ae011a006b81de801ae019e006b8342801ae09fa006b8286801ae08c2006b83d780e8200cb03bf0032c12e400cb04bd0032c088400cb027f0032c001400cb04b70032c201400cb04bb0032c1f8400cb01ab0032c065400cb017d0032c037c00cb00e10032c0f6c00cb00d30032c0f6400cb00010032c0a8400cb08ed0032c0a6400cb079f0032c1dec00cb005b0032c079c00cb025d0032c17bc00cb00bd0032c054400cb014f0032c060400cb07c30032c1f4400cb03ff0032c184400cb04650032c1d1c00cb07510032c0fcc00cb012702304013e077e004f825c8013e097a004f81108013e02fa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2c70009c0adc002702af0009c0b2c002702b90009c0b24002701810009c1f0c002707f70009c194c002705df0009c20ec00270103028740026096e0009825d8002601a60009825c800260cb2000981df80026000a00098402800260fc2000980be8002601ce0009806f8002601c2000981ed8002607b2000980008002605420009825e800260506) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x10004c000c001308050004c1f84001300050004c0044001306590004c0efc001301ab0004c0654001300e10004c0f6c001303d90004c16b4001302830004c00240027) (ReplayFast.packedGroup 0 0x1304b70004c12ec001300d30004c12e40013))))))
def a21 : List (Nat × Nat) := [(2,0x3880fe051826010007f02080c0052019), (4,0xe203f81f80f8056028c13e09804802000fe041018008003a019), (6,0x7101fc0fc057028c13808003f810405201c), (8,0xe205041fc0fc07882b814609004001fc08202e014008003a019), (38,0x1c408f04702000e106c0340138041010007c03a019), (39,0x38814107f03f01e20e1056828c13e09c04802000fe041014008003a019), (52,0xe204701f80f1056828c13c09101e008003a019), (58,0x50415c0ac05180ec06002e010007400c004), (59,0x3880fe078838415c0a3050027c12208003f810405201c), (60,0x38814107e02b014609e04e00f0070030010007803a006), (62,0x7101fc0fc057028c13c08003f810405201e), (65,0x1c40a082b814609e04e026010007f02080b8040019), (67,0x1e20bb056828c13a091)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x41818f80106068a004181a48010605aa0041819b801060082009184278024611f6009182be8024603020091831b802460b8a050e8046c12e4011b04b70046c0c1c011b031b0046c1084011b02070046c217c011b08410046c0944011b03190046c1f44061d0083825b8020e100a0083825d8020e0fc2008380d58020e02fa008380768020e01c60083806f8020e01c2008381ed8020e01a6008381ec8020e0972008380348020e0106008d821080236040e008d842f802361082008d8035802360536008d8137802360f3e008d83bd80236050e008d80eb80236017a06108041c0c7c010703490041c147c066d005780048015e000a0057825b8015e100a0057825d8015e0fc2005780d58015e032a005780758015e01c60057806f8015e01ba005781ed8015e01a6005780018015e0002005784768015e0972005781418015e082a005782098015e0086005780418015e01160057832c8015e011e005782108015e11be005780ff8015e03d2005783738015e04de005782178015e085a005781468015e00ae008d847d802360afa008d80ba80236058e008d8157802360596008d831b8143a00af04bb002bc023400af04b7002bc201400af07e1002bc06ac00af00ed002bc03a400af00e7002bc0f6c00af00d3002bc215c00af05f7002bc12c400af04ad002bc12a400af04a5002bc128400af0283002bc103c00af040d002bc102c00af0409002bc0ad400af04dd002bc0cbc00af02d3002bc0ccc00af0671002bc1f6c00af049b002bc060400af0653002bc18dc00af04cd002bc11ec00af005702874023e096e008f825d8023e01a6008f842b8023e0bee008f82588023e095a008f82548023e094a008f818f8023e056e008f816a8023e09c6008f80ee8023e02ea008f824e8023e093600fc8045c12e4011708570045c17dc011704b10045c12b4011704a90045c139c011702bb0045c048c011703390045c10841165008380008020e096e008384028020e0976008383f08020e000a008380048020e0086008380d58020e032a008380758020e01c60083806f8020e07b6008380698020e0006008381ec8020e09720083842b8020e0bee008382588020e095a008382548020e094a0083840f8020e0506008380418022e060a008b81838022e09b2008b818b8022e05a2008b818d8022e0cb2008b80208022e109e008b847d8022e0afa008b82108022e11be008b824e8022e0302008b82e28022e0a1e008b80ff8022e0c6e04e48021c0384008704bb0021c0f6c008708050021c12dc008700d30021c0f64008704b90021c1054008704130021c09f4008700650021c01c4008704210021c237c008701e90021c1b9c0087026f0021c1dec008700410021c010c00f100718402801c6096e0071825d801c601a60071818f801c6102a02b68032c09f400cb04bd0032c12ec00cb04170032c104c00cb040d0032c102400cb04270032c01bc00cb02710032c17ac00cb067f0032c095400cb031f0032c07fc0d450009800280026096e00098402800260976000983f08002602fa000981ec800260002000984768002609720009800880026001200658032801c6060e0071818d801c6084200718103801c610be00718420801c604a20071818c801c60fa2030e8032c12dc00cb04bb0032c034c00cb04b90032c000400cb03d90032c000c00cb08050032c0f6c00cb00050032c23b400cb00110032c002400cb00130032c196400cb01e10032c1f8400cb01ab0032c065400cb00df0032c038400cb02830032c0efc00cb004f0032c019400e3026f0038c01ac00e303450038c0d2400e302d50038c0cdc00e301810038c1f0c00e307f70038c194c00e306370038c143c00e305ef02f3401ae082a006b8209801ae0842006b810381ab200cb03bf0032c12e400cb00010032c12dc00cb03d90032c000c00cb04bb0032c034c00cb08050032c0f6c00cb00050032c23b400cb00110032c002400cb00130032c12f400cb02210032c1f8400cb00df0032c1e7c00cb077b0032c016c00cb00ab0032c09e400cb01510032c02cc1185004f81df8013e0972004f825e8013e0442004f84338013e0886004f820c8013e082e004f82138013e00de004f81388013e102e004f83868013e04f6004f814a8013e043a004f82e68013e049207928009c1054002704130009c0ce4002704210009c081c0027085f0009c2104002706ad0009c0a6c002702510009c0db40027026f0009c125c0f150011825c80046097a001181108004610ce001182218004608320011820b800460852001180ec8004603be0011810e800460f260011821b80046049205cc8004c0014001304b70004c2014001304bb0004c1f84001301ab0004c0f6c001300d30004c000c001300010004c12e4001308570004c17dc001304b10004c12b4001304a90004c12940013081f0004c1114001304430004c11040013043f0004c0024002303070008c0c2c002304d90008c0c5c0023031b0008c1084002308df0008c19640023049d0008c12fc002306530008c07fc0023049f0008c1394002304c70008c128c002306370008c134c002304a70008c1344002304ab0008c156c095d0009800280026096e00098402800260976000983f08002601d2000981ed8002601a6000980018002607b2000980008002611da000982d680026081e0009820680026081600098204800260022000980278002600120013800980196055e00658165801960572006583fe80196011a006582f08019611760065831681772002708ed0009c00040027026b0009c0efc002704b90009c12f4002702210009c09fc002704b70009c2014002704bb0009c1f84002701ab0009c0654002700df0009c0384002703db0009c034c002702990009c219c0027003f0009c08540027079f0009c1dec0027005b0009c079c002700ab0009c17bc002703bb0009c02f4002701510009c0604002707c30009c1fdc002704650009c230c002702970009c1d440027022d0009c1bd4002705030009c0a540c99) (ReplayFast.packedGroup 2 0x20c020c0083008d0020c021c008300410048c1084012302070048c217c012308410048c01ac0123029b0048c09440123026f0048c0a1c0123062f0048c05ac012301070048c184407110041825b80106100a0041825d801060fc2004180d580106032a004180758010601c60041806f8010607b6004181ec801060506))
def a22 : List (Nat × Nat) := [(4,0xe203f81f80a304f826010007f02080c0040019), (8,0xe203f81f80f1070828c13e09d), (9,0x78830016e0ae051826012208002080f807803801700a0040019), (32,0xe205f82f011e08c03f01e20bb05b828c13c09804882000fe06a02080e006e03001780a0040019), (33,0x38814107e03c414609e04c0240082030014008003a019), (39,0x38811c07f03f01e20e1056828c14009f01e008003a019), (43,0xe203f81f80a304c024010007f02080c0040019), (50,0x38811c07882b414609e04800a003a019), (53,0x1e20b7054828c122088), (56,0x3880a8051827812004101800a003a019), (69,0x7102820fe078838415c0a304802000fe02e0140080038019), (70,0x7102f00fc078828c13809103f80e005001c), (71,0xe2047823011007082a014609e04e824008203001780a0040019)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1154 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1154 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1154 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1154 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1154 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1154 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1154 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1154 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1154 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1154 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1154 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1154 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1154 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1154 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1154 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1154 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1154 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1154 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1154 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1154 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1154 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1154 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1154 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1154 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1154 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1154 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1154 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1154 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 8, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1154 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<1800) : outRef i%2≠0 → outRef i/2<1154 ∧ newAt (outRef i/2)=i := by
  by_cases he0_14 : i<896
  · by_cases he0_7 : i<448
    · by_cases he0_3 : i<192
      · by_cases he0_1 : i<64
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
      · by_cases he3_5 : i<320
        · by_cases he3_4 : i<256
          · have h := routePg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · have h := routePg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
        · by_cases he5_6 : i<384
          · have h := routePg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
          · have h := routePg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
    · by_cases he7_10 : i<640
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
      · by_cases he10_12 : i<768
        · by_cases he10_11 : i<704
          · have h := routePg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
          · have h := routePg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
        · by_cases he12_13 : i<832
          · have h := routePg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · have h := routePg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
  · by_cases he14_21 : i<1344
    · by_cases he14_17 : i<1088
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
    · by_cases he21_25 : i<1600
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
          · have h := routePg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
      · by_cases he25_27 : i<1728
        · by_cases he25_26 : i<1664
          · have h := routePg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := routePg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
        · by_cases he27_28 : i<1792
          · have h := routePg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · have h := routePg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<1800 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<1800 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<1800 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<1800 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<1800 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<1800 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<1800 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<1800 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<1800 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<1800 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<1800 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<1800 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<1800 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<1800 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<1800 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<1800 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<1800 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<1800 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 2, newAt (1152+i.val)<1800 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1154) : newAt i<1800 → wantedMask (newAt i)=get4 s23 i := by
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
theorem oldPg0 : ∀ i : Fin 64, outRef (0+i.val)%2=0 → outRef (0+i.val)/2<7539 ∧ wantedMask (0+i.val)=rootMask (outRef (0+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg1 : ∀ i : Fin 64, outRef (64+i.val)%2=0 → outRef (64+i.val)/2<7539 ∧ wantedMask (64+i.val)=rootMask (outRef (64+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg2 : ∀ i : Fin 64, outRef (128+i.val)%2=0 → outRef (128+i.val)/2<7539 ∧ wantedMask (128+i.val)=rootMask (outRef (128+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg3 : ∀ i : Fin 64, outRef (192+i.val)%2=0 → outRef (192+i.val)/2<7539 ∧ wantedMask (192+i.val)=rootMask (outRef (192+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg4 : ∀ i : Fin 64, outRef (256+i.val)%2=0 → outRef (256+i.val)/2<7539 ∧ wantedMask (256+i.val)=rootMask (outRef (256+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg5 : ∀ i : Fin 64, outRef (320+i.val)%2=0 → outRef (320+i.val)/2<7539 ∧ wantedMask (320+i.val)=rootMask (outRef (320+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg6 : ∀ i : Fin 64, outRef (384+i.val)%2=0 → outRef (384+i.val)/2<7539 ∧ wantedMask (384+i.val)=rootMask (outRef (384+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg7 : ∀ i : Fin 64, outRef (448+i.val)%2=0 → outRef (448+i.val)/2<7539 ∧ wantedMask (448+i.val)=rootMask (outRef (448+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg8 : ∀ i : Fin 64, outRef (512+i.val)%2=0 → outRef (512+i.val)/2<7539 ∧ wantedMask (512+i.val)=rootMask (outRef (512+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg9 : ∀ i : Fin 64, outRef (576+i.val)%2=0 → outRef (576+i.val)/2<7539 ∧ wantedMask (576+i.val)=rootMask (outRef (576+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg10 : ∀ i : Fin 64, outRef (640+i.val)%2=0 → outRef (640+i.val)/2<7539 ∧ wantedMask (640+i.val)=rootMask (outRef (640+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg11 : ∀ i : Fin 64, outRef (704+i.val)%2=0 → outRef (704+i.val)/2<7539 ∧ wantedMask (704+i.val)=rootMask (outRef (704+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg12 : ∀ i : Fin 64, outRef (768+i.val)%2=0 → outRef (768+i.val)/2<7539 ∧ wantedMask (768+i.val)=rootMask (outRef (768+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg13 : ∀ i : Fin 64, outRef (832+i.val)%2=0 → outRef (832+i.val)/2<7539 ∧ wantedMask (832+i.val)=rootMask (outRef (832+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg14 : ∀ i : Fin 64, outRef (896+i.val)%2=0 → outRef (896+i.val)/2<7539 ∧ wantedMask (896+i.val)=rootMask (outRef (896+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg15 : ∀ i : Fin 64, outRef (960+i.val)%2=0 → outRef (960+i.val)/2<7539 ∧ wantedMask (960+i.val)=rootMask (outRef (960+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg16 : ∀ i : Fin 64, outRef (1024+i.val)%2=0 → outRef (1024+i.val)/2<7539 ∧ wantedMask (1024+i.val)=rootMask (outRef (1024+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg17 : ∀ i : Fin 64, outRef (1088+i.val)%2=0 → outRef (1088+i.val)/2<7539 ∧ wantedMask (1088+i.val)=rootMask (outRef (1088+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg18 : ∀ i : Fin 64, outRef (1152+i.val)%2=0 → outRef (1152+i.val)/2<7539 ∧ wantedMask (1152+i.val)=rootMask (outRef (1152+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg19 : ∀ i : Fin 64, outRef (1216+i.val)%2=0 → outRef (1216+i.val)/2<7539 ∧ wantedMask (1216+i.val)=rootMask (outRef (1216+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg20 : ∀ i : Fin 64, outRef (1280+i.val)%2=0 → outRef (1280+i.val)/2<7539 ∧ wantedMask (1280+i.val)=rootMask (outRef (1280+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg21 : ∀ i : Fin 64, outRef (1344+i.val)%2=0 → outRef (1344+i.val)/2<7539 ∧ wantedMask (1344+i.val)=rootMask (outRef (1344+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg22 : ∀ i : Fin 64, outRef (1408+i.val)%2=0 → outRef (1408+i.val)/2<7539 ∧ wantedMask (1408+i.val)=rootMask (outRef (1408+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg23 : ∀ i : Fin 64, outRef (1472+i.val)%2=0 → outRef (1472+i.val)/2<7539 ∧ wantedMask (1472+i.val)=rootMask (outRef (1472+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg24 : ∀ i : Fin 64, outRef (1536+i.val)%2=0 → outRef (1536+i.val)/2<7539 ∧ wantedMask (1536+i.val)=rootMask (outRef (1536+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg25 : ∀ i : Fin 64, outRef (1600+i.val)%2=0 → outRef (1600+i.val)/2<7539 ∧ wantedMask (1600+i.val)=rootMask (outRef (1600+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg26 : ∀ i : Fin 64, outRef (1664+i.val)%2=0 → outRef (1664+i.val)/2<7539 ∧ wantedMask (1664+i.val)=rootMask (outRef (1664+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg27 : ∀ i : Fin 64, outRef (1728+i.val)%2=0 → outRef (1728+i.val)/2<7539 ∧ wantedMask (1728+i.val)=rootMask (outRef (1728+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg28 : ∀ i : Fin 8, outRef (1792+i.val)%2=0 → outRef (1792+i.val)/2<7539 ∧ wantedMask (1792+i.val)=rootMask (outRef (1792+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldEq (i : Nat) (hi : i<1800) : outRef i%2=0 → outRef i/2<7539 ∧ wantedMask i=rootMask (outRef i/2) := by
  by_cases he0_14 : i<896
  · by_cases he0_7 : i<448
    · by_cases he0_3 : i<192
      · by_cases he0_1 : i<64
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
      · by_cases he3_5 : i<320
        · by_cases he3_4 : i<256
          · have h := oldPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · have h := oldPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
        · by_cases he5_6 : i<384
          · have h := oldPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
          · have h := oldPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
    · by_cases he7_10 : i<640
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
      · by_cases he10_12 : i<768
        · by_cases he10_11 : i<704
          · have h := oldPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
          · have h := oldPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
        · by_cases he12_13 : i<832
          · have h := oldPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · have h := oldPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
  · by_cases he14_21 : i<1344
    · by_cases he14_17 : i<1088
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
    · by_cases he21_25 : i<1600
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
          · have h := oldPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
      · by_cases he25_27 : i<1728
        · by_cases he25_26 : i<1664
          · have h := oldPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := oldPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
        · by_cases he27_28 : i<1792
          · have h := oldPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · have h := oldPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.H2 := by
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
