import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2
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
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x32c023032bdc43072c12f2ec812e2ea412b2ea049d11e4478122c48a11c4491124078271089fe71047ff08907f91fe022171006510498125191c644190c12212641b006941a10c7832a0c70316043c10e043420a082028e0a582900a3c1fc07ec1fa06c81aa06cc1ac06ac1030408101 else 0x45ac0ca45911627369cd2731dcbc7299c8a71f1c657120a402904e482938a4241f0a0a2840e1f281ca143890a0c3870a17389ca093d34a0f3879013284ce233cf9c891f848031884b8e18b065d39f84b712acc6f12a84af35984ae129ce1212c44a8319c4ad7114e11711023432e0233) else (if page < 3 then 0x47b8c8547b1ce7732dc8e7130a20287529d287929f287d2a04a7129e4d04917247924f4be53321eb47b71eb11e61ed07ab1ecd1e413184c8131c4c147711db13112464915ce60c343490d212a30d0d2964a4dce572f82b20ac42b045a516808e91fb07441d0458c1ce04cd18903400cd else 0x50551254e4d41774fdd3e74f1d327459d0373adccf7249c504211d3d74edd3173a9cce713d02140b533974e9d3073a5cab7138f5b4c48f553d713144f01d2f744dd0e73a1ccc7305caa723dc817134e3138b92aa38bce3038f92ad4aa53bd4aad3d735e4d78360525636013d53208c89)) else (if page < 6 then (if page < 5 then 0x5975b016ce95b46be95b356c9b0d45f917c44f914545051466339a04631d8d068198c86331a016325a843fc4ffa3fc8ff36924f1a3c6cf1c6645995675d98e677199c60f982b6301837622d8255a6564961bd868619d83f568d5a256817fa5fdd7f65a7164e5695117446511e4e39122 else 0x3e5ce9c390cc8a2cf4aa120407bb19946050d282b90761ae46f2dbcd6f3dbfb6a4da6f6e9da4d6931a556e7da316f91a30683da0e6dd99e8669d9a666b5b37636d8da6db98a262858a76d6185561698546cc1b2f6161b976da1b286c9db4e6d356824a112b24b012af4ae92b04ac565e) else (if page < 7 then 0x1cdc72e1c947121c086f21b8c6d41b1069c16a05a61678599162458215e456f1594559153053e14b851d1430456114c44e112844210dc425106c4080fec3e90f683c90e8838c0dd835e444daf0455d492521545e516543c50dd3f24f9d3ce4e553484ce932a4c592da495d1f14231062 else (if page < 8 then 0x37dcdf337b0de13714dbc36bcd923518d4334f8d3a34a0d143420cfd33bcce0334cc4d312cc483114c4030dcc2c3090c1c302cc002f349e127749d827509ce27109ac268c994261897825a095725188db23608d423408ca23048b722b88a2225886b2168845209075e1d6c7561d30744 else 0x41c10402a409f75f1461512144150b140750113ff4fe937e4ddd3734db927b49e127149ad26148fd23c48e123448b922648591ce47311c947151c046e51a8435d0d343350c743010b4427c0003fa4fe53f84fd83f38fba3ec0fa13c3cf0b3c1cf033bf0ef23b74ed33b1cebc37fcdfc)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0x612d99d5f2dab169a992c649991c646d7d45df15f655114f250d4eac5088cc12ef0bba4eecb7645d080d19906624c3116f4c4c0832448d6f416891035b900b40247a631e079f3e287a531dcc753ce06042de4b753e505ff2dd0ea93a9cb6c17d050e13ec226081020207fc1f9049c115 else 0x75b1d6b75a8f4441a500f1259049389551a63918a46d217545d41b65291ca3e1840a3927e800129a57482994e5d64d59426474f25513993961099314c01ada476993d64f193b64e987c6ec1b426041b986c19b055d45b996e39b8a530989962799e262699de69fd84f667d84769b5a44) else (if page < 12 then 0x17282c6003430668797e83dd0a4b27dcd726e540152ae8ab72ac000c0070019005c0160080f2a381cd51315510f3ff49f227c538b4b7d3094a348e31d993b34ee13a14cbd32e4bc124200b54144f491d351494205085acc4a2548375fdd7d75ddd7675d5d7375c9d7175c1d6f75b9d6d else (if page < 13 then 0xbc4a45291974f1e645c65d0c2fe28f106456042f00a5103a23782f7631846d63a42bf6c102fb0a819a8651525375ed4c627e47a8665d10059e94a23ccd00423dd9d8091196129342ca31d8e463dac7873d08f46056c2c30b696250b94a5e1374a5439144b6395904675e44ce2a88a22 else 0x6addbc06071b2006393196211b4962156796de1a1b560956563a98ee6871a1f6875a6252515685ae9ab86ae5574650d98766214936d2d9cf589d94867555715209a564198e49062414d4070151055021900e50475204b541e851143da937b51e53800b043ee68f03794e0ce814e082db))) else (if page < 16 then (if page < 15 then 0x12d05ae4104a64243ca1a08705cc0974c1306650480be80430014a684b08a662d4418a061827c3de8f800a24142050d06c41b42d50b80e5f39802f40c001530504271092416309545c2096c14955c97c8585d8b05fc18f06ddc1686b419fb541157655d56265b316326985a634ced863 else 0x23a98502e2416e31402593910b411db0f763cc424818ec7f31fc862f1234a15172cd7560e0f246191b0365799eb63bd5032fcc87c409561c60d583b31f96763ba40ed09fc0e8588d8985439a4068f5a7c56fdbac5701a796e241452948e4c2910e660594c79295d839121079416f983a) else (if page < 17 then 0x4444fff3cb0e0947540081a14bd14d7d2193e94462630c1c111816c44369134265c86d50b5941610d46d625582c1dfd2dd64952e164a19473a255734f2904a39f1940247d36f75f85ab64fdba5419d93429740c600f426128e8d9637558f438142811f8c2c767f174728d9b7035b1488 else (if page < 18 then 0x39e1840624d6c1658c4a13cf16c927e0c872a3d44f63ace8812e4e833d447b53928e7d06dc1b85afd1362a1ce872a48a8a4090e7912719271efc49b6098a905f25138240c03062f56225b096ca38fcbd6068002f067819d4fb56c364913b24b78a1c4e8c8e41d9d244354cc574a3d2f2 else 0x7620e4f44ac3ec3898e513c88a49486ce503c856cb60f188c609c4984ab8e534308e2810e840c1b94a43394988e06a4c0e05610160154a8e059107b64c03a512e91a4068991e5885938293d8c205716c064bd93364f8a823978272102c9961c551165af9137102931d)))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 1 then 0x6a0084149805f01c200e42ee81930036014c01d800d0146012c003805b021202840ab81b70bc2009c14b8061036a0c7c10180ab0012007400a80050046000c005810f02fe029404d823900a201cc09d83ab01a6013400b8025006206ac04a81970a8208b402a8181008609640ff81cf008a01240238063 else 0xb200b401f802f00ba013c01e8041003201dc01480130056093c1a98213006600dc081813f017e0d3c00081af06a204b410480c5001e00440f9817b033a02240b0801f0362015c0fc85d9)
  (v >>> (15*(i%64))) &&& 32767
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x1a006801a00680178068005806801a006801a006801a0068000002800f006300c0067010800900d8017018801200c80020004003001c060019406100d403a015803f015c00f0190066016c05d00a8010007c03e011002200dc05f0044021017004a012c034007402300c40200078051 else 0x1a006801a006801a006801a006801a006801a006801a006801a003b01a006801a006801a0068004c06801a006801a006801a004c01a0068014c06801a006801a006801a006801a0068009006801a001a00cc02e01a0068006406801a000d01a006801a006801a004601a006801a0068) else (if page < 3 then 0x6c068012006801a006801a006801a006801a006801a006801a004501a006801a006800b406801a006801a006801a006801a006801a00680150068005406801a006801a006801a004e01a006801a006801a006801a006801a006801a006801a0068007006801a002f01a00680154068 else 0x1406801a004101a0068012406801a006801a006801a006801a006801a006801a006801a006801a0068001006801a006801a006801a006801a006801a006800b002701a00430140068003806801a006801a006801a004701a0068003006800e006801a006801a006801a006801a0008)) else (if page < 6 then (if page < 5 then 0x1a006801a006801a006801a006801a006801a006801a006801a006801a006801a000601a006801a0068016806801a006801a006801a006801a006801a001801a006801a006801a000a01a006801a006801a006801a006801a006801a0068016006801a006801a004d01a00680094068 else 0x1a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006800a406800f406801a006801a006801a006801a0068) else (if page < 7 then 0x1a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a0068016404f014806801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a0068009806801a006801a006801a006801a006801a006801a006801a0068 else (if page < 8 then 0x1a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a0068005006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a0068 else 0x1a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a0068)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0x1a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a0068 else 0x1a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a000b01a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a0068) else (if page < 12 then 0x1a006801a006801a006801a006801a006801a006801a006801a002b01a003901a004001a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a0068 else (if page < 13 then 0x1a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a0068 else 0x1a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a0068))) else (if page < 16 then (if page < 15 then 0x1a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a0068 else 0x1a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a0068) else (if page < 17 then 0x1a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a0068 else (if page < 18 then 0x1a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a0068 else 0x1a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a0068)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0x6b01780b4057780b405600bec05e02d015ca4223a4052027004e7017809c00f9c06e02f013ee02f013801f380bc052027bc052027003ee02f014809f08104042011c202100c804608084032011c202100e80460808403a0118403a019008e1010807c0230404201f008c1010807c0331f088c101f808403f1d088db01d807c037d807c03600bb601f00e806fb00f8074037f00e806c01719088d701b807c02f5c03e017003ee01f00b801eb80dc032017ae01f00c805f700f806402ff00c805c00f04062021008e202100880268804401a0098803c01a009a204f008803e780bc03e00f9e02f008803e7807c02200f9e011007801ef008803c00ff008803c00f3c02200f005fc02200f005c201d0088036680b402200d9a01d0088036d00e804401b3402200d005da011006802fa011006802f101480440130806402200992029008802648064022009a4032011004c9008802400f48044012007c8044012007,0xaff0ad10aa40a770a610a330a0509d709aa097c094f092208f408c60898086a083c080f07e107b30785076f0741072b06fd06d006a2067506490633060505d705aa057c054e052104f504c7049a046c0440041203e403b60388035a032d030102d302a7027a024c021e01f101c30196016a013d011000e200b400870059002c0000) else (0x18a055026811714092045002e28194092045c502a812408b4109dd0426f41097d0425b41094d0423f4108ed0423341088d0010004101f00f007003001050018004101f00f007003001050018008002080f807803801850018008002080f807803801050018008002080f00700300104081fc08203ffe03f017807ff80fc06e01ffe03f01b80bff01b80bc03ffc07e03b00fff01f80ec05ff80ec06e01ffc076037017ff02080fc03ffc08203f017c101f80bc03ffc08203f01bc101f80dc03f0407e037017ff02080fc0770407e03b00fc101f80ec05f0407e03b01bcec23f3a05d01e807c03c01d80c8035ec07602b00dcd816c03e01c00dc06402600b4d816c07601f00e006e0320134d816c07601f00e006e03200b7701f80dc02f0207102080c788104062011e2031014804788104062029820310148047880c405a011e204101880b6080c405a011c405a029008f102080c405f0406202f008e202f0148046080c405e029c405e02d008cbc2230407e031017cb4223ac05e02b005eb01d80bc057d80bc05600b,0xc450c160be70bb80b890b730b5d0b470b310b1b0b050aef0ad90ac30a5f09fb0997093308cf08a008720844081607e907bb078d07600733070506d706a9067b064d061f05f105c305950567055104ed04bf045b03f7039303650336030802da02ac027e0250022201f401c70199016b013e011000e300cd009f0089005b002d0000)) else (if page < 3 then (0x7903881a4093c40d2067014f1034819c093610a0d8425f6108fd84223fc0be04f00fdf02b813c03ffc0be057027df02d813c03ffc0be05b027e102f813c03ffc0c205f027e102f815c09f840be05b027c081f40c205dfa05d0268077e81840ba01dfa06102e8137e81840ba055fa06102e816fc8164092019f206102c806708164092019f206102c8127c81640ae019b20570248067081640ae019c205902b81278814409a011e205102780470814409e011a204f02480478814409e049c205102781268813c09a011e205102781370814409e04da785069c06e02f014009e04a023003b3c0de04f007e7817c09e00fcf037817c09f9e04f025803f3c0de051027e7817c0a204fa685069a12dda04d0228036e813408a00da204d02280376814409a045ba05102681167813409600bb604f026812f4812408a009b20490228027481640920459204702280267812408e007ae04f024811f140ca045002e2813408a005,0xb170ae90abb0a8d0a770a610a4b0a350a0709d909ab097d094f092108f308c508970868083a080c07de07b007820754072606f806ca069c066e0640061205e405b60588055a052c04fe04d004a20474045e03fa03cb039c036d033e030f02e002ca02b402860258022a01fc01ce01a001720144011600e800ba008c005e002f0000) else (0x8103e81e40e30207f03e8106040fe07d030c081fc0fa071bf85f6fe179bf85c6fe161bf853efe149bf8506fe12fbf847efe111fe07b02f80fefa179be85c6fa161be8506fa12fbe8447e81ec0b603bfe07d03d80eff81f40f605bbc85c6f2161bc8506f2129bc8447f81dc0ce037fe077033815fc81dc0ae037fe07903b80dff81e40ee057fe07903b819ee2161b8853ee214db88506e212fb884b6e2129b8847ee211db88447f81bc09e02fde06702780bff81bc0ce04fde06b02780bf881bc09e02ffe07103780bff81c40de04fe206f033813ff81c40de067e206f035813ff81c40de06bfa06d02680b7881b409a02dfa07103680b7e81c40da04dfa06d03580b7e81c40da06bf206902480a7c81c40d2029,0x89c086d083e080f07e007ca07b4079e07880772075c07460730071a070406d606c006aa0694067e06680652062405f605c805b2059c05860570055a052c04fe04d004a2047404460430041a040403ee03d803c203ac03960380036a033c030e02e002b202840256022801fa01cc019e01700142011400e600b8008a005c002e0000))) else (if page < 6 then (if page < 5 then (0x1ba0cd0628237b41ba0cd062ed833c19a0cbd90648314113d20d90648317441920c5044e4831c18a089d7067832418faa0cd0628117541920c5022e082c4142041c105e82c4083820bf05081070417e0b1020ff82fc16e09fff05f82dc15f7e0b7057827ffc17e0bb04fff82fc1760afbf05d82bc13f7e0bb05b827efc1760b7057e082fc15e09fff07d82fc1777c0bc05d82c815409a01d7d02f81780bb05902a8075f40bc05d82c815409a01d7d02f81760b20550268075fe0f705f82def81700b7059029812c036f605c02dc1640a604b00dbd817c0b7059029812c036f105882b4153e20b105782a7c41620af056d882bc15a0a9f107682c415be20e905882a7841820a104cf0828413a099e1060828413fc20a104f82678414209f04ed0827c13a099bf050827c11f7a09d04d8236fc17609f04ded827c13a09bbb04f8274137c20d90508266e4142099044ec826412e089a104c825c113ae0b704c825f5c13e09904bdb827c132097cf057827c11f9a0ad04e823724152099044c081c40c20418103e81840830207d0388106040fa071030c081f40f2041,0xcd10ca20c730c440c150be60bb70b880b590b2a0afb0acc0a9d0a6e0a3f0a1009e109b209830954092508f608c708980869081307bd0767071106e2068c063605e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x5c80e6c40635e02fa9014d1808e840433601b9900ccb805e5402b1e00f8d006c48026020f90708306020f90788386020ff0788386020ff07c8386020ff07c83c7fc1f60db05dfc83dc1b20b9f907b83a41b3fe0f706b82dfe41ee0d705bff83e41ee0b7ff07c83dc1af0107883b41630107883b41d3e20ef07682c7fc1de0cf057f883bc19e0afff07883bc19fe20ed06682b7e41d20c9054f883a41920a9f907883a4153f20f10748327fc1be0cf04ff0837c19e09fff070837c19fc20dd0668277741b60cd04ef083741b609de106e836c19bf20d90648267e41c20d904cf08364192099f90708364193f20d906b8327841b20d704cfc83841b20d7f1070834419fe20d10678327841a20cf064f8834419e0cde1068833c19bdc0de068033c1940c60477703781a00cf065023809dbe0cf047813fbc1be0cf027e7831c11e04fef067831c09f9e0cb047813f4419e08f027f6833418a08d,0xac30aae0a990a840a6f0a5a0a450a300a1b0a0609f109dc09c709b209820952092208f208c2089308640835080607d707a807790749071906ea06bb068c065d062e05ff05d005a105720543051404e504b604870458042903fa03cb039c036d033e030f02e002b102820253022401f5019f0149011a00eb00bc008d005e002f0000)) else (if page < 7 then (0xce051826009c018cc0518260098018c80518260090018c00518260080018ba0518260074018b6051826006c018ae051826005c018ac0518260058018a80518260050018a304f026003c018fe05181f8027f80a303e004fc0146070009f0028c0c0013cc0518130027900a3024004f00146040009dd028c074013b605180d80275c0a3017004eb014602c009d4028c050013a304f00780274609c00e004e8c130018009ff028c12007e0087e028c12007c0087c028c1200780085182400e6010f005182400e0010e005182400c0010cc0518240098010c80518240090010c00518240080010ba0518240074010ae051824005c010ac0518240058010a80518240050010a304f024003c010a304e0240038010a304c0240030010a3048004c0219e0c5060813c08a041e283138a044808207fc0fff607bf903cfb81dfd40ebde06fed036f481a7840c3ba05ddb02dec81675c0afa2051cd026e48126fc07f7a03d,0xb000ac40a880a4c0a1009d40998095c092008e408a80879084a081b07ec07bd078e075f0730070106d206a306740645061605e705ab056f0533050404c8048c0450041403d8039c0360032402e802ac02700234020501bc01a60190017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (if page < 8 then (0x7c02b814607801757028c0e602ef0057028c0e002ee0057028c0c002ecc057028c09802ec8057028c09002ec0057028c08002eb6057028c06c02efe056028c0fc02cfc056028c0f802cf8056028c0f002cac05181cc059c00ac0518180059980ac0518130059900ac0518120059800ac0518100059740ac05180e80596c0ac05180d80595c0ac05180b8059fc0a805181f8051f80a805181f0051f00a805181e0051500a303980a3c01500a303800a3801500a303000a3381500a302700a3301500a302600a3201500a302400a3001500a302000a2e81500a301d00a2b01500a301600a3f814609e03f007bf014609e03e007be014609e03c007a8c13c07300f78028c13c07000f70028c13c06000f66028c13c04c00f64028c13c04800f60028c13c04000f5d028c13c03a00f5b028c13c03600f57028c13c02e00f56028c13c02c00f54028c13c02800f7f028c13807e00e7e028c13807c00e7c028c13807800e5182700e601cf005182700e001ce005182700c001cce051827009c01ccc051827009801cc8051827009001cc0051827008001cae051827005c01cac051827005801ca8051827005001ca304f027003c01cfe05182600fc018fc05182600f8018f805182600f0018f005182600e0018e005182600c0018,0xebf0e830e540e180ddc0da00d640d280cec0cb00c740c380c090bcd0b910b550b190add0aa10a650a2909ed09b109820946090a08ce08920856081a07de07a20766072a06ee06bf06830647060b05cf05930557051b04df04a30467042b03ef03b303840348030c02d002940258021c01e001a40168012c00f000b40078003c0000) else (0x13802400f7004801e2803400b14012005dd86d9fe07e028c0fc07cfe07c028c0fc078fc07c028c0f8078fe05181f80e7fc0f005181f80e1f80f005181f00e1f00f005181e00e1e00a303981c3f81c00a303f0183f01c00a303e0183e01c00a303c0183801460730307f033814607e0277e033814607c02767028c0e604ef0067028c0e004ee0067028c0c004efe066028c0fc04cfc066028c0f804cf8066028c0f004ccc05181cc099e00cc05181c0099c00cc05181800999c0cc0518138099fc0c805181f8091f80c805181f0091f00c805181e0091900a30398123c01900a30380123801900a30300123301900a30260123f81800a303f0103f01800a303e0103e01800a303c01030014607302078030014607002070030014606002066030014604c0206403001460480207f02e814607e01d7e02e814607c01d7c02e814607801d7802e814607001d7002e814606001d6602e814604c01d6402e814604801d6002e814604001d7f02d814607e01b7e02d814607c01b7c02d814607801b5b028c0e6036f005b028c0e0036e005b028c0c0036cc05b028c098036c805b028c090036c005b028c080036ba05b028c074036fe057028c0fc02efc057028c0f802e,0xe050de50dc60da50d840d6c0d300cf40cb80c890c4d0c110bd50ba60b6a0b2e0af20ac30a870a4b0a1c09e009a40968092c08f008c108850849080d07d107950759072a06ee06b20676063a05fe05c205930557051b04df04a30467042b03ef03b30377033b02ff02c30287024b020f01e001a40168012c00f000b40078003c0000))))) else (if page < 14 then (if page < 11 then (if page < 10 then (0x2e416e099b905b82a7d01780b80590290129ea0bdbd05cd9828eac1474e0a3a5051ce826412b46093a3045d1821e8c10bf40f2075e6033ea073d604b015f7033809f4819c04fdc0d2067ca045012ed0328116e816c037dc0ae017b205700bf702c815ec815408bcc0af4403201500980480228013e80f403bf407a02dfa04101ec101e8076080f405bf407a03b8203d01df901c8067c80e4053c80a4033e40820398203900cc101c80a7901b80a6080e406fd402bd404be8097a80e7900af2025e4067d80dc067680a404bd00c80576013b804eb00d802e5803401758034017b006802fc01a00b9c02e0079c01e007,0x7760754073206e906d406bf06aa06950680066b06490634061f060a05f505d405c005ac058b056a05490528050704e604c504a4048304620441042d03d603b50394037303520331031002ef02ce02ad028d026c024b022a020a01e901d501c101ae019a01870174016101410121010200f000de00be009d007d005e004000200000) else (0x5d02d4da82c0da62bfdf810007f03e81b80bc03b01bdf810007f03d01d809e03ebf02000fe07d037017807c03ba002000e204101f00f0070020008df00fe07d03d01e40b803cbf01fc0fa07a038817807c02fe606b032018e086fe07e03c01c20de06e03401800a08003841bc0db06c034013b0007e03841bc0da06c03501a00ccf907903841b40d90497f83c81be0d4067824bf81e00ef075039819d40060020008203e0180082800c0040010407803801780823c04f01f008003e01a00b7103701b00c205e02c014008202d01058010006102e013c09a02000ff1419a0c9b002000c205e02e0140041e40df06a033c13e092b001840bc05c02c01400417004001c40d806802800c3841a80d10678314147d00e2e0a3f8074836418a0a8051ec835c1700b705180db8a0f806a828c0f1f80f807a8350147c20da06c828c133aa0c505e02e0147c507c028c0f0055e106f03701b00d0060f1409a049f3051f5828f9c147ca0a3dd06d826fec1ba0dbdd06d832f641ae097f706c835f741aa0c5d906a8317c81b40d606a024b6c1afb60d5d706af203501980c80628212f415a09dc105e82770417a0adbd05d8276f41760adc105e82efe4172099f905c82a6e4152099f906082e7e41720b7,0xe5b0e430e2b0e130daf0d580cf40c830c2c0bc80b8c0b1c0ac50a540a0b09c20979092208be086707eb07870764070d06c4066d061605cd05a8055f051604d9049d0461042503e8039f037c03670352033d0328030602e402c202a0027e025c023a01fe01e901d401bf017601540132011000ee00cc00aa00880066004400220000)) else (if page < 12 then (0x9c04001f40e805b01d808003a01488024009e04901800a40400110077203881a80d202901100480140060024b815c07103580f8076030017803be41e20ee0760340161b00b804f8274132096bc03e010007d03c81c40b004901c50018008003f810407803701050018008002080f006e02000fdc01e008003e81c40d005002080b7f81f00f7073035b901a80cc06401100480140060025dc0e406a03301900456903901a80cc0640115140e406a03301900454806401600a004a022009002800c00493808802400a00300122e022009002800c00486808802400a003001212022009002800c004a2808802400a00300131b17e416c036c6c5f905700bafd174415802cbf45d105400a32f18d4180040cbc63505d00eae916a413c01eba05a704f007b811bb41c0060db46af06b03500ac054db06c306b015b581a1c19c04eb5057f04e0072d415fc130018e8071507503980d4066e58717073019b8b1bb41c8064e046d906d016b761b0c1b405adb06af06a0153581a1c19804cb0009204502181080120050018009d58e820f003875639683a80d5a20cba0c802476b07c01e3b51d041e4072eae0f203971419c0c0e2830009ddac1fc07ee286ede046dbd60689d5c687d1065fd0c65dcbc637cb8635c6c5fbc685f9bf45d3bf05d1,0xee00e700dff0d830d120cc90c800c0f0bab0b470ad60a9a0a2b09e10997094d08d00886083c07f207a8075e072c06fa06c8069606640632060005ce059c0550051e04ec04ba0488043c040a03d803a6037403420310029d026b0239020701e201b0018b016801450120010800f000d800c000a80090007800600048003000180000) else (if page < 13 then (0x30015c08003881b80ce05002080f805e0200077f03000fe071037019c0bc05002080f8060020fe07803000fe07103701ac0bc05002080f8060020f2070837c1a80cf0494a015006702480e006002901200663809c03e813407802d01000740290007903b41c20d4068033c19a0c80628280130092c005702000dc04101f00f007003001780a801d4003f818408203c01c00c005e0208003f81f40dc06c02f016c09a03ef9074038419e0c906302230015c080037010407c030017809804000eb804a01000710360194070030014809002200de282ec077e40e406b03501900c505e028013e09d04a0248039800ae04001b808203e01e00e006002f013003bc419e0be05782a814c09f8f02780c204f01f008003e016008ff83c41c20de06e03341415009003401400700300148090040019008803a000e106f03541a00c59700f806e03001780a805200ec003a010407c03c01c00c806002400e806c01b0007883b81d80d0054f883a016e0af05482938a065026f02358f883901a80d106783141096004001840b004f024808003fc00c004001840bc05c028010407c03c00cf883b416e0af054f141980c8060028c081dc0be05782a814c08ecc04e024011a08a0425e01f008003e81e40c205701c00def80fc04001f40e806102d80f00777c08e027010007d02d80f007602000ef883b01d00d006782bc15b1004801c40c203000f804401c00ccf05f02c015e0aa05350018007102080f80780380104b815c06e02080f805e02a008803b0010007903881b80a004101f00f0070029f006002000e206e036014008203e01e00e0061fc0f803f81f40f207602f016008203e01d80e30010007903b016008203e01e00dc03e019fe07d03c813c09a03b01bff03e81e80f204f02680f80780379e02f016009e03e00f806402c01100470024010006102f014009e049018008003201100747813c05e02080dc04001f00c803af01600ad05502901191e04f017807c03b010007c03a00eb002000c205e02e012408a020bf03f810007f03e81c80dc06402f015007c037011004a000f207603a01840bc05c02c00e004140060020008203e01d80e00617004001c40dc06b02680c00237004001c40dc06802680c2f808003e81d00d805c01e6ec357de010007903a01c80d006002d015009003800c004bc01c80d406903301900900280116ec361817c09e01f,0x1b1e1a8719f0194c190318921821177c16e51674160415ae1524148c146913c5132e12d812671211117a113010cc10350feb0fa20f7f0f670f110ead0e230de70d9d0d540d0b0c9a0c290bab0b550ae40a9b0a3709c6093c08a5080e0784072f06c00643059f052e04e504740410035e02e1027d021901c2016b015300ae003f0000) else (0x3fc1f40f6077037817d0007f83e81ec0ee06f7c03641ac0d40640263e01c00d906b03501912803400c00520260045e010007903b01a00b1f80dd06d035019809cfc07003741b40d40667e03801ba0d40660273b81600af055029811d0007883b81d80e80687883b81d80e806802c3a01b00d00648318111b00a004c8258128088e106f03701b00d00504001c20de06c03401410007883b01d00d00584001e20ee07603401610007883b81d00d00584001f20f4074036017190098048022410c084d805c028013209404460028413c09c04c0242000ff07b03b81bc0be8003fc1f40ee06f02fae01600a90530290111d00b805802a414c0a4f007483981c80c80547c03a41cc0e406402a2a01300900448218109f80f007683a81c80ccfc07683a81c80cc0567602f015a0aa0520233b01780b005682a8149f80f007683a81c80acd80608274132088ed610007d03d81dc0de03f4001f20e806a83141717e07f02000fe07d035817809e03ecbc6350a0030010003e01e00e00612803c81240700300148090011c009804801840bc058028013408a02000c805802200e0045f01f808003f81f40f407402680ee2009002800c405a02000880380111004801c40c2030010004401c0089702b807c03b01800bc04c011005ca00e406a03200dc06002d01480480140080025f010007d0398170079fe0f907b03b81c20cf05f01fa5807d03580f00760300168092f008003e81e40ae03801b8067c41900b705182040c0048020f1416e0378003fc1f20f207703a81c20de06d03501a00cd05d02480fc0608003fc1f20f207703781a80bb05782480fd0007c83c81dc0e607083701a80d006783341900c0057827012409004301830013009002c014009204101f00e006002000c804401d6c09001b0043dc1e40f107483581920b68082d812005801b0064021c507903c41c20dc06c03501a00a00490182fd17441d80bc05502900e2041018c001f20f207083781a00cd05002480c11e04f015c09e03e010007c03200e,0x170616bd1673162a15e11597154d150414bb1472142913df1396134d130412bb1271122711dd11931149110010b7106e10240fda0f910f480eff0eb60e6d0e240ddb0d920d490d000cc40c6b0c210bb00b3d0ad90a1b09aa093908c8085707bf0775071206ae064a05e705c404f8046d037a02c9029a024401ed016200ef00710000)))) else (if page < 16 then (if page < 15 then (0x5000fe06102080f006e030008c60092038010006402c014be02000fa07a02a81140796004001840b80570280082f808003e81d00b603b00ed800fa061027813408201f8e017007802000e80500171c03d816c07802000e80523807d030808003a0140065a00f00690330190090028a401a00b005002481180117c04001f40f407402e00f25c06e01f00c005e02600743009802c00e003401400484012005001800480180096004001840bc0580280082c008003081780b805802858010006102e01600a00209601b007803001680a80492803400e006002901200225003801800a404c0240044b00d803c01800b404800cbc02000f207403401600717804001e40ec07403400e29806c02e014009a04a0064400a0020008803801800888014006001100700300117e04001fc0ec06e02f00fafc08003f81e80dc05e01f4780bc03e010007c02c00e8f017807c02000f806801d7004001c40dc06802800c2e008003881b80d80500184b807c03001780a804c00e9701b807c03001780a801d1002800c0040011007002220030010004401c00c0044700b803c010007403400c88014006002000880380191802c00e004001900a00223803c01000740340140064700b803c01000740340148e017007802000e80500191002800c00400110060023601820b704f8264111b80bc0500274134094dc05002741340940467f030017e0ba05b027bd81bc0d806b831812d0007083781b80d00504001c20de06e03601a11802c00800320160044041fc0fc07c0380181fc0f007783a81cc0aeae04f024011e08a0437402e01520a60520223a01600a90530290111d80b005682a814808cc005882b81580a80487603701a00cd0650233e41ec0f407403601710007c83d81d00d805c5f010007d03d01b00b9f40de06e036c19409a,0x14bb1457140013a9135212fb12a4124d11f6119f114810f1109a10430fec0f950f3e0ee70e900e390de20d8b0d340cdd0c860c2f0bd80b810b2a0ad30a7c0a2509ce0977092008c90872081b07c4076d071606bf0668061105ba0571052804df0496044d040303b9036f032502dc0293024a020101b8016f012600dd009300490000) else (0x23807d02a80ec04001f00ec001c20de068032418209997013c07c03001780a804d1802c00dc04001f00c8023e41920a905302901100288e017007801f00e805001940060020008203b01b80c25004901c00c005202601247013805c0208074034019bc02000f207603a01240717803f81f40f204901c00de20049018008002200e0065c40ec05e02c015c08c016bf81e80bc05c02d81280357d03d01780b805b025006a2207602f01600ae04600b5800fe07d030813c03a011bf01fc0fa07102780ec03f1c03e816c07602000e8052f808003e81d00c204d016c001c20d0062828c13e099fe07c02f81700b705180dbe81c20db0678334135fe0f1070835419e0c5e806082e015a0a90534001e20ee074034015bf20e106f03701a00a0c806282a01200890435fa2d382d81500360145d22bf82d813803600e5f00fe07d03c8170077c20cd05e027413208cd805e82dc14009f04cf0832417a0a90500266f007d03c8184092029de06082dc13e0990475d80fc077033015806d2603300d805c0270034b007602f01680a40191602b00d80300170037602f015a0a304678833415a0a904edb02781300970437f03e01ee0e605b7c03dc1cc0d605b7f03f01f60ea05d5d027813809b0457f03f01f60ea06d6d027813809b0457e03ec1d40da05d7e03e01ea0e406a60014008203e01e00e00600200088030011c008003c81d00d006102f01600a00380107e02000fa07403881b80c204d01e00c30010006102f01700a004101f00c00410007883b81d00d006002b815009001860026008203e018008003a01900b002300100071037014009204101f00f00530007d03a01c40c205e02680f00410007f83841a80d0066828c1400998f01fc09e03e010007c034011b002000c205e02781240400198c01a409204501c00800320148003841bc0d0066828c140099,0x153214db1484142d13d61380132912d2127b122411cd1176111f10c81071101a0fc30f6c0f150ebe0e670e100dba0d710d280cdf0c950c4c0c030bb70b6b0b210ad80a8f0a4609fc09b30969091f08d5088b084f081307d7079b075f072306e706ab066f063305f7056d04e3046603e9036b02ee027102010190012c00c800640000)) else (if page < 17 then (0xcb80c002065c05d00eb1a02d806d8d015c02ed0c0c8024490240114086042004802000a0030012bf827013001c00c5fa05602a0058028e2c0e407001900c1ac019c0cc02701332f030017404001d5800bf82a014606e01f00e006002f0148098024011f906b82f81700b7051827f2014609001480640136001460900087c82e01600a90518260121f80f807003001460810207e03e01c00a30408107f81f80a304f020408201ebd05d82a0146041018807357828c0e7c0c147f20da06c828c133d041f80a303e7f836c17c0bb0518277d01780b705182741331802c015406e02000f8067811abc0b405602a7c83c41700b0054828f811abc1ae05a02a7e03c01760b0056828ff01e00ea07202f01600ad0550292b81580a30480104063f00c805c02a4146088bf00b805182200f2071034df010007d03d01e40b803cf0056028c12007002080c7a01bb4147f80cc05181840ba01dfc07c03801460750307573766ec009d7e051ff03e01ee0e606cf5638b85f81d40e604001fc0ec05e02780fa000ff07883a01b20d4068033c1980be051f0235785801a808003e81840bc054028012408a020e282b814602e002d80049022810c08400d804801e00900247007802000e806803200ca003001700ae051820007802e01057028c08203f01c80bb8a0ae051815405dc508003fc1e20e807083741a80d0064028c143c506a82b814602e9d04b017407a02080f807803b01780b4019c509d01e807c03c01d80dc03510048013c092041014808002200e8003c41d80d006782c015f0007903841bc0d4068032414009d0495000fa07102080f80520208003fc1e20ec074038419f7c04001f40f406501e00b7f81f80f8060028c10c081,0x13a0137b13561331130c12e7126a122b11ec11ad116e112f108810320fe90fb70f610f0b0ec20e6c0e160df10dd90d9d0d6b0d220cd90c820c430bfa0bbb0b720b020ab90a700a1709c0096a094508fc08b3089b0883086b082f07a207170670063305b3055c04eb04a2046503cd0390030502a1023001d9015b010400ad00560000) else (if page < 18 then (0xf106002dc15c0a304c0240080031f106482e01520a304cf883341760ad0518277c416e0ad054828c130090ff07882f81760af056829b801800a304e0240042011f8060028c072037f105d82b41520a304e0243e01c008003c81d00c205c02b80dc04001fe800a303881a80d2029e00518260120041010f4107c028c0f1fe0e106e03601a00a0ae054028c120041018d702a01460410188047f015c0a304801f0082031e046af0bc02000f20740340168092037e046af03c81680b2019a083fc1bc0be04001f40f207103280f0070030fc07802ec1460900380104063f00a805182600f0011004fe02a014609803e00440130007083781b00d00600278130090fe07e0380146081020d182701200610208086b01500a30480104063c00a304f0240082021fc070028c12007c0208086f808003f81f40d805c01df8030015c0a30480100063c00c00518270080021008ff03c01820be05782b4147b68d5e0fc06b035010007f03e81840a003b0100074035800a304f0270080021008ec02dc13e09d04cd182781380900208087841b60bb0500274129fc0fc078028c102041a304f024008202100efe028c0f800a0030013f81f80fb07883a81c20d8050027fc41760ad0518233c416e0af054828c130090f105d82bc15a0a304e0243a01c5414607103780bfe415c0a3044012005c028f9051806402200a004d1827003800a0030012b014602c00c8044014009b000a300c804802200a004f5638b828c0fe071037f882e01600a90518260121f00f005c02c01520a3d5c1c5032eec02d01580a9abc1c00d402f815009e01fe280e403258104e0072c08260031ab819804cbf00ac0165f805400a357033809db081a8054,0x1380131012c7127e122811d2117c114010ea106010140fcb0f990f500f070ebe0e680de80d9c0d040ca10c4b0bf50b840b3b0af20aa90a600a0a09b3095d090708b107fd07a7076b072206d90690064705fe058e055204fc04a6045a040403bb0372031c02c30277022101d801b301810128010300de00b90094006f004a00250000) else (0xe283341800a30240102e00c005182000fa0710370140080030fc078030014609f048020008370051824010007d03881b80a003000870030014609f04c818008203f017f5638b85c014608003e81c40dc05002480c3fc1700b7051827c132036a0833c10007d03881840a004f02680c00415c0a303881bc09e04ce8017007f028c10007d038814009e0490185f02e016e0a304f826406df80f0070830014609f0487083781b80cf0648280133fe0bb051827c13bfe0f907083781980c0051828013a099b8830015c0a304001f40e204d0208080023c541fc0a303881bc09f70076033015e0a304602000fa0710370140098030e106f03001460a004e82040fa071020635051827c13a04101f80bf841460a004e82400fa0710368043f81f80f007083781800a3050027412004100851827c13a09802080fc05e018a003f01800a304f827410004101c00c00417007c033015c0a304001f40e2050027813006100070837819e0c9051828013b1007c82bc146098048014009e0300100064022009a80518130090028b00110051814009e0300100048022008bf02000fe07d037017808203bb000a3027804802200f002518270130090020808757846014605a01c00800320140047e02d815c0a303e010407ffe0f905f02dc14740060028c12008002080f00700200087802b81460410188047f014607c0260122b014601d00c804401a009fc07c03c015e0ad054828fb015e0ad054828c1190007e03c01da0e106f036019e0a3a0030015e0a304001040780380107f833c15e0a304fc602200ae05181e00c004f02080dc06002000e8064022008f905782b41520a304c0243d817c0b805b828ff81f80be05e02ec147c4051e0028c13c09804801000437004081f40e206e03401400611c02e00f007602000f8074019f80f805182401020410087e03c014609e040810403df80f0051826010204100c7e03c01c00a304081800830007083781b00cf064830013c0980487e03e01e00a30408107f01e00a30480204082010e046af03c81840b4059,0x176c172216a4164115c3155314c6147013e5139c130f12b91263120d11d1115410c9107d0fd80f5b0f020e920dfb0d980d0d0c750c110b6c0b300ab00a4c09f309aa093708e108a5082707de07a2074c06f606ad063c05cb058f04d0047a043e03f503df0389032502c1026b021501bf016900eb00a2004c0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1212 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<7560 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank) i else 0x200000000000000000000000000000000000000000000000000000000000002001000000080000000000000000000001010000000000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<7561 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<7561 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<7561 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<7561 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<7561 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<7561 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<7561 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<7561 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<7561 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<7561 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<7561 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<7561 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<7561 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<7561 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<7561 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<7561 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<7561 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<7561 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 60, refAt (1152+i.val)<7561 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1212) : refAt i<7561 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<7561, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1212) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<7561, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1212
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x59d026fc04b409bf0129026fc064c09bf0197026fc050409bf00a5026fc12fc09bf0329026fc0c9c09bf082b026fc15ec09bf0535026fc14cc09bf0531026fc14bc09bf04a7026fc248c09bf00e7026fc03b409bf01b3026fc076c09bf0733026fc1ce409bf053d026fc165c09bf04d5026fc030409bf05c7026fc0eec09bf03b5026fc160409bf059f026fc155409bf0585026fc169c09bf03b3026fc162409bf05b7026fc03ec09bf058d026fc16d409bf060702c841356122e04d582cd81356028204d580cb81356032604d582ce81356025204d5809681356097e04d5825381356124604d5807681356036604d580ed81356014a04d58073813560e6604d5839c813560a7a04d581788135605d204d5807781356065204d58193813560af204d582aa8135609aa04df807d8137e101a04df80878137e000a04df82a68137e0bda04df818b8137e0b3204df83a28137e0e8604df82478137e090e04df848b8137e064e04df823d8137e05ee04df82778137e0bd204df82ed8137e0bc204df826f8138609c205d9832981d920b3304f302ccc13bc0b3303a902ccc0e9c0b330239038641356122e04d581938135608f604d5817b81356076604d581b081356087e04d583a2813560e8604d5802081356090e04d582f4813560bb204d582698135609aa0599833381d8a0af3091702bcc0c9c0af3047b02bcc0ca40af302f702bcc0ed40af3036302bcc11340af3057902ccc1d0c0b3300fb02ccc00140b33048702f44165e122e059781938165e03120597808d8165e0a9a059783048165e062a0597818d8165e09c6059784748165e054e0597816f8165e0a1206d882bcc245c0af3032702bcc11ec0af302f702bcc0ed40af3036302bcc11340af3074502bcc1d0c0af3004102bcc121c0af305e902bcc17640af304d302bcc13540af3066703b1414f60a7a05798004815e60ade0579806080db20a7b0917029ec0c9c0a7b047b029ec02940a7b04bf029ec0bdc0a7b053d02bcc15540af304a102bcc19340af3018902bcc046c0af3001502bcc15340af306a102bcc18240af305e502bcc138c0af3076d02bcc001c0af3000302bcc0d3c0bf5056f848b815be064e056f823d815be09d6056f8274815be09ce056f8272815be0012056f8002815be06da056f8445815be069e056f82d5815be090e074282a0c20ac0a83001902a0c00540a83035102a0c22340a83089d0439414f60766053d830d80dea094303b50250c186c06f90209829a8082608de020982cc816820303010300c0c245c0303059b00c0c0ca40303034b00c0c0efc0303002900c0c02940303014100c0c016c0303020900c0c15bc0303055f00c0c0c0c030300c100c0c03140303041500c0c10040303093300c0c11c4030304af00c0c248c0303030100c0c1284030304bb00c0c12f4030303ed00c0c0e8c0303092900c0c0f5c03030181029ec19640a7b0387029ec13fc0a7b084d029ec14f40a81056f8428815be03e6056f841a815be0c0e056f82c8815be0b1a056f82c4815be0b0a056f82c0815be0afe056f82be815be0282056f81b4815be122e056f8193815be01ce056f80d9815be127e056f8399815be0e7e056f83a0815be023a056f8087824b2041309170104c166c041308510104c07cc0413052f0104c20d4041306070104c22540413088f0104c14cc041305310104c11d4041300c90104c05c40413067b0104c19f40b7101f38297807ce122e01f3841a807ce0c0e01f3844a807ce111e01f38299807ce0a6201f380cb807ce032605b88081c25840207010300f9c06c403e7043500f9c10bc03e702030216406c6121201b18103806c60412046a8081c2584020709170081c16740207059b0081c21540207064b0081c164c0207058f0081c14cc0207052f0081c13cc020704f10081c13bc020709730081c21fc0207033d0081c10d40207042f0081c10b40207058d0081c1644020706070081c165c0207010300d8c0bf4036308c500d8c02740363063100d8c2484036303e100d8c09640363025f00d8c10dc0363095700d8c21040363086b00d8c101c0363016500d8c14540363057900d8c0e4c036301f103ef4040e10aa010383258040e0b26010382c78040e0b9a010382c28040e0b02010382bf8040e0afa0103843f8040e0b1a010382c88040e0c0e0103848b8040e0b360103819e8040e02820103829a8040e0862010382cf8040e085a0103821a8040e06be010384bc8040e07e6010380158040e033a010384ba8040e03e6010380d38040e0362010380dc8040e12ee0103847a8040e00ce010381bc8040e0ade0103821b8040e12ba010384358040e00e6010382038040e09fe096a8039c245c00e703290039c0c9c00e705330039c14c400e7052f0039c13ac00e704e90039c139c00e704e50039c032c00e707670039c1cec00e705f90039c01cc020700710081c0204020705a70081c16ac020705b70081c040c0b69056f848b815be0b36056f80ce815be09ea056f8278815be02ca056f82b7825ee080e097b827f825ee0422097b84b1825ee0486097b8181825ee063a074882b7c245c0adf059b02b7c06740adf04f502b7c13cc0adf00d502b7c15e40adf056f04bdc106412f7032104bdc143c12f7021f0125425de10fe097782c6825de0b220977848b825de0b3609778193825de10aa097784bb825ee02c6097b80b0825ee1092097b80ab825ee0992075c84bcc21fc12f3058d04bcc164412f3060704bcc165c12f3091704bcc166c12f3014104bcc10d412f3059d04bcc248412f3043704bcc255c12f3016504bcc25d412f301f304bcc069c12f301b904bcc1f7c12f3039304bcc25dc12f3006704bcc0de412f3097904bdc15e412f7041904bdc096412f7050f048c425e6080e0979812f825e609fe096284bbc215412ef064b04bbc164c12ef058f04bbc173412ef058504bbc160412ef057f04bbc15f412ef035f04bbc245c12ef059b04bbc0c9c12ef093f04bbc154c12ef076104bbc056412ef010d04bbc25dc0855) (ReplayFast.packedGroup 3 0x47b029ec1ce40a7b01db029ec06cc0a7b00ed029ec0bdc0a7b04eb029ec13a40a7b04e7029ec13940a7b056f029ec13840a7b064d029ec06240a7b011b029ec00540a7b054d029ec1a840a7b0609029ec17940a7b04e3029ec1db40a7b0007029ec000c0a7b088b029ec0d3c0b5504e180768138601ce04e18399813860e7204e182b781386122e04e18270814f606f6053d82aa80df209c300ed0270c039c09c307330270c1ce409c3056f0270c0b9c09c309170270c001c09c309430270c250409c304e1029ec15540a7b0409029ec13f4107904e1827a8138609e204e1820581386076a04e181308138609fa04e183a28138605de0244826fc245c09bf059b026fc066409bf01f3026fc082409bf))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4bf0000c245c000305330000c14bc000304ad0000c001c0003000102bcc250c0af3094102bcc23a40af3092902bcc236c0af306bb02bcc24ac0af3056f02bcc15540af3070902bcc0ac40729056f848b815be064e056f823d815be05ee056f81b1815be089a056f81f2815be002605e8829ec245c0a7b0327029ec05040a7b00e7029ec1ccc0a7b) (ReplayFast.packedGroup 0 0x302e90000c039c000301410000c02940003))))
def a0 : List (Nat × Nat) := [(0,0x3a085041fe0fc07803841bc0d006502f815e0a304c024010007d03881a80cc04f026012008202000c804401a009), (57,0xeac6ed2c004b815c0a303881b807603701800bc02400e), (129,0x1f80f0060028c13e090), (192,0xfc078030014609004001f00e2041), (216,0x1f80f0070028c102041), (249,0x74005181c40de04f), (260,0x3a083f814607e), (592,0x4781980a304f02600bc04c02080dc04000e), (618,0x78030015e0a304f024010007d03881bc09804101f00dc040011), (623,0x3c01c20c0057828c13c09004001f40e206f02080dc040011), (624,0x14107f82bc14609e04c02400bc050027813007c036018008002200e), (670,0x14107f82bc14609e04c024010007d03881a80cc05e02780f8078036018008002200e), (672,0x28c138098026804401a009), (695,0x1980ac05181a80cc064026004401a006), (715,0x1d042f817007f838414609904001f40e205002680f006000d), (716,0x7602bc14609e04600b005001e), (1211,0xb004401800a304001f40c205002000c0040011)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3c101c5c062c0717038b03aa405ee09e2017b8279805ee122e017b82ce805ee0606017b8318805ee0b36017b80a0805ee014a017b8194805ee064e017b829a805ee0a66017b8298805ee0a5e017b8275805ee0e7e017b83a0805ee0312017b80c5805ee09a6017b80c2805ee111e017b8263805ee0176017b8064805ee0bb6017b8159805ee058e017b82ee805ee0aaa017b8137805ee0bca017b80bd8179e0b7205e784748179e05be05e784998179e0d26040482f2c25040bcb023901f14176e028205db80528176e0bb205db810482592098f03a70263c08e4075101b78052806de122e01b782cd806de09be01b782af806de097e01b78491806de094e01b78257806de095a01b782b7806de095601b7824f806de05fe01b780a0806de064e01b78399806de0e7201b780db8131e031204c7808d8131e0e7e04c780ef81822036f02e700dbc0c0c036f091700dbc166c036f014100dbc0294036f059d00dbc0ca4036f032700dbc14d4036f04eb00dbc131c036f00f900dbc043c036f010d00dbc0014036f010900dbc1d04036f01b702edc176c0bcb032302f2c0acc0bcb02c702f2c17740bcb026f02f2c22040bcb05e102f2c02ec0bcb048b02f2c20d40bcb08e902f2c0b7c0bcb093302f2c1a4c0809048b848b8122e064e048b823d8122e09d6048b82748122e09ce048b82728122e0c0e048b84168122e0c02048b82c88122e025e048b82c68122e091605e582c4817960b5605e582c2817960afa05e582c0815fa0bc303ad02f0c24cc077905dd8205817761266044e82edc0c0c0bb7091702edc0ca40bb7032702edc13d40bb704f102edc165c0bb7026f02edc22040bb7038b02edc0f040bb7020902edc11cc0bb7041702edc20d40bb7091b02edc09140bb7047702edc18040bb7031d02edc0b4c0bb702ef02edc1f9c0b81038b848b80e2e064e038b823d80e2e0606038b842a80e2e0c96038b82c980e2e0b1e038b82c580e2e0b0e038b82c180e2e09d6038b827480e2e09ce038b827280e2e0192038b805e80e2e0b92038b81a980e2e075e038b82be80e2e1232038b828780e2e0b56038b800880e2a098f03030263c245c098f059b0263c0504098f00a50263c1674098f04f30263c13c4098f04ef0263c2504098f07110263c0c54098f07410263c073c098f05d90263c0b1c098f063f0263c0a0c098f02890263c131c0bb7083502edc181c0bb7059102edc22240bb70555043b41766122e05d982cb817660aaa05d981d9817660192044482cbc114c0b2f00c901da415be0606056f81c2815be06da056f81ba815be0192056f849980e2209bf0141026fc245c09bf0327026fc215409bf064b026fc164c09bf058f026fc162c09bf0587026fc160c09bf04eb026fc13a409bf04e7026fc139409bf00e7026fc137c0adf002702b7c00a40adf002102b7c17240adf035302b7c15f40adf093f02b7c11e40b5504df80d98137e0e7e04df80c28137e122e04df81938137e09a604df80c58137e031204df818b8137e0e8204df80738137e0a6a04df82998137e0a6204df82978137e0e6604df839c8137e05d204df80878137e12aa04df82aa8137e10ee04df821f8137e07c604df82c88137e0b3e04df84938137e0c0e04df82d38137e079204df82da8137e02fa05b68000c0294000301810000c12fc000301030000c245c0003059d0000c166c000303290000c14d4000304f30000c13c4000304eb0000c0c64000301990000c07cc000302090000c0acc000304df0000c00040adf055f02b7c248c0adf030302b7c12bc0adf063f02b7c23a40adf028302b7c0b7c0adf093302b7c195c0adf069302b7c0eb40adf00bb0202400060206000180c08000609be0001848b800060b36000180cc8000603e600018104800060b3a00018096800060252000180c980006032e0001818c8000602820001805280006097e0001819480006064e0001817b800060a6a000182798000609e2000182758000601ce00018076800060366000180e58000603b600018399800060e72000181748000605ce00018000815be0b2e056f8247815be0606056f8318815be0c7e056f8141815be050a056f8144815be098e056f807d815be101a056f8087815be021a056f8002815be0a9a056f818b815be0ade05d98137817660e1205d9818881766055605d98350817660a3e05d982f381766061605d983db817660dea05d9847481766059e069e82b7c0f2c0adf023902b74131e122e04c7842a8131e0c9604c782c98131e098e05d982aa81766081205d982d281766126605d9827f817660b1205d9847481766123605d982c281766095e05d9827181766063a05d9841d81d42098f040b0263c10e4098f09330263c13fc098f02a50263c23a4098f091b0263c1b9c098f04af0263c138c098f031d0263c0c540ea1048f81788123e122e048f81938123e0282048f80528123e0e66048f823d8123e05d2048f839c8123e0652048f817b8123e0a7a048f82aa8123e0af2048f807d8123e101a048f80878123e000a048f82a68123e0bda048f818b8123e0b32048f83a28123e0e86048f82478131e090e04c782f48131e0bba04c7826381ec20af304f502bcc13c40af3040902bcc0ecc0af3026102bcc13fc0af3074502bcc0bbc0489053d827a814f609e2053d8205814f6076a053d8130814f609fe053d83a2814f605de02448000c0294000309170000c166c0003059d0000c04b4000301410000c039c000307390000c1ccc000301db0000c06cc000301030000c0604000304df0000c0664000301f30000c0824000302b30000c04a4000301930000c065c000303190000c12fc000303270000c13cc000304f10000c14f4000303030000c18c40003063f0000c0a0c000302850000c15e40003000102ecc00240bb3080d02ecc043c0bb3036f02ecc17b40bb3023901b8415e6122e05798193815e603120579808d815e60c1205798381815e609c605798190815e611d20579816f81b3a000309170000c00040af3037b02bcc155406f9) (ReplayFast.packedGroup 3 0x4e081c5c030409a901b7848b806de076a01b782aa80eca035f00a500d7c12fc035f091700d7c166c035f085500d7c14d4035f052f00d7c117c035f05c500d7c0edc035f059f00d7c181c035f089500d7c21bc035f017b00d7c137c035f055f00d7c248c035f05ef00d7c0c0c035f00c900d7c12bc035f040d00d7c1194035f09330230405ee0a66017b8298805ee032e017b80c9805ee0b4e05b68000c0294000301810000c12fc000301030000c245c0003059d0000c166c000304f30000c13c40003000100bdc137c02f7055f00bdc248c02f7030300bdc126c02f704a700bdc12bc02f704ab00bdc18c402f7017b00d7c069c035f01af00dbc06dc0717002701c5c00a4071705e101c5c131c0717))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x15784b48055e0e72015782a98055e0ec2015780ad8055e02ae038b80aa80e2e021a038b80db80e2e0716048f82478126e0606049b805d8126e093604d582aa8135604de04d5843b81356072a04d5820d813560b2204d5842781356108a051e824dc215409370889024dc24040bb9048f80d98123e01da048f80738123e0282048f80528123e091e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x15780cc8055e0412015782ce8055e025a015780948055e0326015780cb8055e0282015780528055e0652015781938055e10aa0157829a8055e09d6015780738055e02f2) (ReplayFast.packedGroup 0 0x55e122e015782cd8055e03e6))))))
def a1 : List (Nat × Nat) := [(0,0x7e03c01c20c0057828c1200800388104040011), (171,0x5041e00c0057828c13c09004001f40e206f0308104040011), (189,0xeac71705181c40de04f), (215,0x70030015e0a304f02000fa0710300104040011), (219,0xa304f013009001e), (581,0x3761b0c29c0a3037014009e04600f803801a006), (611,0x2c415e0a304f00b005001e), (623,0xa082bc14609e04001f40e206e02780c0040011), (670,0x11e07f833015e0a304f02640bc04c01f00d804000e), (695,0x51827813007802080fc06c018), (700,0x11e07f832015e0a304f02640bc04801f00d804000e), (715,0x3f81980a304f013008203f), (748,0x3f814609e026012008203f), (749,0x17007f028c13c08003f01f40e204f026010407e011), (750,0x3fc1980be05181e0098036), (752,0x3fc17c0a304f01e006c01e)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x45819480116064e0045842a801160b2a00458299801160a5e004582798011609e2004582778011609d200458050801160aaa0045813780116067e0045807c801160276004582d78011603160045817e8011601360045831880116066e004584218011610820045819d801160a2a00458198801160f460045802580116008a01af8491806be0bde01af824e806be093e01af8346806be0bfe01af8130806be108a01af82d9806be069a01af83d2806be117e01af83e980d0a008b03310022c012c008b03030022c218c008b057d0022c15fc008b05810022c1614008b05890022c1634008b05910022c2154008b00eb0022c03b4008b01db0022c07ac008b055b0022c18dc008b07dd0022c2124008b034d0022c0114035f0261034640286000200a18431802860afa00a182bf80286020600a1819980286030200a1848b802860b3600a1842a802860c9600a182c9802860b1e00a182c5802860b0e00a18299802860a5e00a182798028609de00a182748028609ca00a1836180286068200a1809a80286031600a18050806be013601af8342806be066a01af819b806be0a2a01af831e8249a0317091700c5c166c0317053500c5c0d1c0317059f00c5c218c0317057d00c5c15fc0317058100c5c16140317058900c5c16340317059100c5c181c0317052f00c5c0294031705b500c5c05ec031704bf00c5c25c4031701b300c5c157c0317092300c5c17bc0317030300c5c0324031704af00c5c1a340317034d00c5c24cc069100a5848b80296065200a58193802960c9a00a5807d80296068200a582aa80cfa000301810000c040c000309170000c166c000300a50000c05040003018b0000c0004035f019d00d7c0e2c035f01af01ddc062407770959039f40e2e122e038b82cd80e2e0472038b80ce80e2e0282038b805280e2e097e038b819380e2e071603bb81d580eee0abe03bb806e80eee018a081881d5c039c075701b301d5c1ce40757010f03a040e2e122e038b819380e2e0652038b807d80e2e0b36038b80ce80e2e097e038b841580e2e0af6038b829a80e2e0a5e038b82e380e2e0776038b81d580e2e0b02038b82cf80e2e0b0a038b82c480e2e0b1a038b82c880e2e0c0e038b841a80e2e0b6a038b84b680e2e0366038b82af80e2e01ba038b818180e2e018e038b805f80e2e095e038b82f08082204730029011cc00ac075501af848b806be0b3601af80db806be005201af80d7808e6018a023981fb808e60aaa03f480d7c245c035f059b00d7c0674035f014100d7c0294035f032700d7c0bdc035f055f00d7c039c035f00f300d7c06cc035f073300d7c1ce4035f073f00d7c11ec035f04d300d7c0614035f01af011cc1554047303f5011cc0d840473043f011cc1d9c0473067f011cc18b40473047f011cc12240bd101af848b806be0b3601af80ce806be0abe01af80d9806be0e7e01af80c2806be064e01af8269806be0e8201af8079806be05ee01af81fb806be128e01af8226806be0ece01af833f806be063e01af803b8180a033b091700cec14d4033b052f00cec0674035f096700d7c21e4035f03fd00d7c1934035f058900d7c167c035f058d00d7c05ec035f059100d7c16d40c0d018b848b8062e0b36018b80a08062e014a018b80c08062e097e018b80818062e0b3a018b81948062e064e018b842a8062e0c96018b82c98062e1056018b82bd8062e0a6a018b82978062e09d6018b817a8062e1196018b80328062e1172018b802d8062e0b8e018b81dd8062e06da018b82c08062e0b3e018b82c28062e0b12018b82c68062e0b22018b83038062e106a018b80ab8062e0b6a018b80bd8062e031601af829b806be01fe01af80c4806be0b4a01af839f806be054a01af814b806be04da01af80ef806be0cf201af82d7806be0dc601af84a2806be062201af8156806be0c1201af8381806be0b6601af8271806be03a201af81de806be05be020880c5c245c0317059b00c5c14d4031703bb00c5c167c0317082b00c5c15ec031705c700c5c16040317058500c5c16240317058d00c5c16440317060700c5c14bc0317015700c5c16d40317017b00c5c0504031700a500c5c16740317032900c5c0c9c031704eb00c5c0ed4031701b700c5c0a4c0317026f00c5c0ac40317096d00c5c19e40317056b00c5c239c031707cb00c5c073c0317030d00c5c0ef4031704af02f94055e122e015781948055e064e015783268055e01f601b68000c245c0003059b0000c0504000300a50000c0604000304bf0000c040c0003059d0000c0c9c000304f30000c13c40003000100abc06bc02af015700c5c137c0317055f00c5c248c0317030300c5c127c031704a700c5c12bc031704ab00c5c18c40317079500c5c062c047305e1011cc177404730029011cc059c04730555011cc064c04730197011cc1a9c04730173011cc069c04730761011cc042c0e81019780878065e021a019783a08065e0372064680c9c10240327093302204062e122e018b81948062e064e018b842a8062e0c96018b82c98062e0b1e018b82c58062e0b0e018b82c18062e09d6018b82748062e09ce018b82728062e0bb2018b807e8062e0316019380138064e0052019380108064e0b92019381a98064e0afa05aa80c5c17640317030300c5c0504031700a500c5c062c032700bb00c9c03240327042700c9c176c032703d900c9c2464032701a700c9c08e40327050f00c9c1ccc032703ef00c9c005c0749018b80a08062e014a018b848b8062e064e018b81e08062e098e018b80b28062e03160193839f8064e0ab2019380d38064e021a073880abc029402af04bf00abc245c02af059d00abc166c02af032900abc0c9c02af053500abc14bc02af019900abc04a402af01f300abc082402af015700c9c157c0327092300c9c0c0c0327049f00c9c129c032704af00c9c1e2c032708e900c9c17740327093300c9c15540327087b00c9c10440327040900c9c16240327059f00c9c03ec0327058d00c9c05ec0327059100c9c16d40c0d) (ReplayFast.packedGroup 3 0x4eb004ac1554012b026d004ac1b0c012b0679004ac2534012b095b004ac0d24012b04af004ac18ac012b0629004ac0cd4012b07bd034240116122e004582cd8011600020045804d801160a6a004581a3801160b3e00458431801160afa004582bf801160b02004582c2801160b12004582c6801160b2200458303801160a5e00458052801160b6a004580bd80116020600458199801160302004580228025606720095806280256012a00a182af8028603660970804dc245c01370135004dc04ec01370341004dc1554067d004580008011610c6004582be801160afe004582c0801160b0a004582c4801160b1a004582c8801160206004581998011603020045825f80116122e004582ce801160b36))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x917004ac166c012b009b004ac14d4012b0347004ac167c012b0863004ac15f4012b057f004ac1604012b0585004ac1624012b058d004ac1644012b0607004ac14bc012b00a5004ac16d4012b017b004ac12fc012b059d004ac0ca4012b0327004ac2154012b064b004ac164c012b058f004ac162c012b0587004ac14cc012b04f3004ac13bc012b) (ReplayFast.packedGroup 1 0x12b0001004ac040c012b0333004ac0114012b0059004ac0cbc012b08b9004ac232c012b0181004ac0bd4012b094f004ac0154012b))))
def a2 : List (Nat × Nat) := [(0,0xfc078030014609004001c4082011), (34,0xfc078030014609004001c4082020), (74,0xfc07803241800a304802000e2041), (77,0x146090038814409e010), (82,0x5182400ca010), (171,0x5182780ca01e), (201,0x3fc1900be05181e0090036), (203,0x4001c40dc061028013c092045018008003e009), (206,0xae05181c40de04f), (284,0x15c0a304f013c02200f), (469,0x5041000710370140092045018008002200e)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8410053c0f44014f06ed0053c13dc014f08610053c0a0c014f06cb0053c0a9c014f06570053c0afc014f071b0053c2494014f05170053c09fc0e1900558084801560a6a00558233801560b3e005582d480156106a00558303801560b22005582c6801560b12005582c2801560b02005582bf801560afa0055823580156097e005581b380156122e005582ce801560566005582cd801560652005581938015600aa00a7821e8029e0a6e00a7807c8029e089600a781378029e052600a784408029e014e010f830080282021303030084c03040213093302074028600b600a1848b802860b3600a180508038a014f09170053c0ca4014f03270053c09bc014f05350053c13d4014f04f10053c13ac014f02ff0053c129c014f04ad0053c103c014f03830053c0b44014f02a70053c090c014f071b0053c0854014f02ab028f40286027a00a1848b80286065200a181938028601fa00a180148028609d600a182748028609ce00a182728028601ce00a1807680286127e00a18399802860e8600a1800280286090e05aa802ac11ac00ab04bf002ac245c00ab059b002ac00a400ab005b002ac167400ab0329002ac0c9c00ab04f5002ac13cc00ab0555002ac09b400ab0297002ac0a8c00ab044b002ac159c00ab071b002ac04dc00ab0569002ac0c4400ab052b002ac14b400ab039d002ac006400ab0733002ac014c00ab00e7002ac244400ab072b002ac108400ab049d002ac092400ab030300714011602060045800080116121a0045848280116116a0045810280116008a005581818015601820055849981052008b00010022c0c94008b01b10022c22d4008b09050022c245c008b059d0022c0acc008b02050022c240c008b01030022c2434008b00a70022c011400ab0537002ac114400ab0293002ac028400ab059b002ac016c00ab0141002ac0da400ab0851002ac20d400ab01f3002ac0c9c00ab0329002ac03e400ab026f002ac220400ab00550084c14d4021304eb0084c0c4c021306830084c00a40213062f0084c12f4021303a30084c08c40213090b0084c234c0213030d034740286122e00a1819480286064e00a18137802860a6a00a1827a8028609e200a182758028605fe00a1825380286095a00a1820a80286070e00a1816880286054e00a18121802860e3600a1810a802860556051e802ac181c00ab0591002ac163400ab0589002ac161400ab0581002ac15fc00ab057d002ac00a400ab0917002ac0c9c00ab00e7002ac04c400ab093f002ac1ccc00ab0005002ac042409150045848b801160b36004580a08011600520045802d801160b3a0045819480116064e0045827a8011609e60045822180116125a004582aa8011604da0045814b801160546004582b3801160e3600458296801160ad200458188801160a56004581d180116097a0045800c801160e66004580298011601ce004583fa8011612220045824e80116084a0045831780116060602488000c040c000309170000c16740003059b0000c0ca4000303270000c14d4000305330000c14bc000304f30000c13c4000304ef0000c0004008b04670022c0d14008b046b0022c0ee4008b059f0022c12fc008b005b0022c00a4008b05a90022c20d4008b0045002ac10f400ab0537002ac03e400ab044b002ac09bc00ab0881002ac180400ab00550050c0bf4014308d90050c24bc014308370050c1084014306310050c2104014300bb0050c14540143039d0050c012c014306170050c03b4014300b50050c248c014305ef0050c12640143040f0050c02cc014302610050c074c08d90055848b801560b360055829a8015608ce005582cf801560b520055841a80156064e005581948015601f20055829b8015608960055813780156110200558300801560c0e005582c8801560b1a005582c4801560b0a005582c0801560afe005582be8015600b60055825f8015606ce0055802a80286060600a1806080286019200a182078028608da00a184998028608d200a182578028609c600a1806e80256027a0095848b80256064e009580738025603960095849f80256021e0095808681d4a00ab0917002ac166c00ab013d002ac0ca400ab0327002ac03f400ab0029002ac016c00ab04eb002ac13a400ab04e7002ac139400ab055f002ac039c00ab00ed002ac24fc00ab0733002ac1d0c00ab0005002ac121c0b5500458081801160002004581dc8011608d6004581a280116122e00458299801160a5e004582798011609de004582748011609ca004582aa801160d86004580228015605fa0055841b80156108200558386801560a2a063c8022c245c008b059b0022c14d4008b04670022c167c008b05a90022c20d4008b03290022c0c9c008b026d0022c1554008b044b0022c03fc008b08810022c1804008b01370022c181c008b05910022c1634008b05890022c1614008b05810022c15fc008b057d0022c00a4008b005b0022c12fc008b03670022c011400ab0303002ac031400ab00c1002ac032400ab03fb002ac103c00ab046d002ac24cc00ab0469002ac12bc00ab04e3002ac248c00ab00e7002ac076c00ab0733002ac046c00ab011d030440116122e004582cd80116026e00458193801160652004580808011600520045802d8011609d6004582748011609ce00458272801160abe004580738011601da0045849f801160e66004583a280116002a0045823e816aa000301030000c245c0003059d0000c166c000303290000c0c9c000305350000c14bc000304eb0000c0604000304bf0000c0004008b08630022c0d1c008b03330022c15f4008b059f0022c15fc008b05810022c1614008b05890022c1634008b05910022c181c008b00a50022c16d4008b017b0022c026c008b0045002ac0bd400ab08cb002ac22e400ab0059002ac0154012b094f004ac0cbc012b00950050c0cfc014305370050c1e34014303410050c0cd40143026f0050c0a4c014302b10050c1414014306790050c1f2c014308970050c0d24014302fd0050c12bc0c51) (ReplayFast.packedGroup 3 0x533002ac14bc00ab04eb002ac155400ab026d002ac1b0c00ab042b002ac193400ab00ff002ac062400ab05b5002ac16bc00ab017b002ac25d400ab01a7002ac06d400ab0045002ac18cc00ab0733002ac10b400ab02f5002ac22f400ab0915002ac19e400ab095f002ac0c4400ab02ad002ac1d3c00ab011102d94011609e6004582778011605d20045800d801160032004581f08011607260045828a81afa000301030000c245c0003059d0000c166c000303290000c14cc0003052f0000c13cc000304f10000c13bc000304e50000c0004008b03250022c06c4008b08b50022c240c008b09050022c2434008b02b30022c011400ab00550053c0bf4014f092f0053c20dc014f009f0053c0b1c014f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa780028029e001200a781748029e0b5600a781bc8029e002200a780098029e072600a781f08029e0a2a07c0802ac000400ab087f002ac163400ab0591002ac181c00ab033d002ac245c00ab059b002ac040c00ab03b1002ac00a400ab042f002ac050400ab0535002ac10c400ab059f002ac10d400ab059d002ac0ca400ab0327002ac215400ab) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xa782c78029e0b9a00a782c28029e0b0200a782bf8029e0afa00a781af8029e0b3600a782758029e09d200a782738029e09ca00a784bb8029e127e00a783998029e085a) (ReplayFast.packedGroup 0 0x29e122e00a781948029e064e00a7807e8029e10aa00a783258029e0b26))))))
def a3 : List (Nat × Nat) := [(0,0x1f80f0060028c120041), (34,0x3b01800a3026810002200d), (42,0x7e03c01920c00518240100030), (74,0x5800a0828c10007903a013c0920380180080024011), (80,0x580060028c0bc04902080f8078038018007c024011), (83,0x2c0110066830014608003e8140092040018008002200e), (132,0x7f83e41e00a3038010407e01f)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x55841a801560c0e005582c8801560b1a005582c4801560b0a005582c0801560afe005582be8015606d20055848b801560b3a005582cd801560652005581938015609e6005582788015608a20055807f8015602020055849d8015600aa00a382318028e0146010381d18040e01a6010381818040e0cbe010382008040e018e0103805c8040e08ea010384ae8109201a701370069c157c01a700e70069c05e401a707330069c046c01a707930069c1de401a7016104494028e122e00a382cd8028e026e00a3825e8028e106600a3800c8028e0e6600a380298028e01ce00a383958028e093a00dc802ac114400ab0917002ac166c00ab00550051c11c4014704af0051c0274014700e70051c2524014700dd0051c12f40745009d81b48027610a2009d841a802760c0e009d82c8802760b1a009d82c4802760b0a009d82c0802760afe009d82be80276122e009d8193802760652009d8080802761276009d829b802760886009d809b80276127e009d83998027605ce009d800a802760032009d845880276113a009d81d1802760006009d81c3802760456009d82768027607ae009d8152802760a0a06d4802ac245c00ab059d002ac13ac00ab0535002ac0ca400ab0327002ac114400ab0537002ac110c00ab026d002ac154400ab0299002ac166c00ab0369002ac214400ab0835002ac181c00ab0591002ac163400ab0589002ac161400ab0581002ac15fc00ab057d002ac040400ab093b002ac04dc00ab02e3002ac0a8c00ab07d7002ac159c00ab0387002ac15a400ab04ad002ac0e8c00ab04bd002ac006400ab00dd002ac039c0e650001848b800060b3a000182798000609e2000182778000602060001800080156067a0055821a80156085e0055802a802760406009d80ff8027603f2009d8216802760866009d821b80276026a009d80698027605fa009d8462802760146009d804e804ee058e013b8318804ee078e013b81f0804ee04b6013b8283804ee123a013b8365804ee0262013b815f81902026b0203009ac10b4026b0917009ac1674026b01f9009ac10dc026b02b3009ac0bd4026b0953045e4034e000200d382178034e086a00d3802a8034e040600d382168034e122e00d382ce8034e03f200d3821b8034e056600d380ff8034e086600d381928034e020600d381d88034e065200d381938034e0a6a00d382758034e026a00d383208034e085200d381378034e027600d381818034e126600d382038034e019a00d38069805fe0832017f81f9805fe058e0692809dc245c0277059b009dc14d402770431009dc167c0277087f009dc163402770591009dc181c0277052f009dc0c9c02770329009dc03ec027705b5009dc05ec0277026f009dc03e4027705af009dc080c0277042d009dc13ac027701ff009dc10cc02770325009dc1674027701f9009dc10dc027702b3009dc0a4c02770683009dc21540277064b009dc164c0277058f009dc173402770585009dc16040277057f009dc15f40277033d009dc0ec402770029009dc05040277035f009dc16540277013b00bfc08c402ff037900bfc234c02ff000900bfc0a7402ff093f00bfc170c02ff00570340404ee0406013b8216804ee0a6a013b8275804ee03fe013b8219804ee064a013b848b804ee0b3a013b80fc804ee086e013b8159804ee0526013b8341804ee0652013b8193804ee04de013b819e804ee0b36013b81d8804ee0052013b80a0804ee10aa013b81c9804ee0da6013b8284804ee054e013b838d804ee0556013b828f804ee0b66013b8167804ee009a013b80b5804ee0e0a013b83a1804ee062a013b80d58244a026b0001009ac10bc026b0435009ac0154026b0203009ac10b4026b0917009ac1674026b01f9009ac10dc026b02b3009ac07fc026b0433009ac0c94026b087f009ac1634026b0591009ac181c026b033d009ac166c026b0103009ac0ec4026b0029009ac0504026b0535009ac10c4026b059f009ac0ca4026b0327009ac14cc026b052f009ac13d4026b04f3009ac1554026b026d009ac0a5c026b02a3009ac1b0c026b042b009ac159c026b08d3009ac1c6c026b064d009ac0114026b0569009ac1424026b0311009ac14ac026b052d009ac16d4026b0733009ac0e4c026b017b009ac014c026b01a7009ac130c026b0913009ac2444026b0315009ac1064026b06d9009ac13e40495005580008015610fe005582c6801560b220055830380156067a0055848b801560b36005580818015607620055801480156085e005580a080156086a005582ce801560652005581938015610aa00558325801560b26005582c7801560a66005582978015609e6005582788015609de0055802a804d605fa01358462804d601460135804e804d60c62013581e3804d607c201358181804d6125201358421804d6108201358283804d6123a01358435804d60a2a01358366804d6117a013581c9804d6041601358025804d60c8201358214804d604de0135807c804d6021e0135821b804d6058e01358098804d60b8a01358448804d61046013580ba8185a026309170098c0ca4026303270098c09bc026305350098c14cc026304eb0098c0c4c026306790098c152c026302a70098c0b7c0263071b0098c0aac0d29010f83c38043e03ce07dc802ac000400ab087f002ac163400ab0591002ac181c00ab033d002ac245c00ab059b002ac040c00ab03b1002ac00a400ab042f002ac050400ab0535002ac10c400ab059f002ac10d400ab059d002ac0ca400ab0327002ac215400ab052f002ac13d400ab04f1002ac13ac00ab00550087c1904021f04290087c09bc021f00fb0087c16d4021f017b0087c25b4021f01a70087c06e4021f01cf0087c029c021f02f50087c22f4021f005d0087c2454021f042d0087c19e4021f054b0087c0ac4021f07cb0087c1b8c021f04330087c0c34021f053f0087c138c021f017f0087c1d4c021f06f50087c0c3c021f08df0087c0bfc021f04b30087c0c74021f04070087c0f1c021f02430087c08641079) (ReplayFast.packedGroup 3 0x59b009ac0da4026b0851009ac20d4026b0607009ac1644026b058d009ac1624026b0585009ac1604026b057f009ac15f4026b0329009ac0c9c026b0307009ac24b4026b00fd009ac24ec026b013d009ac0004026b080d009ac24fc026b0733009ac0f5c026b0005009ac1eb4026b08b1009ac004c07d90103848b8040e0b360103825e8040e0146010380738040e0abe0103806e8040e06060103817f8040e094e010382568040e082a010384b180e1a014703690051c2144014708350051c181c014705910051c1634014705890051c1614014705810051c15fc0147057d0051c245c014703290051c0c9c014700fd0051c24ec0147013d0051c24fc014707330051c00140147001104584015610a2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x439009dc163402770011009dc162402770585009dc16040277057f009dc15f40277089d009dc16ac0277037d009dc000c027709410081c141411f9005580008015600aa010381838040e125a01038081804ee0746013b809a804ee01ce013b84a4804ee0abe013b817f804ee094e013b8256804ee0606013b820a804ee12c60386809ac245c026b) (ReplayFast.packedGroup 1 0x2770917009dc0c9c02770479009dc21540277064b009dc13ac027704e9009dc139c027704e5009dc16b402770363009dc0e5c0277))))
def a4 : List (Nat × Nat) := [(0,0xfc0780300146090), (42,0x3f01800a304f824010007c02080c0040011), (78,0x4401f80e1051827c0f804f02680c0040011), (81,0x2200fc05181f009e049018008003a011), (105,0xdd80c004001840a804f026811408203e018008002200e), (129,0xf106482a4146099), (135,0xfe07d038813c07c03b010007c034011), (152,0x1fe0f9077038419e0cd05d028c13207e), (154,0x8803f019a0c0051827412007c02080c0040011), (157,0xf1066028c13804c024004401a009)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1298001804a60252014780d280602025308a501ff4049e09e6012782788049e0cbe012781078049e1242012781628049e04b2012783768049e0476012781f78049e118e03de8090c157c024301db0090c05e4024300f50090c03cc024300e70090c12fc024309170090c16740243059b0090c0c9c024308550090c192c024305ad0090c2224024303630090c10e40243058d0090c1624024305850090c16040243057f0090c15f40243093f0090c11e40243093b0090c1ccc024301210093c0fdc024f01270094c1124025301810094c04a4028f01a500a3c1d84028f079300a3c114c028f030d00a3c1324028f015500a3c2574028f084900a3c21f4028f014700d5c1334035704cb00d5c0df4035700ab00d5c22ec081500ab834b802ae094e00ab824b802aa0303091700c0c0c9c0303047900c0c13ac030304e900c0c139c030304e500c0c18b40303076700c0c12240303047f02d54049e07ee0127848b8049e064e0127823c8049e10aa012783258049e0b5a012782c68049e0b12012782c28049e0b02012782bf8049e0afa012782ce8049e09d60127829a8049e0652012781368049e0aa2012784448049e0c0e0127841a8049e0532012781b18049e0b36012782748049e09ce012782728049e0456012784048049e05c6012781708049e089e012781048049e095e012780d28049e0ce2012783308049e09120127823f816aa024309170090c0c9c024304790090c2224024306070090c20d4024308550090c192c024305ad0090c1634024303630090c0bdc024304f30090c13c40243065f0090c083c024309210090c0b14024302590090c1bb4024302090090c21f40243023b0090c08f4024301d30090c0f94024303cb0090c1dec024308030090c004c024300030090c175c09890095802a80256097e0095800080256122e009582ce802560b360095842a802560c96009582798025609e2009582748025609ca0095831e80256024200958181802560cbe009580c080256024e0095829b802560b5a009581b18025607ee009582c680256018e0095805f802560b1200958229802560b0a009582ee802560b02009582578025609c6009582bf802560aba009582be802520303000100c0c245c0303059d00c0c166c0303085500c0c192c0303053300c0c14bc0303030900c0c04fc0303013700c0c1124030305ad00c0c0fdc0303058d00c0c031c030300b900c0c21f40303045300c0c22b4030302c300c0c0b84030306c100c0c1b740303065103854049e097e0127848b8049e0b36012781948049e064e0127842a8049e0c96012782c98049e0b1e012782c58049e024e0181808080606030201ab809d806ae005601ab82e9806ae06b201ab82c0806ae127601ab82bf815f2030304bf00c0c20ac0303005300c0c039c030300dd00c0c1274030304ab00c0c12b40303017f00c0c0e540303087300c0c040c0719017f80ae805fe0032072a8093c0c0c024f09170093c166c024f08890093c0fdc024f06070093c00ac024f00c70093c02fc024f08350093c04ec024f02090093c039c024f05dd0093c12bc01b90121848b804860b360121819480486064e0121842a804860c96012182758048609d2012182738048609ca012182af8048601ce012180908049e0a6e0127807e8049e027a012782d68049e06c6012781cb8049e0b1a012782c48049e0b0a012782c08049e0afe012782be8049e127e0127849d8049e000a012783998049e002205aa8090c245c0243059b0090c05fc024301210093c04fc024f01370224404860abe012180f5804860242012780738049e122e012782ce8049e0b36012781948049e064e012782798049e09e20127809d8049e05d6012780138049e0042012780158049e025a012780958049e024e018180c0806ae020201ab8450806ae02ba01ab800c806ae0f2601ab83a7806ae07f201ab80c7806ae058a01ab81f3806ae047606ec809dc245c02770327009dc1ce402770733009dc11e40277013b00d5c00640357054100d5c00540357039500d5c22840357010300d5c000c0719017f82af805fe03d6017f8079805fe01ce017f8075805fe097e017f848b805fe0b3a017f82cd805fe0652017f8193805fe10aa017f8325805fe0a6a017f827a805fe09e6017f8275805fe0626017f814d805fe02fe01ab809b806ae005e01ab8091806ae024a01ab82d6806ae111201ab81b1806ae072e01ab821c806ae030201ab82c6806ae0c0e01ab8136806ae05f601ab8334806ae0e7601ab82c4806ae106a01ab82c2806ae0b0201ab82bf806ae031601ab8116806ae054a01ab83eb806ae020601ab8343806ae05c201ab81e5806ae0de601ab8295806ae041201ab8035806ae0aea01ab8205806ae083a01ab83df806ae04ae024c80c5c15f40317091700c5c166c0317002f00c5c20ac031705bb00c5c062c0357073700d5c20740357048d044e4062e122e018b81938062e09d6018b82748062e09ce018b82728062e08f6018b80198062e0022018b83c78062e090605aa80bfc0a6c02ff01eb00bfc048402ff00e700bfc03ac02ff091700bfc0ca402ff032700bfc215402ff064b00bfc164c02ff058f00bfc162c02ff058700bfc13cc02ff04ef00bfc13ac02ff04e900bfc139c02ff04e500bfc05fc0317002700c5c00840317002b00c5c04b40317012b00c5c049c0317018100c5c0404031708a100c5c05740317001900c5c1ca40317073500c5c1d3c0317049100c5c207c0317031700c5c063c0317057d00c5c15fc0317058100c5c1744031705d300c5c08ec0e190181842a806060c96018182798060609e2018182d6806061112018181fb806060b1a01818303806060cbe0181849080606106a0181812c806060412018182ba821f202ff01db00bfc039c02ff091700bfc0ca402ff032700bfc1ce402ff073300bfc11e402ff013b00bfc046c02ff001500bfc006402ff011d00bfc150402ff039500bfc228402ff060900bfc1f5c02ff010300bfc000c02ff04e300bfc0b8c07a9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1b5814c806d6057206ea80d7c13cc035f04ef00d7c1454035f07af00d7c08dc0c3101298174804a6118e01298094806be06ae01af845680d720357091700d5c0c9c0357032900d5c03fc0357064d00d5c16740357059b00d5c14bc0357044500d5c08240357047300d5c15240357083500d5c051c035700d304374051e122e014781948051e064e014781368051e0a6a014782758051e056a0147814d8051e04560147817182022025304bf0094c1824025304e30094c0ba4025308550094c192c025305930094c163c0253058b0094c161c025308c70094c04a4028f057d00a3c15fc028f058100a3c1744028f058500a3c22b40b9501298173804a609d601298274804a609ce01298272804a60b56) (ReplayFast.packedGroup 2 0x129848b804a6064e01298194804a6024201298080804a60abe012980ed804a601e601298073804a6097e012982ce804a60b3601298299804a60a5e0129839c804a60e6601298174804a600360129808d804a6023a0129800a804a60c1201298271804a6024e01298094806ae035601b58161806d6035e01b581f5806d607c601b58360806d605ba))))
def a5 : List (Nat × Nat) := [(74,0x7e03301800a304f827012008002080c0040011), (85,0xe284d80ec04101f00ec06e016), (144,0x7883301800a304f827410007d028013009004101f00c0040011), (147,0x5f01e20cf057828c13e08003e81b00b802c), (148,0xfc07883301800a304f827410007d028012008203e018008002200e), (157,0x4401e20cc05182700a0048018008002200e), (163,0x7c83c41c20cf064828c13e09d), (191,0x8e01f409a03c0100074028011), (192,0xb0012e057028c0dc04101f00c005e012008803801a009), (197,0x5a808e04401800a304c014408203e01e00c00560270100074024011), (215,0xf1056828c13a08c)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f70013c009c052701eb0149c0a5c052705df0149c245c052703270149c0ca4052700fb0149c03bc052704ab0149c1254052707f10149c1d64052704d90149c0a4c0f69029781b580a5e127a035c8149c1254052701eb0149c03c4052700ef0149c12fc052708550149c192c052705930149c163c0527093b0149c15f40527057f0149c1604052705850149c172c0527093d0149c1a740527046f03514086610aa02198325808660b26021982c7808660b16021982c38086609d6021982748086609ce02198272808660e720219840680866000a021981aa808660b9e021982d5808660afe057c80ffc215403ff064b00ffc164c03ff058f00ffc162c03ff058700ffc0f0c03ff035700ffc174403ff080d00ffc15fc03ff057d049d407e6122e01f98193807e605ee01f9821f807e6088a01f9820d807e6081201f981f1807e6128201f980e9807e6092a01f983bd807e6100601f982bb807e60d3a01f98262807e6038a05e2800bc245c002f059d000bc0a54002f04bf000bc166c002f0329000bc0c9c002f04f3000bc13c4002f01f9000bc0c0c002f065f000bc07fc002f00fd000bc073c002f0129000bc014c002f00e7000bc0374002f02ff000bc1274002f04a7000bc12bc002f04ab000bc12b4002f0819000bc031c002f00b9000bc080c002f0017010cc1dbc043301b5010cc0864052703750149c24cc07090219848b808660652021984b78086605c207d68102c2154040b064b0102c164c040b058f0102c162c040b05870102c1604040b05cf0102c1614040b08f102e5406d6082e01b584b180e22002f02e9000bc005c03690203842a8080e0c96020382c98080e0b1e020382c58080e0b0e020382c18080e1056020384398080e12c607c480dac20ac036b01b50101c15fc040705bb0101c258c040703dd0101c22b4080901ff8181807fe122e01ff82aa807fe0b3601ff8090807fe07ea01ff8073807fe018e01ff805f807fe01ba01ff8222807fe095e019280fcc245c03f3059d00fcc166c03f3032900fcc0c9c03f3085500fcc192c03f3059300fcc163c03f3058b00fcc161c03f3082b00fcc15ec03f302f700fcc13cc03f304f100fcc157c03f300e700fcc07ac03f3012100fcc03ec03f300f900fcc03f403f3012900fcc0bac03f3002700fcc008403f3012d00fcc04ac03f301cf00fcc228403f3065f00fcc248403f302c500fcc097c03f306ed00fcc08ec03f3023d00fcc07e403ff001700ffc1ca403ff000b00ffc0f6403ff07c700ffc0d5403ff03d30309407e605ee01f981f7807e607ba01f981f4807e606ae06128094c245c025303290094c0c9c025301210094c03f4025305550094c13cc025304ef0094c13ac025304e90094c139c025304e50094c1ccc025307390094c2034025302e90094c0b9c025300050094c00240253012900fcc228403f3001700fcc06d403f3057f00fcc15f403f305ab00fcc0d5c03f3035500fcc0b0403f3023f0386406d610aa01b58325806d60b2601b582c7806d60b1601b582c3806d609e601b58277806d60ba201b582e7806d6058201b5811f81c320253082b0094c0044025300130094c21cc0253038d0094c0e3c0253023f0094c141402530847041e40486122e012182aa80486060e012181938048610aa01218325804860b26012182798048609de012182758048609d2012182738048609ca012182d28048606c2012181ca804860b12012182c2804860b02012182bf804860afa0121849f8048608f20121849d804860e66012181748048600220121800b804860b56012181f1804860006012181608048612820121811f81c32012b0055004ac0004012b0917004ac1674012b059b004ac0ca4012b0327004ac2154012b064b004ac13cc012b04f1004ac0254024301210094c14dc025300fd0094c04f4025305ad0094c0d8c0253058d0094c1624025305850094c16040253057f0094c15f40253093b0094c06d4025300e70094c157c025303030094c197c025101b5842a806d60c9601b5848b806d60a6e01b582d6806d60b1a01b582c4806d60b0a01b582c0806d60afe01b582be806d606c601b58194806d6064e01b5807e806d609d601b58274806d609ce01b58272806d60e6601b5839c806d605d201b58002806d6035e01b582d5806d6002603e48090c245c0243059d0090c166c024304f50090c13cc0243012100dac04fc036b013700dac048c036b012500dac1124036b043900dac0ad4036b022b00dac051c036b094500dac113c036b02e100dac12bc036b045300dac2524036b01eb00dac24f4036b041d00dac087c036b050f00dac2464036b024b00dac0c0c036b032103a340486122e012182ce804860b360121819480486064e012182798048609e201218090806d6060601b5832f806d6025201b58080806d6036a01f980e7807e60e6601f98073807e6129201f9817f807e6094e01f98256807e6103201f984a5807e612a201f984b1821ea039f085500e7c192c039f059300e7c163c039f058b00e7c00ac039f05d300e7c0d64039f058100e7c24ec039f057f02be406d605d201b5800d806d6035e01b581ed806d6110e01b584a881612025303f70094c031c025300b90094c114c0253095d020e40486097e0121848b804860b3a012182cd804860652012181938048610aa01218325804860b26012182c7804860b16012182af8048601e20121807b8048603b601218090804a6020201298094806d6005601b58093806d60ba601b581ac806d60b0201b5849d806d60afe057c8093c0bac024f09170093c0c9c024f03290093c0404024f08550093c192c024f05930093c163c024f058b0093c161c024f04f30093c13c4024f065f0093c2484024f02c50093c0964024f025f0093c1bb4024f023b0093c08f4024f012700dac06ac036b057f00dac15f4036b093b00dac1244036b036b00dac0d74036b035b00dac074c101d01ab82e8806ae0b9e01ab80c7806ae092a07548093c245c024f03270093c006c024f011b0093c0474024d) (ReplayFast.packedGroup 3 0x9170013c1674004f059b0013c0c9c004f08550013c192c004f05930013c163c004f058b0013c161c004f04f30013c13c4004f02fb0013c197c004f020f0013c2484004f02c50013c0964004f025f0013c1bb4004f023b0013c08f4004f00270095c1ccc025707290095c04b40257012b00fcc11e403f3029700fcc07e403ff093b00ffc002c03ff057d00ffc173c0afd002782af8009e03d6002780ed8009e01e2002780738009e097e0027848b8009e0b3a002782cd8009e064e0027842a8009e0c96002782c98009e0b1e002782c58009e0b0e0027823d8009e03f2002780ff8009e00260027810c8009e025a002780958009e00620027814b8009e1276002782be8009e004e029382e7815fa004f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7b842a801ee0c96007b82c9801ee09d6007b8274801ee09ce007b8272801ee0b4a007b81b0801ee07ea007b81f1801ee0b12007b8009801ee0b0a007b82c0801ee0afe007b82be801ee0302007b82d5801ee034a007b823f801ee088a007b839e801ee12ba007b803d8106a004f055f0013c07ac004f01db0013c03c4004f00e70013c12fc004f) (ReplayFast.packedGroup 0 0x7b848b801ee064e007b823d801ee039e))))
def a6 : List (Nat × Nat) := [(11,0x1e20cd060028c13e09c04802000fa05002080c0040011), (19,0x7883201800af051827c12008003e814009804101f00c0040011), (61,0x4b81900ae056028c13e09d027812008203e018004401a009), (74,0x3f01980c0051827c12008002080c0040011), (144,0x4401e20cd05182700a004f02400c0040011), (147,0x17c09d04b01e20cf057828c13e08003e813c09a03e01e00c002200f), (148,0x110078833414609c048014009e041018008002200e), (213,0xbf45d109602b015007d02680f006000c), (218,0x7f02f81700a304f81f806c018), (231,0x15c0a3027804401e004), (257,0x5f02e014609f04e00d8038018), (258,0x2e883c415a0a304e0240074028), (268,0x2200a805182400a004f02481040600200088038014004)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x13801c8004e0ece001382048004e06f60013843c8004e09fe001382bc8004e0486001382228004e063a07488002c245c000b05550002c0c9c000b04eb0002c13a4000b04e70002c1394000b00950002c0ba4000b047b0002c00c4000b07390002c04a4000b02e70002c06bc000b022d0002c2034000b00090002c00140027012b0009c004c043302190149c04b4052705050149c0d3c0527088b02d5408b605ce022d848b808b6064e022d823d808b60aaa022d8183808b610aa022d8325808b60b26022d8275808b609d2022d8273808b609ca022d82d2808b606c2022d81f1808b60b12022d8009808b60b0a022d82c0808b60afe022d82be808b60b56022d844e808b60006022d81bd808b61282022d8282804b20317055f00c5c07ac031700f300c5c03b4031700e700c5c005c0317091700c5c16740317059b00c5c0c9c0317085500c5c192c031704eb00c5c13a4031704e700c5c13940317002700c5c04f40317013700c5c00bc0317012300c5c0494031701b700c5c16b40317036300c5c1d0c0317058d00c5c16240317058500c5c16040317057f00c5c15f40317022d00c5c062c052701ff0149c16ac05270479039b4062e0e8a018b82418062e0316029383b380fda045b08550116c192c045b05ad0116c1634045b05890116c1614045b05810116c15fc045b02f30116c20ac045b04f50116c13cc045b00490116c013c045b05bd0116c1074045b050f0116c092c045b024f0116c0c84045b02510116c1d1c08a501ff848b807fe064e01ff8275807fe09d201ff8273807fe09ca01ff823d807fe090e05aa80c5c1d14031702ef00c5c13d4031704f100c5c01040317003900c5c102c0317037d00c5c13fc0317053d00c5c090c0317045300c5c0c740e91002780738009e002e002780008009e122e002782cd8009e012a002780188009e004e018b839c8062e0a6e018b84068062e05ce018b80048062e0796018b81be8062e0a0a012c804ac245c012b0327004ac2154012b064b004ac164c012b058f004ac162c012b0587004ac160c012b0733004ac1ca4012b0029004ac11e4012b05c9004ac0d4c012b057d049d4009e01ce002781748009e004e0095825f8025600620095809d80256012a018b80d78062e0872018b800d80f8a006308550018c192c006305930018c163c0063058b0018c161c006305830018c00a40063003100c5c17240317035300c5c15f4127d009581748025603b6009580bc8025601ce0095848b80256064e0095842a802560c96009582c9802560b1e009582c5802560b0e009584158025602760095839c80256035e009581738025600aa0095800d8025602360095808e80256002a009581d4802560ba2009582ab802560c120095844f802560afe009581f38025609c6009582dd80256054a009581f580256046200958276802560a1206d4802ac245c00ab0327002ac11ec00ab0855002ac192c00ab04eb002ac13a400ab04e7002ac139400ab05ad002ac0d8c00ab03e5002ac163400ab0013002ac162400ab0585002ac160400ab057f002ac15f400ab05ab002ac227400ab0003002ac0df400ab010304a04009e05d2002781df8009e08a2002780148009e00360027809d8009e035e03ec800bc0004002f0917000bc1674002f059b000bc0ca4002f0327000bc14d4002f04f3000bc13c4002f04eb000bc0254002f0555000bc09bc002f0551000bc005c004f013f0013c04f4004f043b0013c009c00ab0303002ac197c00ab03f5002ac031c00ab00b9002ac02fc00ab0445002ac106c00ab0409002ac0b0c00ab02e1002ac1b3c00ab06d1002ac0b6c00ab02d5028f4009e10aa002783258009e0b260027848b8009e012a002782aa8009e0b360027800b8009e027a002782d28009e0b12002782c28009e0b02002782bf8009e0afa002781b08009e027e0027821d8009e0b3a002780928009e0246002780178009e09d60027829a8009e0652002781938009e04de002782a88009e060e0027802a8009e097e002780008009e09d2002782738009e09ca002782af8009e01d6002780738009e01e6002780f58009e004e018b81fa8062e0ece018b839d8062e03fe018b812c8062e0e6e018b823c8062e0b56018b80408062e00fa018b820d8062e07c6018b82868062e115a018b847d8062e11e2018b813f8062e072a018b84a08062e0316022d8035808b6045a0293820480a4e0cb60293812b8246204b30917012cc0c9c04b304eb012cc13a404b304e7012cc139404b3047b012cc12240b5501ff827a807fe09e201ff8273807fe09ca01ff8038807fe00da01ff8204807fe128201ff827e807fe025a01ff836b807fe042201ff84b5807fe048601ff8222807fe063a07488013c13cc004f04f10013c197c004f09210013c0964004f04450013c24f408350017848b8005e012a001782aa8005e060e0017802a8005e0002001782ce8005e0b36001781948005e064e001782798005e09e20017800b8009e004e01ff8181807fe0cbe01ff80fc807fe04be01ff807e807fe129201ff80e7807fe01ce01ff80ff81cca04bf0303012fc0bfc04bf04a7012fc12b404bf0819012fc254404bf094b012fc258c10f501ff848b807fe064e01ff823d807fe039e01ff8174807fe035e01ff80fc807fe0e7201ff8406807fe05ce01ff8004807fe025601ff8009807fe043201ff8096807fe0a0a01ff84a580dca03f303f500fcc031c03f300b900fcc111403f3095d020d4009e122e002782cd8009e064e002782af8009e01ce002780798009e004e01f9803d807e60e6601f98394807e608f201ce803dc245c00f70327003dc13ac00f704e9003dc139c00f704e5003dc0ba400f7047b003dc06bc00f701cf003dc1ce400f702e7003dc01ec03f3000b00fcc002403f3000500fcc04ac03f3001300fcc086403f3012d00fcc141403f3034f00fcc222c0b55012d8278804b609de012d8366804b6046a07108095c13c4025704ef0095c0f0c025703710095c14140257083d0095c0aec0e21) (ReplayFast.packedGroup 3 0x170009c0004002709170009c16740027059b0009c0c9c002708550009c192c002705930009c13d4002704f30009c13ac002704e90009c139c002704e50009c157c002700e70009c03b4002700f30009c07ac0027018b0009c0c1c002705550009c00140027013d0009c00bc002701230009c0494002701b70009c1694002703610009c1d0c002705890009c0bcc002705850009c16040027057f0009c15f400270013001cc07fc00730737001cc11e4007305ab001cc01240073004f001cc0e540073041b001cc143c0073024b001cc093c00730321001cc09440073074702224004e0e8a001381778004e10aa001383258004e0b26001382d28004e0b120013827a8004e09e2001382418004e0082))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x303001cc21540073064b001cc164c0073058f001cc162c00730587001cc20ac0073057b001cc0e9c007307c7001cc0f54007300c9001cc24cc07b1002f8181800be09e2002f81df800be018a002f8060800be0176002f8064800be0802002f820a800be084a002f823a800be11ee002f8499800be07da002f8238800be0976002f8257803720027) (ReplayFast.packedGroup 0 0x1cc12ac007304af001cc129c0073))))
def a7 : List (Nat × Nat) := [(2,0x8803c419a0a304f02400a004f02080c0040011), (9,0x1f80c0051824010004101f00c0040011), (11,0x1f80c0051827c12008002080c0040011), (19,0xa083f01980c0051824010005002080c0040011), (23,0xa003f01e20c0051827810007c02080fc060020), (24,0x2200a304f014009e030010004401e00d), (28,0x1500a304f010407e039), (42,0x1e20cc06482b014604c024004401a009), (61,0x12e08803c41900ae051827c13a090028013c08203e018008002200d), (74,0x11005182780a004f018008002200c), (150,0xf105c02a4146088), (252,0x6402b814609f04e812008203f), (255,0xb000a300d804801a006), (278,0x7883341580a3024004401a009), (300,0xb000a3015804801a006), (303,0x2b814609f04e810407e039)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x778000801de122e007782ce801de0b3600778194801de064e0077842a801de0a6a00778297801de09d600778274801de09ce00778272801de002e00778080801de01ba00778163801de04da0077814c801de0aa20077803b80bee124202fb80e780bee0e9602fb817380bee024e02fb84ae80bee043202fb818f80bee0f3602fb816f80bee0b8a02fb81b280bee070202fb81fc80bee083e02fb830380bee020602fb82c880bee079e02fb82c680bee000602fb83d980bee0b1202fb81f380bee0b0a02fb828a80bee0b0202fb842680bee0afe02fb820680bee0afa02fb832a80bee010205aa816fc245c05bf0329016fc0c9c05bf026d016fc14d405bf04eb016fc0b8410110127848b8049e06520127849c8049e11ea0127817081f5a00ef0917003bc167400ef0001003bc004c00ef02f5003bc01a400ef02c7003bc076c00ef00dd003bc019400ef0061003bc005c00ef00e7003bc166c00ef02df003bc04ac00ef04bf003bc049c00ef074b003bc0b9c00ef0219003bc0bec00ef04af003b4049e122e012781938049e0652012780808049e03b60127807b8049e01e2012780938073a05f704ed017dc245c05f70329017dc0c9c05f7026d017dc0bd405f70001017dc167405f704f5017dc13cc05f7018b017dc086405f70465017dc138c05f70293017dc107c05f7021f017dc143c05f70725017dc092c05f7052b0378401de002600778032801de00c20077848b801de0b3a00778000801de05ea00778034801de058e0077816f801de02560077825f801de03b60077806e801de064e00778194801de002e00778080801de01ce007782cd801de09ea00778279801de069e00778445801de07120077809f801de127600778271801de0e9600778149801de052e0077803b80bee043e02fb828780bee04ae02fb812580bee06ea02fb819081882025709170095c1674025704eb0095c14d4025703290095c0c9c0257026d0095c1544025702f50095c0004025705310095c2324025703870095c04ac05f70147017dc0a9405f7095f017dc09cc05f708bb017dc0ab405f707a9017dc147c05f70213038f40b7e000202df848b80b7e0b3a02df800980b7e05ea02df803480b7e058e02df814c80b7e03b602df806e80b7e00ca02df803080b7e002e02df807880b7e10aa02df832580b7e0b2602df82c780b7e0b1602df82c380b7e105602df827480b7e09ca02df849c80b7e0c7a02df81d280b7e0b7a02df81d180b7e005e02df808180b7e0afe02df825f80b7e09c602df82c080b7e035602df814980b7e0b0a02df84568172a058f09170163c0ca4058f052f0163c1394058f05170163c10ec058f05210163c148c058f02b50163c0a6c0dc50077848b801de0b3a00778009801de00ca00778030801de05ce00778095801de09e600778278801de00020077832f801de05ea00778034801de002e007780ed801de03960077803b80b1e043202c7827180b1e049e02c7814b80b1e031602c7823280b1e0526041e814bc0e24052f03770149c074c0d55024f828782462043302f5010cc04fc043304ed010cc062c04330461010cc0aa404330509036a4062e09da018b82758062e0a6a018b848b8062e0652018b81938062e04da018b82a88062e054a018b84af8062e0dca018b81568062e0426051e809fc23ac027f014701c2401de122e007782ce801de09d60077829a801de065200778193801de04da007782a8801de00020077814c801de002600778032801de00c200778173801de02560077825f801de0b360077817a801de00d20077800b801de0202007780e7801de01fe0077849c801de11ea007781d2801de0722007781cf801de06a200778017801de0206007784af801de034a00778330801de09c6007781c6801de0de60077803b804fe061e06048095c0bd4025709170095c0ca4025703270095c14d4025704eb0095c110c025703a30095c2324025703870095c09b4025702b50095c0a940257095f0095c13b4025702ad0095c1b9402570213028f40376122e00dd82ce80376000200dd817a8037600d200dd80328037600c200dd800b80376065200dd8193803760a5e00dd82728037605d200dd800d80376023600dd808e80376004e00dd825f803760c1200dd82718037601ba012b8220804ae0a2e012b821d804ae0a46012b815a804ae053607ca806ec01a401bb0917006ec167401bb0299006ec00bc01bb01af006ec0fac01bb014701f3400be00c2002f848b800be0652002f849c800be11ea002f81d0800be05c607d68013c0e8c004f01af01f64005e122e001781948005e064e0017829a8005e0a62001782758005e06fa001781cb8005e08920017821c8005e054a0017815a8005e0536001780a38005e04da0017845d8005e0dc6001783708005e055a001781708005e0a3e001783d48005e04260017813881c7a002700010009c245c0027059d0009c166c002703290009c0c9c002705350009c13ac002700170009c004c004f03030013c009c005f03070017c1554005f026f0017c0314005f002f006ec039c01bb0005006ec04fc01bb013d006ec10ec01bb05d9006ec06dc01bb02b3006ec0b8401bb02c3006ec030401bb00bb006ec1b3c01bb06d1006ec102401bb041b006ec0b6c01bb02d5028f40316060600c5825380316095e00c5801c80316008200c5840c80316018a00dd8063803760bc203c08020c13cc008304f10020c08f40c61002780098009e06060027800b8009e00020027848b8009e0b3a002782cd8009e06520027829a8009e09d6002780208009e005e0027801380376027e00dd809e80376026e00dd822480376076a00dd82ec80376056600dd817080376018200dd805d80376058600dd83e8803760d9e00dd836880376081600dd820e8037605b600dd816a8147a005f002f006ec12fc01b90041818180106122e0041825380106095e00418256801060ade0041801c80106020600418020804ae0a6e012b82ee8165a008303030020c0ecc008301930020c03240889) (ReplayFast.packedGroup 3 0x2fb83f580bee0fda02fb83e280bee063a02fb810880bee09fe0242803bc13ac00ef0535003bc245c00ef0329003bc0c9c00ef026f003bc154400ef0295003bc155400ef0533003bc10ec00ef037b003bc0e5400ef07d7003bc13b400ef02b1003bc0b8400ef06e3003bc14fc00ef027b003bc088400ef08b7003bc1e940e01001780098005e00c2001780328005e00d20017817a8005e00020017848b8005e0b3a001782cd8005e01ba0017800b801de026e0076806ec245c01bb0329006ec14bc01bb04e5006ec0c1401bb0537006ec145c01bb0449006ec148401bb0523006ec0ad401bb029b0371401de03b600778079801de01e200778073801de002600778030801de00ca00778034801de05ea))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7cb018fc1b8c063f0581018fc0e14063f030d018fc1bec063f04af018fc138c063f07eb018fc1d4c063f05d5018fc060c063f0545018fc13f406dd02fb803080bee000202fb842a80bee0c9602fb82c980bee0b1e02fb82c580bee0b0e02fb82c180bee105602fb827a80bee09e202fb849c80bee074a02fb81d180bee005e02fb825780bee09c6) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x327018fc09bc063f0555018fc0bd4063f0855018fc192c063f0593018fc163c063f058b018fc20ac063f08eb018fc0e1c063f05bb018fc0e24063f02b1018fc15fc063f) (ReplayFast.packedGroup 0 0x63f0917018fc0ca4063f))))))
def a8 : List (Nat × Nat) := [(9,0xfc060028c12008002080c0040011), (11,0xa083f01980c0051827c12008002080f8060011), (19,0x3f01e20a304601f005801c), (23,0x3c41a00c0051827c13809003c0104042011), (32,0x1e20cf05f02bc1520a3), (59,0x3f01e20cf066828c14009f0300120038018), (98,0x3c419e0a304f010407e039), (110,0x78833c1980a3050027c0c0049), (147,0x3fc1e20d0060028c13e09c0480104042011), (149,0x1fc0fc064830014609f04e82400f80480208084038018), (159,0x78833c1920a304f827413009003c0104042018), (197,0xe106783241460a004f8274132088), (268,0xf1067832414609f04e82401100780300104042018), (295,0x1fc0fc05f02ec14609d), (329,0xbe03f010007f03e81d009a03b), (331,0x5f01fc0fc05d028c13008003e81d009a018), (355,0xf106783301900a3050027c0c0048), (367,0xff07883841bc0d0064828c14009d), (381,0x2f00fe07e03401800a304f82701200800248104042011), (399,0x5e01fc0fc06f034019a0a304e82601200800248104042018)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f825f800be065a002f8275800be09d2002f8273800be09ca002f8256800be0926002f83f7800be0ee6002f8395800be0cea002f843a800be023a002f819b800be0e06002f8456800be0ee2002f819d800be126e002f8058800be08fe07fa800bc076c002f00f1000bc0d2c002f0331000bc0574002f0917000bc14dc002f033f000bc218c002f057d000bc15fc002f0327000bc2154002f064b000bc164c002f058f000bc162c002f0587000bc005c005f04a50017c124c005f06090017c0a4c005f032f0017c0474005f033b0017c040c005f08ad00d54005e03b6001780758005e0662001780ae8005e122e001781938005e0e560017833a8005e023a0017819b8005e118e0017845680cea002700010009c245c0027059d0009c166c002703290009c0c9c002708550009c192c002705950009c20ac0027057b0009c14d4002704eb0009c004c002f02f5000bc0194002f005b000bc005c005f08cb0017c22e4005f05c70017c0efc005f036d0017c0a6c005f05810017c13b4005f05850017c1624005f058d0017c1644005f002f0034c16b400d301b70034c09bc00d302b10034c03e400d306790034c196c00d307cb0034c1b8c00d303c10034c0ef400d3030d0034c0a7c00d3053f0034c12bc00d305c30034c22dc00d3016d0034c06f400d303af0034c02f40c4d002f8415800be0af6002f82e3800be0b02002f82c2800be0b12002f82c6800be0b22002f81df800be097e002f848b800be0b3a002f814d800be0b36002f8194800be064e002f842a800be0a6a002f8299800be09ea002f8279800be09d6002f829b800be01fe002f81d9800be04da002f8081800be054a002f833c800be0b5e002f81d3800be0dc6002f8370800be05be002f8255800be0622002f8156800be05c6002f81e0800be0f42002f82d9800be077a002f80b4800be0222002f80e8800be1072002f80ed800be0fc6002f8070800be05e6002f8181800be017a002f812480eba002f0013000bc0194002f0069000bc0bd4002f0001000bc245c002f059d000bc13cc002f04f1000bc005c005f03030017c197c005f002f003bc04ac00ef02b5003bc0a6c00ef0077006ec07e401bb00f7006ec0374027f035301a2404ae00d2012b8032804ae09e6012b8278804ae122e012b82ce804ae0606012b832f804ae005e012b817a804ae0652012b8193804ae0a6a012b8298804ae09d6012b8136804ae0532012b82a8804ae00ee012b80a3804ae05be012b807b804ae0316012b8152804ae12be012b8139804ae1176012b8156804ae0f52012b828f804ae0426071e807bc252c06e500778279801de09e20077848b801de0b3a00778181801de0cbe00778030801de024e007781c8801de018e03a48017c0e04005f096f01fc4005e0026001780308005e00ca001780348005e05ea001780008005e122e001782ce8005e0652001781938005e0a6a001782758005e002e002f807b800be052a002f8137800be00ee002f8017804ae0aa2012b807d804ae0256013f809f8075612ba01d581a980756083e01d583f9807560c1e01d582068075605fe01d581318258a027f0917009fc1674027f04eb009fc14d4027f0329009fc0c9c027f026f009fc1544027f0533009fc14bc027f0345009fc118c027f086f009fc117c027f04bf009fc1524027f00e1009fc1684027f02ff009fc129c027f04af009fc168c027f040d009fc0d3c027f0963009fc09ec027f02af009fc0884027f0257009fc1e940e01012b848b804ae0b3a012b8000804ae052a012b8009804ae00ca012b817a804ae11d6012b81c3804ae0562012b825f804ae0f96012b8070804ae095e0384807bc005c01ef0013007bc018401ef0065007bc01a401ef02f5007bc000401ef0917007bc167401ef0329007bc0c9c01ef0535007bc13ac01ef00dd007bc0b1c01ef026d007bc0a6401ef0551007bc00bc01ef00f70095c0384025704bf0095c23240257012b009fc0b84101100f7848b803de065200f7842a803de0c9600f782c9803de0b1e00f782c5803de0b0e00f78415803de0af600f78253803de095e00f78255803de027e00f7810c803de020600f7813c803de117607c68017c005c005f00130017c0184005f00010017c0e8c005f002f007bc12fc01ef04af00704005e0026001780308005e00ca001780348005e05ea001780008005e122e001782ce8005e0652001781938005e10aa0017829a8005e0a66001782758005e01e20017807b8005e0396001780ed8005e03d60017800b80756052a01d58137807560aa201d5803b8075601f201d584408075605f601d5849080756058601d580938075612ba01d581a98075608c601d582e280756070201d581fc80756083e01d5825f807560c0e01d58276807560b2201d582c6807560b1201d582c28075606aa01d583ce807560b6201d581a78075603aa0357823080d5e1062035783b480d5e095e035783f680d5e09a20357818e80d5e101e0357837f80d5e04c6040c81aac09ec06ab02af01aac088406ab035101aac1c0406ab02e901aac083406ab032101aac2044110d035381588196a05f70917017dc0ca405f70327017dc09bc05f7059d017dc000405f702f5017dc01a405f70065017dc018405f70077017dc03e405f70881017dc03ec05f704eb017dc14d405f70551017dc0a5405f70555017dc166c05f70533017dc14bc05f702fb01a9c0c7c06a704ed01a9c0d1406a7046301a9c21bc06a7035301aac147406ab027b01aac0abc06ab022101aac198c06ab070101aac143c0f490353842a80d4e0b8a0353841780d4e08ca0353829980d4e0a62035382d880d4e069e035380b480d4e08c20353835980d4e104e035382d380d4e037605b681a8c0abc06a30221039140d3e0a12034f829a80d3e09d6034f828f80d3e10a6034f8109817d2068b04ed01a2c13ac068b053501a2c245c068b032901a2c0c9c068b026f01a2c1544068b053301a2c0ac4068b06e301a2c14fc068b027b01a2c0884068b08b701a2c1e940e01) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4af0017c138c005f09310017c076c0c11001780098005e0696001781988005e02ba001780008005e122e001782ce8005e0a6e0017819f8005e0532001781938005e06520017807f8005e10c6001782be8005e0afe001782c08005e0b0a001782c48005e0b1a001782c88005e097e001782cd8005e10aa001782af8005e01d6001780748005e01e6001780bc8005e03b60017800b800be069a002f8490800be0672002f8017801de065e00778034801de068600778099801de0f26007783bc801de02c208488034c245c00d303290034c0b840fad002f8198800be02ba002f848b800be064e002f8194800be0202002f8431800be0afa002f82bf800be0b02002f82c2800be0b12002f82c6800be0b22) (ReplayFast.packedGroup 2 0xbc004c002f0341000bc0d2c002f04bf000bc0004002f0917000bc1674002f04f3000bc13c4002f04e9000bc1394002f0331000bc18f4002f015d000bc005c005f03030017c197c005f03390017c031c005f00b90017c02fc005f034d0017c0cec005f068d0017c22b4005f09330017c0cdc005f03490017c063c005f))))
def a9 : List (Nat × Nat) := [(9,0x7e03001460900400104060011), (11,0x3f01980c0051827c1380900400104060020), (52,0x3fc1e20e1068028c13e099), (418,0x3f81f80e1068033c19a0a3050027c13a099), (423,0x3e41b40d4051827c13a099), (424,0x36c19a0a004f827412808c), (425,0x3fc1e20e106f033414009d)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x58d007bc164401ef0607007bc16d401ef0535007bc0d1c01ef059f007bc14cc01ef0531007bc13d401ef04f3007bc076c01ef01eb007bc1f0c01ef0827007bc0cec01ef030301244005e0026001784318005e0afa001782bf8005e0b02001782c28005e0b12001782c68005e0b22001781a58005e097e001780008005e122e001782ce8005e0b36001781948005e064e0017842a8005e0a6a001782758005e002e00f782aa803de04de00f7819f803de0aa200f7807c803de01ee016381088058e02f2016380ea8058e0426016381a18058e0272016384118058602c6016180b0821220427022b01a940846122e021182ce8084609e602118278808461262021182af8084604be021181818197a03ab034d00eac245c03ab032700eac0ca403ab055500eac0cfc03ab00f900eac167403ab04eb00eac14d403ab026f00eac154403ab000100eac0a5403ab086300eac15f403ab057f00eac160403ab058500eac162403ab058d00eac164403ab034b00eac166c03ab085500eac05e403ab01d50108c0cbc042302290108c0d14042303430108c059404230139041140756039601d580bc80756069a01d5848b807560aaa01d5819f80756095a01d580c580756068601d580b281e12031702f100c5c0d340317091700c5c15540317033f00c5c0ca40317032700c5c09bc0317053100c5c13d4031704f100c5c08ac031702b100c5c01dc0317071d00c5c1b8c0317034900c5c0c340317082900c5c1bec0317052700c5c1fac031700dd00c5c1a240317024300c5c060c031704fd019a403de002600f7848b803de002e00f782aa803de067e00f781a5803de097e00f78000803de0b3a00f782cd803de09ea00f78279803de09e200f7807b8062e0606018b832f8062e0672018b80638062e017e018b81a68062e0d1a018b84998062e0692018b82578062e09c6018b84988062e01d6018b80748062e01de018b80bc8062e0396018b80ed8062e0fda018b80c580756063a01d581978075604220240807bc004c01ef0331007bc245c01ef0327007bc0ca401ef0017007bc155401ef033f007bc03e401ef059d007bc000401ef0295007bc218c01ef057d007bc15fc01ef0581007bc161401ef0589007bc163401ef0591007bc0d2c01ef059b007bc215401ef055f007bc03ac01ef00e9007bc03bc01ef0179007bc072c01ef01db007bc03dc03ab018b00eac0cbc03ab006900eac0d0c03ab015b00eac04e403ab061500eac1de403ab016104244062e0662018b848b8062e0aaa018b819f8062e097e018b81938062e095a018b82498062e0f06018b83be8062e01ba018b81a48062e031601d581a18075602b601d5809c80756029e075c80c5c0b74031702c300c5c0c8c0317033100c5c245c0317032700c5c0ca40317055500c5c0cfc031700f900c5c13ac0317053500c5c09bc0317055100c5c0a540317086300c5c15f40317057f00c5c16040317058500c5c16240317058d00c5c16440317085500c5c14cc0317053100c5c139c0317031300c5c01dc031700f100c5c0cec0317069500c5c18dc0317051d00c5c09ec0317084900c5c15b40317029100c5c00fc0317022700c5c24cc0d1900f18161803c6064600f1848b803c6065200f18193803c604de00f182aa803c60a6a00f1827a803c609e600f18275803c60cca00f1812e803c601e2018b834f8062e049a018b81678062e05b6051e807bc157c01ef01cb007bc05e401ef0013007bc0cc401ef0917007bc005c01ef0555007bc0cfc01ef059d007bc000401ef0295007bc0d2c01ef059b007bc0c9c01ef034d007bc03dc0317032f00c5c04ac0317034900c5c04fc0317034300c5c056c03170165030a404fe122e013f8194804fe05c607d68095c13d4025704f10095c12bc025704e30095c1fac025707ed0095c1a340257031d0095c0844025704ff0121403de002600f781a6803de0abe00f780f5803de03b600f78077803de01d200f78075803de066200f7848b803de064e00f78194803de002e00f782aa803de067e00f7807c803de10c600f782be803de0afe00f782c0803de0b0a00f782c4803de0b1a00f782c8803de069600f7825f803de000200f782cd803de10aa00f78256803de092600f783c1803de0efa00f7807b804ae0676012b831b804ae03a6012b8424804ae099e0576807bc245c01ef0327007bc0ca401ef0555007bc0cfc01ef00f9007bc09bc01ef0863007bc15f401ef057f007bc160401ef0585007bc162401ef058d007bc164401ef0855007bc165401ef0533007bc13d401ef04f3007bc199401ef00f1007bc246401ef0257007bc088c01ef068d007bc092c01ef003f007bc1e8401ef051d02e1403c609ce00f18272803c605e200f1836b803c609ee00f18286803c6025a00f1819b803c6066a00f18432803c6092a0758806ec138c01bb015303a9401de06260077829a801de09d60077817181a0a002f0013000bc218c002f057d000bc15fc002f0581000bc1614002f0001000bc245c002f059d000bc13cc002f04f1000bc005c00ef0077006ec0c0c01bb0951006ec197c06710077800b801de00260077848b801de06820077829b801de067e00778193801de06520077807f801de10c6007782be801de0afe007782c0801de0b0a007782c4801de0b1a007782c8801de069600778000801de0b3a007782cd801de10aa007782af801de02f20077803b80376016200dd81a18037602b200dd8099803760ef200dd84248037602c207928058c13ac016305350058c245c016303290058c0c9c0163026d0058c1544016302e10058c08ac1289007782af801de03b60077800b801de00260077848b801de06820077829b801de067e007781a5801de097e00778000801de0b3a007782cd801de069a00778017801de0692007780a3801de0686007780ac801de02ca0077809981e4a005f034d0017c0d2c005f04f50017c13cc005f04e30017c0a4c005f033b0017c087c005f050f0017c093c005f024b0017c095c005f03210017c18840d19) (ReplayFast.packedGroup 3 0xc7007bc13ac01ef0535007bc0ca401ef0327007bc0d0401ef0537007bc0cfc01ef026d007bc154401ef0299007bc03fc01ef0017007bc0bd401ef0863007bc15f401ef057f007bc160401ef0585007bc162401ef058d007bc164401ef034b007bc12fc01ef059b007bc215401ef064b007bc164c01ef058f007bc14cc01ef0939007bc0cc401ef08cf007bc040c01ef015d007bc0d0c01ef0335007bc0a9401ef095f007bc04fc01ef04ab007bc22bc01ef06f3007bc14b401ef0349007bc1ac401ef030f007bc212401ef016d007bc06f401ed00c782798031e09e200c781818031e018e0163832f80ce201ef00a5007bc14bc01ef0863007bc15f401ef057f007bc160401ef0585007bc162401ef))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2f82da800be0696002f825f800be0a6a002f81a3800be0b3e002f82cd800be10aa002f8299800be0a62002f80bc800be03b6002f80f5800be005e016381a48058e028e016381a18058e11d6016380ac8058e02ca016380998058e069e016383af8058e104e016381878058e09960848807bc245c01ef059d007bc000401ef0013007bc0d3401ef) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2f8193800be0a6e002f819f800be04da002f807f800be014a002f8297800be10c6002f82be800be0afe002f82c0800be0b0a002f82c4800be0b1a002f82c8800be0c0e) (ReplayFast.packedGroup 0 0x2f848b800be0b3a002f8000800be069a002f8063800be0652))))))
def a10 : List (Nat × Nat) := [(11,0xfc060028c13e0900400104060020), (23,0x14107f03f01800a304f82741200800268104042010), (59,0x7c83c41c20de06803341460a0), (88,0x7f83c41c20cf064828c13e09d), (99,0xf1067828c13e09003f810407e010), (110,0xbc02000fa0790340124070019), (120,0x9403fc1f20f1070833c19a0bb051827c12006801c00c0032010), (123,0x3f81f80cc060028c13e09c0480200082030), (149,0xbc028c13e09904802000fe07d03c8124082010), (159,0x3e41e20e1068028c13e099), (176,0xe046af030817c0a804f), (197,0xbc03f81e20e106f034019a0a304f827412008003e80e0032010), (265,0x3fc1e20e106f033413e09d)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xad814a802b60aaa00ad829a802b60a6200ad8297802b609d600ad8369802b60ce600ad803b802b60dd600ad832881b1a005f09170017c1674005f00010017c0b0c005f03230017c218c005f057d0017c2154005f064b0017c164c005f058f0017c162c005f05870017c160c005f05c90017c14d4005f03470017c15fc005f05810017c1614005f05890017c1634005f05910017c181c005f08350017c1684005f034b0017c12fc005f059b0017c0ca4005f03270017c14cc005f052f0017c13ac005f03410017c14dc005f033f0017c09b4005f02990017c058c005f05630017c24c4005f00eb0017c05e4005f07750017c0d0c005f02e10017c00bc015b02a50056c1c6c015b05670056c14ac015b051d0056c1adc015b06cf0056c091c015b068b0056c1f34015b06c10402400be122e002f82ce800be0a6e002f819f800be0532002f8198800be0652002f8197800be120e002f8249800be04ee002f833a800be0f9a03368016c218c005b057d0016c2154005b064b0016c164c005b058f0016c162c005b05870016c160c005b05c90016c15fc005b05810016c1614005b05890016c1634005b05910016c12fc005b09170016c1674005b03290016c0c9c005b05950016c14d4005b04eb0016c0d34005b00c90016c00b4005f02f50017c0164005f08cb0017c22e4005f032f0017c0a6c005f002f0056c0d04015b05550056c09bc015b02b10056c0cfc015b06790056c1f2c015b06e30056c03e4015b03490056c0a7c015b04af0056c138c015b05c30056c1ac4015b01bd0056c072c0fd9002f848b800be0b3a002f814d800be10c6002f82be800be0afe002f82c0800be0b0a002f82c4800be0b1a002f82c8800be097e002f8194800be064e002f842a800be0c96002f82c9800be0b1e002f829a800be09d6002f829b800be01fe002f819f800be04da002f80b1800be054a002f833c800be0b5e002f8358800be0dc6002f8370800be03b6002f8188800be055a002f8171800be0b66002f81a4800be03a205708016c245c005b059b0016c0d34005b01710016c0324005b00a50016c14bc005b08630016c15f4005b057f0016c1604005b05850016c1624005b058d0016c1644005b06070016c16d4005b05350016c0d1c005b059f0016c2154005b05330016c14c4005b055f0016c07ac005b06b30016c209c005b05a70016c0c74005b05b70016c0684005b01bb0016c070c005b01c50016c136c005b093d0016c1d1c005b03490016c1a34005b033b0016c0744005b05010016c246c005b08490016c0954005b08170016c00b40cd1001780098005e10c6001782be8005e0afe001782c08005e0b0a001782c48005e0b1a001782c88005e06960017825f8005e00020017848b8005e0b3a001781948005e064e0017842a8005e0c96001782c98005e0b1e0017829a8005e09d60017800b800be05ea002f8017802b60aaa00ad814a802b604de00ad819f802b60aa200ad807c802b6015a00c784908031e01ee00c7819c8031e12ba00c781098031e12a200c7819d8031e068600c784758031e015e00c781a48031e095e00c783588031e09c600c780e58031e03b600c7831c8031e108a00c784248031e0df200c7831d8031e1176068c8057c13b4015f09170057c1674015f02c30057c2484015f03290057c0c9c015f026f0057c0a54015f02dd0057c0d3c015f03510057c0a04015f020d0057c17dc015f06510385402b6122e00ad82ce802b609d600ad829a802b6065200ad8193802b6005e00ad8137802b60aa200ad8009802b60aaa00ad819f802b6000200ad814a802b6002e00ad81a5802b6097e00ad8299802b6069a00ad8063802b6015a00af80578038601c200f5817f803d6094e00f58257803d6095a00f58346803d6069200f58197803d612c600f581a7803d604ae00f5813d803d6055e00f58110803d60f4a07008057c245c015f059d0057c0004015f034d0057c031c015f03270057c0ca4015f05550057c0cfc015f00f90057c09bc015f02f50057c0294015f052f0057c218c015f057d0057c15fc015f05810057c1614015f05890057c1634015f05910057c181c015f05b50057c14d4015f03470057c167c015f034b0057c166c015f08550057c14cc015f05310057c072c015f01eb0057c02bc01eb0343007ac23ac01eb0165007ac04ac01eb06b3007ac209c01eb0349007ac169c01eb034f007ac16dc01eb030f007ac070c109100af848b802be0b3a00af8275802be0a6a00af8194802be064e00af8137802be0aa200af8000802be052a00af81a5802be068a00af8197802be095a018a8056c245c015b059d0056c031c015b08630056c15f4015b057f0056c1604015b05850056c12fc015b08550056c192c015b05930056c163c015b09390056c233c015b03430056c04fc015b03490056c12bc015b012b0056c072c0d61002f800b800be05ea002f8009800be10c6002f82be800be0afe002f82c0800be0b0a002f82c4800be0b1a002f82c8800be0696002f825f800be0002002f848b800be0b3a002f82cd800be0652002f8193800be10aa002f8325800be0b26002f82c7800be0b2a002f829a800be09d6002f81a0800be0a6e002f807f800be067e002f8136800be0532002f82a8800be02c6002f8017802b6124200ad819c802b601ee00ad816f802b612ba00ad84a8802b6068600ad8475802b6067600ad8358802b602b200ad8099802b602c200ad8081802b601ea00ad80bc802b60ebe00ad819a802b6061a00ad845d802b60d1a00ad824b802b600d600ad8056802be015e01d5818e80756099601d58177807560b8601d5813881c7a01ef0939007bc233c01ef006901a1400be0002002f8009800be122e002f81a0800be0a6e002f819f800be02c6002f800b800be10c6002f82be800be0afe002f82c0800be0b0a002f81a5800be097e002f82ce800be10aa002f8325800be0b26002f82c7800be069a002f807b800be018e002f801781ac202c704ab00b1c12b402c7033500b1c040c065d) (ReplayFast.packedGroup 4 0x70c245c01c3059d0070c000401c302c30070c218c01c3057d0070c215401c3064b0070c164c01c3058f0070c162c01c305870070c160c01c305c90070c0d2c01c304bf0070c166c01c303290070c0c9c01c305350070c14cc01c3052f0070c13ac01c303410070c14dc01c3033f0070c09b401c302990070c058c01c305630070c24c401c301790070c1dd401c303430070c0b8401c302df0070c08c401c309070070c09dc01c307cd0070c1b04100900c780008031e002600c781a58031e002e00c780168031e10c600c782be8031e10aa00c783258031e0b2600c782c78031e0b1600c782c38031e0b0600c782e48031e0a6a00c781a38031e0afe00c782c08031e0b0a00c782c48031e0b1a00c782c88031e0c0e00c7841a8031e0b4200c7825f8031e122e00c782ce8031e0b3600c781948031e064e00c781988031e005e00c782aa8031e04de00c7819f8031e01f200c7806380386068600e184488038602b600e1809c803860c2a00e183c98038602f200e18062824c2018f09170063c1674018f04eb0063c14d4018f03290063c0c9c018f026f0063c158c018f02950063c1554018f02c30063c0c8c018f05310063c14bc018f02e10063c02b4018f07890063c0874018f071b0063c09f4018f02ab0063c2054018f06510063c147c018f06c70063c0b3c018f01310063c1a7c018f0251035b402b6122e00ad8194802b6064e00ad8137802b60b3a))
def a11 : List (Nat × Nat) := [(11,0x7e030014609f0480200082030), (22,0x3f81e20c0051827812008003e8104060010), (23,0x7f83f01980c005182781380900400104040010), (86,0x8003c41dc0e106f03341800a304f0270130090), (87,0x3fc1f20f106683001460a004f8274132090), (99,0xfc060028c1380900400104060020), (112,0x7f83f01980c0051827813a0900400104040010), (177,0x3c41920a30480104072010)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x125825e804960146012582848049601ce0125809080496094e0125805f8038a0243096b020a400ce122e00338194800ce064e00338000800ce002600338010800ce002e00338137800ce0b3a0033814a800ce0aaa00338161800ce12420033815b800ce064a003382cd800ce09ce00338272800ce00d20033836b800ce01b60033825f800ce040200338070800ce0066012182208048607420121829d8048611d2012181c28048607fe0121809e8048611020121841a804860012012182498048600560121823b8048602520121807380486008e01218071804860e620121818180486017e012180a4804860da2012182098048605aa05c08019c139c006709170019c1554006704e50019c1b5c006700e10019c0c4c006703290019c0c9c0067026f0019c1674006702950019c0b0c006703250019c166c006705350019c13ac006700330090c038c024303030090c1b44024302cf0090c147c024302ab0090c1c6c024302d90090c0b5c0243012d03c84038605fe00e1825580386095a00e1809680dba006709170019c0ca4006703270019c039c006700330070c03f401c3013d0070c073c025100338079800ce01d200338073800ce01d60033848b800ce0aaa0033834c800ce06f6003381ca800ce07ea00338090800ce081200338249800ce005600338092800ce017e0033848f800ce0c5a0033801980386114600e1824681cba01b70917006dc166c01b70443006dc0e8c01b70387006dc12f401b700a3006dc12b401b70009006dc124c01b700e7006dc011c01b700e3006dc1cc401b70303006dc24d401b70153006dc24cc08e10017848b8005e0b3a001781618005e064a001782998005e0a5e0017800b8036e10ba00db80638036e053200db815c8036e0dd600db83e681b02018f09170063c0314018f02070063c1124018f0537021d40316122e00c58228803160a6e0442800bc245c002f059d000bc0b0c002f02b7000bc0c94002f059b000bc0ca4002f052f000bc1394002f029b000bc01a4002f07d1000bc145c002f00170062c12fc018b02010062c0274018b02b90062c0af4018b02770062c113c018b03a10062c0e14018b08d70062c1c6c018b05670062c04dc018b00190062c12b4018b07990062c14ac018b03030367402760536009d8161802760a66009d829780276100a009d83e681b02002f052f000bc1394002f0917000bc0ca4002f059d000bc1f44002f0517000bc0a6c002f0069000bc0adc002f059b000bc1144002f03a3000bc0e1c002f0017004ec0274018b04bd0062c12b4018b03110062c039c018b071b0062c038c018b02770062c0c0c10490021800980086064a0021800080086122e002182ce800860652002182738008611a200218400800860536002183eb80086005a0021849c80082005b02b50016c245c005b03290016c0a6c005b06570016c0c4c005b05350016c14bc005b04eb0016c1394005b022b0016c051c005b0683028b40086122e00218194800860b3a0021846880086053600218192800860fae0021815a8008609ce00218400800860b3600218193800860a660021827a8008609e600218010800b60aaa002d801680316097e00c580fe80316088a00c581c480316041200c581b580316074a00c5807c80316027a00c5825680316001200c5824980316106a00c58303803160b2200c582c6803160b1200c582c2803160b0200c582bf803160afa00c5849f8031600a600c5807380316008e00c58071803160e6200c5818180316061a00c580a4803160e3600c5844980316062200c58155803160fb600c58396803160f4200c582138031605e602488016c245c005b059b0016c110c005b03a30016c0e1c005b04750016c12f4005b00a30016c12b4005b00db0016c039c01c50021819280086122e002181948008611a20021832b800860fae002182978008609ca0021828b80086060a00218151800860e360021818880086002e0021825f8008603fa00218229800860712002181d280086026e00218249800860032002180bf8008600a60021809d800860e52002180108228a002f0451000bc0e8c002f0387000bc0274002f04bd000bc0064002f0493000bc014c0e55001380008004e122e001382ce8004e06520013842a8004e0c96001382c98004e0b1e001382c58004e0b0e001382c18004e0a6a001382978004e09d6001382728004e0026001784318005e0696001782be8005e002e002d82e4800b6005a00c580628031e05ea00c7802c8031e119600c7845c8031e065e00c7814d8031e05c200c783e88031e056600c783c48031e101205168062c0004018b00130062c0d2c018b00170062c00b4018b04bf0062c245c018b059d0062c031c018b00e10062c24c4018b00c502af40386122e00e1819380386065200e18070807160aaa01c5819f8071601f201c581378071610c601c582be8071610aa01c58325807160b2601c582c7807160b1601c582c3807160b0601c582e4807160afe01c582c0807160b0a01c582c4807160b1a01c582c880716069601c582cd8071601da01c580bc80716031601c581a180716112201c5809c8208a0317091700c5c0c9c0317032900c5c15540317033f00c5c03e40317059d00c5c13ac0317053500c5c09bc0317056300c5c00040317029500c5c0b0c0317086300c5c15f40317085500c5c192c0317059300c5c163c0317058b00c5c161c0317058300c5c17240317034700c5c15fc0317058100c5c16140317058900c5c16340317059100c5c181c0317083500c5c16840317053300c5c0b840317035300c5c0ac40317023100c5c1c6c0317032f00c5c03dc031706fb00c5c03d40317030300c5c0304031709330346403de064600f7828e803de0a4a00f78368803de0d6e00f7812881e7201eb0917007ac0ca401eb0327007ac09bc01eb0555007ac167401eb059b007ac215401eb0595007ac14d401eb0531007ac13ac01eb04e7007ac0a7401eb0565007ac15b401eb05c3007ac09ec01eb0681007ac0bac0521) (ReplayFast.packedGroup 3 0x425005cc039c017304b7005cc02e4018f00e30063c0bfc018f04a70063c12b4018f012101c3402c610ba00b18192802c60a6600b18297802c6018e00b1814c802c6057200b18375802c60f9a06c08019c0adc006709170019c0ca40067052f0019c1394006700b10019c084c006707d1028b4005e122e001782ce8005e0042001784908005e0026001780008005e0b360017800b800ce0aaa003380198036e10ba00db806d804a6097e01298103804a607f20129821d804a600560129809e804a60252014780738051e024a014780718051e094e014782068051e04c609328092c0c0c024b00bf0092c24cc081900db848b8036e0b3a00db84908036e0b3600db82218036e074600db82008036e01b6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb10015c1554005700b90015c12fc005702070015c0fe40057043b0015c00ac00f70125003dc01ec018f00e30063c129c018f040d0063c098c1265007b809e801ee01ce007b8079801ee00f607e8805cc245c0173059d005cc000401730013005cc0084017302c3005cc005c01730033005cc02c40173095d005cc248401730135005cc10040173) (ReplayFast.packedGroup 1 0xbc245c002f059d000bc0004002f0021000bc0b0c002f0921000bc004c002f059b000bc005c005700330015c21740057))))
def a12 : List (Nat × Nat) := [(9,0x3f01800a30480200082030), (11,0xfc060028c13e09002080c0040011), (16,0xfe07e030014609f0480104060011), (22,0x8003e41e20e1067828c13e09d), (25,0x3fc1e20e1067828c13e09d), (78,0x10007f83f01e20e8070833c1980a3), (88,0xfc07883b81c00cf066028c102041), (98,0xfc066032014607c), (112,0x1e20a304c0220082039), (122,0x6af08f03e41dc0e106f03641a00cd060028c13c05401f008003e019), (123,0x76b08003fc1f80ee07503781b20d7), (197,0x11e07f83f01c20cd060028c13c09d0480104040010)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d8231800f61196003d8273800f609ca003d836b800f6070e003d8070800f6029e068e8004c028c001309170004c1674001304eb0004c14d4001300210004c0ca4001303270004c0004001300130004c01ec0013026f0004c158c001302950004c1554001302c30004c005c001303250004c166c001304e70004c1394001302b10004c0d4c0013071b0004c0bd4001302310004c1b5c001300e10004c0024007b04bf001ec0804007b003d005cc04f401730005005cc039c017300e3005cc0c0c017306d1005cc14940173051f005cc1bec0173084f005cc24cc017300b9005dc0304017700bb0202402e6060600b982f0802e6016e03ae801ec0c34007b0313001ec245c007b059d001ec0a54007b0555001ec1a64007b03b3001ec0dec007b0877001ec1104007b0409001ec1644007b00c1001ec038c007b00e9001ec03b4007b084b007a400260002000980518002600420009848b800260b3a00098275800260a6a0009819480026064e000980098002600f600098137800260ac6000981a980026046200098273800260aaa00098272800260dae0009807080026052a000981928002605620009838d80026061a0009817a8002605860009800b800260b360009842880026077e0009809a800260886000981c380026106a0009801480026008e0009807c80026027a00098004800f60d1e003d823b800f61102003d83fc800f60e32003d8181800f6082a003d801e802e60da200b9816a81702014709170051c0ca4014703270051c1674014700010051c004c014700210051c01ec0147026f0051c1554014700170051c0c940147059b0051c2154014708b90051c02c40147085d0051c028c01730207005cc0edc0173039b005cc171401730365005cc10ec01730029005cc03e4017300fd005cc04f401730881005cc001401730601005cc015c01730049005cc0c0c017300c1005cc24cc081900498303801260b22004982c6801260b12004982c2801260b02004982bf801260afa004982758012609d2004982738012609ca004983a1801260e8a00498024802e6009a00b982d5802e6008608928051c245c014703290051c0c9c014703bf0051c110c014703a30051c118c014700f90051c03f4014700a3005cc015c017300b90063c0c0c018f00c10063c24cc082900b981df802e602ce00b98014802e610a200b9841a802e60e8600b9832e802e6009200b98026802e6116200b980218224a016309170058c1674016304eb0058c14d4016303290058c0c9c0163026f0058c158c016302950058c1554016302c30058c0c8c016305310058c14bc016300ad0058c1e240163021d0058c1c6c0163027d0058c0aac016308150058c19440163051f0058c1b1c016302cf0058c04c4016306d10058c09440df9007b8161801ee064a007b848b801ee0652007b8298801ee0a5e007b8272801ee0162007b804e801ee0536007b83e8801ee0566007b828b801ee0572007b813b801ee0e36007b82b3801ee0a3a007b8295801ee0d9e007b837e801ee048e07a68010c005c004300130010c0c94004300010010c245c0043059d0010c166c004303290010c0c9c004305350010c13ac004304e70010c1394004308d10010c20040043085b0010c0a6c0043005b0010c00a400430021003dc01ec01730555005cc09bc017302b1005cc19e40173071d005cc1c6c01730231005cc0c34017306d7005cc0384017300b90063c07f4018f04450063c0e24018f013d0063c1a3c018f03030063c02ec018f024f0213402e6000200b98010802e6002600b98468802e6064a00b9848b802e60b3a00b9814d802e60a6a00b98275802e6065200b98193802e609ce00b98400802e600f600b98137802e60cf200b98158802e60e3a00b98118802e60aaa00b98272802e60dae00b98070802e60e3600b98186802e60b3600b9800b802e610b600b98014802e600b600b98221802e608ea00b981c3802e6027a00b9806481a3a00f708d1003dc0c9400f70917003dc00ac00f700c5003dc07f400f70453003dc14dc0889002b848b800ae0652002b8193800ae0a6a002b8275800ae04da002b8151800ae0cf2002b82b48159a004309170010c166c004300170010c004c0043085b0010c00a40043005b0010c00040043059d0010c23440043029b0010c0c4c004304e70010c2004004303250010c0ca4004303270010c14d4004305330010c13d4004304f30010c13ac004304e90010c0084005705550015c09bc005706790015c1a0c005706d30015c0a9c0057071b0015c0aac0057051f0015c1e840057079f0015c0c2c0057002b003dc07f400f70209003dc0e9400f70445003dc20d400f700f9003dc04f400f70893003dc001400f7004d003dc05ac00f70057003dc1d0c00f70303003dc02ec00f702490213400ae0052002b802d800ae122e002b8194800ae064e002b8428800ae0886002b81d1800ae08ea002b841a800ae01f2002b8051800ae0192002b80b8800ae1126002b802b800ae009a07428010c004c004309170010c0084005700c50015c07f4005704530015c14dc08890021800b8008600260021842d8008600b60021800080086122e002182ce8008611a20021814d8008609ce0021840080086064a002182cd80086065200218193800860a6a0021827a8008609e60021827580086060a002181368008605460021815c800860cf200218469800860e36002182b3800860a120021808180086062200218296800860a560021836c8008609f200218010800ae097e002b80fe800ae074a002b8229800ae0032002b809b800ae012a002b8029800ae1222002b81258109a004309170010c166c004300290010c016c004304510010c0e8c004304750010c0f5c004301370010c12f4004300c90010c12ac0043013b0010c039c01c5001780098005e00020017848b8005e0b3a001780108005e05860017800b800ae05ea002b8015801ee0066007b842e801ee11d6007b8057802c2005709170015c1674005708f50015c0a6c024d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3d0051c0c0c014700c10051c24cc0829003d8000800f6122e003d82ce800f60026003d8010800f600f6003d8051800f60172003d8428800f6106a003d8303800f60b22003d82c6800f60b12003d82c2800f60b02003d82bf800f60afa003d800b800f6077e003d82cd800f60012003d8231800f602ce003d8465800f6026a003d802b800f60aaa003d8221800f606d2003d842e800f609ea003d8278800f60cba003d8177800f6007a00bb8284802ee014200bb8253802ee082a00bb81688090a017304b7005cc12ec01730425005cc23ec07d9003d848b800f60b36003d82ce800f60002003d8009800f60042003d803d800f60aaa003d8221800f6027a003d800b800f6077e003d8014800f60012) (ReplayFast.packedGroup 2 0x29842a800a60b8a00298303800a60b22002982c6800a60b12002982c2800a60b02002982bf800a60afa0029848b800a60b36002980148028606ca00a1827a8028609e200a183a280286014200a381778028e05fe00a382538028e081a00a381688090a007b0013001ec0024007b085d001ec0084007b0017001ec0efc007b))))
def a13 : List (Nat × Nat) := [(4,0x7e03841800a30480104060011), (11,0x7e030014609f0480104060011), (16,0x7f03f01800a30480104060011), (20,0x8f03fc1f20e0060028c0c005e024810407c03c018008003e011), (21,0x2000fc07c83841a00cf066032414609d), (30,0x7e030014609003e0104060011), (36,0x376047814605e02a00f804001f00e804801c004), (61,0x7f83f01e20cf066028c102041), (88,0x2000ff078838419a0c00518278138090)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x643005cc22ac017304fd005cc202c0173012d005cc090c01730717005cc085c0dc500a3848b8028e079600a3829b80f22014309170050c0ed40143053701d9401a6000200698004801a605fa0069804f801a6006e0069800b801a6004200698016801a6097e0069848b801a60b3a006982cd801a609e600698278801a6058a00698376801a6050600698175801a60c6200698181801a600260069804c801a60a6600698297801a609de00698034802860e4200a180508028e014600b9815e802e6020600b98387802e60d9600b98173802e605fe00b98491802e601ce00b98076802e6016200b98374802e60e9a00b98360802e605d208ac8058c245c0163059d0058c166c016301370058c048c016304a102054028e122e00a383328028e097e00a3801b8028e013e00a382cd8028e10aa00a383258028e0b2600a382c78028e0b1600a382c38028e105600a382bd8028e09ea00a382798028e119a00a381ec8028e079600a381ea8028e0f8e00a382868028e0c4200a382f88028e064200a380768028e049600a3817981e1a014309170050c166c014304f10050c13bc014303a90050c0e9c014303c10050c0ed4014303ad0050c22b4014302bd0050c1c3c014301370050c17c4014302e90050c0b9c014300e703a6401a6097e00698277801a604aa0069801f801a607b2006981e5801a607aa006981e2801a6095e00698271801a61246006980ed80a4a007f02bd0327400b6122e002d842a800b60c96002d82c9800b6007a002d81e5800b6110a002d82c2800b6005a003f829b800fe0b12003f815c81692005b09170016c1674005b00130016c00f4005b03a70016c0f2c005b03d90016c0b14005b059b0016c13cc005b04f10016c1bb4005b02830016c17dc005b03170016c12fc005b06310016c2154005b064b0016c164c005b058f0016c162c005b05870016c20ac005b057b0016c1b6c005b02e30016c00b4007f03cf001fc1f1c007f0775001fc05e40be1003d82838211a005b04ef0016c0954005b064f0016c0f3c005b03d90016c0f2c005b03c50016c0e9c005b07750016c0564005b01dd0463400a600020029848b800a60b3a00298162800a60b3600298279800a609e200298376800a605060029815c800a60db600298171800a6065200298193800a604da00298299800a60a5e002982fb800a60d8200298142800a6051a00298009800a60c620029829a800a609de00298275800a609d200298272800a60c7a00298454800a60dde0029830c800a60f46002983d2800a60e420029827b800a609f200298380800a60a3e00298150800a605a607068010c245c0043059d0010c166c004300090010c0bf4004304f30010c13c4004300010010c005c004302c50010c1bb4004302830010c0bac004306310010c0c0c004300130010c00dc0043009f0010c0264004303290010c0c9c004304ef0010c2144004303690010c0efc004304750010c0fb4004303d70010c20d4004301710010c0084005303070014c0b04005307ad0014c24b40053080b0014c1af4005305f70014c0e8c005300f90014c03f4005303250014c0c04005304710014c0124005304af0014c03b412450021842880086106a0021823b80086122e002182ce8008600020021800980086077e002182cd8008608ea002180b88008609e60021827880086058a0021837680086051200218146800860c620021818180086065200218193800860a62002182778008609ce0021822880086018a0021807f8008604da0021815e80086020600218440800860c9e0021838780086070e0021848e80086082a002183d5800860f52002181738008604f2002182388008600760021838f800860c3e002180a581702002f0009000bc00dc002f0093000bc0bf4002f0001000bc245c002f059b000bc13cc002f04ef000bc2384002f083f000bc238c002f0403000bc2084002f04bf000bc07f4002f01cf000bc005c004305550010c0b04004303f50010c1af40043070d0010c04f4004304f70010c0ba40043012d0010c206c004302e70010c039c0e990017848b8005e0b36001784108005e039e001784098005e0652001782978005e09e6001782788005e09de001782728005e07ee0017828b8005e026e0017815e8005e0206001783878005e0d960017847c8005e05ce0017827b8005e07e20017830c8005e0be2001781748005e01ce074c8009c13cc002704f10009c083c002702c503764002600020009848b800260b3a0009800980026064a000980048005e121e001781a58005e097e001780fe8005e040e001781a68005e06860017803d8005e0536001781598005e00ee0017817a8005e002e00218199800860162002180c58008604620021807680086065e002182568008601c6002181818008601820021849981a32002f0917000bc1674002f0343000bc0a6c002f034d000bc0acc002f0077000bc0bd4002f04bf000bc2484002f0069000bc0ce4002f032f000bc12b4002f00170010c038c004303030010c02fc0043093303464005e0686001780168005e06620017814d8005e069a001780348005e065e001782498005e10c6001782be8005e0afe001782c08005e0b0a001782c48005e0b1a001782c88005e122e001781938005e0652001782aa8005e067e0017807c8005e05660017803b8005e05ea001783e88005e05860017842a8005e0a6a001782998005e0a62001782758005e09ce001780758005e01d2001780778005e0f06001783be8005e01e20017819d8005e0d2a001783ed8005e0a3a0017813d8005e1092001782b68005e007e001781488005e0d1a00178113824ca001300130004c0004001309170004c16740013059b0004c0ca4001303270004c2154001300170004c00840013007b0004c15540013026f0004c0024005308cb0014c21740053003d0014c12fc005302070014c0edc005305c50014c10ec005300f90014c04f4005308810014c0014005306010014c015c005300290050c0c0c014300c10050c24cc0819) (ReplayFast.packedGroup 3 0x2fd0016c245c005b059d0016c005c005b06310016c0c0c005b00010016c004c005b00370016c027c005b00990016c166c005b03290016c14cc005b05310016c14bc005b04e50016c00b400d30069005cc145c01730519005cc146c01730521005cc148c01730543005cc17ac017307a1005cc12bc01730923005cc03b4017301cb005cc0284017300a3005cc02e401770721005dc030401770537005dc02ec081500c1848b803060cca00c1827a8030609e600c182228030607c600c183c3803060a1a00c181798092a017f02310371402ee08a600bb83f5810e201730917005cc16740173059b005cc13cc017304f1005cc0004017302c5005cc1bb401730283005cc0a34017304f5005cc1a5c0173))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xbb816081ba2017302fd005cc17dc0173003d005cc0b04119900698273801a61002006980fe801a6007a03d88016c0084005b04bf0016c13c4005b04f30016c0024005b) (ReplayFast.packedGroup 0 0xbb805c802ee122e00bb82aa802ee05fa00bb8298802ee0a5e00bb8466802ee0d8e))))
def a14 : List (Nat × Nat) := [(4,0x1f80c00518240082030), (9,0x1e20cf05802bc14609f), (11,0x7f03f01800ae0518240082011), (16,0x7f03f01800a304801f0082011), (20,0x3f81f80f906603241800b0057828c138090), (22,0xfe07e03301800a30480200082011), (30,0xf907882c01520a3), (31,0x1e20c905b82bc1520a4), (52,0x1fc0fc07883001600a304081f4082028), (80,0xcc064028c13c01e), (81,0xcc06402a0146028), (88,0x8f03301800b60518278130051020808002200e), (92,0xf907883b81a00cd0518240082031), (93,0xf1077034019a0a80518240082031), (95,0x3841bc0dc06c034013a099)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3ea8016c0004005b00090016c245c005b059d0016c005c005b02c30016c0084005b02950016c02ec005b00b90016c1554005b00370016c027c005b00990016c024c005b02fd0016c166c005b04f30016c13bc005b002d001dc12fc0077003b0025c20fc009708210025c0fd4009702c10025c073c0097013d0025c1af4009700690025c13dc009700e7040d400ee097e003b848b800ee0b3a003b8279800ee09e2003b8318800ee0606003b8130800ee0076004b806f8012e094e004b82578104a007704f3001dc13c400770917001dc1674007702c3001dc1bb4007702eb001dc18c40077025b001dc098400770303001dc24840077059b001dc0ca400770327001dc2154007700eb001dc039c007700ed001dc072c0077003b0025c012c015300f90054c04f4015300690054c0fac015308870054c0f74015303df0054c138c015305850054c16240153058d0054c1644015300510054c12bc015307ed0054c07041091005180b58014600a207428034c13cc00d304ef0034c0b0400d306bd0034c1c3400d304f70034c0ba400d3012d0034c0b9c0e99004b82798012e09e2004b81618012e0dda004b81758012e0c62004b812d8012e0606004b84908012e122e004b81948012e064e004b81378012e052a004b82aa8012e10ee004b81f18012e0836004b82c88012e0582004b83d68012e1016004b81ca8012e05c2004b83ff8012e11220616801dc13cc007704f1001dc1bb4007702eb001dc12fc00770917001dc167400770295001dc0c1c00770327001dc0ea4007701b7001dc0eb4007703bd001dc0b04007704a7001dc138c007706e9001dc030400770315001dc04340ea5002d8000800b60012002d848b800b60b3a002d800b800b60586002d8010800b6052a002d805d800b60652002d8193800b604de002d8183800b6006e002d804c800b605fa002d82cd800b609e6002d8278800b609de002d8428800b611c2002d81f6800b6125a002d841a800b61242002d8318800b60dda002d8160800b60f5a002d805a800b601f2002d81df800b60606002d8130800b605d6002d835e800b60746002d8212800b61102002d820a800b60602002d8025800b60c02002d82f7800b601da07428010c245c0043059d0010c0004004300170010c0b0c004300090010c00dc0043009f0010c024c004302fd0010c166c004303290010c0c9c004308550010c14bc004304f10010c13bc004304e50010c01ec004300210016c12fc005b002d001dc00ec00d300690054c20fc015308130054c21e4015308210054c205c015303f70054c0ffc015306490054c145c015305890054c073c015301370054c12bc015304e30054c0af4015301030054c1634015306db0054c1c3c015303730054c23e4015305910054c0b84015302e70054c0fc4015303f90054c0564015301610054c0544015306110054c1914015300a90356401a6097e0069848b801a60b3a0069803d801a60586006982cd801a6065200698297801a609e600698278801a609ca00698490801a60c6200698130801a600d200b1828b802c6014200b183e8802c60a8600b18257802c6124600b180bc802c6016200b3829b802ce0eea043a8058c10e4016304490058c04f4016301670058c05340ec10069848b801a60b3a006982cd801a609e600698278801a60dda00698141801a605d600698299801a60a5e00698277801a6057a00698081801a60dd200698387801a60d9600698360801a605ce0069827b801a605fe0069830c801a6124600698174801a601ce00698076801a60162074c801dc245c0077059d001dc000400770009001dc0bf40077009f001dc005c0077002d001dc0084007704bf001dc01ec007702c3001dc00dc0077059b001dc0ca400770855001dc192c00770593001dc163c0077058b001dc161c0077082b001dc15ec007704f3001dc13c4007708e5001dc0f2c007705cf001dc0f54007700a3001dc2484007706ed001dc171c007704af001dc138c00770299001dc0a3400770923001dc05e4007701db001dc1dd4007703cf001dc0b840077009d001dc1b7400770547001dc0c5c0077071b001dc0c440c11002d8161800b605ba002d801e800b60146002d814c800b6057206da8010c245c0043059d0010c0004004300170010c01ec004302c30010c0024004300370010c027c004302fd0010c166c004303290010c0c9c004304f30010c13c4004304ef0010c2144004308e10010c0f5c004304510010c0314004308350010c2484004306310010c1bb40043003d0010c040c0043003f0010c03fc0043026d0010c0efc004303030010c096c004302eb0010c11c4004303870010c1054004308810010c1094004304af0010c00ec004306010010c12dc004309230010c03b40e89001780048005e006e0017804f8005e01320017817e8005e00020017848b8005e0b3a001782cd8005e09e6001782788005e002e00218162800860c620021837680086002600218141800860042002d825f800b600d2002d8016802ce0aaa00b3805c802ce017600b380598031e0e4200c7805a8031e07c600c781f58031e07de00c781ee8031e095e00c783f58031e039605f0805ac1eb4115100b38183802ce097e00b3848b802ce0b3600b382ce802ce09e600b38278802ce058a00b38376802ce050a00b38141802ce05d600b38318802ce060600b38009802ce04aa00b38321802ce09fa00b38096802ce05ce00b38060802ce018e00b3806f802ce093200b38257802ce08e600b381f5802ce084600b380b8802ce0f5a00b380e9802ce074200b38025802ce0c2e00b3805a802ca018f04f30063c13bc018f00e70063c03b4018f01db0063c031c01b7013d006dc1d3401b702e9006dc1c2401b7070d006dc0c4401b703eb006dc0fbc01b707c301ef4031e122e00c782aa8031e088a00c781f18031e083600c780b88031e0f5a00c7830b80e52018309170060c166c018301b70060c0ef4018305990060c04f4018304af0060c0ba4018309230060c039c0e99) (ReplayFast.packedGroup 3 0x3b8472800ee119a003b8162800ee0c62003b8376800ee0026003b8181800ee051a003b8199800ee02e2003b8010800ee005a003b81a4800ee09c6003b801b800ee03d6003b80fb800ee1262003b8149800ee05ea003b8459800ee00b2003b819d800ee10b2003b8197800ee0d7a003b84af800ee062e003b818881822006f0533001bc14c4006f06b3001bc209c006f05a7001bc06ec0b6d002d815c800b605c606da8010c0ccc004304bf0010c245c0043059b0010c232c004303430010c24c40043017903ba4005e0012001780008005e122e001782ce8005e01320017800b80086058600218010800b6052a002d805c800b60176002d8016800de064a00378328800de0582003781f6800de0402))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3b800b800ee122e003b829b800ee067e003b80b1800ee0b3a003b814c800ee0696003b81a6800ee03fa003b8052800ee0a5e003b8431800ee0afa003b82bf800ee0b02003b82c2800ee0b12003b82c6800ee0b22003b8303800ee0b6a003b825f800ee0a6a003b81a3800ee0b3e003b8004800ee05fa003b82cd800ee09e6003b8278800ee09de) (ReplayFast.packedGroup 0 0xee0002))))
def a15 : List (Nat × Nat) := [(11,0x1f80c00518240082011), (16,0x3801800a304f024010007d0268104070010), (22,0x3e41e20ee07083401920b0), (27,0x3ab1c5c2fc0fe05182000fe07d03c817809e03e), (29,0x7f03f01800a8051824009a041), (40,0x8f016c09e03e01d808003e00e), (52,0x4401e20cd05802b41520a3028008002200e)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2183208008600020021815c80086067a0021821a80086002e0021817e800860b360021842a800860c96002182c9800860b1e002182e6800860b0a002182c0800860afe002182be8008606be00218193800860652002182158008602020021849d800860b3a0021814c80086026e002182748008609ca0021801080226005e008981648022605160089814380226008a008983998022600a6008980b980226009600898216802260cd6008980158022607260089831e802260986008980bf8022600f6008981058022609260378803dc0a8c00f706e1003dc245c00f7059d003dc19ac00f704f3003dc13bc00f7070b003dc00ec00f70907003dc086c00f706d9003dc13e40d7d004b80ac8012e02ca0552801dc245c00770329001dc139c007704e5001dc19ac007707d70362400be0a66002f8297800be0f9a002f836081baa004302fd0010c245c0043059b0010c21540043064b0010c164c0043058f0010c1734004305850010c16040043057f0010c15f40043035f0010c0c9c004303290010c04040043093b0010c04dc004302e30010c0b340043042d0010c0114004301590010c0594004307330010c05cc0aa50017817e8005e122e001782cd8005e10aa001783258005e0b26001782c78005e0b9a001782c28005e0b02001782bf8005e0afa001781af8005e064e001781948005e0856001780808005e1276001782ce8005e0c820017814c8005e04da0017809b8005e0a6a001782758005e09d2001782738005e09ca0017811e8005e0476001781e38005e07c2001782608005e031e0017800d8005e092a001783aa8005e010e0017808f8005e0e96001783998005e001a001780018005e05ea001781bc8005e0b56001780898005e0e9e001781888005e02b2001782168005e0cf20017815281b8a001300010004c245c0013059d0004c166c001303290004c0c9c001308550004c0024002f02fd000bc005c004308630010c0d2c0043057d0010c12fc0043057f0010c1604004305850010c16240043058d0010c16440043003b0010c0b0c004300210017c1554005f02950017c012c005f00bb0017c0cfc005f03490017c243c005f00f90017c12bc005f04e30017c00bc00f7083f003dc0b0400f707ad003dc1b7400f706e9003dc0b8400f70315003dc0d0c00f708cf003dc04e400f70161003dc05340f2d002f848b800be0b3a002f8275800be0a6a002f8194800be064e002f8137800be0ac6002f82aa800be067e002f8161800be09e6002f8278800be1242002f8318800be0dda002f8199800be0606002f8130800be04b6002f8175800be0d1a002f819d800be005e007b817a801ee1196007b81a9822e2005f04af0017c245c005f03270017c0ca4005f00f90017c218c005f057d0017c15fc005f05810017c1614005f05890017c1634005f05910017c166c005f08550017c24c4005f00ed0017c072c005f00510017c1fb4005f01c1042440086122e002182ce8008600020021801d8008605860021800b8008610c6002182be800860afe002182c0800860b0a002182c4800860b1a002182c88008606960021825f8008600120021817e800860b360021819480086064e0021842a8008606820021803d800860a6e0021807f80086067e0021814c800860042002f8490800be0672002f8472800be0112002f815e800be0206002f836d800be065e002f8170800be0686002f80ac800be0266002f80b081912004309170010c1674004304eb0010c14d40043003b0010c0ca4004303270010c005c004303410010c14dc0043033f0010c09b4004305630010c0004004301630010c0a640043007b0010c0b0c0043034b0010c0024004302fd0010c0084005f02e10017c1b6c005f02770017c241c005f06e10017c0bd4005f023100174016605ba0059815c81b6a00770017001dc218c0077057d001dc15fc00770581001dc161400770589001dc163400770591001dc0d2c00770009001dc0bf400770001001dc245c0077059d001dc166c00770329001dc0c9c00770855001dc13cc007704ef001dc0d34007701fd001dc00ec00b30341002cc155400b3033f002cc03e400b3004b002cc0d2400b304e3002cc0164011f03390047c20fc011f08e50047c023c012701a50049c0b04012707ad0049c1af4012703310049c0814012704f70049c226401270093004cc22cc0133012b004cc07d4013301e1004cc24f40133016d004cc1ddc1091009381988024e09c6009382578024e122e009381938024e06520093807c8024e03fa009384318024e0afa009382bf8024e0b02009382c28024e0b12009382c68024e0b220093825f8024e10aa009384988024e01d6009380e58024e03b60093831b8024e0fda009380de8212200b304e3002cc12bc00b30917002cc0c9c00b30329002cc155400b3033f002cc03e400b3026f002cc167400b30295002cc0d3400b301fd002cc029400b3052f002cc218c00b3057d002cc15fc00b30581002cc161400b30589002cc163400b30591002cc181c00b305b5002cc12fc00b30535002cc0d1c00b3059f002cc166c00b30855002cc165400b304f3002cc13c400b302c5002cc18c400b306ed002cc004c00b30303002cc0a3400b30333002cc05c400b30037002cc07ac00b301f5002cc24c400b307ed002cc0164012708cb0049c22e4012701bd0049c0cbc012702b10049c170c0127029f005f4012e052a004b817e8012e007a004b805c8012e058a08e4801dc005c0077034b001dc0d34007701fd001dc218c0077057d001dc15fc00770581001dc161400770589001dc163400770591001dc12fc00770009001dc0bf400770001001dc245c0077059b001dc2154007704f5001dc13cc007704f1001dc13bc00770537001dc0cfc0077003b0025c00f4009702bd0025c040c009703490025c1b2c0097032f0025c13dc009704fd0025c1a34009700c30025c188c009701bf0025c18840097033b0025c0c84009701d10025c24640097024b0025c2374009702230025c18940665) (ReplayFast.packedGroup 3 0x21800080086122e002182ce800860012002183208008605320021819480086064e0021813680086086e0021821a800860a6a002182758008600420089817a802260112008f833c8023e05c6008f815181b82011304370044c245c0113059b0044c0cf4011300170044c0fcc011301a50044c0bf4011303270044c0ca40113042b0044c03fc0113064d0044c1904011308550044c192c011305930044c163c011305cd0044c1614011305810044c15fc0113057d0044c10c40113035f0044c0bdc0113042d0044c23d40113005d0044c0594011300670044c0ec4011303790044c040c011302a90044c22ec011303c70044c101c011300d50044c12a40113006b0044c21a40c250021800480086122e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8f83258023e0b26008f82c78023e0b9a008f82c28023e0b02008f82bf8023e0afa008f81af8023e0202008f849d8023e0c0e008f82978023e0c9a008f82da8023e026e008f829a8023e0862008f82cf8023e046e008f80228023e0e66008f80f28023e03ae008f801b8023e0526008f81818023e0832008f8286824620113016d0044c05a41091) (ReplayFast.packedGroup 1 0x8f821a8023e09c6008f817e8023e10aa008f848b8023e0b36008f843f8023e0b1a008f82c88023e086e008f81938023e0652008f807f8023e0112))))
def a16 : List (Nat × Nat) := [(4,0xfc060028c120041), (11,0xf106603001620af05181f4080011), (16,0xfe07e03e41980c0058828c120080), (23,0x8003f01e20ee07403401980a3), (29,0x8003e41d00e1068033c1920c6054028c13e090), (37,0x16004001fc0fa061028013c09a020), (44,0x3fc1f20f107703401920b0), (61,0x8003e41d80e807083781a00c906303001620ae054028c12008c), (68,0xe046af03f817c0a804f), (71,0xfe07e03c41800b1056828c1000790268100040011)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3b818182462005304330014c245c0053059b0014c21540053064b0014c164c0053058f0014c1734005305850014c16040053057f0014c15f40053035f0014c24ec005304370014c14d4005304310014c167c005304350014c1674005303c70014c00a4007703f3001dc024c00770303001dc033c007700d5001dc106400770407001dc2464007704f703ea400a60afe002982be800a61056002982bd800a609e600298278800a60c6200298009800a60606002982e3800a6006e002980f3800a603ca002983c3800a60e660029849f800a6000601fe800bc0034002f0917000bc166c002f0009000bc0cf4002f0855000bc192c002f0593000bc163c002f05cd000bc1614002f0581000bc15fc002f057d000bc0d7c002f0327000bc0ca4002f042b000bc0404002f093b000bc0004002f059d000bc1904002f0299000bc04dc002f0437000bc10d4002f082b000bc15ec002f003d000bc0f1c002f00170014c0244005300970014c003c005303f30014c0f84005302c50014c004c00530029001dc06bc0077002d001dc171c007702e9001dc10b40077005d001dc012c0077017303a64005e001a001780008005e122e001782ce8005e0012001783208005e0532001781948005e064e001781368005e08560017807f8005e0c9a0017821b8005e086a0017829a8005e09d60017800b800ee05ea003b801d801160cf20045817180116054606e0801dc00f4007703c7001dc215400770917001dc166c0077087f001dc163400770591001dc10dc00770089001dc192c00770593001dc163c007705cd001dc161400770581001dc15fc0077057d001dc0cf400770431001dc0d7c0077059d001dc0bdc0077042d001dc23d40077005d001dc019c007703b1001dc0de400770013001dc0aa4007708bb001dc0fcc00770407001dc0694007700d5001dc12a40077006b001dc21a40c250017848b8005e0b36001780048005e067a0017842a8005e0c96001782c98005e0b1e001782e68005e0b0a001782c08005e0afe001782be8005e06be001781938005e0652001782158005e02020017849d8005e026e0017829b8005e086a001780008005e0b3a001782998005e0a5e0017800b800ee0516003b8143800ee0042003b8216800ee0096003b80b9800ee0e66003b809d800ee05d2003b8022800ee035e06c08010c0024004309170010c1904004300010010c0ae40043003d0010c166c0043033d0010c21540043064b0010c164c0043058f0010c1734004305850010c16040043057f0010c15f40043035f0010c0c9c004303290010c10ac004301010010c24ec0043059d0010c0a64004301370010c14dc004304350010c20ac0043057b0010c14cc0043052f0010c13a4004304e50010c0b8c004302a30010c00ac0043003b0010c1b7c0043071b0010c0e4c0043063d0010c04ec004305c70010c1b04004303110010c130c004300190010c22b4004300530010c244410d50017848b8005e0b360017842a8005e0c96001782c98005e0b1e001782e68005e0b0a001782c08005e0afe001782be8005e06be001781938005e0652001782158005e02020017849d8005e0b3a001783208005e05320017809b8005e0a6e0017821a8005e0a66001782978005e0bee001780168005e0d82001782168005e0096001780b98005e0e660017809d8005e05d201ae8006c245c001b059b0006c0024001b033d0006c2154001b064b0006c164c001b058f0006c1734001b05850006c1604001b057f0006c15f4001b035f0006c0c9c001b03290006c10ac001b01010006c24ec001b00010006c1674001b06410006c0a64001b026d0006c04dc001b04370006c10d4001b05350006c13ac001b04e90006c139c001b04e50006c0bf4001b00170006c0034004303250010c2004004301fb0010c0ae40043042d0010c00bc004306790010c0a8c0043002b0010c0b24004302870010c1b84004303930010c18f4004300450010c1b9c004302f50010c130c0043007b0010c1ccc0043020b0010c014c004303790010c124c02fd000d8000800360012000d819e80036086a000d800b8003605fa000d842a80036122e000d82cd8003610fe000d82c6800360b22000d821b80036064e000d8194800360856000d807f800360112000d8325800360b26000d82c7800360b9a000d82c2800360b02000d82bf800360afa000d81af800360202000d849d800360c0e000d8297800360c9a000d82da80036026e000d8320800360a6a000d8218800360b3e000d8010800360866000d827180036011e000d804c80036047e000d80818003607c2000d81bc800360036000d80068017e00be009f83a58027e0726009f80f28027e03ae009f801b8027e0526009f81818027e049e0418804cc0024013303f3004cc0bf401330855004cc245c0133059b004cc21fc0133058d004cc164401330437004cc0c9c01330329004cc03fc01330089004cc181c0133052f004cc1934013305b5004cc04040133064b004cc164c0133058f004cc173401330585004cc16040133057f004cc15f401330535004cc10c40133059f004cc10d40133033d004cc0d7c013303c7004cc1c2c01330093004cc0c0c013300cf004cc10640133050d048c4024e0966009380d28024e1276009382998024e0a62009382758024e09d2009382738024e09ca0093801b8024e03d2009384348024e0e76009380368024e00de009382d58024e0b6e009380428169a011f04350047c138c011f02fd0047c2154011f09170047c166c011f087f0047c1634011f05910047c10dc011f03270047c0ca4011f00ff0047c0224011f064b0047c164c011f058f0047c1734011f05850047c1604011f057f0047c15f4011f035f0047c0404011f093b0047c181c011f052f0047c1934011f05b50047c04dc011f05350047c10c4011f059f0047c023c012703e10049c13040127018f0049c006c012707330049c0794012701d70049c00dc012702930049c1824012703030049c10640127015d0049c093c0725) (ReplayFast.packedGroup 3 0x915001dc00dc0077005d001dc07dc0077042d001dc0a4c0077095f001dc106400770311001dc0ab40077050f001dc1e84007705b3001dc092c00770111001dc0744007702f303f2400a608660029842a800a6122e002982cd800a610fe002982c6800a60b220029821b800a6064e00298194800a601fe00298044800a60c96002982c9800a60b1e002982e6800a60b0a002982c0800a60afe002982be800a606be00298080800a6127600298303800a60a5e00298326800a60b6a0029809b800a60a6a00298218800a60b3e0029821a800a609e200298277800a60052003b815e800ee0e1e003b8365800ee05ce003b827b800ee09fa003b839c800ee080e003b80f2800ee0c46003b801b800ee0832))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x26d001dc16bc00770607001dc14bc0077064d001dc16d40077064b001dc164c0077058f001dc173400770585001dc160400770535001dc10c40077059f001dc0cf400770001001dc16740077082b001dc15ec00770533001dc13d4007704f3001dc13c4007702c5001dc18c4007706ed001dc004c00770303001dc0a34007705c7001dc22f40077) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x433001dc138c0077000d001dc215400770917001dc166c0077087f001dc163400770591001dc10dc00770327001dc0ca40077042b001dc03fc00770089001dc19040077) (ReplayFast.packedGroup 0 0x7702f5001dc002400770435001dc005c0077))))))
def a17 : List (Nat × Nat) := [(6,0x3f81f80cc06002c4146090), (11,0x7f03f01f20cc060028c120080), (16,0x7e03e41c20de06603181800b00518240060020), (20,0x1fc0fc07c03c41920c0058028c10004d02000c0040011), (29,0xfe07e03301800af0518240100021), (73,0x1d58e2e58007f02a014608003f81f40f205e02780f806002f0148048022004)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf81378003e0b3a000f80008003e052a000f829a8003e0862000f82cf8003e086a000f82ca8003e09ea000f82788003e0042000f801e8003e078e000f80058003e0bfa000f80f28003e00f2000f80b98003e001e00298411800a606060029800b800a6085a002981f9800a601aa0029806c800a6080e002981d8800a60a0200298433800a6048a0029848d800a6027e002982e1800a605de0029818e800a606f200298082800a6029207e08010c245c0043059b0010c00240043033d0010c21540043064b0010c164c0043058f0010c1734004305850010c16040043057f0010c15f40043035f0010c0ca4004303270010c0034004305550010c10a4004300fd0010c24ec0043087f0010c1634004305910010c10dc004300f90010c0224004306070010c14bc004300fb0010c16d40043013d0010c09bc0043059d0010c0004004302950010c14d4004304310010c167c004304350010c20ac0043057b0010c14cc004305310010c139c004304e50010c0084005302350014c08f4005305070014c0fcc0053012d0014c0b9c005306d70014c1ce4005301e50014c05cc005308230014c10b4005302e30014c04fc005302a70014c171c005307050014c03640053031d041340086122e002182cd8008600120021819e8008610aa00218325800860b26002182c7800860b9a002182c2800860b02002182bf800860afa002181af8008606520021819380086001a002182aa8008608520021807e8008612760021843f800860b1a002182c880086086e0021807c80086011200218303800860a5e0021807d800860b6a0021809e8008604de0021829a800860862002182cf80086086a002181e3800860016002182fe8008603ca0021803c8008602e60021841180086001e0021818180086002e002181f9800860e16002180678008608320021828682462002f0303000bc0004002f0009000bc10b4002f02e3000bc245c002f0329000bc0c9c002f000d000bc09bc002f059d000bc14d4002f04eb000bc19e4002f0295000bc1554002f0437000bc2154002f064b000bc164c002f058f000bc1734002f0585000bc1604002f082b000bc15ec002f0531000bc13d4002f04f3000bc13c4002f04e7000bc0b14002f065f000bc171c002f00d7000bc0344002f0407000bc1064002f0501000bc093c002f0245000bc1a44002f00ad000bc0854002f02ab028f4003e0a66000f82988003e104e000f83598003e0b4e000f82db8003e09ae000f826d81bda001b00090006c10dc001b04350006c0cf4001b00010006c245c001b059d0006c166c001b03290006c0c9c001b05350006c13ac001b04e70006c1904001b026d0006c0a64001b000d0007c003c002f0325000bc2004002f01fb000bc00f4002f02b9000bc10b4002f03c7000bc1b6c002f0679000bc0a8c002f02c5000bc0a1c002f06e1000bc0fcc002f02f5000bc02440041000f80068003e10aa000f848b8003e0b36000f80048003e10fe000f82c68003e0b22000f821b8003e064e000f81948003e0856000f807f8003e0112000f83038003e0a5e000f83268003e0b6a000f83208003e0a6a000f82188003e0b3e000f821a8003e067a000f80008003e09e6000f82788003e09de000f800b8003e0866000f80148003e001e003b801d8017e07e6005f80468017e0122005f80d28017e008a005f81f08017e078e005f801b8017e057a005f80818017e0d96005f80fa8017e06f2005f847f8017e09ee005f817f8017e080e005f835e8017e0d36005f818b8017e0cda08488007c00a4001f00090007c005c001f04330007c0034001f08550007c245c001f059b0007c21fc001f058d0007c1644001f04370007c0c9c001f03290007c10ac001f00ff0007c0224001f033d0007c192c001f05930007c163c001f05cd0007c1614001f05810007c15fc001f057d0007c0d7c001f01010007c24ec001f06070007c14bc001f064d0007c16d4001f01370007c1904001f05350007c10c4001f059f0007c10d4001f00010007c13c4001f04ef0007c003c00bf03c7002fc0af400bf070f002fc1b2c00bf02e7002fc13dc00bf04fd002fc101c00bf0623002fc106400bf0919002fc0c0c00bf0037002fc079400bf074d002fc1aa400bf02e9002fc22b407c1000f821a8003e09c6000f842a8003e122e000f82cd8003e10fe000f82c68003e0b22000f821b8003e064e000f81948003e01fe000f80448003e0c96000f82c98003e0b1e000f82e68003e0b0a000f82c08003e0afe000f82be8003e06be000f80808003e1276000f83038003e0a5e000f83268003e0b6a000f809b8003e0a6a000f82188003e0b3e000f82ce8003e09e6000f82788003e0122000f804b8003e001e005f81f98017e07c2005f83188017e0606005f801b8017e03ca005f80fb8017e0e9a005f81498017e05d2005f845681062005300090014c005c005304330014c0034005308550014c245c0053059b0014c21fc0053058d0014c1644005304370014c0c9c005303290014c10ac005300ff0014c02240053033d0014c192c005305930014c163c005305cd0014c1614005305810014c15fc0053057d0014c0d7c005301010014c24ec005306070014c14bc0053064d0014c16d4005301370014c1904005305350014c10c40053059f0014c10d4005300010014c13c4005304ef0014c00a400bf003b002fc0fcc00bf01a5002fc011400bf0037002fc079400bf01e9002fc1cec00bf0767002fc017c00d702bd0035c1c3c00d706cb0035c0b9c00d704fd0035c1d2c00d704070035c01c404b1005f842a8017e122e005f82cd8017e10fe005f82c68017e0b22005f821b8017e064e005f81948017e01fe005f80448017e0c0e005f82978017e0c9a005f82da8017e0202005f83258017e0b26005f82c78017e0b9a005f82c28017e0b02005f82bf8017e0afa005f829a8017e0862005f82cf8017e06be005f804980f1a008b04370022c0c0c008b00cf0022c0354008b04190022c101c008b09190022c13dc0fa9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x34f001dc13b40077051d001dc09ec00770221001dc0abc00770663001dc1c040077050f03d2400a6122e00298194800a6064e00298137800a6052a0029829a800a609d600298189800a60cf20029817181a0a004308550010c0224004305330010c14c4004308270010c1acc004305a70010c16dc004301a10010c070c004307470010c07441091000f848b8003e0b36000f80048003e067a000f842a8003e0c96000f82c98003e0b1e000f82e68003e0b0a000f82c08003e0afe000f82be8003e06be000f81948003e064e000f80068003e0aaa000f82148003e01fa000f849d8003e10fe000f82c68003e0b22000f821b8003e01f2000f80448003e0c0e000f82978003e01f6000f82da8003e027a) (ReplayFast.packedGroup 2 0x7c245c001f03290007c0c9c001f000d0007c09bc001f05550007c0024001f033d0007c0004001f059d0007c14d4001f05330007c14bc001f04eb0007c003c007702f5001dc00a40077042d001dc23d40077005d001dc018c00770067001dc0ec400770379001dc15440077))))
def a18 : List (Nat × Nat) := [(6,0x1fc0fc0660300146090), (7,0x7f03f01f20c00518240100030), (11,0xfe07e03e41800af05182400c003f), (16,0x3ab1c5cd5e17e07f028c10007f03e815009e03e), (20,0x3e41e20e106783341460a0), (34,0x7f03f01f00c0051810007e02f)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3583ab800d60b6e00358085800d60b4e0035838c800d6030e00358241800d60eaa0035812c81d6a001f08550007c245c001f059b0007c0024001f087f0007c1634001f05910007c10dc001f03270007c0ca4001f000d0007c1554001f04290007c03e4001f00890007c181c001f052f0007c03ec001f05b50007c0cf4001f013d0007c09bc001f059d0007c0004001f02950007c14d4001f04310007c167c001f04350007c192c001f05930007c163c001f04f30007c13c4001f04ef0007c13ac001f000f001ac0bf4006b001d001ac10cc006b079b001ac138c006b003b001ac0114006b0037001ac07b4006b01f5001ac07dc006b005f001ac01ac006b02f5001ac00d400c705050031c1b2c00c703150031c018c00e303f30038c023400e303e10038c0b0400e307ad0038c1c3400e303930038c230c00e308f10038c09fc00e306790038c21ac00e306e30038c1ddc00e3030d0038c212400e3010503b54018e05ea0063848b8018e0b3a0063814a8018e10aa006383258018e0b26006382c78018e0b9a006382c28018e0b02006382cd8018e1056006382bd8018e0a660063827a8018e09e6006382788018e09de006381628018e0dda006380098018e051a006381428018e0b8e0063845e8018e00ba006382768018e085a0063827d8018e0f02006381588018e0a1e006381658018e0e120063805f8018e0f4a006381128018e0fa6053e8022c245c008b059d0022c13cc008b04f10022c0c0c008b00450031c18c407e5005f819e8017e0076005f800e8017e0866005f817e8017e122e005f82cd8017e10aa005f83258017e0b26005f82c78017e0b9a005f82c28017e0b02005f82bf8017e0afa005f81af8017e0652005f81938017e0aaa005f82148017e01fa005f849d8017e027a005f80f28017e03ea005f80348017e00d6005f81f08017e0a0a005f83548017e05ce083c801dc007400770917001dc167400770295001dc155400770531001dc14bc007703c7001dc1b1c00770091001dc025c007703f3001dc0f84007702c1031a4007605fa001d848b800760b3a001d814a80076007a001d81e3800760122001d804b8007607e6001d81f080076058a001d8160817da001f000d0007c0024001f04370007c2154001f064b0007c164c001f058f0007c1734001f05850007c1604001f04350007c0cf4001f00010007c245c001f059d0007c20ac001f057b0007c13cc001f04f10007c003c003b003b000ec007400bf0303002fc011400bf03f3002fc197c00bf05c7002fc22f400bf00d1002fc093c0831001d821980076122e001d82cd80076067a001d842a800760c96001d82c9800760b1e001d82e6800760b0a001d82c0800760afe001d82be8007606be001d819480076064e001d82aa800760852001d807e800761276001d843f800760b1a001d82c880076086e001d807c800760112001d8303800760a5e001d807d800760b6a001d809e800760a6a001d8218800760b3e001d8299800760a62001d801b8007603ca001d80f48007603de001d80fa80076003a005f802f8018e00c6007181f9801c6034a007183b3801c60e7600718035801c60a0a0071841e801c605ce007183a5801c604b200718083801c600ea00718097801c60b6e0071826e8169a00d704290035c13c400d704ef0035c139c00d704e50035c0de400d706d70035c12d400d7070f0035c0c5401b90063817a8018e122e006382cd8018e067a0063842a8018e0c96006382c98018e0b1e006382e68018e0b0a006382c08018e0afe006382be8018e06be006381948018e064e006382aa8018e08520063807e8018e12760063809e8018e0b3a0063814a8018e1056006382bd8018e09e6006382788018e09de006381628018e0dda006380098018e051a006381428018e0b8e0063845e8018e122a0063802e8018e0a0a006382168018e0d960063841e8018e0f02006381588018e0596006381738018e0e120063817481d2a00bf0855002fc192c00bf0593002fc163c00bf05cd002fc161400bf0581002fc15fc00bf057d002fc14d400bf0431002fc167c00bf035f002fc245c00bf059b002fc14cc00bf0531002fc13ac00bf04e9002fc139c00bf04e5002fc08fc00bf023d002fc0f8400bf03f3002fc069400bf0767002fc1cec00bf007d002fc01fc00bf05ab002fc169c00bf007502db4007603ea001d80f28007605ea001d827180076122e001d82cd80076067a001d842a800760c96001d82c9800760b1e001d82e6800760b0a001d82c0800760afe001d82be8007606be001d819480076064e001d82148007601fa001d849d80076027a001d827380076078e001d83e4800760016001d8259800760306001d83a5800760fd6001d806e800760ea6001d800e8017e080e005f81bc8017e061a005f81c98017e09fe005f827681b5200770009001dc003c00770433001dc215400770917001dc166c0077087f001dc163400770591001dc10dc00770327001dc0ca40077000d001dc155400770429001dc03e400770089001dc181c0077052f001dc03ec007705b5001dc14d400770431001dc167c00770435001dc0cf400770001001dc16740077003b002fc0f1c00bf005f0031c00dc00c703030031c011400c7004101f94017e122e005f82cd8017e10aa005f83258017e0b26005f82c78017e0b9a005f82c28017e0b02005f82bf8017e0afa005f81af8017e0652005f81938017e0aaa005f82148017e01fa005f849d8017e027a005f80f28017e03e200a6801dc10cc00770917001dc166c0077033d001dc21540077064b001dc164c0077058f001dc173400770585001dc16040077057f001dc15f40077035f001dc0ca400770327001dc03f40077093b001dc21fc0077058d001dc164400770437001dc03e400770089001dc181c0077052f001dc03ec007705b5001dc14d400770431001dc167c007705fd001dc12cc00770183001dc0794007701c7001dc1fac007700dd001dc00dc00770407001dc0de400770303001dc13fc0fa9) (ReplayFast.packedGroup 3 0x450026c0fcc009b023b0405401160a66004582988011609d6004582748011609ce0045827280116034a004583b3801160e76004580378011600da004582db801160b56004580428169a006f02f5001bc245c006f0329001bc0c9c006f026f001bc1674006f0535001bc13ac006f0679001bc21fc006f058d001bc1644006f0555001bc10a4006f00f9001bc16bc006f0295001bc2154006f064b001bc164c006f058f001bc1734006f0585001bc1604006f059b001bc20ac006f057b001bc04fc006f02a7001bc08c4006f05c7001bc1c6c006f0393001bc1e1c006f02ab001bc01340b650035824a800d6098200358005800d6122e00358193800d60a6600358298800d609620035833b800d60cb2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x57d0026c0d7c009b03290026c0c9c009b00fd0026c24ec009b001d0026c0f1c009b05fd0026c022c009b00870026c01e4009b00570026c011c009b087f0026c1634009b05910026c181c009b052f0026c03ec009b05b50026c04f4009b059d0026c0a54009b05350026c10c4009b059f0026c00dc009b03790026c00d4009b03e10026c0b04009b) (ReplayFast.packedGroup 1 0x9b02f50026c245c009b05550026c10a4009b059b0026c0cf4009b08550026c192c009b05930026c163c009b05cd0026c1614009b05810026c15fc009b))))
def a19 : List (Nat × Nat) := [(7,0x1fc0fc060028c120080), (14,0x7c83c419a0c00518100062011), (26,0x3ab1c5cb0012c09404601500a304801f40a004901800b405202000c804802200e), (27,0x23c10007c83c41c20cd060028c14209903f810007c011), (29,0x7883341800a80518100062011), (34,0xeac7172c004b814607f02780f806002f014804801c004), (38,0x2000f9078838419a0c0054028c14209003f81f408003e), (53,0xbc03201800b0054828c13009004001f40f2040)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x47814c8011e0586004781918011e0a62004781708011e013a0047813b8011e0ace0047838d8011e0a3a004782958011e0d9e0047835b8011e048e07a68021c245c0087059b0021c21540087064b0021c164c0087058f0021c1734008705850021c16040087057f0021c15f40087035f0021c0c9c008703290021c10ac008701010021c24ec008701370021c03fc008705370021c21fc0087058d0021c1644008701590021c0584008705530021c05cc008701dd0021c1ccc0087013b0021c1f64008702e90021c06bc07c10017848b8005e0b3a001780008005e001a001781618005e10aa001783258005e0b26001782c78005e0012001782e68005e0b0a001782c08005e0afe001782be8005e10fe001782c68005e0b220017821a8005e067a001781af8005e0b36001781948005e064e001782ca8005e0a6a001782758005e09ce001782728005e05ba001780078005e0aaa0017814a8005e04de001782148005e0ac60017807c8005e01fa0017809e8005e1276001780238005e002e00438021801360576004d8283801360ca2004d80968013604fa004d8173801360dae004d801b801360e72004d82168013602e6004d80af8013602c2004d82a780136061a004d80a2801360e0a004d81678170a008709170021c1674008702c30021c0b74008700350021c166c0087033d0021c21540087064b0021c164c0087058f0021c1734008705850021c16040087057f0021c15f40087035f0021c0ca4008703270021c03f40087093b0021c21fc0087058d0021c1644008706070021c14bc008700fb0021c16d4008700f90021c14d4008704310021c167c008705330021c14c4008704eb0021c13a4008704e70021c1394008703c70021c002c008705fd0021c015c008700790021c022c008700430026c0fcc009b07910026c0c54009b06f70026c01bc009b006d0026c16dc009b05ab0026c169c009b019f0026c02140e750043801a8010e122e004382ce8010e09d60043829a8010e0ac6004381918010e10aa004383258010e0b26004382c78010e0b9a004382c28010e0b02004382bf8010e0afa0043843f8010e0b1a004382c88010e06be004382cd8010e1056004382bd8010e09d2004382738010e09ca004384908010e0d26004382e38010e10d6004380288010e1092004380b78010e0e8a004383a18010e0086004d8027816aa008f033d0023c245c008f059d0023c0bd4008f00290023c10b4008f08f50023c0174008f00670023c0ec4008f00af01bc4005e122e001782ce8005e05860017816e8005e0652001781938005e04de0017801a8005e0b360017819e8005e10aa001783258005e0b26001782c78005e0b9a001782c28005e0b02001782bf8005e0afa001781af8005e0aaa001782148005e01fa0017849d8005e027a0017807c8005e09d60017829a8005e0ac60017814a8005e10fe001782c68005e0b22001782738005e09ca0017800b8011e0a0e004783288011e025a0047813e8011e05ce0047836b8011e0e72004780b98011e006e004782168011e02c20822801bc0a9c0e350035848b800d60b3a00358275800d60a6a003582b1800d610aa00358325800d60b26003582c7800d6060600358368800d60d9e00358499800d6059e00358203800d60a3e0035816d800d610d600358066800d60196003581d8800d6124203f2800bc245c002f0555000bc10a4002f059b000bc0cf4002f0855000bc192c002f0593000bc163c002f05cd000bc1614002f0581000bc15fc002f057d000bc0d7c002f0329000bc0c9c002f00fd000bc24ec002f03c7000bc17f4002f008b000bc01e4002f000b000bc21fc002f058d000bc1644002f0607000bc14bc002f00fb000bc16d4002f013d000bc1674002f0295000bc0b74002f02c3000bc14d4002f0431000bc167c002f0533000bc14c4002f04eb000bc13a4002f04e7000bc1394002f0017001ac0fcc006b0791001ac0c54006b06f7001ac01bc006b006d001ac16dc006b05ab001ac169c006b019f001ac02140e75001780b98005e00ae0017848b8005e064e001781948005e0aaa001782148005e01f2001782ce8005e09d60017829a8005e04de001782b18005e06460017843f8005e0b1a001782c88005e10aa001783258005e0b26001782c78005e0b9a001782c28005e0b02001782cd8005e1056001782bd8005e1242001783498005e0b8e001784358005e00a2001784248005e0d02001780b78005e06f2001784118005e0262042c8007c245c001f059d0007c1904001f02990007c0ae4005d000d842a800360c96000d82c9800360b1e000d8004800360b9a000d82c2800360b02000d82bf800360afa000d821a80036067a000d81af800360002000d848b800360b3a000d82cd800360652000d8193800361056000d82bd800360a6a000d82758003609ce000d827280036086e000d80068003e0aaa000f814a8003e04de000f82148003e01fa000f809e8003e1276000f80078005e064a001784008005e03f60017800e8005e085a0017833c8005e0d060017817a8005e002e0035801e800d60a0e0035811e800d6025a003581f9800d605ce0035836b800d60e720035809f800d600ae003582e3800d601b20036800bc0024002f0435000bc10dc002f000f000bc07ec002f0535000bc13ac002f000d000bc0c94002f0917000bc1674002f0001000bc0a54002f04e7000bc2004002f0329000bc0c9c002f026f000bc10b4002f0679000bc1a0c002f02f5000bc0cf4002f001d000bc166c002f0855000bc192c002f0593000bc163c002f05cd000bc1614002f0581000bc15fc002f057d000bc0d7c002f0555000bc10a4002f00fd000bc24ec002f087f000bc1634002f0591000bc181c002f052f000bc03ec002f05b5000bc04f4002f0431000bc167c002f03c7000bc17f4002f0047000bc01e4002f0087000bc0134002f0303000bc005c006b03f3001ac033c006b00d9001ac1064006b03b1001ac2464006b013f001ac1434006b0379001ac00d407c1) (ReplayFast.packedGroup 3 0x4380808010e026e004382da8010e008e004382168010e10be004380ac8010e02c2004380218013611ea004d802e8013600ce004d81d88013606f2004d84908013612ba004d80818013607e6004d843580136078e004d80268013e009e005781818015e0196005782038015e09fe09628027c24ec009f05330027c14c4009f04eb0027c13a4009f04e70027c1394009f004f002bc16ac00af006d002bc1cf400af0767002bc020c00af01a3002bc169c0b6d004f82998013e0a62004f83528013e0102004f80378013e0e76004f82db8013e033e05a68026c12e4009b04e30026c05dc009b01d90026c1d7c009b063904804011e09d60047829a8011e122e004781948011e064e004781368011e0ac6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4380068010e0a6a004382188010e10fe004382c68010e0b22004383038010e106a004382d08010e10aa004383258010e0b26004382c78010e0b9a004382c28010e0b02004382bf8010e0afa004382cf8010e067a004381af8010e00020043848b8010e0b3a004382cd8010e0652004381938010e0a5e004382158010e0c82004383268010e01fe) (ReplayFast.packedGroup 0 0x10e00120043821a8010e002e004382198010e09c6))))
def a20 : List (Nat × Nat) := [(6,0xfe07e0300146090), (7,0x10007e03e41e20ee0660300146040), (11,0x1f80f9060028c120030), (26,0x10007f83e41dc0d4060028c08003f), (27,0x4001f20e106f03701a0099), (33,0x1f80cc060028c120030), (35,0xed60ff07e03e01e20e106783301920a3)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b9000ec0e8c003b04bd000ec20cc0e69001781748005e0036001784438005e0a2207ae8007c14cc001f05310007c0644001f019502dc40036122e000d819480036064e000d80628003604da000d8228800360a6a000d8275800360546000d8172800360a96000d833c800360056000d829c800360ffa000d81d1800360622000d81c38003611aa000d825e800360032000d8249800360e52000d802981caa001708510005c20d4001706070005c16440017058d0005c1624001705850005c16040017057f0005c15f4001701430005c245c001703270005c0ca4001701010005c0da4001701f30005c24ec001700090005c069c001707330005c24fc001700150005c000c116100098305800260c1a08ec8000c245c000303290000c0c9c000305350000c13ac0003059d0000c0004001300090005c21fc001704310005c0cf4001704350005c1634001705910005c181c001708350005c16840017000d0005c0b0c0017000b0007c003c002f0017000ec0a54003b026f000ec00ec003b0563000ec013c003b042d000ec217c003b001d0021c23d40087005d0021c1eb4008703b10021c0f84008709210021c023407e5001d842a80076122e001d82cd8007610fe001d82c6800760b22001d8193800760652001d82aa800760852001d807c8007602c2001d819e800760c96001d82c9800760b1e001d82e6800760b0a001d82c0800760afe001d82be8007606be001d807e800761276001d809e800760076001d8137800760866001d817e800761046001d80b980076039a001d80348007600d6001d81f0800760a0a001d83548007605ce083c800bc10d4002f000f000bc10cc002f04e3000bc0bf4002f0535000bc10c4002f087f000bc1634002f0591000bc181c002f0835000bc1684002f0855000bc192c002f0593000bc163c002f05cd000bc1614002f0581000bc15fc002f057d000bc0d7c002f0917000bc1674002f059b000bc0ca4002f0327000bc13cc002f04f1000bc13bc002f042b000bc1904002f00ff000bc0404002f0137000bc011c002f093b000bc10b4002f085f000bc0564002f0161000bc005c003b03f3000ec0234003b0091000ec0f84003b03c7000ec0af4003b0103000ec1b2c003b070f000ec0de4003b04f7000ec0b9c003b0067000ec1864003b0553000ec0ba4003b017303a64005e085a0017848b8005e0b360017842a8005e0c96001782c98005e0b1e001782e68005e0b0a001782c08005e0afe001782be8005e06be001781938005e0652001780808005e12760017807f8005e08660017843f8005e0b1a001782c88005e0b3a001784158005e0af6001782798005e09e2001784908005e0c62001782e38005e0606001781308005e04b60017802e8005e0aae001782038005e10d6001780ba8005e11de0017802882122001f09170007c1674001f02c30007c0b74001f001d00074002e122e000b82ce8002e0002000b80068002e0586000b829a8002e0012000b82188002e10fe000b82c68002e0b22000b83038002e106a000b82d08002e086a000b81948002e064e000b82758002e002e000b80218002e052a000b81378002e0ac6000b802b8002e10be000b80278002e0016004c802bc245c00af059b002bc002400af033d002bc215400af064b002bc164c00af058f002bc173400af0585002bc160400af057f002bc15f400af035f002bc0ca400af0327002bc010c00af0555002bc10a400af00fd002bc24ec00af087f002bc163400af0591002bc09bc00af00f9002bc16bc00af013d002bc167400af04eb002bc14d400af000d002bc158c00af0001002bc0a5400af0435002bc005c00af0433002bc138c00af02c3002bc10c400af0607002bc20d400af05a1002bc015c00c702f50031c002c00c7004f0031c10b400c708f50031c017400c700670031c058400c7014d0031c1eb400c703b10031c0de400c703e10031c257400c705050031c13b400c704c10031c21ac00c7083d0031c0b9c00c7005f0031c16cc00c708490031c211400c703510031c1be400c702e90031c22ec00c7074b0031c101c00c701c70031c23cc0c75005f831c8017e02aa005f80ee81d7a001702f50005c245c0017059b0005c0cf4001708550005c192c001705930005c163c001705cd0005c1614001705810005c15fc0017057d0005c0d7c001703290005c0c9c001705550005c10a4001700fd0005c24ec0017013d0005c10cc0017059d0005c14c40017052f0005c0f1c001706c70005c002c00bf04b3002fc017c00c7042d0031c23d400c707bb0031c071c00c701c90031c1d2c00c706af0031c0ba400c704950031c06bc07c1005f82758017e0a6a005f848b8017e0652005f81938017e04de005f82b18017e052a005f82aa8017e05c2005f83c08017e0ce60804802bc245c00af059b002bc002400af033d002bc215400af064b002bc164c00af058f002bc173400af0585002bc160400af057f002bc15f400af035f002bc0ca400af0327002bc010c00af0555002bc10a400af00fd002bc24ec00af013d002bc03e400af059d002bc13ac00af0535002bc003400af026f002bc158c00af0001002bc0a5400af0017002bc0b0c00af0431002bc21fc00af058d002bc164400af0607002bc20d400af05a1002bc10d400af004d002bc013c00af042d002bc058400af0823002bc187400af0173002bc0de400af093f002bc141400af02e7041e4013e122e004f81948013e064e004f81378013e0aaa004f82998013e05c2004f83288013e04fa004f838e8013e0e36004f810e8013e01ee06fa8026c245c009b059b0026c0cf4009b08550026c192c009b05930026c163c009b05cd0026c1614009b05810026c15fc009b057d0026c0d7c009b03290026c0c9c009b05550026c10a4009b00fd0026c24ec009b04330026c1674009b05310026c14bc009b03c70026c1b1c009b000b0026c17f4009b04b30026c01e4009b01c70026c1abc009b07bb0026c1254009b042d0026c0f84009b02e10026c0b041009) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x65000ec0184003b005b000ec2324003b0387000ec16f4003b05c7000ec0a8c003b02e5000ec1ae4003b027503eb4003608a2000d80a180036018a000d82818003609e2000d827780036001a001d817c800760fee001d815f8007605ce001d83e7800760e52001d81f680076034e001d80c681cfa001b08510006c20d4001b06070006c1644001b058d0006c1624001b05850006c1604001b057f0006c15f4001b04510006c050c001b09170006c0c9c001b03290006c0404001b00c50006c0da4001b04eb0006c13a4001b04e70006c1394001b03d70006c002c001b00090006c116c001b01a90006c069c001b000d000ec1ca4003b0733000ec118c003b02e7000ec2354003b081f000ec0aa4003b) (ReplayFast.packedGroup 2 0x1b05330006c14bc001b06c30006c22d4001b00010006c245c001b03290006c20ac001b057b0006c2144001b046b0006c0d2c001b04750006c1144001b00c50006c20d4001b064d0006c181c001b088f0006c1644001b058d0006c1624001b05850006c1604001b057f0006c003c001b00170006c0034003b))))
def a21 : List (Nat × Nat) := [(0,0x7e0300146090), (4,0xe8017005182000e206e02680c0052011), (5,0x3f014608003e01c409e04d01800a4040011), (6,0x1fc0fc07c83c01980a304801f0082030), (7,0xe8071505181fc0e206f), (11,0x17e01d80c1051813402200d), (39,0x3b583fc1f80f807883b81c20de06803341520a3), (47,0x3f010007d03a01840bc05b02c014007803b)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3770030c15440f71005d828582462004b09170012c0c9c004b08550012c046c004b00170012c1c0c004b05850012c1624004b058d0012c1644004b06070012c20d4004b05c50012c0824004b01e302a94008e0a5e0023848b8008e0c9a002384478008e0632002380088008e0b22002382c68008e0b12002382c28008e002e002383998008e05d60023800f8008e10f2002384538008e03360208800fc13cc003f04f1000fc1bb4003f0265031f400460a6a00118297800460c0e0011842b80046106a001182da800460b3e0011844d80822000f04550003c006c000f045d0003c0f34000f04570003c0564000f01b30003c06e4000f01df0003c0624000f05530003c201c000f01e303814000e097e000382998000e0a5e000383618000e116a0003842a8000e0c96000382798000e09e2000382258000e0b5a000382298000e0796000382248000e0b1a000382558000e0b12000380018001e01ce000780d38001e0cde000784038001e00760007843c8001e06060007805e8001e088e000783188001e083a0007813482462000708550001c192c000705ad0001c1634000705890001c1614000705810001c15fc0007057d0001c12ac000704530001c0d8c000704bf0001c245c000703270001c20ac0007057b0001c13ac000704e90001c139c000704e50001c008c000702e70001c11e4000700070001c000c0023037d0008c16ac002302a90008c1ae4002303970008c056c00230011000fc1ccc003f001f0012c207c004b05c70012c1cd4004b07270012c03ac004b077f02054008e10aa002383258008e0b5a002382c68008e0b12002382c28008e0b02002382bf8008e0afa002381b18008e08960023848b8008e064e002384158008e0af6002382798008e09e2002382758008e09d2002382738008e09ca002383948008e0e72002381748008e08f6002382428008e05d6002382d58008e004600258012801760902005d82e38017610f2005d8129801761182005d831f8017607ca005d818c80176092a005d84aa80176035a0756800ac0034002b04bf000ac22d4002b0001000ac140c002b0917000ac0c9c002b02e5000ac0064002b0015002ec0c2400bb005d0030c050c00c301370030c045c00c301190030c045400c3005b0030c115c00c300eb0030c076c00c3002b0030c182400c3039d0030c12940e55005d8184801760a06005d8172801760032005d815180176122e005d819480176064e005d813680176116a005d829a8017609d6005d8225801761112005d81e5801760282005d825580176088e005d833c801760056005d8370801760ace005d83fe80176072e005d811780176061e005d81be801760926005d82cb80176000e005d849b8017601d20572800ac0004002b0503000ac0b94002b0019000ac0a8c002b0917000ac0ca4002b0327000ac09b4002b000d000ac12fc002b08b5000ac14d4002b04eb000ac005400bb00e7002ec069c00bb01d7002ec016c00bb005d0030c014c00c301890030c006c00c3054d0030c152c00c306790030c0c5400c305390030c1b6400c303110030c0c6c0c11005d848b801760652005d829a8017609d6005d81e5801760076005d840380176088e005d82cb801760a96005d833c80176045e06e0802dc22d400b70057002dc0f4400b704ab00724015e08da005781818015e017a005782108015e0a1609188029c14bc00a709170029c193400a7088f0029c062400a70957039f40136023a004d808d81822008704a30021c0c6c008707590021c0c540db1003b848b800ee064e003b829a800ee0a66003b8298800ee0a5e003b8225800ee1112003b8226800ee08a6003b81e5800ee0c0e003b82cf800ee0332003b839f800ee0e82003b8269800ee030a003b80be800ee0b6a003b82d3816da00370917000dc14d40037052f000dc117400370457000dc220c00370459000dc111c00370189000dc181c0037059f000dc19340037073f000dc226c0b690019848b80066065200198298800660a5e00198272800660a2e0019836481ad2002b0001000ac0b94002b000d000ac12fc002b0533000ac14bc002b06c3000ac22d4002b0917000ac0ca4002b0327000ac14d4002b0531000ac13cc002b04f1000ac13ac002b04e9000ac139c002b026d000ac0a8c002b0015000cc0cac0033054b000cc19e400330539000cc1b8400330567000cc14a400330267000cc08bc0033026b000cc18c400330715000cc1c4c051d0015828180056122e0015819480056064e0015842a800560c96001582c9800560b1e001582c5800560b0e00158299800560a62001582b080056003a0015808080056007600158173800560086001580238005605d20015800d80056002a00198451800660032004d80018013610e2004d828881eba008f04f30023c13c4008f07330023c0254008f02eb0023c073c008f0253031f40066122e00198193800660652001980808006609e6001982778006605d20019800d80066002a0019800c8011e1142004782898011e0d720047835f80dc2008702e70021c245c0087064d0021c21540087064b0021c14d40087052f0021c1174008704570021c220c008705bf0021c0f34008704590021c0624008706070021c1634008700070021c167c008705b50021c16240087037f0021c226c008705850021c08cc008706b90021c1b540087073f0021c005c008703990021c0bb4008701a90021c05740e55003b848b800ee064e003b8194800ee0202003b842a800ee0c96003b8279800ee09e2003b8394800ee0e72003b800b800ee05d6003b82c2800ee0b12003b82c6800ee0b7e003b8018800ee039e003b8129818fa003b0917000ec0c9c003b0855000ec192c003b082b000ec13ac003b04e9000ec139c003b04e5000ec21b4003b05ad000ec0d8c003b03cb000ec1634003b0589000ec1614003b0581000ec15fc003b057d000ec24fc003b02e7000ec11e4003b0007000ec000c003b093b000ec16ec003b05ab000ec1ccc003b06b9000ec0044072d) (ReplayFast.packedGroup 1 0x63805b8018e036a03c08030c14d400c304eb0030c02f400c300c30030c032400c303af0030c101400c3))
def a22 : List (Nat × Nat) := [(1,0xfe07e03e41e00e006603241820a805181f40a004c02080c0040011), (3,0x3f81e00e006703301500a304001f40a004e0268104060020), (8,0xd5e0fe05181c40de064), (10,0xfe07e03e41e00e106602a014609002080c0040011), (12,0x8003e41e00cc06402e01500a3), (13,0x5c01fc0f0067033014608003e814009c030), (14,0x88036019c0cc06082a014605002600c0040011), (15,0x1dc0c1057828c11c041), (17,0x11007f03b01820a303881bc0a004d02080c0040011), (18,0xbe05801fc0ec070030414608003e81b00a004d01f808002200d), (29,0xb803f81e00cc054028c10007d028013c098030), (33,0x25010007c836017007501c00c0052008), (35,0x4401dc0c1051814009e0300100044018004), (38,0xbe02000fa074026811407800d), (41,0x2e00fe05182000fa071028013c09a030), (43,0x7f03f01e00c105181c008203f), (45,0xa003f81f80f006082a014607002080f0060020), (46,0x1fc0fc06082f81760a3), (48,0x1a80cf06082e814608e03f810407e018), (49,0x1fc0be05c028c0fc04101f80ec03c018)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1214 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 40, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1214 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<104) : outRef i%2≠0 → outRef i/2<1214 ∧ newAt (outRef i/2)=i := by
  by_cases he0_1 : i<64
  · have h := routePg0 ⟨i-0,by omega⟩
    rw [show 0+(i-0)=i by omega] at h
    exact h
  · have h := routePg1 ⟨i-64,by omega⟩
    rw [show 64+(i-64)=i by omega] at h
    exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<104 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<104 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<104 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<104 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<104 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<104 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<104 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<104 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<104 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<104 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<104 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<104 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<104 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<104 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<104 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<104 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<104 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<104 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 62, newAt (1152+i.val)<104 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1214) : newAt i<104 → wantedMask (newAt i)=get4 s23 i := by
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
theorem oldPg0 : ∀ i : Fin 64, outRef (0+i.val)%2=0 → outRef (0+i.val)/2<7561 ∧ wantedMask (0+i.val)=rootMask (outRef (0+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg1 : ∀ i : Fin 40, outRef (64+i.val)%2=0 → outRef (64+i.val)/2<7561 ∧ wantedMask (64+i.val)=rootMask (outRef (64+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldEq (i : Nat) (hi : i<104) : outRef i%2=0 → outRef i/2<7561 ∧ wantedMask i=rootMask (outRef i/2) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.H1 := by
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
