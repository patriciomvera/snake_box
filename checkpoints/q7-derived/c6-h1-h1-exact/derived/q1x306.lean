import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H2_R2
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
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x78b5e10777015833441560554cc80550cc6054ccc500044d313dc502790de0f0d95e2b78382d60964257237de0d77f9dd90540712053414b1c1452c075835b0d703560d5413408f023b08e82d10b2c2cc0b182c503040c002fc22e08b422c07881e307701db02dc0b602d4128049c126 else (if page < 2 then 0x79cde577925e327854b443de8b552d190722c50f592c150813d451513d590717920dc32320de923ade717955e131b846e232ac6ed1b9472033607171c54559158c54315a05521581e8579c1e467848cca79bde4578b9e110b802db7995e3a7885ddd378826837742660994dd97949e44 else 0x4e64a0d281539c518139b282d4984e69ebb79f9de3226089a15fc57a160457b15f9eb2786034d0d4838a0e254010e003844fc53ee7a29e4b785c2e64ae534a79d1e164cb41ff4ac12ad057c15e05752da056d2d74b59e7b03c52be03b92b803ad2b14abc0e84aa92a97a99e9e7a4de88)) else (if page < 4 then 0x5a7d26549992717bf5eb77a95e90797de1d47451d355654bb7bf1edb7ad9e8f7941e1c52a14aa52a54ab45a516b527d5437bcd08942394783d88f5f3db54093dbd40b3a98ea33aa539f3a90ead4e89ebe7a05de636adeb37a31e4d7864b1d2c9d3fb2ca93fe52693fc79fde6a2818a08 else (if page < 5 then 0x69cda776f11a03449d13044b112a44a112941290594141096426509342750986d31b516e5dbc3609db9e5f517796df57776de17755dd1b746cc16c46cc56c35b05b255b01b24671d9d568b99c069a199768e1771684976e683576c5dada0a682576a663d6b566459905ac981f5d51721 else 0x3dd4eaf37b8db53374c952eccb2c283c8f71c986c719985860e2c2ee081816103c9d987165d737049c186f49d3e7501bb06ec9b6b7405da076a5a8574d9a4d693d9f567edcfa67e1d5873d1d3473c98054f553da4f61416508d412507141a505177f5df97305cb96c773596764b25a72))) else (if page < 9 then (if page < 7 then 0x402861b3cc0f2c184cef31838eea3b7060c39b460739a8606393ce3c1804e2517fce0817e45f817cc5f131305e9178c9c81760999174898221145c7210082920487e51f5075e72e12a457f55c7570d5a656855875571550551153754a94fc53014ae524147c50f133f475d1a34334fc7 else (if page < 8 then 0x249090b241890420fc828209c81b2068811204080c202c808201c7fb1fc87eb1fa87e91f7c7dd1f307c21f047bd1ee87b81ec87a91e887a11e647961de07771dcc7711d7075b5720661538d4dc194d38b1911388190c64018f13054bd0637487463347ac62e478462d447911a189501f else 0x2b3cab62ad4aa82a78a9d2a6ca992a54a942a40a8e29f4a7b29d8a7229c0a632984a572944a4f2914a4428f8a3c28d8a3528c0a2e28aca1c270c9ab26a8998265c993263098b261497f25e897925e097225c496d25ac962257c95d2554954253494b251093824d093024bc92b24a4927)) else (if page < 11 then (if page < 10 then 0x3514d433508d3f34f8d3634d0d2e34b0d2934a0d273490d23347cd1d3470d133448d0b3420d033404cfd33f0cfb33e8cf733accea3398ce53390ce23380cdf312cc3a30b8c2d30a8c29309cc263084c1c305cc163034bfc2fdcbf62fbcbee2fa4be72f94be42f80bdb2f68bd92f5cbd6 else 0x3bf8ef23bc4eef3bb4eec3ba4ee83b88eda3b60ed53b50ed33b30ec63b14eb73ad4eb439a0e5f3934e4c3928e3f38ece3a38e0e3338bce2e38a0e233884e1e3874e1c3854e10383ce073818e033804e0037e8df937d4df337c8df137c0def35c0d693570d5b355cd50353cd4b3520d47) else (if page < 12 then 0x52412f7d3df4756454db53453c54ef53ad4e1d37f4df93714dc136e4d7d3174c4130f4c113034c052fa4bcd2f24bbd2ec48411f247c11e9479d1df47651d8446510243b90ed43a50e4438d0df43750374071008401d0044008ffe3ff4ff83fd8fe53f84fde3f74f2b3c84f113c3ceff else 0x52654971c9472351c92e31b152bd1970650193d47919380a1466c9ff3a6d1473a611452230da22224da041ac6c632506be1b08c9043286c1323cfd93238fd63f54fd30394c8d038c0e2321cc012f8cbd52f500d51adc6b5185c5ca16d85b50904231053c13504b012904940c217b0250)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0x7349ace76ada1f75fda1e75f5d7b7591ccf63a1955655195358c9a3f6905ba067bdb5d70299656605b1565ddc796c45c006c3dbf96c396696c296686c21974596165765b98ef5dbd74f5ab16a2596564a590d63a5199518564158b33712e8336ccda54912c14b00c3f549551254388f4 else (if page < 15 then 0x701d06057b95dd7d41f4e7d21f427d05f407cf9f3d7cf1f3b7ce9f397ce1f35573004146b56e35ff569406541c00cb9a4c7079d1263ac8c46e457fe4499cfe57a15d159fdbd435e4b4d70b8b40656d622581cb7c02cd8d332991b146d82bc66116034ca1d5f7699dbb6e1dd0f76e5b3b else 0xa7c70a22b96196b31be46608b522dc574a16680172f38bcc2f28bc42ef401516ac5a4167859d00b002900a0027007c01b006801800886991a7505d3ce8e7935f525b44cca122f454f1511946f4fa15075481521542d495516538f16d153a01581004c85589562158a72513e47115136)) else (if page < 17 then 0x69c162112c82f43944f143579ccd33c0d050a115fc0cdcf976d9994b6bf13a075491cc5415f4665f0d835a082ae537db176f197ff1bc18025ff160e32b46a500e01716e6979b03fc06b5e9404e0adc5982bfd6623f6db284dad187541858b1ba97020bd42807d114051b742b21a380c9 else (if page < 18 then 0x46a9677402430d2e5c06926bc56a41f8c53642d83905f4eab0d68db8051cd7a4a20c56093484a64ecf383cf53072738042462024c050d14f014ce8c31b80d06d4db56450cc696c048b342796046574ade5d64f35639961a3de56296b156185bf432a08dd0be70051782b7c357635018c else 0x200029105d1663598566d708410c5bd96e15fcd96965857956a7dd4306517985e4d6f15bd56f36c1174c6dc184c70c5c2d70a5c2b5285a0506fdd135fc97fa6c69be875102b55bf96e06a75be26f95be370a95ff5b898495fd57ef5fc17f86be5b8f5ea97a76bfd613583dc1d05a91a9))) else (if page < 22 then (if page < 20 then 0xaacc702d28f952cb9ac813a114915ac4fa19ad18119f4b77079013f0520b1765096ff0a4c0f834e4ef82a881cc07252fe1ffd1b9463918946189900cd804d0018b7b06e0c5a31ac2ad0ab01ba06d82b10af82bf05b416e46c91b30c383190c183300cf417f05b02a709f818f19b818d else (if page < 21 then 0x596d4183a6518513bc1c1327419b4560d7706ec0d1315c27c02c011c32d0cb31bd411902accbb32bcc7204600a9046ccb813ed1556f71b616eb9be66a796bf58ccd1567f80452fc80db6004199085010f405810b083c11204442b46d29bfe6d358f763c5c0458c162c50902881358170 else 0xaa81a6610dc2545891b5670813c658c2f107794494fdd4c3754cec25434f3b49713224fa53904e44e7b35fd3ea51694f0525925d44d505f3cf13235474cf34d9936744f81a3581544319a06c90a5c8ca53a83482a2d0c405682fe4119bbf09d98cf2edd78e5e5964636098ee4075021)) else (if page < 24 then (if page < 23 then 0x12c517a45e513829311ac44e8e8d707055415307bc151c53844e45131ff050a5880566586d44141554fe34607d9062ca1134444a91e407c6147cfcd1480a101430c715fe54406d4855501414ff14a1444127944c2b8cb5c708032d09f52610b8d9f62dcdbde4fd515a12ac2ff4550173 else 0x1a94f33a0010650fc20b132cb6160dd3f32d80526589d9e7632cedd677051614385426af81890be44b714442093e5056c1cb8d73538407a092c84415840cf3cbc512145531a14ed7f6315424a0514ca71ca40ca199d5980511f4c2ee1ad047191a82d15bc86e60d8c2a2852133304e9) else (if page < 25 then 0x3bd055e1361ac71cf98d01ce04ec63187495e8005113cd80412f0b6213e4b4821044b412d49cd204d1af138452a1cb07421cdc73a1cb4f80318452b15344a463680686ae0f391d1867919e81a93198b6d12d9150161c301501c7f526040762b711a60164a86002054f13d003314dc53c else 0x1f53137cece134407821f0b4713744de21d455c1ca873d1cd875d1da473963105561cf073b2d2451d3e4c07b58bd5733c1403e3b40cf916dc5ed0d811486b01ac1)))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 1 then 0x70a062c0778057023204bc11e80c1028e03f407c81670236025c09581250002090c07481f701ba09ac18683d50262001c006805500c2008401980170062083c055817d051a032404a801f00f6052c04980b9016e00fc0718025030e001402780e10202018c0248305005e014c05f809b031204b4007800b else (if page < 2 then 0x6ae04a4079834d06be0024119818f01d6012c047802900760cdc0ff8111068a029406a801500ce010c0738087019e0134011804101fe047403280f7196e0d3c0f5813d067a036403580b301ca004403f809105d2035c083806d018a00b40018099018e00f409b80c3003a01cc02f80190026037c112821d else 0x78c02c8155))
  (v >>> (15*(i%64))) &&& 32767
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x154083005c083020c0830118083020c050016408301ac06100280230114083020c08100f00240018083003406601d8009020c08301a8064004804a01cc083020c083008401f001c04e020c074020c01001940220060047020c044008006c010c0560004025000007a009800e013402f else (if page < 2 then 0x18c036020c035018008301f408300f408301dc02d01a4057004400c010802b020c05a014806d020c083019c083020c01a012c04f01200380014083020c014004c0830160083020c0830074083020c06e020c083020c083001004c00c8019005405401d4083020c08301a0083020c083 else 0x20c01c020c083020c083020c083020c083020c08300d0083020c083020c083020c083020c080020c083020c083005808300dc083020c083020c05c020c0830124083020c02700e800200c407e020c030020c083020c06200cc03b020c083020c070020c083020c0830144083020c00b)) else (if page < 4 then 0x1c4083020c08300b0083020c083020c0830174083020c0830208083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c08301e008300f8003003c083020c083 else (if page < 5 then 0x20c083020c083020c083020c083020c08300a8083020c083020c083020c083020c083020c083020c083020c083020c083020c08300b8083020c039020c083020c08301e4083020c083020c083020c041020c083020c040020c083020c083020c0830078083020c083020c083020c083 else 0x20c083020c083020c083020c083020c083020c053020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c01b020c083020c083020c083))) else (if page < 9 then (if page < 7 then 0x20c083020c083020c083020c083020c083020c083020c083020c08301ec083020c08301fc083020c083017807c020c083020c06f020c083020c05b020c08301c8083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c029020c083020c008020c083 else (if page < 8 then 0x20c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c028020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c03f020c083 else 0x20c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083)) else (if page < 11 then (if page < 10 then 0x20c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083 else 0x20c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083) else (if page < 12 then 0x20c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083 else 0x20c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0x20c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083 else (if page < 15 then 0x20c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083 else 0x20c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083)) else (if page < 17 then 0x20c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083 else (if page < 18 then 0x20c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083 else 0x20c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083))) else (if page < 22 then (if page < 20 then 0x20c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083 else (if page < 21 then 0x20c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083 else 0x20c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083)) else (if page < 24 then (if page < 23 then 0x20c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083 else 0x20c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083) else (if page < 25 then 0x20c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083 else 0x83020c083020c083020c083020c083020c083017c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then (0x12908cca422327084e701b809c00f9c06e02f013ee02f013801f380a404e007ce037014809f7014809c00f9c05e029013de029013801f701780a404f84082021008c101080640230404201d008c1010807c0231f08ec7c2237c03e017007c742331d088dd00e806c01bd807c03600bec03a01b005f601f00e806e321118b843e2e109ae03700b801eb80dc03e017dc03e017003ee01900b801f700f806402f04062021008d10088034013880bc02200f9e02f008803e7807c02200fbc03e011007cf008803c00f3c02200f005de011007802fe011007802e8813402200dc405a011006cd016804401b3403a011006da01d00880366804401a005b402200d002f402200d002cd00880340176804401a00be804401a00bc4052011004c9014804401324032011004d2019008802648044012005a4022009002e4022009002c9008802400f48044012007c8044012007,0xa710a5b0a450a2f0a0109d309a60978094a091d08ef08c2089508670839080b07dd07c707b10783076d0757072906fc06cf06a2068c067606600632060405d705aa057d054f052104f404c60498046b043d040f03e203b60388035b032d02ff02d202a40277024b021d01f001c401970169013b010e00e000b300870059002c0000) else (if page < 2 then (0x141094d0423f4108ed0423341088d0018004101f00f007003001050018008002080f807803801850018008002080f807803801050018008002080f00700300107f01f80ec06ffc08203f00fff02080fc05f0407e02f00fff02080fc06f0407e037017ff02080fc0770407e03b017c101f80ec06f3b08ece817407a01f00f00760320154e817407a01f00f007603200d5d81ec07602bbb01d80ac03737094cdc23f37088cd80ec03e01c00dc06402600b4d816c03e01c00dc06402600b4d816c07601f00e006e0320134d816c07601f00e006e03200b4d816c07601f00e006e02600b5b81dc06e017b703b80dc04f6e037013805ff01b809c02f04062029008c101880b4023880b4052011820310178047101780a4023880bc05a0119784b65e1299784765e111fc05e02b013cb42532d08ecb42332d088ed01680ac01b680ac04a00d95849e5611b95845e56109d603b01780afb01780ac017ac07602d015f602d015802ef01680ac017d80bc05a02b94847e5211d,0xba50b8f0b790b630b4d0b370ad30a6f0a0b09a70979094b091d08ef08c1089308650837080907f3078f072b06fc06cd06b706a1068b062705c3055f04fb049704680439040a03dd03af03810354032602f902cc02b602a0028a027402470231021b020501ef01c10194017e01680152013c010e00e100b300860059002c00160000) else (0x3e81740aa04dfa06102e80770817409a01dfa06102e8137e81840ba055fa05d02d8137081740b601dfa06102e816f081740b604dac8516b212bac8427081640aa019c205902b80670814409a011a204d02480470814409e011a204f02480468813c09a011a785069e111a701b80bc050027812808c00ea703380dc05e028013c09400ecf037813c01f9e05f027803f3c0de05f027e7813c08e00fcf027812c01f9e06f028813f3c0be051027d3425b4d08ed342237409a045006ed02e813408bac09e04d025d2425349088e902c814409364092045004e902c812408ba40a2049022e7027811c00f5c09e047003e7024811c00f9c0ae049023cf024811c00f9c09e049023d7027812408f45095e2819408a005c5032815408b8a04d0228017140aa04d022e2812408a005c5032812408b8a05502481166812408a005ca04d0248116a8134092045a084ee82137a084be8212d,0xa920a640a360a0809da09ac097e0950092208f408de08c808b208840856082807fa07cc079e0770075a074406e0067c064d061e05ef05c0059105620533051d050704f104c3049504670451043b040d03df03b103830355032702f902cb029d026f0241022b01fc01cd019e016f0140011100e200b4008600580042002c00160000))) else (if page < 4 then (0x324132089043c081f40c20418103f81840830207f03e8106fe161bf8506fe137bf84b6fe11fbf8447f81ec0de03ffe07b03b80fff81ec0ee06f8103f81bc0bf7d0b0df429b7d0a0df425b7d08edf4223f40ea06d02ec081f40da05dfa07b0368177e81ec0ea05dfe07b03580eff81f40f603bfe07d03d816ff81f40f606bbb8577f81dc0ae037fe07703380dff81dc0ce057fe06f02780bf7819c09e02ffe06f03380bff81bc0ce04ffe06f03580bff81bc0d604ffa06d02680b76819409a02dfa06d03280b7e81b40ca04dda06b02680b7e81b40d602dfa06d0358136d2145b484aed2109d206702480a6c2141b084b6c211db08447f817c09e01ffe05f02b807ff817c0ae04ffe06102f807ff81840be04ffe06102f816f0817c0b604fae84aeba127fa05d0268077e81740aa01d,0x9760947091808e908ba08a4088e08780862084c0836080807da07ac077d07670751073b0725070f06f906cb069c066e0640061205e405b6058805720544051604e804ba048c045e0430040203d403a60378034a031c02ee02c00292027c026602500222020c01f601e001ca019c016e0140011200e400b600880072005c002e0000) else (if page < 5 then (0x2fc1760af04fdf82ec16e09fbf05d82dc15ff40be05e02ec1640aa04d5f02f01760b20550268075f40be05e02ec1640aa01d7d02f81780bb0590268075f40be05e02ec15409a01d7d02f01760b20550268075f40be05d82c815409a01d5f02e016e0b2053025806dec0be05c02dc1640a601b7b02f81700b7059025806dee0b704b80dfdc16e0a701bdb829c12e037f705f82dc06f7e0b705380dfc41620ad054f882c415e0a9f105882bc15be20ef05882bec415e0ab047f883b41620aded056829411bd60bb055822fac1760af055dd82bc15608beb05d82b4157760ad055822ebc15a0ab045dd82bc15a0abbf05b82bc14fce0af053821f9c16e0af053db82bc14e087b7054829c10fce0af054829ebc1520a7043db82bc1520a7e10508274133c20a104f82678414209f04ed0827c13a099e106f828413f7e09f04d825f841ba0a104eed82ec13608bdb05d827c137b609f04d822f6c17609d04ded827413608bbb04e826c117b609f04e826eec13e09d04dcf827413608ba104f826412f6e09f04b821f5c13e09904bdb827c1320979f04c825c10f9e0af04f823eb413a08d045e482a4132089,0xd460d170ce80cb90c630c0d0bb70b610b0b0ab50a5f0a0909b3095d092e08ff08d008a108720843081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x5780beb405b5602ba9014d3809e9404b420219f00fce80766c0372e0179500ac9804e440231e00f8d006c480261c00f0a0058083e41e20e1fb075836c177f20f50748367e41ee0d705bfc83dc1ce0b7f1077833c15fe20ef073833fc41de0eb067f883b41ca0adf107683ac15bf20f107482a7e41e20e9064fc83c41d20e5f907883a41cfc20df067827f841be0d7067f083741aa09de106e836c13bf20d90648267e41c20d904cfc83841b20c9f906c8354133f20e106c8357c41c20d1064f883841a20cff1068833c193dc0de068033c1940c604777034019e0ca063023809ddc0de068033c19408e0277703781a00cf063023809dde0cf047813fbc1be0cf027e7831c11e04fdf067831c09f9e0cb063813f4419e08f027f5833c19608bdb067832c117b20c906282272418e0c5044e7832418e087d7067832418fca0d50628217541920c5022df82dc15e09f,0xa6f0a5a0a450a300a1b0a0609f109dc09c709b2099d09880973095e09490934091f090a08f508e008b008810852082307f407c5079607670738070906da06ab067c064d061e05ef05c0059105620533050404d504a604770448041903c3036d031702c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 9 then (if page < 7 then (0x33016c09302600db3016c04c01b004ff815c09303f00bbf015c09303e00bbf015c07c017004f3015c09302600bb3015c04c017004f2015c09302400bb0015c09302000bb0015c040017004ff815809303f00b3f815807e016004ff015809303e00b3f015807c016004f8015809303000b33015809302600b33015804c016004f0015809302000b300158040016004ed815809301b00b3f815007e014004ff015007c014004f3015004c014004f00150040014004ff012607c011ff02780fc01e009e6027809801e009ff027012607e00e7f02700fc01c009e6027012604c00e66027009801c009e0027012604000e7f026012607e00c7f02600fc018009fe026012607c00c70026012606000c66026012604c00c5d026012603a00c5b026012603600c4e026012601c00c714189c5022404103f607bf903cfb81dfd40ebe2071ef037f681b7ac0d7d2069e7033f081877c0bfba05dd902ceb815f440a392049bf01fde80f6e407362031,0xb4e0b120ad60a9a0a5e0a2209e609aa096e093208f608ba087e0842080607ca078e0752071606da069e0662062605ea05ae057f0543050704cb048f0453041703db039f0363032702eb02af0273023701fb01e501cf01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (if page < 8 then (0xae054027005c02800e7f027813807e00f00738013c09c03000780399809e04e013003c01cfe07e02600fc07c00c7f038013007e0300063f01c009803e0180031fc0ce04c01f809c018fc06702600f804e00c7f033013007e0260063f019809803e0130031c00cc04c0180098018ce066026009c04c00c7f032013007e0240063f019009803e0120031980c804c0130090018fc06002600f804000c67030013004e0200063301800980260100031900c004c0120080018e005d02600c003a00c6602e813004c01d00633016c09802600d8031fc0ae04c01f805c018fc05702600f802e00c7002b813006001700633015c09802600b8031800ae04c010005c018fe05602600fc02c00c6002b01300400160063f815009803f00a0031f80a804c01f0050018cc054026009802800c6002a01300400140063f813c09803f0078031f809e04c01f003c018e004f02600c001e00c66027813004c00f0063f813809803f0070031f809c04c01f0038018fe07e024c0fc07cfe07e01f80f8013fe070024c0fc060fc070024c0f8060fc07001f00c0013fe066024c0fc04cfe06601f8098013fc066024c0f804cfc06601f0098013e00660180098013fc06401f0090013e0064024c0c0048cc064024c098048cc0640130090013fc060024c0f8040fc06001f0080013cc060024c098040cc0600130080013c8060024c090040c80600120080013fe05d024c0fc03afc05d024c0f803acc05d0130074013e005b024c0c0036,0x110810bf1076102d0fe40f9b0f520f090ec00e770e2e0de50d9c0d530d0a0cc10c780c2f0be60b9d0b540b0b0ac20a790a3009e7099e0955090c08c3087a083107e8079f0756070d06c4067b063205e905a00564052804ec04b00474043803fc03c003840348030c02d002940258021c01e001a40168012c00f000b40078003c0000) else (0x3f81f809e03f01f003dfc0e004f01f80c001efc07002780f806000f7e033813c07c027007bf819809e03f013003df80cc04f01f009801ecc04f01cc09801ee006602780c004c00f7f032013c07e024007bf019009e03e012003dc00c804f018009001ecc064027809804800f66030013c04c020007b2018009e024010003df80ba04f01f007401ee005d02780c003a00f6602e813c04c01d007b8016c09e03000d803d980b604f013006c01efc05702780f802e00f6602b813c04c017007b0015c09e02000b803dfc0ac04f01f805801efc05602780f802c00f6602b013c04c016007b0015809e02000b003dfc0a804f01f805001efc05402780f802800f7002a013c060014007b3015009e02600a003d800a804f010005001ecc04f013004601efe07e02700fc07c00e7f038013807e0300073f01c009c03e0180039fc0cc04e01f809801cfc06602700f804c00e7003301380600260073f819009c03f0120039f80c804e01f009001ccc064027009804800e7e030013807c02000733818009c0270100039980c004e013008001cc8060027009004000e7f02e813807e01d0073f017409c03e00e8039c00ba04e018007401ccc05d027009803a00e7e02d813807c01b00738016c09c03000d8039980b604e013006c01cfe05702700fc02e00e7e02b813807c01700733015c09c02600b8039800ae04e010005c01cfe05602700fc02c00e6002b01380400160072b815809c01700b0039fc0a804e01f805001cfc05402700f802800e7002a013806001400733015009c02600a0039800a804e010005001c,0x122611dd1194114b110210b9107010340feb0fa20f590f100ec70e7e0e350dec0da30d5a0d110cc80c7f0c360bed0ba40b5b0b120ac90a800a3709ee09a5095c092008d7088e084507fc07b3076a072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000))) else (if page < 11 then (if page < 10 then (0x33015007302600a3801980a803001300519c0cc0540138098028fe06402a00fc0480147e032015007c02400a3801900a80300120051980c80540130090028fc06002a00f80400146002a00e604001467030015004e02000a3301800a80260100051900c00540120080028fe05d02a00fc03a0147e02e815007c01d00a3801740a803000e8051980ba0540130074028c805d02a009003a0147f02d815007e01b00a3f016c0a803e00d8051980b6054013006c028ba05b02a00740360147f02b815007e01700a3f015c0a803e00b8051c00ae054018005c028ce05702a009c02e0146602b815004c01700a32015c0a802400b8051800ae054010005c028fe05602a00fc02c0147e02b015007c01600a3801580a803000b00519c0ac0540138058028cc05602a009802c0146002b015004001600a2d81580a801b00b00515c0ac05400b8058028fe07e01f80f8023fc07001f00c0023fe06601f8098023fc06601f0098023e00660180098023ce0660138098023fe06401f8090023fc06401f0090023cc0640130090023fc06001f0080023cc0600130080023c80600120080023c805d0120074023fc05701f005c023cc057013005c023c8057012005c023fe05601f8058023fc05601f0058023cc0560130058023c00560100058023b605600d8058023ae05600b8058023fc05401f0050023cc0540130050023c80540120050023c00540100050023ae05400b8050023ac05400b0050023,0x10ba107e10350fec0fa30f5a0f110ec80e7f0e430dfa0db10d680d1f0cd60c8d0c440bfb0bb20b690b200ad70a8e0a4509fc09b3096a092108d8088f084607fd07b4076b072206d906900654061805dc05a00564052804ec04b00474043803fc03c003840348030c02d002940258021c01e001a40168012c00f000b40078003c0000) else (0xfc06702b80f804e0177f033015c07e02600bbf01980ae03e013005d980ae039813005dc00cc057018009802ece06602b809c04c0177f032015c07e02400bbf01900ae03e012005d980c8057013009002efc06002b80f80400176002b80e604001767030015c04e02000bb301800ae026010005d900c0057012008002efc05d02b80f803a0176602e815c04c01d00bb201740ae02400e805dc00b6057018006c02ecc05b02b80980360176402d815c04801b00bbf81f80ac03f01f0059f80ac03e01cc059fc0e005601f80c002cfc07002b00f80600167002b00e606001670033815806002700b3f81980ac03f0130059f80cc05601f009802ccc05601cc09802ce006602b00c004c0167f032015807e02400b3f01900ac03e0120059980c8056013009002cfc06002b00f80400166002b00e604001667030015804e02000b3301800ac0260100059900c0056012008002cfc05d02b00f803a0166602e815804c01d00b3201740ac02400e8059fc0b605601f806c02cfc05b02b00f80360167002d815806001b00b33016c0ac02600d8059900b6056012006c02cfe05702b00fc02e0167e02b815807c01700b38015c0ac03000b8059980ae056013005c02cc805702b009002e0166002b815804001700b2e815c0ac01d00b80596c0ae05600d805c02cfe07e02a00fc07c0147e02a00f80730147f038015007e03000a3f01c00a803e0180051c00a80398180051fc0ce05401f809c028fc06702a00f804e01470033815006002700a3f81980a803f0130051f80cc05401f0098028,0x11d8118f114610fd10c11078102f0fe60f9d0f540f0b0ecf0e860e3d0df40dab0d620d190cd00c870c3e0bf50bb90b700b270aeb0aa20a590a1009d4098b094208f908b00867082b07e207990750070706be0675062c05e3059a0551050804bf0476042d03e4039b0352030902c00277023b01f201a9016d012400db009200490000)) else (if page < 12 then (0x4c00f6007e8072ddd86d9fe07e01f80f8073fe07e03800fc07c0307e03800f80730307f03f019c07e03e013bf019c07c039813bf01c00ce03e018009dfc0fc06601f80f804cfe06601f80e604cfc06601f00e604cfe07003300fc0600267e038019807c0300133801980730300133381980730270133f81f80c803f01f0091fc0c803f01cc091f80c803e01cc091fc0e006401f80c0048fc07003200f80600247003200e60600247e033819007c0270123f81980c803f0130091f80cc06401f0098048cc06401cc098048e006603200c004c0247e03000f80730207e033818007c0270103381800730270103f01980c003e0130081980c00398130081f80c806001f0090040ce064030009c04802066032018004c0240103f81f80ba03f01f0075fc0e005d01f80c003afe06602e80fc04c01d7e033017407c02600eb801980ba0300130075fc0c805d01f809003afc06402e80f804801d70032017406002400eb301900ba0260120075fc0fc05b01f80f8036fe07002d80fc06001b7f033016c07e02600dbf01980b603e013006d980b6039813006dc00cc05b0180098036fe06402d80fc04801b7e032016c07c02400db801900b6030012006d980c805b0130090036fc05d02d80f803a01b7002e816c06001d00db301740b602600e806d900ba05b0120074036fe07e02b80fc07c0177e02b80f80730177f038015c07e03000bbf01c00ae03e018005dfc0ce05701f809c02e,0x109f108d107c1064104c10100fc70f8b0f420f060ebd0e740e380dfc0db30d6a0d2e0cf20ca90c6d0c310be80b9f0b630b1a0ad10a880a4c0a0309c7097e094208f908bd0874082b07e207990750070706be0675062c05e3059a0551050804bf0476042d03f103a8035f031602cd0284023b01f201a90160011700db009200490000) else (0xf605d02ddf02e816fb815c02f640ae017ee05902bd902b811ee815402b740aa045e6013b6013ae013e6057aa013a201900a804c0240114009f408203d8203d00ec101e80b7e80f4077e80ec05b0407a03b8203900cc101c80a7901b8067901b80a6080e406fd402bd404b28057d00afa025ea039e402bc8097a80cf3012fa033e4067d80dc0679404a005ca02d012da025002d2025002da029012e6023ac0473808e5011f402a005aa01900af4032015cc027b009dc0275009d600f005ec01a00b9c02e007b803c00f3802400f7004801fc012007a803400b1804e600b,0x6e806c706a60685066406430622060105e005cc05b805a40590057c0525050404e304c204a104810460043f041e03fe03de03bd03a903950382036f035c034803350322030e02fb02e802d502b502940273025302330213020001ed01da01c701a801870168015501430131011f00ff00e000c000a1008100620044002500120000))))) else (if page < 19 then (if page < 16 then (if page < 14 then (0xed0728317c81d40e6072028bac1cfbe0db04dfd837c1b7ba0db04dfd83741b7be0dd06dfb83641afba0d5062f903681ac0d40496d824f5c127aa093e406a03301900c50425e82b413b7a0bb04ede82ec15bf20b904cfc82e4153f20b905bfa02f01700b20520253d412bea0a5a504afa82f6f414bea0b3b3052dd82dc167ca0ad052d6829410bca0a9052d4829410b5a0a9052ea827412b3a095042cc825410b3a09904acb824eac13608b8f046822e9c11e087c7044821f1412a085950468217141120858d0448217e81d40abf40ea065f6073ea073ee067013f7033811f7819c04fa40ce027ee069033ed03281174819408b9c047ac0cfac0cb9c0cb740b601b,0x80807e607aa079507730751072f070d06eb06c906a7066b06560641062c05e305c1059f057d055b0539051704ce04b904a4048f047a04650450043b041903f703d503b30391036f034d032b030902e702d202b0028e026c024a0228020601e401c201a10180016c01580137011600f500d400b300920071005d0049003500210000) else (if page < 15 then (0xe202db88036ed60fe03f76b07e01f3ab1cbf9f1c5f811b6f581a27571a1f44197f4319772f18df2e18d71b17ef1a17e6fd174efc1746d315ffb483f81f807e03e554043021000c004bf02000fe07a03b013c07d7009f04e826412c088ee05d82c015e0a60477303581900c70434600aa04901c006402c00894019409203801480980112e03700f805e0230074001c20de06d83601a009d8003e41ca0d806282e2000fc07083781b40d806a0340199f20f207083681b20929d01e807c03c01d80a8035f80ed0738330159dc0be05802bc14c08efe07e02f81780bb04980eb8a0e5064f141fc0cc064024c0fdc507e033019009303e67027812008f045021a000f107603a01a00afa804980a2800c0040010407c0300104001f20f6078839417140060020008203c01c00bc0415501279e0af051024811e084bb051027c13608604258010006102f01700a0020b804401e009002f9037c1a80cf04f824a5c06e01f00c005e02a0135f80fe07a03b01b80bc03ebf02000fe07a03b017807d4c036014009a04a02200337817c0a004f826812d440920450218109c50268127e41ea0d5f907a8397ec1de0ebed07582afb41d60cbfb07683afdc1ce0a7,0xdd40dbe0da80d830d5e0d460d2e0d160cfe0ce60cce0cb60c9e0c860c6e0c560c3e0c260c0e0bcf0b900b390af00aa70a6b0a1409bd0973091c08d20861081807c10785073c06e606c30679062f05e6059c057a052304d90475045d041403cb0374033b02f2029b024401ed0196014d011100ee00cc00aa00880066004400220000) else (0x5601e807c03b01800b405402000e80680197e05b81fc0f406e01f00dc03e01b00bc7813c07f02780f805e02000f806bb817c0af05682a41440920470213c81e20ef072033c145f20f107703b01a00b0d805c027c13a09904b50018008003f81040780370105801c008003f81840b004f0248083a81b40cc065822b901a80cc06402d01580a80220097203501980c8022009002800c004b781c80d4066032008ad207203501980c8022ae81c80d4066032008a5607203501980c80228481c80d4066032008b901680ac05401100480140060025640e405a02b01500252b03901680ac0540094340e405a02b01500250903901680ac0540095dc044012005001800969011004801400600257c04401200500180095d01100480140060024ac044012005001800917011004801400600243c044012005001800909011004801400600251404401200500180092d03a00f007003201200528207401e00e006402400a6362fc82d806d8d8bf20ae0175fa2e882b00597e8ba20a801465e31a8300081978c6a0ba01d5d22d3828813c02200f5d02d38288045c08dda0e00306da35783581a805602a6d836183580adac0d0e0ce02772e38183981c806603273e38a83980cdcb0e2e0e603371637683900c9c08db20da02d6da35883500a9ac0d0e0cc02657e2aa8248025d00e2e0ea0355540450210014004aa808a043002800da20cba0c802476a3a083c80e5da0e7e0f203975707901cb8a0ce06071418004ee202eb8803a,0x1117108d100f0f9e0f2e0ee50e9c0e530def0d7e0d420cd30c640c1a0bd00b860b3c0af20a830a3909ef09a5095b091108c7087d083307e9079f0755070b06c1066a061305e105af057d054b051904e7049b0469043703eb03b90387033b030902d702a502730241020f01dd01ab016c012d00fb00c900970072004f002c00160000))) else (if page < 17 then (0x1e20cf05f02bc1540a604fe7828813e09204782123c09e030813c07c02000f80580235009003401400700300148090040019008803b8a0e006603201580600167141c00cc06402b80c002ee283801980c805401800510007083781aa0d0062f141980c805602a0058028e283301900ae05400b805180090028010407c03c01c00a4040019008803388093040cb807c03701800bc0540290074001e20ee07403401800ae05682a00610007883b81d80d0054f783ac17c0bc05d824fc41d00b705782a4149c50328137811abc1b40d606a71008203fe806ed03501980c9c08d63c80cc064031412b2e03700f806e03001780a8053d80bb05802b4144092046021a580ac036010407802f0168090019c507e03801980c803e0183b41ca0b805802a414d9c0bf05b82bfb41d60b0057829811dc40bf04d81fc08003f81e80ce04100b7702f81600af055023bb817c0af055029811d9809c0480234114084e204d80be057020809a8207d03280f00700320168052aa002800c004e2013c0820300100044018008f107603a01a00cf05782b7701780a004e826811955010a00a003554042013c02200f0025e02c015a0aa05202325c0ae039019009e03e01b80c005e02a011004801c00a00250415807d03081340820300168032fc0fe04001fc0fa07203701900bc05401f00dc044012fe03f81f40ec06e02780f806002f013007f701780a004e826810bc4019f903a81c80b7054829f8019806a03301900c004cbe02000fa0740360170079d58e0606a0330193901800ba05a02b015009801c00971026c07f03380f807002f00b6482a41440920450226b812006e02800f806e03001780a4040019008803ab80dc03e01e00ec06002f016809001c00cdd86afeac70307201fc0de064027d401d80d003e01b80c8060029013009002d5006801e00e006002d01500a404c00ca803a01a007803801900c00520260120052a012003801800a404c02000e804401c005,0x165d160715be154d14b6145f140813b11367131012b9122211ff119b111d10d3108a1041101e0fdf0fbc0f7d0f650f290ec50e620df10d9a0d510d220cd90c5b0c120bc90b800b360ad20aa00a3c09e6099d096b091f08d6081707a606f4066a0621060b05c2056c051504d60467040303ba0316028c0274021b01910114008a0000) else (if page < 18 then (0xbf03f810007f03e81ac0bc04f01f714192085c6c55506602d814409202600da3c09e02f00ec04001f00b003b801980980480130082021aa801f008803c009c5070035413806000e71018009301880bc0237e04001fc0f406102b80f806fc0c1e4023e20274127760ac05002741260908802400a0031016808002200e00475638181f40da066016f1025812801800bc05a029008803e580ac03e819407803001680aa5c03e01b80c005e02a008801f880f107202b4126028e2024c083800a804001a008203e01e00e006002901300925c0ae01f00ec06002f013004401774013009300c7101f20e5056824fc41dc0be05d82bc15a0a60177f02dc10007f035810407c03b01b80c005f6803c01c00d20660320122e8027012601c9401c80d406401b80c005a0290090028010004be02000fa07302e00f25803c01d80c005a024008802e3c03e01b808003e01a008801efc0fe04001fc0fa07603700f8077c80d406401b80a404e01200500138814104001f40ca03c01800b65807d03580f00760300168092500a801c00c00520260088017c41ca0b705782a78810007c83a017e0b0054df01f808003f81f40e806c01e00ee5804d01e00c005a02a0127883ac1760b005682923c09e03f815c07c037010007c035c505b80debf02481140860426c02e014009904b0253f01e40dd06a033c1980be051028013e092042007b281760ad04e8238117dc0e705f02ec1600af051024811c0840177903841be0d4067824bc81dc0e405f02c015e0a9051024811c084fe06002000fe076037017808203e01e00e0061e40d406782f81440a004f8274124084f207883bc1c80af0517903b81c80be05782a414e0a20490238109f20e8070833c1920c60446002b810006e02080f806002f013008001d5c090037014007c03001780b4040011007002f301920b60448130082039e202cf8a0bb01df9035019e0be050027c134092047007aaa04401200500278114060020008803fc81c20df06a027c125550220090042014009e0450180080022008,0x174c16db16b8165215ee15981559150f14c51461143c141913d0135f131312a2123e11da1190116d10d6106510330ff60f930f090eb20e800de80d9e0d3a0cd60c650bf60b920b2e0aca0a8e0a3709c6096f092608b508920853080a0766071d0693064a05c0052904ac046303d9038302f90262020c01f601d3015600d6008d0000) else (0x2b007803001640a804800c4700b803c010007402800c8801400600200088030011b80c505e0274134085c505e028013a09a042e282f01600ad0550217e41ec0e506c03241711602b00780300170037883241700ad05482238417009904b0250111c20be04f826812c08ef406e03601aa0c404a6e02f014009d04d02537017809d04d02501190007083781b80d00504001c20de06e03601a11802c00800320160046e02f014009d04a0232f014009d04d0250119d00b80548298148088e805c02c01520a60447402e01600a90520223d01d80e80728310149940aa04d023811808bfa07703b01d60ca0556002c415c0ac0540242000f907b03d01d00b88003e41ec0f406c02e3e41ec0f407403601710007c83d81d00d805c5f010007d03d01b00b9f40de06e036c19409a9401a00600290130023f01c00dd06d0350199bc0be04f826812c08ebe05802bc1540a60477702f81600af055029a000f107703b01d00b08003c41dc0ec07403425806c01800b405400ce806c03401920c60446c02e013209604a0222000e106f03601a00a08003c41d80e806802c2000f107703b01a00b08003c41dc0e806802c2000f907a03a01b00b8c804c02401120860426c02e014009904a0223801800a104f0270121bc0be050027c12c08ebe050027c1340960476f028013e09a04b023b7817c0a004f826811dd00b805802a414c0a4fc07683a81c80cc0567602f01600ad0550233b01780ad0550290119d80bc05802b41540a4cc056027012008d0426602b012008d0450212000f9074035418a0b8a804801a0060029013008002200e0060023ab1c0c2fc0fe04001fc0fa069032017809e03e,0x130e12b71260120911c01177112e10e5109b105210090fc00f770f2e0ee50e9b0e510e070dbe0d750d2c0ce30c9a0c510c080bbf0b760b2c0ae20a990a4f0a0509bc0972092908e00897084e080407ba0770072706de0694064a060005b6056c052304da0491044803ff03b6036d032402db02920249020001b7016e0124009a0000)))) else (if page < 22 then (if page < 20 then (0x2b010004101d80e006002f016809004000ca082ec10007d03a01b007603001680930010006102f01700a004101f00c00410007883b81d00d006002b81500900186001b008203b01c00bc05a0240104001f20f107403601a00b8058028a3c07f02780f804001f00d0046fc07f03b01b80b604f01f00ee8007f030810407803701800465804101680a804801d008c60092038010006402c014be02000fa07a02a811407918030815c06e02000c8052c008003081700ae05001070832017009301480440131801b8080032014008801e5c04101b80bc054011003d800fa061027813408201ff907883841920b8058024fe41ce0d8068033c1920888e01f40c202000e80500190e02700b803c00f005001ad007803801a40c80480145b80e006f035019809c02eaf01800be05a02b013803d4803401600a0049023002290068028012408c0440045600f006002c81580a8048ac01e00b205602a01200317e04001fc0f406903380faf808003e81e80e806c01e5f010007d03d01d00b803cbe01f40f407403601700795c03001740b405402600725c06e01f00c005e02600743009802c00e003401400484012005001800480180096004001840bc05802800825006801c00a404c0240044a00d003801800a404c0249601b007803001680a80492c03600f005a02a01200325803c01800b40540240064a00d003801800a40480089400e006002901300900112c03600f006002d01200329806c02e014009a0440065300d805c028013409400c88014004001100700300111002800c002200e0060022fc08003f81d80dc05e01f5f810007f03d01b80bc03e8f017807c02000f805801d1e02f00f804001f00d003a3c03e010007c0340160074b807c03001780a804c00e9701b807c03001780a801d1002800c0040011007002220030010004401c00c0044700b803c010007403400c88014006002000880380191802c00e004001900a00223005801c008003201600a46007002000c8058028008,0x16be163415b6153914bb144b13da1376131212ae1257120011a9115210fb10a5104e0ff70fa00f4a0ef40e9d0e460def0d980d410cea0c930c3c0be50b8e0b370ae00a890a3209db0984092d08d6087f082807d1077a072306cc0675061e05c70570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000) else (if page < 21 then (0xc505c0280132096042c001c20dc06c033c14004fbe02000fa07a03280f005b7c04001f40d806102a80f3880ae01780b403e01d008ca006e03001780b40520089401a00ca03801800a404d1802c00dc04001f00c8022f808003e81b00b604d01dfc83241520a605202200512801b80c005a02901300225803c01800b4054011002ca009203801800a404c02488012406002000880380194d022009002800c004001652046013005801c008003cb40ec06e034019c08c0269481d80dc068033811804d2d03b01780b0057023005a32046013005801c008003c7408802400a0030010005b081d80dc068033811804d1103b01b80d0067023009a2207403601a00ca04401244408c02600b0038010007888110048014006002000b1f023009802c00e004001e8207603701a00ce0460135800fe07d030813c03a011bf01fc0fa07602f010407700078839419e0c50584001f20f406c03241530007883b81d00d0056f883b81d80e807082c3e41c20de06e0340141d00b805802a4148087e203501980c80628213301900b605400d8051aa0c505e028013a09aaa804f008803c0120049601b0078030016808e3802d0100074034005ee05f02bc1540a90474600b004100e80640112a03500e805c02b00549806c02e014009c00d7603c01dc0cc05601b45806c01e00c005c00d1a02d00e803801b0054980cc036017009c00d2603300d80500270034b007602f01680a4019d80bb05782b4153f20e706b8324167e20e705b82b4153f20e10500264127f20e104e8264127fc0f7073035816dc80ac0540294109a809c04c0254109c4067813ff819e0c004001fc0f4050027810407c038018008002200cc0054010407c03c01800a404c02400c8047000a004101f00f00700300100044018008,0x1450140713b01359130212ab125411fd11a6114f10f910a2104b0ff40f9d0f460eef0e980e410dea0d930d3c0ce50c8e0c370be00b890b320adb0a840a2d09e30999094f090608bd0874082a07e10798074c070206b8066f062505db0591054704fd04b30469041f03d50399035d032102e502a9026d023101f501d20114008a0000) else (0x38814104001f40c202000e80338811d05401a006002901000640110007083781b00d00600278130090f907b03d01e20e106c02e2f808003f81f40d805c01ddf810007f039817807db00b704f8274133c409b01d8082029007801f841b60bb0500274129c4054024006002d01480740320110075f807882e01620a60520064022009d620d702d01535883500fe05f02a013fa003800d406603201837603681ac0d4c6c0b605700d805dc501c8064bf60ae01763706001032f8320091a2419c04ed120cc0266ae0660132fc02b00597e0150028d5c0ce0276c206a01536d83800c1b6c1b405acb80c002065c05d00eb1a02d806d8d015c02ed0c0c802473e07503980d4066bf40ac05400b0051a1c19c0cc027013358033819804e0265f010007f03e81840aa03c01df1025011802c00c005202000c8022aa022810c084e046af02d01580a9bb00271802c00dc04001d00c805a3803c010007403401900671427407a01f00f007603700d6af070024c0c14104001fc0f406e03380f806002f0077f030013c093020807ad303e41920b804981040733605b01d807c03801b80c800f10048013c092041014808002200ebe05b82bc15209301b4001e20ec068033c1600afafc0d806282e014009904a002e000f207083781a80d0064828013a092cc06401c80d40660320130090022e203c81c20a404e82641280920467082f013a09a04a0232f01760a004f827411808596013407802f01680a8053920b8050026412c093e2838016c08503000db8a0e006a82d80c0036,0x11aa114610d51064100e0fb70f6d0f310eda0e910e130da00d6e0d220cd60ca40c650c400c1b0bf60bd10bac0b870b620b3d0b180af30ace0aa90a840a5f0a3a0a1509f009cb098c094d090e08cf086b07fa07c807890771071a06c3065f062d05af0566050d04a9043803ef0398033202b4024401d3018a013400dd0094004a0000))) else (if page < 24 then (if page < 23 then (0x8f017809e03e010007c02c011e205f82f810007e03e41e20e806802bc10007f03e813c07c03cbf05f02000f907402e010007f03e81e80d804f01f00f2fc17c08003f01f20e805c02000fe07d036013c07c03c01de5e07c83c81d60d405f02b815a0a204900e806c02e00f5f810007f039813c07d7c07e02000fe07d032811407803beac7030e2050410007d03300f006002df907b03a01aa0c505c4a00ce04901b80c00520119701fc09e03e01b80c005e029008fe03e41b20ae03e018005c018aa812e09404001e20e8068030015c03e01d80e006e03001780a40232803401240600290130046fc17c08003f81f20f1074034017008003f81f40b803e01e00ee5011007702f815e0aa03401400920300148080023f80f906c83380f804e0240062fc12c08e03f01760b7054027c10007f03e01840b205701f00f007603701800b4050020008d7828813e0920478212820fe05d82dc15c08003f813c07c03b01b80c005e011f207883b81c80be05782a4144092047021357835012605a02b0153e41ae0be05d82dc13e036e060e403901a80cc064c680f907883b81a00af01b00a28207d03c01c80b405902b015009804802280f0070018eac6af0bf04a02200cf04001fc0fa06a02f01640a805002780f807003701800a40400110045001f80f907883b81a00c005782b013c08003e010406c030010007bf01e20ee07202f816c0af051023810807c01b00a23807003681a80c805c02d013007803a010007803a014008f0207c835019e0be05c02b814409f04200e806c02e0140062e802b813002e00c686088032015c059028013c08a0300100046740ba03f81740b603e01e00ec0651007c83c81e20e805d82dc15e0a905100c0040011e0617e0b003e41e20b8054028813c09203f81f40d4064030815008203e01d80dc05002000f71028207f03e81cc0e0061027010406002e01680a4040011a081740aa03c01c00c8049c407c83dc1e40ee07202bc14408eed407203501980c805a02b0153e41e20ee06802dc15e0a994019409203801800a40232803c01c80e006a033019009003001480980440120088028009da8d5e07203501980c96004001840bc0570248080023ac40b405602a71018007f03d01840b405002080c005e02d011008003c01c00900475881fc0c205f02a5d0051027812401ee046af0bf05f02c00fc07c83a017008003f81f40c205602a00f8076020f907b03a01aa0c905c6ec0b0053810006e03081700a8050027813408a0200074001840bc05c02800c004001100700338118d42fc0ba04001fc0fa06e03081500837c04001f40e804d02280f001b0007c83841bc0dc0680266c008003f81f40c20500278134041f20f107703841a00c905870235781840be054027df01f808003f81f40e804d01dc700fa04d01e008003a014008eec06002000c2054027813408a04101f00c00400110075f810007f03e81b80bc04101dc4009e0300100044018008,0x2180211c20501f9e1edf1e2b1de11d701cf01ca71c501bdf1b7c1aa11a4a197e18d91876174f1706165415ca157e152814dc147613c4129b11c2111e105f0f9e0f5f0ed20e610dbc0c930bd40b7d0b0c0aa60a5009f9092d08e1087d084b0772073306f4060c05c3050f0492040503a1034a02d90283023701d3016f00bb00570000) else (0xaa802f008803c009ac438817e0be03f010007f03e81980c3c407f02000fe07a03380c005e02daa812e09604401d00b805702a407c03c01d80c005e02d010004400dabc1c006002d01580a95502500a801c00c00520260120044015c08d5e1c40bf04a02300a804001fc0c20300148080032011fc04001f40e806102f016c0a003b0107903c41d00ce05d82e016e0af0548288124090d5e0e003f81800be054027c001fc0fa06102f01540a003b0106b10b002000fe07d0308150092020008fb83c81c00d406782f81440a004f8258124084e204001f20e806482a4133f20f206d0364132092b4e0c0057028808002ee204001f20e806c0280133550220050027812406002d0100046aa04400a004f01800b4052020008f56381871022207d02480c005a029008c001e40f107402dc15e0a90515540e204b023005801e00c005a02000c804401110027812406002000c804401d900c005702a013007f027810007c0370100060023fc09e04901f00dc05e0290100046aa07102300a802480c005202601000740320110054001fc0f907883941a00ce06002b815009001871025c0c806002b815007f0278120080030008f142800fc07903801a80c0054028013809204701fc0c00410180078038018aaa0fe054028812407e01455507f038014409203f0182aa04400a004f01800b405202000880125803c01800bc05a024008802eaa83f814409804901f80312e05701ac09e04101f00bc05a01188013c08a0300168080022005aaa0fe057028812407e0175001fc0fc064030015c0a803f01a009e04101f00c0052020008df82aa05041e20be05782a007803b01c00dc06002d0100046aa83f81900a204901f8091c409704b01fc0fc05702a014407e02080c005a028008df02dc13e09d04d026411dda8d5e02388014009e030016808002200b88013c092030010004400f2e02780f807603001780b404dfc0b805b82a011007e0140078038018880140060020008803800bc08d5e013e046af039c400a004f01800a4040011003f6a381d5507f032014409203f0120045f20f207883a81d20a2fe077033c1800b0057829814408403f810407fc0c2fc0fe07202000fe07d03301900bc04f01f50018007f02080f00700300107c83c41ce0cf06482dc15fe20ec07282ec15e0adeac7030e2050410007f03e80f807803801800b4053fc0cf06002bc14408f042010403dc408803e41e40f105782a41440300100047ab1c0c2fc17c04001fc0fa07a035013c07c03c016809ff819e0c003f81f40f406603201800ba05a02b015009e04c02080f80700300110080036011,0x1dbc1d7d1cfd1c8c1bb11b651ae51a2419a7191018b7184717c7173016d91690164415ed157a1507148714231389132512811212116b10d3103b0f480eef0e960e160db20d590ce80c840c2b0b5f0a9e0a450993093d091808b4085d07f9077c0725070006db0677065f05f905b00519047f041b03c5037c02d5026501da01260000)) else (if page < 25 then (0x5a706602b814404c0177101fc0fc07c83c81e20c0051010406002c008f0235787101f80c005401f40c204101800a4032011f907883841b00c905c02c0145fc0f907903801780bb05b828012407e0300078038018f907903c41c20d806482e014009f0497f03e41980b703f018009801e00e00623807d02680f007602000f8074023e40e106c02ec1700b7051027c132092e204001fc0f9074038415c07e0170070031c407903c415e0ad0510232aa04400a003001780a404001100500138814104001f409a03c0100074023c4078833c15e0ad0474700fa04d01e008003a019008df90e205f82f816007e03e41e40e806602b810007f03e818407c03c0107102c011c0880300100072030816809a041018008803a011c003f81840b6050026810407c0300105d007e028813007c00c7102820fc07c83c81980a8051024810007f03e018409803e01e00e006002000e0060023c407e03e41e40cc06002a014407f03e81840820300148070030011ba00a204e02480397401980a204c0130031ac438817e0be03f010007f03e81840ac05401f7102fc17c0b004a02300fc06602a00fe06102c0104032011b002000fa06102c0134040011e203e41e40f107403841980ac050024812002c00f0070031f80f907903841b20bc05d82dc1440a004902400f801e00e0063f01f20e106402dc0f804800f0070031f20e0066032416e0600260078038018e006c02dc15c0600170078038018e205041fc0e006602b815007f03e81800980410184a009203801b80c005e0290127102fc17c09404001fc0fc07c83841980a803f81f40e004c024810406002f01080465006802480dc06002f01480463005802480e004001900a0047880f907903c41980ad0548288125f80ae051026012407c00c004401e004e203c81e20e405782b41480a2e203c41dc0af056829805d7e07f03e41e40e106c82ec16e0a8051024810808003f81e80a803e01b80a0038018e5c17e08c03f81f20f407883841900bb05b82b415008003f81f40c805402400f807603801b80a004001900a6b108c03e41c20d902a00e006e02000c80535884601f20e106c815006e02000c80238817e06002a00fe07d03381040600290127102fc17c07f03f01f20f107083240fe07d0208082f811c07e03301780b805902a014809804282000fe07d01e00ec05002000c0046fc10007f03e41e40f1077833c1700a204001fc0fa03e01dff03f01f20f10668300144011e046af0b0053810007f03701840a804f024811404001100774037681fc0de064027d5506002881300920200062aa830014409c0490100039550220084028013c08a03001680800320110027903781a80cf05f028814009f04c824811c08400f6af0bf03f81c80e004001fc0fa06e03201800a804f01f76a357955025c0ae03901b80c805001f00c005e02d010004401c004aaa0c0051027812404000f6af0bf04b81fc0f204001fc0fa06402f013c07c030017803801400600272c38b84a01f20f1074812406002f0148047811abc2c008003f81840bc054028012404001d008eaf07901c80d4066032008801400600255408f82a007603801800b4052026008d540e202b807c03001780b4052011,0x246b241f238722e0227d21cc214f20d220611fe41f591f021e821e111dc71d631c7b1bbc1b3f1af319d9190018c1187517db171c16b815f9152e14b1143413c4131f12bb11ae114a10e610750ff80f940f3d0e300cd30c460bc60b3b0a96099608d7087407b30767070e06b5061b057704c303e8038f02a7021a017300f300730000) else (0xd5e0f907903c41dc0e807203401980c906002b414409204202000fe07d03081780a004f026011408203801800b0032011e283f81f80f907903c41800ad051028412407f0308104060019008e5c07883b817c0ad04700e805dc082820a804001840bc054028013408a0300100064023f80c8051024810007c03081780a804f026812008a0300100064022004e046af0b002000c205e02a014009a02000ce001fc0fa061028013c09a04101c00c0041e40cc06002a014409204201fc0fa061027813008a04101800640238007f030813c0920410180064023f80cc06403000fe06102f014009804802080c0040019fe07e03e41e40f106002880fe06002080c0058011e283e41e40f1070833c1980ac050013c05801e00e00638a10007c83c81c20d006783301400920278078038018e283e41e40f1070833c1980ad051028009e04800f0070031c508003e41e40e106f03401980c805002480380188003e41c20d0067832015c0a002400b803c018f907903c419e0cc06282b41440a0030013003c01c00c79033c18a0ad051028013e09d04d0264125fc0e006603000fe07d03201800bc04f026012408203e01800a4023f20f2078838419e0cc050013003c01c00c4001f20f2070834019e0cc050013003c01c00c6af07f03901c00c003f81f40dc064030015009e04101f00c0041d58d625540bf05382200fe06a031410007f03e813c09204501f00c0040011e283f01f20f207883841980c906002b01500a2049024006155022004f026811406002901000440090007c83c81e20e806783141700b00510212000f207883a01a80cf06282c01440840385f90e283801980ae030015005d55022004f02681140600200088018009e20ee06282f81760b705782b414409f01d00bb8a0f907903c41c20cf05682a014404801700a3e41c006002400d803c01c00c004e6c0b601f00e006e026009df81fc0cf04001fc0fa06402a013c07c037011004801fd58d5e17e0be03f81f80e003f81f40c004f022810407c03bf907903c41c20cf05782b4145c507c83c81e20e1067832415a0a2,0x17e0165c1583151d1469138412f7126d1195112510740fd00f1e0e6c0dad0d080c700bbf0b350a5d09d3093b086d077806b9063905ae052304bd043d03a6030e029e0247019500d400710000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1637 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<8019 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6MidBank) i else 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002064110000112010000200400040011a0000002400190220101100002020000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<8020 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<8020 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<8020 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<8020 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<8020 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<8020 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<8020 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<8020 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<8020 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<8020 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<8020 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<8020 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<8020 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<8020 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<8020 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<8020 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<8020 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<8020 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<8020 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<8020 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<8020 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<8020 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<8020 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<8020 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<8020 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 37, refAt (1600+i.val)<8020 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1637) : refAt i<8020 ∧ rawSeed i=rootMask (refAt i) := by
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
  · by_cases he13_19 : i<1216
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
    · by_cases he19_22 : i<1408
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
      · by_cases he22_24 : i<1536
        · by_cases he22_23 : i<1472
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
        · by_cases he24_25 : i<1600
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<8020, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1637) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<8020, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1637
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9b501eac0c4407ab017701eac05c407ab030f01eac0f540883044103d8c0d2c0f630b1f03d8c1ec4123b091d04a0c0ed41283075f04a0c1d74128306e104a0c1acc1283076304a0c1e5c1283076704a0c22141283088104a0c1dac1283098704a0c0b7c1283079904a0c0b841283092f04a0c1e6c1283096504a0c0a2412830ac704a0c08640e2103d583fb80f56054e03d5816180f56064e03d581ea8250606060941832a82506168a0941835d8250604b6094184b7825061226094183fa82506111a094181638207207ab028301eac0a9c07ab030901eac108c07ab021d01eac0c1c07ab00e901eac039407ab046301eac08a407ab03d504a0c0f4c12830c8f01e54118e08320463820f8118e191e0412810ec1c74043b030f010ec07d4043b00f7010ec198c043b0309010ec2dd4043b0b4d010ec0c34043b0677010ec1bac043b089b010ec1d5c043b0151010ec0ca4043b098d010ec0b7c043b092f010ec0a24043b0295010ec1c44043b021d04a04108e03ea042383318108e01c2042385228108e16ea0423833b82d3204230ad30108c202c042301fb0108c019c042304230108c084408c707790231c0e7c08c705cd0231c11d408c704b10231c179c08c70b990231c1e3408c7010f0231c044408c708550231c306c08c707990231c1dac08c707670231c1d8c08c7075f0231c1ebc08c7075d0231c1e5c08c704630549c1cb4152703070549c03a41527057b0549c0384152702cf0549c08141989046380af8118e05ca0463807b8118e02b2046380ce8118e110a0c1c8108c07ec042300670108c0c84042302e50108c198c04230c070108c0444042304630108c2e3c042309ef0108c1cb4042303030108c1904042306430108c1954042300e90108c038404230b3f0108c08441527045b0549c1114152704570549c0b14152706bb042f408460fde02118162808460d760211812d808461472021184aa80846196e02118388808461242021185498084604220ca68549c10641527085f020941fbe077e07ef820181fbe09c207ef81098329a08c701130231c043c08c70ad50231c1db408c707690231c1d9408c707610231c063408c7015f0231c07ec08c700670231c0c5408c700f70231c067408c7046303f7c2e9c0fdf0a4703f7c1fbc152707210549c2c9c152704730549c11041527034b0549c1ec4152703b50549c0fe41527030f0549c05c41527075d0549c1b6c152706b30549c2a4c0fb90c0783318301e15aa0c0780fd8301e00ce0c0781f08301e072a0c0782538301e0f1e0c0783b38301e0ec60c0783af8301e0f5e0c0783ae8301e0f2e0c078603832e6171e0cb984f7832e60e5a0cb9832a832e60b260cb98074832e609e60cb982b7832e6058a0cb9835d8217a180f018d0603c057c180f02e50603c03dc180f019d0603c2214180f0a470603c1c84180f09870603c10bc180f03110603c0b84180f06e10603c1acc12b9042385698108e031a042380af8108e03f6042380338108e08460c0783bc8301e0b9a0c07823a8301e07d60c0785cc8301e021e0c0781148301e10aa0c07821b8301e0f320c0783308301e180e0cb983b5832e6033a0cb980cb832e60ece0cb985c7832e613de0cb98396832e60ec60cb98560832e60caa0cb98074832e601c20cb98567832e60af60cb982d8832e6058a0b3a8211c06340847015f0211c07ec084700670211c198c08470423065cc043c19730cb90660c2c7c1983075f0660c1d8c198307670660c1dac198307990660c2fa41983019d0660c065c19830b8f0660c27bc1983072d0660c19541983045b0660c03a4198300e10660c1114198304570660c117c198302c5059d432e600ce0cb980af832e6031a0cb98211832e602220cb98087832e60cc60cb980fd832e606420cb98172832e608c60cb985c7832e613de0cb98396832e606060cb98320832e60c860cb9832a832e601d20cb98070832e6167e0cb985a2832e6058a0cb9812d832e6196e0cb9835d832e614720cb98489832e612aa0cb98490832e604520cb9820c832e604620412865bc1b04196f06a304aa42d16077e0b4581148100a167f0a47059fc05f4167f0199059fc078c167f09c1059fc2064167f01c9059fc072c1689046380c68118e02be046380fd8118e00ce0463818a8118e01ee046380ce8118e03ea046383f78118e17d2046380988118e0f32046384c68118e0ed60463859f8118e05c60463801b8118e02a2046381678118e1606046386628118e04fe0ac28211c07ec084703e10211c11a4084702290211c10bc0847017d0211c27ec084703070211c03a4084700e10211c15bc084705a70211c095c084702cf0211c08140847024104204107618fa041d83c281076196a041d80c68107602be041d80fd8107600ce041d83c381076065e041d819681076183e041d832b810761972041d866381076196e041d808a81076022e041d865e810760ef2041d8660810761732041d839c8107611fa041d8141810760fee041d866481076171e041d8396810760cb2041d833081076060e041d80748107601ca041d820e8108e08b2042382318108e04ae042383928108e04820840820ec2264083b041d0211c105408470c8f02114332602be0cc9807b83326033a0cc98661833260e420cc9836c83326027a0cc984b78332605be0b00865bc1e14196f0cb9065bc195c196f018d065bc057c196f01fb065bc019c196f0787065bc0cbc196f032d065bc0b94196f0ad3065bc32dc199307390664c23f4199302c30664c0a9c199302830664c1fdc19930cc90665c1de41997039f0665c11d4199704b10665c2e64199707730665c2154199707990665c1dac199707670665c1d8c1997075f0665c1ebc1997075d0665c1e5c19970ccb0666c03dc199b019d0666c2204199b07210666c26d4199b02df0666c19c4199b030f0666c0594199b092f0666c0a1c0f550ccb85c78332e0e5a0ccb83308332e060e0ccb844c810da199302c30664c2b4c199306570664c06341993015f0664c07ec1991) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x30d818681106043606ea810ec0c24043b0423010ec0a0c043b02a7010ec0874088303070220c03a4088300e50220c226408c503d5833180f560fee03d5815380f5603f603d5803380f56064203d581ea8110613de0441839681106171e044181838110601d204418070811060c8204418321811060caa044180be811060882068d822d81a3608ae068d859781112088307f70220c21f4088304630220c2d14088302290220c2d5c0795017d8523805f602fa0441859f8110603c6044183468206207ab028301eac0a9c07ab02c301eac2b5407ab076d01eac1da407ab076501eac1d8407ab018d01eac057c07ab01fb01eac019c07ab031501eac0b9407ab00f701eac067407ab0a4701eac1c8407ab) (ReplayFast.packedGroup 2 0x6bc198c01af032d006bc222401af00e1006bc073401af0b03006bc291401af0b73006bc036401af08ff006bc2dd401af00d70186c06e4061b06770186c189c061b061903f5408760cc6021d8141808760612021d821180876043a030d823980c36076a030d81fc80c3608be030d85a680c360d66030d837080c3612ce))))
def a0 : List (Nat × Nat) := [(107,0x1c50bf05f02740fe07e02000fe07d02f01680b20540278104076032), (190,0x4001fc0fa074038018409e04c02280f007402000f0074028011), (264,0x1f80f907903c419e0cc06403141800ad05102480fe061027813008a0410180078030011), (270,0x14107f03c81e20ee074037019e0cc06483141800ad051028012408404001fc0fa07802f01680b2054028013c09804502080e006002000f0070030011), (490,0x1fc0f907903c41c80cf066032418a0c0056828814209204201fc0fa061027813008a0410180078030011), (526,0x7f03f01f20f2078830015a0a204901fc0820300160078032011), (1015,0x3c819e0cc06282b41500a2050027c12404c01d00a0038018), (1442,0x6602a014209f02600a0038018), (1627,0x3a018a0b805802b4152085), (1636,0x7020a083e41e20c905682000c205e02a013c09a0450180080032011)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1eb8589807ae138201eb83c4807ae162e01eb8580807ae039201eb80f4807ae03d60305830380c160296030584db80c1603420305803d80c1613a60305851280c1614aa0305840b80c160fbe0305858a80c16091e0305824080c16091a026b816282cea04870ad10121c1d8c048707670121c1dac048700550121c06340487015f0121c07ec048700670121c0d7c04870ad50121c1524048704930121c0d840487044f0121c1e640487076d0121c198c048707690121c1d94048707b90121c1ebc0487075d0121c1e5c048702110121c314c048706db0121c08640487072d0121c2e3c048709ef0121c0c1c048700e90121c0384048706550121c149c0487051d0121c14c404870ab90121c0824048706c50121c08c404d5021980c68086602be021981728086601ee021980ce80866110a021984da80866148e021984c680866061e0219862a8086605be02198114808660d66091e8108c198c042301fb0108c195c04230b8f0108c0674042307210108c26d4042306710108c05c40423016505924083e18fa020f81968083e0f0a020f865a8083e00aa020f80c68083e02be020f80fd8083e00ce020f83c38083e065e020f860f8083e041e02118372808460d6202118373808460dd20211854f808460422021983878086610ba0219808a80866022e0219810c8090e0ef20243839a8090e069e024385cc8090e10b6024383b78090e0ed6024383b38090e0ec6024383af8090e0f5e0243812180c1611aa0305836d80c16056a0305854e80c160fe60305846580c160cc2030580bd80c16171e030580ce81c82048707790121c2e640487018d0121c07ec048700670121c195c04870cc90121c1cb404870b8f0121c0c1c048700e10121c0c140487073b01c24086602be0219803380866197a0219832b80c320423018d0108c057c042301fb0108c019c04230ad30108c0e84042306630108c084404330337010cc1b6c043302190121c06740487072d0121c2e3c048709ef0121c0c1c048700e90121c19540487037f0121c0dd404870a970397408660d62021980c68086602be021984da80866148e02198187808660fe603448108c198c042306e50108c07ec042306570108c2e3c0423019d0108c1c84042309b50108c19c4042301710108c059416a9005580c68015602be005580fd8015600ce0055807580156006a005583968015613f60055807b8015601fa005580ce8015603ea0055833880156130e005585d08015613e6005584cb80156136a005585ba80156027a0055830c801560c22005583408015600aa0211833c808460fae09b88107c31f4041f07850107c32d4041f018d0107c07ec041f00670107c1e1c041f032f0107c0cb4041f041d0107c0844041f070f0107c2174041f01170107c0c34041f03f90107c1ce4041f08fd0107c0a0c041f07f70107c0864041f072d0107c0c1c041f00e90107c0384041f00e50107c083c048704590121c1c940485020f83fb8083e0ef2020f85cc8083e10aa020f83b88083e0eda020f83b48083e10fa020f838e8083e0486020f81e78083e16ee020f82b18083e15c2020f836d8083e1826020f81078108e0dfa042383628108e05a202668121c095c0487073d0121c2104048702430211c0904084707110211c08e40b210219814180866054e021981618086602be0219807b80866033a0219839080866136a021980bd80866027a0219818780866130e0219858080866006e0219816f8086613b202198497808660dfa0219814380866051202198163808660dd602198388808661066021981e780866082a0219822c8086604520219810c8329a07f3077901fcc2e6407f3085501fcc1dc407f3018d01fcc07ec07f3006701fcc1e3c07f3046d01fcc0e6c07f304a901fcc1d9c07f3076301fcc1d7c07f307af01fcc1d7407f3079701fcc0f5407f3072d01fcc0c1c07f300e901fcc038407f3057101fcc16ac07f3025701fcc0b3c07f3020501fcc0904108103d580af80f5605ca03d5807b80f56033a03d5844280f560e4203d5809e8261a061b018d0186c057c061b01fb0186c019c061b03210186c0c9c061b06630186c05e4061b0b0f0186c32f4061b09fb0186c065c061b01e30186c0c0c061b06430186c193c061b06550186c03a4061b00e10186c231c061b0b130186c2704061b08190186c2c5c061b0b010186c0724061b01e90186c07ac061b031d0186c181c061b014b0186c0b7c061b09b70186c0684061b007b0186c274c061b0a250186c2954061b07df0186c0874061b02c30186c0a9c061b096f0186c20cc0905021d8243808760932021d850b8127a042307850108c057c042301fb0108c019c042307870108c0cbc0423032d0108c307c04230211010ec1ce4043b08fd010ec0b0c043b07f7010ec0874061b07790186c0e7c061b04750186c12c4061b03eb0186c2e64061b087d0186c1b6c061b02b50186c2154061b07990186c1dac061b07670186c1d8c061b075f0186c1ebc061b075d0186c1e5c061b030d01eac03dc07ab072d01eac0c1c07ab00e901eac03841989030d815380c3605ca030d844280c361102030d85d080c3605be030d849780c3612de030d814480c360a02030d85cd81d62043b0787010ec307c043b032d010ec0cbc043b0785010ec0844043b0739010ec1fdc043b02a7010ec23f4043b01fb010ec019c043b0321010ec198c043b03d5010ec0874061b072d0186c2e3c061b00e10186c1904061b06430186c1954061b00d90186c05f4061b07ef022240876183e021d819680876065e021d83c2808760f0e021d8108808760e72021d847e8087607aa021d83fb80876054e021d816180876031a021d80af8087603f6021d803380876064e021d808380876033a021d80ef8087603ea021d8523808760e42021d84da808760622021d80bb8087602e2021d810e80c360c6e030d832a80c3601ae030d806c80c360fde0444806cc0c0c01b302c3006cc1aec01b3025b006cc25bc01b30913006cc1fd401b3088d006cc0b1c1039) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x20f00f5c090c03d7070f00f5c217403d7011500f5c045c03d701eb0182c1de4060b03670182c1254060b03650182c1504060b04510182c2e64060b07390182c0a0c060b08550182c1dc4060b076d0182c1da4060b07650182c1ee4060b07af0182c1d74060b07970182c0f54060b072d0182c0c1c060b00e90182c0384060b00e50182c1484060b05330182c14ac060b06c50182c2d4c060b0b8d0182c1bac060b06fd0182c087c060b02d70182c092c04d901eb8568807ae0ec601eb80c6807ae02be01eb80fd807ae00ce01eb8190807ae064e01eb8331807ae02f201eb8587807ae197a01eb84fd807ae03ee01eb80cb807ae03c601eb8321807ae0c9e01eb832a807ae0cae01eb8074807ae118e) (ReplayFast.packedGroup 2 0x182c00dc060b02e50182c1fdc060b079f0182c28fc060b02c50182c2b3c060b0a990182c01f41811020f801b8083e0cae020f85e98083e01ee072880f5c31f403d7078700f5c1e1403d7032f00f5c0cb403d70c1f00f5c32d403d7006700f5c07ec03d7018d00f5c015403d7))))
def a1 : List (Nat × Nat) := [(42,0x18007f030813c08a04101800b003e011), (108,0xf907903c41dc0e406803301920ad0548130082039), (245,0x7f03f01f20f2078830014407f02080c0058011), (263,0x30010004f02481040780300178080032011), (264,0x35883000fe07d03081780a004502080c0040019), (268,0x5d02aa05041700a204f826412408003f81f40c204f02280c0040011), (270,0x76032015a04801d00b8050023), (289,0x3f01f20cc06002b014407f030813c09804502080c0058011), (309,0x8803e41e40f105d82dc15e0a905100c0040011), (386,0x3961bb4bf010007c83c81e20e4068033c15a0a2032013c09204101800bc040011), (490,0x1550282080030817809e04d02280c0040011)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbb80af802ee00ce00bb819b802ee01de00bb8396802ee0c8a00bb8323802ee0cb200bb8331802ee0b6e00bb825b802ee075a00bb83ad802ee0bee00bb83c5802ee0eea00bb83cf802ee0bf200bb8405802ee0ede00bb83b5802ee0ece00bb83b1802ee0ebe00bb83d7802ee0eba00bb83cb802ee060a00bb8416802ee009a00bb803e802ee01760345836c80d160d760345812d80d1612260345851c80d16115e034583ac80d16103a034584f08169201770307005dc0b9401770513005dc003401770879005dc261401770981005dc269c01770165005dc0bac017700bb01a2c1a44068b07a901a2c1694068b07a301a2c2854068b02d301a2c1b5c04cd033780af80cde0ef6033785cc80cde01ee0337866480cde060a033780a780cde131a0337816f80cde001a033785e280cde0db2096e8174c0cb405d3032f0174c045405d3070f0174c019c05d3077b0174c2e6405d307850174c177405d304ab0174c2af405d307370174c198c05d301fd0174c2e5c05d3076f0174c03bc05d30b0b01ea4036618fa00d983c280366044a00d980af8036600ce00d980f5803660ef600d985cc8036610aa00d9819780366065a00d9860f8036615a600d981d1803660a9600d98259803660bd600d983cc80366074a00d983318036603fa00d983b5803660ece00d983b1803660ebe00d983d7803660eba00d983cb8036605d200d981f6803660db600d9806c80cde0b9e0337808780cde16160337809880cde01de0337839680cde0c9e0337832a80cde060e033782d080cde0a060337816280cde0d760337812d80cde196e0337842f80cde1472033782be80cde11520337807380cde01be0337823b80cde0b660337836e80cde0e460337812280cde0d8a02768098c057c026302e50098c03dc0263019d0098c22140263098d0098c04c4136900d98196803660f0a00d981d280366074600d98259803660ef600d985cc8036610aa00d983cc803660ed600d983b3803660ec600d983af803660f5e00d983ae803660f2e00d981748036607da00d9836d803660f0e00d9839c8036611fa00d9816180366054e00d9815a803660fee00d981868036601ee00d98077803660caa00d9806c8140a061b02a70186c0b94061b08850186c2634061b0ba10186c0b7c061b096f0186c24bc061b0acf0186c0a24061b0b9b03ac40ba605ca02e9832b80ba601de02e9807b80ba6110a02e984c680ba617a602e9816f80ba6001a02e982e780ba60a0602e9836c825ba044b01eb0112c31f4044b07870112c1e14044b032f0112c307c044b02e90112c0bcc044b00650112c018c044b00610112c0c34044b070f0112c0894066f0cb302a940896065e0225819680896066e022586578089607ea022582eb80896087a0225823e808960db60225815a8089611fa0225814180896194e022583f980896044a08988186c32a40a9502e980f580ba60ef602e985cc80ba610aa02e983b880ba60eda02e983b480ba60eca02e9863e80ba60f0e02e983c280ba6065e02e9819680ba6183e02e9819080ba605ca02e9817480c360e1e030d808b80c3602b6030d818680d160aae034581b480d16092e034582a980d1606d6034583dc80d160a860345833180d1605b20345815480d160562034583d780d1611fa0345816180d1605060345864d80d16192a034583ae80d16113e0345812c80d160f2e0345849580d1612c20345829180d16105a0345811180d16081e0345801180d16130e0345802b80d1601ee0345863180d16160e034581e380d160c820345811680d1601ea034580738114a061b070f0186c1e1c061b030d01a2c17d4068b0c8102ee40c360f0e030d838780c36183e030d819b80c36061a0345842e80d160f0a0345819780d160cc6034581a780d1606ca0345802b80d1601ee0345803e80d16068a035f839c80d7e0586035f815380d7e1902035f83fb80d7e07ea035f851f80d7e0656035f807780d7e0caa035f81af80e160402050e81a2c198c068b077b01a2c2e64068b085501a2c1dc4068b05d701a2c0f94068b05db01a2c2af4068b078f01a2c0b64068b02a901a2c320c068b06db01a2c0acc068b078d01a2c1dbc068b076701a2c2afc068b074701a2c17ec068b080b01a2c1d8c068b07f701a2c1e7c068b0a3f01a2c0c64068b02c501a2c0afc068b0acf01a2c1e84068b065501a2c2ed4068b006d01a2c0d14070b09b101c2c1924160d036580ad80d96065e0365819680d96022e0365838780d9605ca0365864c80d96110a036584c680d9605be036581af80d960bae036581f280d9609f20365816c80d9605520365836d80d9605660365816280d9604b609f481afc320406bf050f01afc1b6412dd034f833180d3e0f0e034f838780d3e061a034f819780d3e065a034f808b80d3e0f0a034f832b80d3e060a034f802b80d3e01ee034f863180d3e01de034f807a80d3e0656034f81a280d3e0e72034f816180d3e054e034f83fb828fa068b030701a2c1dec068b0b9901a2c2154068b077101a2c175c068b043301a2c1e3c068b02a901a2c320c068b06e101a2c1d9c068b0abf01a2c039c068b00df01a2c11bc068b05ad01a2c0af4068b022b01a2c084c068b087101a2c25dc11310337839b80cde190203aa8186c2f0c061b0c8105d840c1602b60305817280c1619220305844280c160002098c8174c07ac05d3077b0174c2e6405d308550174c31f405d307870174c1e1405d3032f0174c0cb405d30c1f0174c0b9405d305e50174c2b4c05d3054b0174c17ac05d305e90174c1e6405d302d90174c0aa405d30c810174c320c05d3080b0174c198c05d3078d0174c1dac05d305cf0174c15f405d305fb0174c1d9c05d301110174c00dc05d307630174c0c1405d3070b0174c1b0c05d30a430174c096c05d30acf0174c195405d30a990174c004405d300f70174c013405d300f50174c038c05d300df0174c168405d305b30174c1b5c05d306c50174c1b7405d307470174c1b5405d3030f0174c0acc05d302e90186c261407d9) (ReplayFast.packedGroup 3 0x2e981f280ba6095602e9855e80ba60e6e02e9817480cde03fa033780bc80cde0db6033785cb80cde0ede0337832a80cde16160337827c80cde0e420337816280cde0d760337812d80cde032e0337865b80cde12aa0337816f822020177032f005dc0cb401770117005dc04540177085d005dc1e140177015f005dc019c0177077b005dc2e6401770787005dc307c01770657005dc0ba401770739005dc23f4017702c3005dc0a9c01770283005dc1fdc01770acb005dc28fc0177032b005dc02ec066f06e7019bc1ba4066f03af019bc198c066f0179019bc03bc066f019d019bc3324066f09e5019bc0624066f079d03d4402ee058600bb8153802ee0fee00bb851f802ee065600bb856f802ee0cae))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x30f019bc0624066f014f019bc271c066f0987019bc2634066f07db019bc008c066f0b13019bc0b7c066f034d019bc0d1c066f033d019bc0c8c066f09d9019bc24bc066f0af3019bc1b6c066f0947019bc0a1c141902e9819680ba6065e02e9808a80ba60e1e02e983c280ba602be02e9803380ba60ef602e985cc80ba6183e02e9817280ba60bba) (ReplayFast.packedGroup 1 0x19bc05e4066f0663019bc057c066f0067019bc0c9c066f00f7019bc0674066f01df019bc3134066f09dd019bc1c84066f09e5019bc231c066f))))
def a2 : List (Nat × Nat) := [(93,0xe283f81f80f907903c41800ad05101f80c204d02080c0032011), (108,0x7f03f01f20f2078830014404c02080c0058011), (152,0x1550282080030817809e04902280c0040011), (274,0x7f03f01f20f2078830014406002080c0058011), (372,0xe283f81f80f907883201800ad05101f80c204d02080c0030011), (386,0xaa8110027813408a0300100064022004), (390,0x5f82aa04401e20e806c033c1920b805682100a004f02280c0040011), (411,0xa083f81f20e8068033c19208003f01f40c2054027813409004502080c0030011)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x34583ab80d1617de0345819280d160a3e0345816c8252a044b01f90112c1e04044b0b090112c1a7c044b069d0112c0c8c044b01cd0112c2164044b04c30112c2ae4044b02d90112c1d94044b07690112c1db4044b07710112c2154044b01eb0112c2304044b07570112c1c5c044b031f0112c1304044b02a90112c1fd4044b09250112c0c74044b073f0112c0b04044b0a6f0112c1e94044b0b250112c1a4c107501eb83bf807ae0dae01eb83be807ae064a01eb80e1807ae0e5601eb84a5807ae057e07a48060c236c018300b30060c02e401830c1f0060c30dc018303450060c030403d7050d00f5c134c03d70c83028340306068a00c1860f8030611b600c1861b803060f0200c1832c803060efe00c1836b803060efa00c183278030610b200c18445803060f0600c1805980306007a00c1805c80306060200c180fc803060fe200c1807d8030601f200c180ef8030603ea00c1863380306161200c18326803060d3200c18191803060d3a00c1834f803060f1200c183bb8030606be00c181b48030603d600c181a6803060182022480f5c0b6403d7077f00f5c1b5c03d7078100f5c1df403d7092300f5c2be403d70b9500f5c0c9403d7026300f5c0b1c03d708c100f5c0c7c03d70c3100f5c1fd403d702a90267403060f0600c183c0803060efe00c183be8030603d600c181b28030601820385818f8230206d304d101b4c141406d30725063240d960efe0365836b80d960f06036583c080d960efa0365816c80d96185a0365861c80d96061e0365849180d9615f2036585ca80d9604c60365816380d961862036583fa80d96055204ce81afc1e0c06bf06dd01afc1dfc06bf06d701afc222c06bf06c101afc0d3c06bf06d501afc1adc07fd0345860f80d1611b60345861b80d160f06034583bf80d1601660345805c80d1606020345817280d16140e034581a280d7e09a6035f863580d7e0482035f813d80d7e069e035f81ab80d7e112e035f861880d7e1082035f835580d7e16b6035f835681cca06af02c905c54093e18d6024f86198093e112e024f8127828f2069f0c6b01a7c1e0c069f06dd01a7c1dfc069f06d701a7c222c069f06c101a7c1a94069f0c3301a7c1c2c0da9034d8158831e2068f027b01a3c0b8c068f003501a3c00bc068f003101a3c24e4068f0b1f01a3c20bc068f023901a3c0984068f072304b540d1601720345860f80d1611b60345861b80d16159e034583b180d160ece034583b580d160ede034583c080d160cb2034583bf80d160dae034583be80d160c9e0345842c80d161116034583c180d16007a034580fc80d16039a034583f880d1601f60345807c80d1603be034580fa80d1618ce0345858480d1616ea034583ab80d160c9a0345819180d160d3a0345834f80d160f120345819280d1603860345806080d160eee0345817480d1615f20345811280d16184a034584f5830b2044b01cd0112c1b74044b06d70112c0894185d02e9840580ba60f5a02e985f680ba611fe08168112c1b04044b06d50112c1ad4184501eb84f5807ae185a04f4806cc1e0401b30659006cc1dfc01b306d7006cc236c01b30859006cc1e0c01b3077d006cc036403d701fb00f5c1fc403d701df00f5c07d403d7018900f5c0b1403d70c3700f5c147403d70bef00f5c08c403d7085f00f5c0b3c03d7075300f5c1af40e49018983c0806260efa0189828080626159e018980e6806261566018983b18062611de018983b38062618a2018983cc81daa01b30ad5006cc1db401b30769006cc1d9401b3077f006cc03640313054500c4c2ae40313051d00c4c0b64031302c505eb403660f0200d9832c803660efe00d9836b8036611b600d9842c803660f0600d983be80366186e00d982808036609fa00d982668036603f200d980e68036605b200d9863580366190600d981208036604f600d983f88036609f600d980fa803660eae00d98192803660e5600d9861980366112e00d9836080366186200d98420803660d5600d9835681c4201770c7d005dc0cb40177032f005dc1e14017701eb005dc1dec01770b99005dc215401770771005dc1db401770769005dc1d9401770225005dc019c0177015f005dc03640177070f005dc045401770117005dc02ec03130ad100c4c155c0313036900c4c125c0313036b00c4c1ee40313054300c4c1d8c0313066300c4c07f40313017900c4c1ebc031308fd00c4c1d9c0313075d00c4c1dac0313079700c4c1dbc0313082d00c4c2c2c031303d500c4c1c8403130b1700c4c03bc031301e300c4c190c162500bb8197802ee065a00bb808b802ee022a00bb842e802ee0e1e00bb83c2802ee02be00bb8033802ee0f0e00bb805d8062605d20189839c8062611fa0189816180626054e018983fb80626147e018981958062603120345825b80d16075a034583ad80d16075e034582fb80d1607ee034583c580d160db60345815a80d160eea034583cf80d161016034583b780d160ed6034583b380d160ec6034583af80d160f5e034583ae80d160f2e0345841680d16061a0345858280d1601ee0345803e80d16060e0345819b80d160a260345832a80d1601de0345832280d160cb20345833080d160b6e0345821f80d16067a0345849780d1605be034580ff80d16134e034583ac80d1605ee0345803580d1611a20588819ec0a24067b0295019ec0a64067b08a3038840cde0402096e80c4c0b0c031302a700c4c28fc0313032b00c4c019c0313066300c4c0cdc031300ef00c4c0c0c0313064300c4c193c0313065500c4c0624067b0345019ec0cf4068f033f01a3c1cbc068f020104b740d16105a034480c4c05e40313015f00c4c0c9c0313019700c4c076403130c4d00c4c1c84031309e500c4c231c0313081900c4c0624068f09c701a3c0c74068f07db01a3c1fd4068f025b01ab40d160cc6034580af80d1600ce0345817280d161102034584c380d1605be0345801180d161626034584b780d1603c60345826e80d1613ba0ba2819ec2ef4067b0bc5019ec080412dd) (ReplayFast.packedGroup 3 0x55101a2c1314068b052101a2c0b64068b02c505eb4089601760225817280896183e022581808089601720225801e8089601660225806c808960182022583c0808960cb2022583be808960c9e0225846d8089610b2022583c1808960efe022580fc80896039a022583f88089601f2022580828089603be022580fa80896161202258326808960d3202258191808960f12022583bb80896044a0345816280d16068a036581b280da60a3e036982a680da604620369842f80da6059e036983a980da60d7a072481b2c0b1406cb06d701b2c0b6406cb034d01b2c2f5c06cb092301b2c146c06cb0add01b2c0c3c06cb02b301b2c1ee406cb0c3905a040d16058a034583bf80d160dae034583c180d16140e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x22585848089615660225857b808960e42022584f28089606460225834e80896034e022580c7808960316022585908089606be02258556808960ee2022583d3808961672022583b68089610fa022583b48089618ca07ba8060c0b9401830c1f0060c02ec018303010060c02e40183003d0060c02cc018300d90060c1dfc018300c10112c0894068b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x22580ef80896033a022580b18089603f6022583c0808960cb2022583bf808960dae0225846d8089610b2022583be8089601660225801e8089602f20225863380896161e) (ReplayFast.packedGroup 0 0x896017202258567808960ec6022583b3808960ed6022583b78089603ea))))))
def a3 : List (Nat × Nat) := [(93,0x3f81f80f907903c41800a202080c0058011), (96,0x1c407f03f01f20f2078830014407f0300104058011), (108,0x1c407e03e41e40f106603001600a204801fc09804101700b0050020), (196,0x1c40bf05f01f80cc05402000fe06102600f8078028), (245,0xe5c7030e204001f20f407881fc0ee064), (274,0xe205041f80f907903c415a0a805101fc0fa0610268104062011), (295,0x3880f207883a01c80e105802bc15a0a2), (372,0xeac6af0bf03f81c008003f81f40cc064030015009e03e), (411,0x1e20c905c02b4152099), (414,0x19e0c906382ec15a0a204e824810804f), (419,0xba055407082ec16e0b005782a814409202780dc02200f), (422,0x3e41e20e106482e01600a2), (423,0xe203e41e40f105782b4144085), (427,0xf107282ec15e0ad)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ff0064c1de4019305010064c14440193048b0064c0d54019304d30064c2e640193078d0064c1c3c0193085d0064c0454019301170064c0b3c019308550064c306c019304f70064c1dc4019307390064c23f40193035f0064c1db40193079f0064c1c94019306fb0064c2e34019307690064c1e54019304db0064c1d94019301390064c193c019300e50064c1edc019307af0064c1d74019307970064c20b4019301550064c1fc4019306390064c1964019304e50064c2284019307530064c09fc019302f70064c08f401930b1f0064c1d64019300430064c2dfc019300cf00644055602b2015580ce8055602aa0369839080da6136a036980b780da60cea0aac80ffc02e403ff072f00ffc1e1403ff0c1f00ffc0c0403ff003d00ffc02cc03ff00d900ffc057c03ff01fb00ffc1e1c03ff032f00ffc198c03ff01ff01b4c1c3c06d3085d01b4c05e406d30b0f01b4c067406d301e301b4c1fc406d308c701b4c0da4078f02cf01e3c0e14078f03c701fcc23f407f302a701fcc0d7c07f3072501fcc1fd407f30b8d01fcc0c7407f304d701fcc206407f308a101fcc190c07f30307007840f1e0e5e03c7851a80f1e068a04de81c2c198c070b00e101c2c2c24070b0643007840da6159e0369843680da60f760369839c80da6054e036983b480da60fee036983fa80da60eda036981af80da6063a036983b880da6062e036984a180da610aa036980e482d4203ff066300ffc02e403ff0acf00ffc1d8c03ff076700ffc1dac03ff072f00ffc1e1403ff0c1f00ffc0c0403ff003d00ffc02cc03ff00d900ffc063403ff015f00ffc07ec03ff078700ffc0cbc03ff032d00ffc13fc03ff04cd00ffc1e6403ff078900ffc0b3c03ff085500ffc07fc06d307f101b4c136406d3034501b4c138406d300e101b4c2fac06d300f101b4c190c06d30bf101b4c2c9406d3036501b4c07dc06d30be901b4c13cc06d30b8d01af40d960cc6036580c680d9603f60365811280d96148a036585b980d960cee036580f1826d2068b06dd01a2c0904068b027b01a2c25d4068b0725042040896031a022580fd8089601c2022585818089611fe022580dc8205a03ff00b900ffc02cc03ff04cd00ffc0b3c03ff0acf00ffc1d8c03ff076700ffc1dac03ff079900ffc1cbc03ff018d00ffc057c03ff01fb00ffc0cbc03ff032d00ffc00f403ff030100ffc067403ff01f500ffc291c03ff072100ffc26d403ff040300ffc0c4403ff067100ffc05c403ff030f00ffc1b8403ff0be900ffc2ba403ff0b2500ffc13cc03ff016500ffc19dc03ff08fd00ffc0a9c03ff028300ffc0d7c03ff03bf00ffc291403ff06eb00ffc276403ff06b300ffc138403ff021b00ffc07fc044b09650112c080c0e2100d983c3803660f0a00d9819780366065a00d9806c808960e1e0225842e80896022a0225811280d16058a0345836c80d160d760345865b80d16192e0345848980d1605b2034581a280d960b060365842580d96059e0365811a80d7a068b078701a2c0d94068b02c501a2c0cbc068b06d901a2c32dc068b0c9701a2c0cac068b078501a2c198c068b034503f840d96058a0365819780d960db20365865b80d96192e0365816c80d960d760365848980d9606ca0369816780da610be0369811a80da606be059481b2c0b1406cb032f01b2c1b6406cb0cb701b2c325c06cb02d901b2c21d406cb055d01b2c1ce406cb0a1301b2c1fdc06bd0345816280d16065e0345836c80d16196e0345864b80d1605b20345835d80d1612260345819680d1603be034580fa80d16068a0365816780d9610be0365811a80d96031e036581af80d96157a036582e980d960b2a036582d480d960ede036583c480d9601ca0c8481afc1ce406bf02a701afc1bf406bf02c703fa40d16058a0345819780d160db20345865b80d16192e0345816c80d1606560345835d80d1612260345843a80d16157e0345839c80d16054e034583b380d160fee034583fa80d160ed60345816380d160ede0345840e80d160dfa0345840580d1617da034582ae80d16062e034583d680d1601ca0b908112c1e1c044b07850112c0cbc044b032d0112c2b3c044b0c8d0112c1d8c044b0ac90112c324c044b04f50112c142c044b050d0112c1d9c044b02cf0112c1ce4044b02a70112c0a0c044b07890112c198c044b01f90112c1dac044b07f50112c1e6c044b076f0112c0b1c044b07710112c202c044b0bed0112c1bf4044b076d0112c1eb4044b03170112c2e34044b07690112c2024044b0b510112c1ef4044b01c90112c0394044b07f10112c07d4133100d985698036601b202258162808960db20225835d80896196e0225848980896192e0225816c808960bc2022582bb808960f120225811880896046a022582cd8089601ca022580c7808960656022582f1808960b5e02258331808960fe2022580ef8089603ea0c8480c7c22bc031f0357037e4036609fa00d9864181332018300bb0060c02cc0183003d0060c02e4018303010060c307c018302e50060c1df40183077f0060c1e04018307830060c2164018308db0060c1b5c018306590060c0364018300c100c7c07ec031f016300c7c1fc4031f019d00c7c077c031f01f500c7c0894031f018b00c7c1314031f052100c7c0b14031f0bef00c7c08c4031f02cf00c7c217c031f075300c7c1af40e49018b85688062e0ec6018b83b38062e0ed6018b83b78062e02f2018b85878062e1612018b85598062e15ee018b83908062e13ca018b84638062e0d3a018b80d38062e031e018b80c580d161642034583c480d16155a034583b880d160f4e0345840b80d160eda034580e180d160ed20345846080d160eca034583dd80d16063e034583dc80d1615720345811880d16163e0345810281d4a044b08db0112c1e0c044b077f0112c02cc044b00b90112c0c04044b02e50112c30dc044b022501a2c134c068b0c6b01a2c0904068b027b01a2c0d3c068b035701a2c225c068b0c3101a2c2104068b06ab01a2c2d6c068b072501a2c1ab40e65) (ReplayFast.packedGroup 3 0xcf80b88033e019e0155816780556046a015580c78055606be0155806b805561586015582d3805560ed6015585f481e6201af0663006bc063401af01fb006bc0cb401af00e1006bc2c0c01af0a45006bc2dcc01af00d700aac2dd402ab08ff00aac06e402ab067700aac186c02ab062903f54033e157e00cf81ba8033e0af200cf82098033e0ece00cf83888033e0f1200cf83708033e0ed600cf81018033e0f3200cf84158033e10aa00cf85928033e048a00cf81b281582019307850064c307c019303010064c02e40193003d0064c02cc019300d90064c06340193015f0064c07ec019307870064c0cbc0193032d0064c1cbc01930acf0064c1d8c019307670064c1dac0193076f0064c202c0193))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x76700aac1e2402ab033700aac1dac02ab078f00aac1e6402ab011100aac215402ab0be900aac07dc044900cf836c8033e060200cf81628033e0d7600cf851c8033e122600cf81978033e196e00cf80c68033e02be00cf80fd8033e065a00cf80598033e007a00cf80838033e033a00cf80ef8033e03ea00cf85238033e0e4200cf84da8033e0ce2) (ReplayFast.packedGroup 1 0x2ab015f00aac07ec02ab003d00aac063402ab0beb00aac2b5402ab00b300aac2afc02ab057900aac0f2c02ab))))
def a4 : List (Nat × Nat) := [(96,0xe203f81f80f907903c41800a203f8104058011), (100,0x38a0fe07e03e41e40f106002b41500a203f8104062011), (103,0xe285041fc0fc07c83c81e20cf06602b41520a203f81f40c204f0260104062011), (107,0x7142fc17c09d03f81f807f03e81840b405902a013c08203b), (108,0x1c507f03f01f20f207883301800b005682880fe06002080b8050020), (170,0x7f03c81e20cc06282e015c0ad05481fc0fa061027813008a04101d80c4030011), (197,0x2fc17c0b003f81f80f205d82dc1600ac051024810007f03e81840a004d01f00f007603701700b0050020), (199,0xf207883981760b005782b41480a2), (274,0x1d58e0617e07f01fc0fa064030813c08203b), (418,0x1dc0cf06282ec16e0b005782b4144092), (431,0x7141f20f207883b81cc0cf06482c015a0a2), (450,0x5f02800fc06002000fe07d0268104076020)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f78118807de165e01f7814981d4a039f070f00e7c1e14039f015f00e7c07ec039f078700e7c1484039f051b00e7c198c039f017900e7c2c3c039f073900e7c0a9c039f019900e7c0674039f01e300e7c1fdc039f07f500e7c1fc4039f038500e7c0c74039f091100e7c1454039f051700e7c2064039f070300e7c1c1c039f06c500e7c190c039f064d00e7c03c4039f0b0700e7c0c1c039f040b00e7c1b7c04e9013d860f804f60176013d8180804f60172013d801e804f60166013d8060804f60192013d8067804f60f0a013d80af804f601b2013d80c6804f603f6013d8568804f60ec6013d83b3804f60ed6013d83c3804f6065e013d8196804f606c2013d83cc804f60a92013d82a3804f60a3a013d8331804f60f12013d8167804f6027a01cf829f8073e0e7201cf847e8073e054e01cf83928073e113a01cf83fa8073e165e01cf81838073e063a01cf84888073e0a4e01cf84228073e0c9e01cf83f88073e05ee01cf80828073e033a01cf80ef8073e0e4201cf84da8073e14f201cf80b88073e164a01cf80e28073e0cf200c2809ec0b3c027b0663009ec2b44027b0763009ec1d9c027b076b009ec1e64027b0855009ec07ec027b010f009ec0444027b0be9009ec0674027b01f7009ec1fc4027b0225009ec149c027b0531009ec08c4027b0b2f009ec0a4c0ea500d980fd803660f0e00d983c2803660e5e00d9825f8036610de00d9826280366097200d98587803660e7200d9847e80366054e00d9833180366059e00d980ce803660e4a00d983fa803660fe200d9848880366097600d9838380366108a00d9811f82102019f0ad10067c1d8c019f07670067c1dac019f076f0067c202c019f07870067c1e14019f032f0067c0cb4019f00cf006cc0b1401b306d9006cc0364027b070f009ec2174027b0115009ec04f4039f02cf00e7c0554039f036300e7c21dc039f054f00e7c1eb4039f073900e7c23f4039f02a700e7c1e24039f080900e7c1c94039f089d00e7c2cbc039f030700e7c14a4039f055100e7c198c039f01f900e7c3044039f01f503f84055605b20155815482492027b051f009ec0d340a3500d982a2803660a3a00d9816c80366055200d9816782492019f04c30067c21bc019f04b90067c0b64019f02a90067c0b0c019f02cf0492403260f0e00c983c280326065e00c9819680326016600c9801e80326017200c9818080326183e00c9806c8032603f600c980c680326019200cf81628033e0db200cf835d8033e196e00cf84aa8033e122600cf851c8033e019e013d80aa804f60e1e013d808a804f6022e013d809e8073e039e02018100808f6059e023d811a808f6031e023d81af816aa040307790100c2e64040308550100c1dc40403076d0100c1da4040302df0100c1aec0403015f0100c2afc0403049d0100c0ddc040303790100c1eec040305630100c05bc040307670100c1c440403075f0100c1b740403076b0100c0914040307af0100c1dbc0403082b0100c1d7404030cbf0100c0b84040307970100c065c0403082d04cf4073e058a01cf836c8073e0d7601cf84898073e12aa01cf83c38073e0cb201cf80708073e0fe201cf80788073e0cae01cf80b78073e059e01cf842f8073e046a01cf81af8165a02df057100b7c0804079d013d8197804f6065a013d808b804f6022a013d842e804f60e1e013d83bc804f6058a013d8180804f60db2013d835d804f612aa013d816f804f61226013d865b804f6031a013d80af804f603f6013d8059804f6007a013d807b804f6033a013d80fa804f60e42013d84da804f602de013d809e8073e133e01cf80a88073e005e01cf80188073e039e023d811e80a36059e028d811a80a36031e028d81af816aa047b049d011ec0ddc047b0587011ec15c4047b0379011ec1f74047b0201011ec0594186901cf81878073e065e01cf80708073e16ea01cf84cc8073e133601cf80e7808f6064a023d833b808f61662023d85b7808f6128e023d818b808f60e16023d83fb808f606be06e280aac1de402ab0b9900aac215402ab030100aac0b1402ab06d900aac1aec02ab091300aac0cbc02ab0cb700aac07ec02ab078700aac1e1402ab032d00aac02cc02ab003d00aac2b4c02ab039f00aac12c402ab05e700aac0e8402ab057b00aac1e6402ab080b00aac1e3402ab02cf00aac217c02ab023500aac1dac02ab059f00aac063c02ab035f00aac1d9c02ab05b100aac173402ab076300aac196402ab010f00aac044402ab011300aac1d7c02ab07f100aac306c02ab07af00aac056402ab019d00aac307402ab075d00aac1e5c105900cf80648033e0db200cf81808033e058a00cf835d8033e147200cf84898033e12aa00cf81978033e196e00cf83c28033e183e00cf805c8033e007a00cf80598033e01b200cf80af8033e03f600cf83c38033e0cc600cf8067805560e1e015580bc80556161e015580ce8055603c6015583f880556070a015580ff8055602aa023d842f808f6046a023d80c78162a03ff032f00ffc1ce403ff02a700ffc0a3403ff07f700ffc1fd403ff035f00ffc0c7403ff070100ffc206403ff032304a3405560d76015582ac805560abe015581b8805560dba01558457805560e220155840e80556048a015581648242a019f06630067c0324019f06d90067c0c04019f02c50067c1aec019f0a390067c244c019f032f0067c32dc019f0c1f0067c02e4019f003d0067c02cc019f00d90067c07ec019f07870067c1e14019f032d0067c033c02ab07f100aac055403ff01ff011ec217c047b0235011ec063c0b1901ff835d807fe06ea01ff82ad807fe0ac201ff8388807fe0dba01ff8122807fe115e01ff8485807fe0592081c80aac198c02ab003d00aac07ec02ab07f100aac0c0402ab06bb00aac255402ab018d00aac057c02ab00e100aac2fac02ab00f100aac195c02ab015500ffc217c03ff0ac100ffc167403ff088d00ffc1d9c03ff078900ffc164c03ff076b00ffc044403ff079900ffc215403ff0be900ffc07dc0449) (ReplayFast.packedGroup 3 0x13d809e8073e0e1e01cf842e8073e039e01f38167807ce03ee01f383bc807ce06ce01f382aa807ce0a8201f383c6807ce0e7201f3847e807ce054e01f382fd807ce183601f383cf807ce0e4a01f3844e807ce0fea01f38597807ce060e01f3839f807ce122201f38295807ce0f4201f38422807ce0c9e01f380e1807ce05ee01f384cd807ce03ea01f380f9808060fe20201831c8031a03ef078700fbc0b3c03ef070f00fbc07ec03ef078500fbc198c03ef017900fbc2c3c03ef019d00fbc078c03ef07f100fbc0e1403ef01f70100c1ce4040308fd0100c0a9c040307f50100c2cbc0403031d0100c0d64040308190100c1c940403089d0100c190c040303070078407de059e01f78292807de0a5e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc830064c211c0193034f0064c0904019303570064c225c01930c310064c2104019302390064c2d6c019306ad039940306017600c1805980306007a00c1805c80306060200c1860f80306018200c983c2803260f0e00c980648033e15a200cf83b18033e0ece00cf83b58033e0ede00cf84058033e019e00d980fd8036602be00d980c68036601b2) (ReplayFast.packedGroup 0 0x64c1dfc019307830064c236c01930c370064c143c019304d50064c31ac0193))))
def a5 : List (Nat × Nat) := [(96,0x3f81f80f907903c41800a203f8104058011), (100,0x7101fc0f907903c41980b0056828812007e030010405c028), (170,0x3e41e20ee074038419e0b0), (183,0x7e02b815208903e012005c018), (255,0x38a17c07c83c81e20e806783241700b0056829c14408904001f40b803c)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc6e8122c0fcc048b043b0122c11ec048b06df0122c1acc048b02130122c2bcc048b02090122c259c048b07130122c1bc417c5023f8008808fe0ef2023f85cc808fe0efe023f83c1808fe04f6023f83be808fe05ca023f8100808fe0632023f85ca808fe1352023f818d808fe0496023f803e808fe133a023f8171808fe107e023f817b808fe047a023f83af808fe0ec6023f83b3808fe0ed6023f83b7808fe173a023f83c680892047b06d7011ec316c047b0b1f011ec0acc18dd022584058089616520225860d808960242022580e1829720403077f0100c1b5c040307830100c07fc040303b10100c1b7c04030c490100c248c040309450100c1b4c0403070d0100c0b4c04030aef0375407fe05660bde80fbc009403ef062b00fbc06c403ef0b2d00fbc028c134901f383bf807ce03e601f781f9807de087601f7823d807de056a0af280f9c0b0c03e7077f00f9c1b5c03e702b100f9c2f7c03e70c7501dc4078e188e05d480e7c02dc039f062b00e7c0094039f00c900e7c1de4039f077f00e7c1e0c039f02fd00e7c0b94039f094d00e7c09ec039f025500e7c1df4039f064f00e7c236c039f085900e7c207c039f078100e7c197c039f00f700e7c03fc039f010100e7c0414039f01f500e7c2314039f08b100e7c2694039f02fb00e7c189c039f008b00e7c0354039f031d00e7c06c4039f00dd00e7c0364039f032b00e7c04f4039f02c300e7c1cc4039f02ab00e7c17b4039f03a700e7c17cc039f078d00e7c2b94039f01b900e7c070c039f007100e7c1c64039f00cb00e7c29ac039f08b900e7c280c039f019500e7c0644039f000300e7c1f2412e1013d83bc804f61732013d842a804f60ee2013d855e804f60f1e013d81cd804f60bb2013d83b7804f60ece013d8594804f60ec6013d8038804f60ebe013d85fa804f60f5e013d83ae81e5a01b30779006cc0c8401b30327006cc0364027b02c3009ec03c4027b05ed009ec0b64027b02ab0398403c616ea00f183ab803c60f1a00f1805f803c6038600f1842b803c6117200f1855582caa01bb0161006ec004401bb0a67006ec267401bb02f7006ec0b8c107d00d983bc803660ba200d9855e803660bb200d983ab803660ede00d980e182ca20193077d0064c193c019308590064c197c019301f90064c06cc019300f30064c0404134900bb83bf802ee0f0600bb813d802ee0efa00bb8327802ee11b600bb842c802ee0f0200bb801e802ee0cbe00bb805b802ee183e00bb805d803260ef200c982f180326073e00c9825880326173200c9842a803260f3200c983b5803260ece00c983b1803260ebe00c983d7803260eba00c983cb80326018200c985d9803d20183077f0060c1b5c018308db0060c1e0c018300650060c0184018303eb0060c11d4018302b30637402ee0c5600bb83be802ee0c9e00bb842c802ee0f0200bb83bf802ee0cbe00bb805b802ee064200bb80fc802ee01e600bb807f802ee020200bb80ef802ee03ea00bb845e802ee117600bb8613802ee103600bb816c802ee017200bb84d8802ee140600bb8533802ee063200bb8059802ee056200bb8155802ee184a00bb85be802ee05e600bb85ef80f9a017301cd005cc1894017300bf005cc230401730757005cc177c017307e704e8402ce0b9600b3825382a3a007b0c1f001ec0b94007b00bb001ec0c04007b00b9001ec00f4016700b30060c03040193077b0064c2e64019300c9006cc152c01b30ad1006cc155c01b3036b006cc131c01b30523006cc1d8c01b30663006cc0b1401b306d9006cc1d9c01b3076b006cc1dbc01b300cf006cc0cb401b3032f006cc1e1401b30787006cc1c3c01b30115006cc056c01b302cf006cc150c01b30155006cc1ce401b308fd006cc0a9c01b30553006cc1c9401b30b2f006cc07f401b30179006cc2c2c01b30b57006cc14b401b30721006cc0c1c01b3064f006cc067401e100cf83bf8033e0f0600cf842f8033e116e00cf813d8033e17de00cf835e8033e112e00cf839282d5a019300c10064c1dec01930b990064c02ec019300b30064c00f4019300b90064c0c0401930c1f0064c0b94019300c90067c033c01b3032d006cc0cbc01b30785006cc1e1c01b3015f006cc036401bb02c5006ec1b6401bb06bb006ec32dc01bb0c97006ec244c01bb032b006ec0374027b085f009ec0b3c027b0235009ec0d7c027b0737009ec1c94027b07f9009ec0c1c027b013d00e7c1c3c039f011500e7c1774039f059900e7c2af4039f066300e7c05e4039f064f00e7c1dbc039f00f100e7c2c2c039f019d0390404f602be013d83bd804f61732013d8569804f60bd6013d82d0804f60b9e013d8331804f60c9e013d8087804f601e2013d8585804f6033a013d8390804f6164e013d80b882ab201bb032f006ec1b6401bb02c5006ec32dc01bb0c97006ec0cac01bb06bb006ec244c01bb0955006ec0cb401bb077b006ec2e6401bb0855006ec1dc401bb057d006ec162401bb0abf006ec1c3c01bb0115006ec198c01bb0179006ec1d9c01bb078f006ec1dac01bb0337006ec07fc01bb076f006ec0f4401bb01e3006ec2c2c197d00d983c3803660f0a00d9819780366065a00d983bd80366173200d9842a803660ee200d98289803660e5e00d98567803660a0600d9826a803660cc600d980fe8036602f200d983b1803660e1e00d9808a80366059e00d983b3803660f1e00d983b58036611fa00d981af803660ede00d9839280366171a00d985858036609ba00d98390803660c9e00d980ce8036601e200d981838036601ba00d984508139a019f077f0067c1e0c019f08db0067c30dc019f04d50067c31ac019f034f0067c0904019f027b0067c0d5c019f08970067c30c4019f08410067c08e4019f0b5b0067c1c94019f06ad039940326019200cf81978033e0f0e00cf806780366058a00d9836c803660d7600d9865b80366122600d9864b8036605b200d982f2803660b0a00d9838780366059e00d9811a8036606be05d68067c140c019f050f0067c1c3c1919) (ReplayFast.packedGroup 3 0x28d832f80a3603f2028d806480a3601e6028d832580a3603be0b08811fc2b3c047f0763011fc1d9c047f076b011fc1df4047f064f011fc2164047f0781011fc197c047f0501011fc13fc047f04fb011fc1e64047f01f9011fc0734047f0789011fc2154047f00f3011fc2dc4047f01f5011fc070c0ead01cf83bf8073e0f0601cf801e8073e05fa01cf81728073e129a01cf813d8073e04aa01cf836b8073e0efa01cf83278073e11b601cf842c8073e0cbe01cf805b8073e0c5601cf805d8073e004a01cf80648073e039e023f85c7808fe01e6023f8179808fe00ca023f8031808fe00c2023f8195808fe03e6023f80f1808fe02c2023f80fb808fe048a023f811f80a3607de028d823c80a360566))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x48b01b0c0d5406c3050701b0c2e6406c3015b01b0c215406c3077101b0c1db406c3076901b0c1d9406c307b701b0c1ebc06c3075d01b0c1e5c06c3035901b0c20d406c3000701b0c03d406c300f704c34001e006a000785188001e000e023c81acc236c06b3078301acc1dfc06b3006501acc01840479028d83be80a360c9e028d842c80a360f02) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x77d00e7c193c039f08db00e7c2164039f078300e7c1dfc039f003d00e7c197c039f00b700e7c307c039f01cf01b0c08fc06c3002501b0c0a3406c3077901b0c143406c3) (ReplayFast.packedGroup 0 0x39f))))))
def a6 : List (Nat × Nat) := [(3,0x1740aa80fc07c83c81c20bb05b828812407c027804401e009), (30,0x1fc0fc07c83c81e20c00510104058011), (89,0x33019006a0330190098048), (92,0x2fc0fe067033016e08003f81f40e006a033019009803e01d80dc05c027), (93,0x3880fe07e03e41e40f1067030015e0a805101fc0c004c02080b8052011), (96,0xe203f01f20f2070833014407c0260104042011), (100,0x3880c003f81f409a04101800b404800c), (103,0x3880f207883a01700af0548288124090), (108,0x5f82500fc07c83c81e20ec06702dc15e0a804001fc0f807a03501900c004801f00e006e030014808802200a), (110,0x25011007702f815e0aa0268124070030014809002200c), (120,0x1da82fc12807902dc15008003f81e80f0070035019009e04801f00e006e030014808802200a), (158,0x2500fc06402a014409203e01a80c804801c00dc060029012008802200a), (231,0xe203f81f80f907903c419c0c005882a014407f030010405c011), (241,0x1f80f906402dc0f80600240078038018), (249,0x38810007e03e41e40f1064828012407c0300078038018), (251,0x65026812407803801800b4052011), (255,0x7102000f90740384140099), (256,0x7102000fc07c83c81d00e1051028012409003e0078038018), (274,0x76a3a01abc25207f03901a80d0064027812406e026), (286,0x2e803f01f20f207082ec16e0a204901f003c018), (287,0x1c407e03c819c0cc06002a00fe04c02080c005a028), (290,0x1f80f9079038017c0bb05b828012407c0300078038018), (326,0x3880fc06001fc0fa04d02080c005a00c), (428,0x17403880fc07c83c81c20a203e0104042011)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x13780ef804de03ea01378092804de004a013780b1804de104e01378500804de130e0137862e804de0ef201378303804de05c6013785cc804de10aa013783b8804de0eda013783b4804de0eca0137809b8059e159e016782888059e0916016781aa8059e0f6e016783b18059e18be016783d78059e0ece016782038059e0eba016783b58059e0f2e016783b78059e039e016783248059e0c5e0167847a8059e0892016781098059e175a0167862d8059e189e016784f38059e02ce0aac80e7c181c039f002500e7c1e0c039f078100e7c197c039f00b700e7c2314039f08b100e7c2694039f083700e7c022c039f00d500e7c06c4039f071f00e7c210c165101738567805ce0ec6017383b3805ce0ed6017383b7805ce0ef2017385cc805ce016e0173832f805ce0efa017384f7805ce03ea017380ce805ce02020173807d805ce03f601738033805ce0c9e0173842c805ce103e017383c1805ce0f02017383bf805ce031a0173801a805ce1462017384fd805ce136a01738224805ce0c5e0173859a805ce16ba0aac809bc0094026f062b009bc0024026f0011009bc2314026f08b1009bc2694026f02fb009bc189c026f008b009bc0354026f01b1009bc20fc026f02f7009bc26c4026f09c5009bc2334026f07d1009bc19bc0fc90125801e80496016e0125832f804960efa012584f78049603ea012580ef8049602020125807f8049601f20125807d8049603f601258033804960c9e0125846d8049610b20125840f804960f06012583c080496183e012585698049603120125831580496024a013783bc804de1732013785f9804de18b201378010804de13da0137806a804de01a601378477804de13120137859a804de02e60aac8092c307c024b003d0092c02dc024b065f0092c1df4024b09ef0092c07d4024b08590092c077c024b01fb0092c0624024b0ad30092c019c024b064f0092c0c84024b0125009bc281c026f0b37009bc1e24026f0b89009bc31ec026f0c57009bc008415fd012580fd80496007a0125805b804960cbe012583be8049613de012580fa8049603be0125860f8049610b2012580c4804960c56012586138049617fa01258080804960f020125845d80496117a012580ce804960efe0125819080496156a0125805c80496148e012585018315a0097077f0025c1e0c0097003d0025c0bf4009702e50025c25340097027b0025c09540097077d0025c193c009708db0025c21640097065f0025c02dc009701cf0025c012c024b005b0092c0094024b028d0092c1de4024b050d0092c122c024b03550092c2e64024b08550092c1dc4024b076d0092c1da4024b07650092c1edc024b07af0092c0d64024b075d0092c03d4024b07970092c03dc024b00fd0092c0404024b0125009bc13dc026f0161009bc2994026f0a01009bc002c026f000f009bc23d40479012581548049605b2012583bf804960dae012583c1804960f02012583be80496058601258158804960e620125849180496128a0125818e804960e16012584d280496126201258599804960c5e012580448049601a60125810280496106e0125846182c7a00b70acf002dc1d8c00b70767002dc1dac00b7077d002dc193c00b708db002dc216400b70781002dc00f400b7065f002dc02dc00b70c1f002dc2b5400b704fd002dc140400b70353002dc122400b704ff002dc1e6400b7076d002dc0b6400b702a9002dc0d8400b701f9002dc073400b70789002dc215400b70769002dc03d400b70b71002dc1d9400b700fb002dc03dc00b70105002dc077c00b701f5002dc210c00b701c3002dc1edc00b70c25002dc291400b707af002dc13cc00b7075d002dc1e5c00b7005b0092c005c024b00210092c0074024b08370092c010c024b00410092c1114024b0b4506504016e0626005b81758016e15aa005b83b68016e0ed2005b83b28016e0f6e005b85328016e05c6005b802d80496088a0125848d8049612d601258116804960456012581768049618a60125855383152009701cf0025c281c0097077f0025c1e0c0097003d0025c0bf4009702e50025c25340097027b0025c09540097077d0025c193c009708db0025c21640097081f0025c1e040097065f0025c02dc0097062b0025c0d8c009700250025c0a34009707790025c2e64009700dd0025c2e3c009700f30025c0bcc009700650025c018c009700610025c0cac009702450025c08f4009701f30025c08040097075f0025c078c009703190025c2e54009707630025c0584009700110025c07dc0097031b0025c1d9c009709a90025c1dac0097007d0025c028c009700d10025c04dc0097076f0025c2674009708c50025c2eac00970b9f0025c2e7400970b290025c070c009700710025c2bc4009700cb0025c27540097004b0092c1f1c024b09710092c0434024b012504e5403760ef200dd8012803760c5600dd807b8037601fe00dd80808037603ea00dd846280376116200dd84d28037605f600dd831380376011600dd806a80376063a00dd80d88037601ba0365809e80d9605860365815380d960e620365819580d9605b2036582f980d960f1a0365857280d9600e2036584e2826c206c7077f01b1c1e0c06c7027b01b1c1df406c7064f01b1c236c06c7085901b1c1e0406c7003d01b1c197c06c700b701b1c307c06c7036301b2c1de406cb05e301b2c0e7c06cb04b101b2c2e6406cb00c101b2c215406cb00f501b2c1e6406cb076b01b2c1d9c06cb076301b2c1d7c06cb0bb301b2c1ebc06cb075d03cb40d8e0c560363850380d8e0efa0363832780d8e10b2036383c180d8e0f02036383bf80d8e0cbe0363805b80d8e0642036380fc80d8e01e60363807f80d8e0202036380ef80d8e03ea0363845e80d8e11760363861380d8e10360363816c80d8e0552036381b080d8e184a0363805980d8e00220363853380d8e13520363831280d8e017e0363818c80d8e11820363839880d8e13a20363818e80d8e0fce0363834c827f206c302f301b0c019406c3006301b0c01841945) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xb98025802e6007a00b9860f802e6017200bb82bd802ee06c600ba805cc18ac0173077f005cc1b5c0173077d005cc193c01730859005cc1e040173065f005cc02dc01730321005cc07e4017300f3005cc03fc01730101005cc07d4017308bd005cc22ec01730c27005cc206c017302d9005cc0d34017300b3005cc004401730a67005cc26a4017300b9009bc0c64026f0c2100aa4012e0efa004b83278012e11b6004b842c8012e0f06004b83c08012e0efe004b801e8012e0cbe004b805b8012e05fa004b860f8012e0642004b81938012e05ca004b84a68012e04aa004b813d8012e009601378033804de03f6013784f7804de01f60137807b804de01f20137807f804de020201378082804de033a) (ReplayFast.packedGroup 2 0xb983bc802e6173200b9842a802e60ee200b983b6802e60ed200b983bf802e60dae00b982c1802e60afe00b983dd802e6069a00b983af802e60ae200b981ac802e600220834802dc1e0c00b7077f002dc00f400b700b7002dc307c00b70125002dc02e400b7023f002dc133400b7027b002d402e6024a))))
def a7 : List (Nat × Nat) := [(37,0x3880fe07e03e41e40f106002c41500a203f810405c011), (45,0x3880fe07e03e41e40f106002a014407f026010405c011), (92,0x1c407e03e41e40f106702c015c0a203e018008203001700a402200c), (110,0x2820fc07c83c81e20ee06782f81760af054028812407f03e018009a03e01e00ec07003701800b4052011), (185,0x5540e203f01800a803f81f00c205a028013c08202d014004401e009), (231,0xed46af2aa07102fc13609603f810007f039013408202d012004401e009), (432,0x1f20f2078838419e0cc0260104042011)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdd83be8037611c60866805cc0214017300b7005cc197c01730a69005cc0bf4017309ff005cc286401730a65005cc188c017304ff005cc00b40fd1004b83bf8012e0dae004b83be8012e0c9e004b846d8012e10b2004b84458012e0f06004b801e8012e0cbe004b805b8012e183e004b81728012e009600b98162802e6019e00b9855f802e60ece00b983b5802e60ede00b9805c80376004a00dd8146803760ef200dd81bb803760b0e00dd824e80376173200dd842a803760ee200dd83b6803760ed200dd83dd803760ebe00dd83d7803760eba00dd83cb80376000e00dd80338037603f600dd84f78037602c600dd807d8037601ee00dd808080376020a00dd80ce8037603ea00dd850080376130e00dd862e8037605be00dd83038037605c600dd80e78037618be00dd817a803760c5e00dd820a8037612b200dd85188037611ea00dd836f80376046e00dd81308037604ba00dd83d38037608b200dd83ac80376042600dd835b80376127600dd836a803760e1a071c8003c236c000f02e50003c1dfc000f06d70003c0b14000f00cf0003c0ddc000f049d0003c1de4000f0b990003c2154000f07710003c1db4000f07690003c1eec000f075f0003c1ebc000f075d0003c1e5c000f00250003c2afc000f07670003c1dac000f076f0003c202c000f077d0003c193c000f08590003c222c000f07830003c197c000f00b70003c1eb4000f02d90003c0d64000f00f50003c03dc000f00f90003c0404000f0007006ec1e9c01bb02a9006ec037401e309450078c248c01e302d30078c0b4401e3025f0078c1b3401e3070b0078c1c3401e306eb0078c1fdc01e306fd0078c227c01e302d70078c218c01e307070078c258401e306f5013c40376157e00dd83b3803760ed600dd83b780376101600dd83bc80376173200dd83d680376061e00dd81588037616d200dd82b880376001e0bd48003c0d64000f08db0003c1e0c000f077f0003c056c000f08350003c001c130d00b9855f802e60ece00b983b5802e60efe00b9836b802e60efa00b98327802e610b200b983c0802e60cbe00b982bd802e60af200b983cc802e603f200b980e6802e60f1200b9842a802e601e600b985b8802e6020a00b980ef802e603ea00b98421802e6038600b9805e802e6148a00b98460802e60eae00b9841d802e6063e00b982ba802e600b600b982bb802e615660b20802dc0b1400b702d9002dc0aa400b70863002dc2d8c00b7031d002dc19f400b708b3002dc1a7c1649004b83be8012e0c9e004b846d8012e10b2004b83c18012e0efe004b801e8012e0cbe004b805b8012e0096005b802d802e6004a00b98146802e60ef200b985cc802e610aa00b983b8802e60eda00b983b4802e60eca00b9805c80376159e00dd828880376091600dd81aa803760f6e00dd8269803760ec600dd83d78037604f600dd83b3803760eba00dd83b5803760f2e00dd83b780376101600dd806c803760f5a00dd80338037603f600dd84f78037602c600dd807d8037601ee00dd808080376020a00dd80ce8037603ea00dd850080376130e00dd862e803760c0e00dd817180376039e00dd862f8037602e600dd817a803760c5e00dd8203803760a0e00dd841b8037611ea00dd8167803760c2600dd822480376108200dd83a980376126200dd810980376049600dd811c8037604c200dd811d80376063a00dd849d80376172a00dd837e803760eb200dd838e803760e1600dd81428254a01b308db006cc0d5401b3048b006cc1de401b30b99006cc215401b30771006cc1db401b30769006cc1d9401b307b7006cc1ebc01b3075d006cc1e5c01b3077f006cc1b5c01b3077d006cc193c01b30859006cc1e0c01b3034d006cc0d6401b304f7006cc03d401b30161006cc03dc01b30a01006cc261c01b3000b006cc003c01b308f5011e402e6016e00b98012802e6051a00b983bc802e60efe00b9836b802e60efa00b98327802e611b600b9842c802e60f0600b983c0802e60cbe00b98190802e6064e00b98172802e60c5600b9805c8036600ce00d980fd8036613de00d980b180366017600d9807b8036601fe00d980808036603ea00d9850080366130e00d9843580366118a00d9845880366134a00d9830380366001200d981718036605f600d9831380366011600d9806a80366036200d9809e8036601e200d9806c8037604f600dd842080376127200dd844b80376059e00dd81318037616be0972806cc0ddc01b30587006cc1fa401b308bf006cc2714136100b98315802e6016e00b98012802e6051a00b983be802e60c9e00b9846d802e610b200b983c1802e60efe00b9832f802e605ca00b9806c802e604f600b9805c80376171e00dd80798037605e600dd80328037600c600dd803080376065600dd812280376040200dd80f980376063200dd816080376172a00dd862380376112e00dd81258037602c200dd800880376108200dd84d48037605c600dd803e826720173077f005cc1e0c017300b7005cc197c01730025005cc0a34017300d9005cc09ec0173062b005cc1df40173064f005cc236c01730859005cc1e04017300ff005cc0404017301f5005cc2314017308b1005cc269401730627005cc022c017300d5005cc0c74017301b1005cc02e401bb02cf006e403660ef200d985cc8036610aa00d983b8803660eda00d983b4803660efe00d9836b803660b0600d983dd80366069a00d983af803660ae200d981ac802ea0173077f005cc1b5c0173077d005cc193c017308db005cc1e0c017302e5005cc02e401b3027b006cc0364024b02f30092c0194024b00630092c0184024b02450092c0b64024b034d0092c0804024b013d0092c0c64024b001104d4403660efe00d9836b803660efa00d983278036611b600d9842c8036605ca00d9805d80366027a00d9806c804960586012581a68049606560125849a8049612520125844b804960616012583858049610d60125849180496056a03f2805dc1df40177064f005dc216401770161005dc00441401) (ReplayFast.packedGroup 4 0x78c00f401e307810078c012c01e300850078c073401e3065f0078c216401e3077d0078c193c01e300b70078c07e401e300f30078c041c01e307410078c186401e308bd0078c307c01e3077f0078c233c01e30bfb0078c206c01e302d90078c040c01e308df0078c040401e30a690078c1e0c01e302ff0078c2d6401e301f50078c077c01e300f70078c02e401e306d70078c309401e300b30078c03c4024b00170092c0494026f02a9009bc3084026f0863009bc0c74026f09f7009bc192c116501258256804960bbe07e88078c186401e301cd0078c07e401e3065f0078c02dc01e302fd0078c27fc01e30a650078c188c01e3064b0078c00cc01e3002d0078c270401e307e90078c1f3c01e306810078c19a401e309cf057a402e6009600b983be802e60c9e00b9842c802e6007a00b9832f802e6016e00b9860f802e6017200f18280803c60bc600f1806e803c601820b8e805cc0bf4017302e5005cc0bfc0173094d005cc1e0401730085005cc1dfc017306d7005cc1df40173064f005cc21640173065f005cc02dc01730c1f005cc0c84017301f9005cc0734017308cf005cc03cc01730bfb005cc03dc017300ff005cc040401730103005cc041c017301df005cc07d4017308bd005cc310401730a69005cc237c01730741005cc0b640173034d005cc1864017300b3005cc30f4017300b90078c005c01e300dd0078c122401e304ff03f440376020600dd80808037601fe00dd83c080376010a))
def a8 : List (Nat × Nat) := [(3,0x7101f80f907903c41800a905101f00c004d02080b805a011), (37,0xe203f81f80f907903c41800a203f810405c011), (45,0x35885f82f80fe07e03e41e20ee070833c1700a904001fc0fa05f02b00f807803b), (92,0x3880fe07e03e41e40f106002a014407f0300130082011), (93,0x71018004d0248104078030014808002200c), (108,0x3880fc07c83c81e20e106002c01500a203e013408203c01800a002200c), (110,0xe2050407c03001780b4052011), (120,0x7101fc0fc07c83c81e20c005101fc0fa0600260104040011)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x18980d48062603c60189818c806260586018980c48073e091201cf83978073e06a601cf83db8073e09e601cf83d78073e02ba01cf83ae8073e0f2e0bdc80c4c193c0313018904d4404b601ee012d80b9804b601fe012d83c2804b6065a012d817e804b605ca012d81ba804b606e6012d863f804b60aee012d8266804b60182012d864d804b60eba012d84d4804b60ade012d83cb804b6025a0bdc80a3c193c028f00f700a3c012c028f032d00a3c00f4028f00b700a3c1e14028f0c1f00a3c0cbc028f078700a3c0804028f0bb900a3c07e4028f01f500a3c2dd4028f078900a3c0564028f010100a3c2b4c028f080b00a3c197c028f0b0100a3c073c028f02df00a3c0b14028f06d900a3c051c046702590119c0b3c046709550119c255c046701550119c0bd4046706bf0119c1af404670233011ac08d4046f0aa3011bc1eb4046f09ab011bc2694046f06fd011bc1c44046f02fb011bc0c74046f08e5011bc0a44046f01c3011bc253c046f032903ab4051e1602014780fc8051e157e014781ba8051e06e60147863f8051e0aee014783b38051e0eba0147816c8051e0ed6014783cb8051e120a014783cc8051e14620147864e8051e130e014782b78051e028a014780a3808de05620237844d808de064a09448100c07e4040301f50100c2dd4040307890100c077c04030ad30100c0bcc040300630100c0184040303610100c10d4040304710100c2a8c040305770100c3214040305af0100c1b7c040302130100c28cc040302050100c09fc110d01cf80fa8073e020201cf807b8073e03f201cf80258073e0f0e01cf83c28073e065e01cf81968073e007a01cf832f8073e016e01cf817e8073e183e01cf85808073e018201cf81678073e02e601cf84d58073e134a01cf817d8073e0c4e01cf818e8073e035201cf80d78073e039e020180f18080610360201818b808060386020183ab8080606520201827e807ce03c601f3816f807ce002201f38006807ce0b9201f381f4807ce0e7201f38153807ce056a01f3837e807ce125e01f3814a8253a03c702d900f1c0aa4126501cf807b8073e160201cf80fa8073e03f201cf818c8073e058601cf80c48073e06a601cf82798073e14ca01cf80878321a0313064f00c4c0044031308d900c4c01c401650173856a805ce0eda017383b4805ce0eca017383c2805ce05fa01738172805ce0c4601738315805ce09fa01738397805ce06a6017383db805ce1936017383d7805ce09e6017383ae805ce02ba017383cb82f72018302e50060c0dd4018305770060c133401830c9b0060c00440add00b980fc802e6039a00b98502802e6028a00b980a382c0a0097003d0025c197c009700b70025c0bf40097077d0025c1dfc009707810025c21640097064f0025c012c01730085005cc02e4018300250060c0a34018307790060c030402e7006700b9c07ec02e709ef00b9c058c02e708cf00b9c27fc02e700fb00b9c03dc02e7010300b9c041402e7098700b9c317402e7064900b9c188c02e7062f00b9c18c402e708df00b9c04dc02e7003300b9c00b402e7012500b9c1fa402e7069b00b9c2c8c02e7017b04be40306016e00c1801280306051a00c183bc80306173200c1842a803060ee200c183b6803060ed200c183b2803060f0200c18042803060efa00c183278030611b600c1842c803060f0600c183bf803060cbe00c18172803060182017385c7805ce01e601738179805ce00ca01738031805ce00c201738195805ce02ce01738100805ce047a0173818c805ce058a017383db805ce00d208048060c02dc018300250060c0a34018307790060c1e04018300850060c0bfc0183077f0060c1b5c0183077d0060c193c018308db0060c2164018307830060c197c018302fd0060c03dc018301010060c040c018301050060c0374018308b10060c24c4018308df0060c188c018306310060c06ac018300c100b9c0b1402e7012500b9c04dc02e7013d00b9c1dbc02e7076b00b9c1d9c02e7076300b9c1d7c02e707af00b9c1d7402e7079700b9c2fe402e702f300b9c019402e7006300b9c018402e7035900b3c091402cf027d023d404f61732013d85ce82ca2026f0077009bc06ec0e350125830b804960cce01258335804960cda012583378049610260b308078c215401e302ff0078c1e5c01e3075d0078c1ebc01e3075f0078c1d8c01e307670078c1dac01e3076f0078c1e9c01e30b9d0078c056c01e30ba90078c00dc105100d983bc803660bde00d9859482b32018302e50060c2534018300d90286402e6007a00b983c0802e6009600b98042802e605fe00b983bf802e60dae00b9846d802e610b200b983be802e60cbe00b9805b802e6183e00b98569802e6017200c180338030603f600c184f78030601ee00c1808080306020600c1808380306033a00c180ef8030603ea00c1806e8030611be00c180c480306058a00c185fc80306018200f183bc803c6073e00f18258803c6173200f183cb803c610aa00f183ae803c60f3200f183d7803c60ed600f183af803c60ece07628060c1dfc018306d70060c1e040183077d0060c073401830ab30060c3184018308ef0060c1d040183075f0060c2c74018306190060c23b4018307970060c1ebc0eb900b9801e802e60f0200b98025802e6010a00b9817f802e60efe00b9836b802e60efa00b98327802e611b600b9842c802e60cbe00b9805b802e6183e00b9805c80306058a00c18078803060ef200c181cf80306096200c182f180306173200c180608049610aa0125807a804960f320125807b80496020201258081804960ed60125846f804960ece012585fc804960ec6012583cb804960ebe012583d781d7201e300b90078c0b1401e3004b0078c0bfc01e3077d0078c193c01e308590078c1e0c01e307810078c1dfc01e3003d0078c197c01e300b70078c307c01e301f90078c073401e308cf0078c03cc01e30bfb0078c2d6401e308bd0078c206c01e302d90078c03c4024b02f30092c0194024b03610092c07fc07cd) (ReplayFast.packedGroup 3 0x1cf80ef8073e020e01cf80828073e01fe01cf81978073e0cbe01cf80c38073e046601cf85138073e039a01cf80e7808d6154a0235846c808d60c3208be8119c1f84046701c30119c01c4046700c30119c29ac04670c890119c18240f9501cf83278073e03ea01cf80ef8073e020e01cf80fc8073e0f0e01cf83c28073e065a01cf84448073e0c6a01cf80e68073e15ee01cf85528073e13d201cf83ab8073e138a01cf859e8073e038a0b8080c3c1a74030f0a7b00c3c2dcc030f011900c3c2064030f01cb00c3c289c030f018704de4062602020189807f8062601ee0189856a806260eda018983b4806260eca018983c3806260f0a0189832f80626016e0189817e8062611c2018984d780626063a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x189817e8062605ca018980c4808d60c4e0235804d808d604660235818d808d6039e02358397808d606a6023583db808d61936023583d7808d609e6023583ae808d602ba023583cb82f7204670b950119c078c046706ff04884073e0c4e01cf83278073e115601cf807b8073e065a01cf805b8073e0f0a01cf85dc8073e03f201cf80fa8073e16ea) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1898197806260f0a01898100806260c9e0189809680626059e0189807b8062602e6018980a38062600420189800b8062615aa018983b6806260ed2018983b28062603f2) (ReplayFast.packedGroup 0 0x1898025806260f0e0189860f80626007a0189805b80626065a))))))
def a9 : List (Nat × Nat) := [(37,0x7101fc0fc07c83c81e20c005101fc082011), (92,0x5f81fc0cf06001fc0fa04f02080f8076038018008002200c), (96,0x1c507e03e41e40f1066030015c0ac05402880c004c01800b8022009), (108,0x3f019c07c03501980c804e), (120,0x381155425c110067028812406402680f806e03001780b40540220100048022004), (146,0xed41c409b01fc0d406401f00e005e013), (150,0x7142820fc07c83c81e20cc06002b81500a2030013007003001700b4040011), (155,0x9701fc0ce03e01b80c005e02a), (158,0x76a35781a80cc064), (163,0x2820fe07e03e41e40f106002880fe07d030013008203e01b80b802200c), (179,0xfc07c83c81c00bb05b828012407c0300078038018), (185,0x1c508803f01f20f207883301800a805101800980300168094040011), (195,0x2f80fc06282000fe07d03601a80ca060026011407802e01680ac03800a), (196,0x5041fc0fc07c83c81e20e106002a014407f03e818009804101f00dc05c011), (231,0xe285041fc0fc06002a00fe07d03601a80c004c02080f806e02e01680ac052024010007002200a), (241,0x3e41e20ee07603a01c20cf), (249,0x7141f40f907903c41dc0ec074039819e0cc05502880c004f02600a4022009), (256,0xa083f81f80f907903c419e0cc06281fc0fa060027813008a04101f00b8042011), (281,0x7e03e41e40f107703a81c20cf06603141580a2)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7f700e7c0ca4039f070700e7c0554039f025900e7c2afc039f037500e7c156c039f037300e7c31fc039f056100e7c1d9c039f089f00e7c1d74039f06c500e7c1dac039f079700e7c1e64039f0c9d00e7c15bc039f02b100e7c248c039f074500e7c2584039f06cd00e7c1bd404dd019f84318067e0e62019f83fb8067e06ea019f81b98067e18fe019f839c8067e0eba019f82b78067e0f2e019f80ae82f72018300c70060c03dc0183004b0060c0cb40183003d0060c02dc018307850060c307c0183032f0060c1e1c018302010060c2ee4018301f90060c07d401830b750060c1e24018301df0060c040401830ad30060c197c018301730060c0304033f057700cfc0e74033f04af00cfc3214033f04fd00cfc16bc033f023700cfc166c033f02cf00cfc1954033f027b00cfc1b14033f019f00e7c005c039f002100e7c10d4039f06df00e7c07cc039f09af00e7c061c039d01f382d7807ce15a601f38405807ce0f5a01f380fc807ce0f0a01f380fa807ce16ea01f383c4807ce03be01f38197807ce065a01f3832f807ce016e01f380d7807ce11ca01f3818b807ce037201f380f9808d60b920235839c808d60dfa0235864f808d60496023584f4808d60652027480f9c2b4c03e70ca500f9c043c17d9019f85698067e1016019f83d68067e03f2019f83c28067e03ea019f85ba8067e0f12019f80ef8067e0202019f807b8067e0f0e019f81968067e0cbe019f805b8067e1602019f84d58067e134a019f80088067e05f6019f818e8067e035e019f84728067e0b92019f818b8067e0372019f839c8067e0586019f864f8067e03e6019f8194827a201830c1f0060c00f4018300b70060c012c018300f70060c0cb40183032f0060c1e14018307870060c0804018301730060c031c01830bb90060c07e4018301f50060c2dd4018301df0060c0404018300ff0060c03f401830ad30060c197c018302fd0060c0b94018300c100cfc005c033f002100cfc051c033f065500cfc04ac033f012d00cfc0c74033f073f00cfc1bfc033f02cf00cfc28bc033f09af00cfc1bf4033f02fb00cfc0c6c033f018700cfc073c033f05ff00cfc1864033f02e700cfc0df4033f0c0500cfc27cc033f0c9b00cfc0d2c033f039500cfc0a04033f015d00cfc067c16c101cf80fa8073e16ea01cf80ef8073e020e01cf807f8073e065a01cf80c48073e144e01cf84448073e039a01cf84598073e15ee01cf84f48073e0eae01cf831e8073e167a01cf840a8073e137a01cf80e081f8a031307e100c4c1f2c0313000300c4c01cc134d0147856a8051e0eda014783b48051e0eca014783c28051e05fa014781728051e0912014783978051e06a6014783db8051e1936014783d78051e09e6014783ae8051e02ba014783cb82f72025707870095c0aa4025702d90095c02dc025700f70095c05cc025700ff0095c0cbc025706550095c04b4025707310095c0c64025702c30095c0b04025709a90095c214c025702df0095c00440257000d0095c164c025703e10095c10bc025706d70095c0acc0257022f048f40306009600c183c380306055200c1816c80306183e00c1801e80306016e00c1807b80306065a00c18197803060f0a00c181008030602e600c180638030603ea00c180808030615aa00c183b6803060ed200c183b2803060cbe00c1817e80306160200c184d580306134a00c18060804ae0c4e012b818e804ae0352012b80d7804ae0e62012b818c804ae0586012b80958051e0e5e014781a98051e0f6e014782798051e0f5e014780ae8051e17ba014783ae81e5a025701f90095c1954025700110095c0034025708d90095c02e4025705930095c02cc025703e10095c169c025703970095c1a4c025706970095c1b5c025702b30095c31bc0257099b0095c065408d100c7860f8031e009600c781968031e065e00c783c28031e0f0e00c781008031e03f200c780fa8031e16ea00c783c48031e03be00c780828031e020200c785698031e007a00c7832f8031e016e00c7817e8031e064200c781938031e115600c783278031e028e00c7800b8031e004200c780c48031e05f200c781628031e0db200c780e78031e0aee00c781ce8031e095e00c786428031e04b200c781678031e046a00c7811b8031e025600c784708031e135e00c7840d8031e05ea00c7831d8031e038600c784898031e05ee00c6811bc1a14046f0687011bc0724046f09e90174408d615a602358405808d60f5a0235818e808d611ca023583fa808d60386023580dc808d6054e023584cd808d60b920235808782fb2039f06d900e7c0b14039f02f900e7c03dc039f0bb900e7c07d4039f0b7500e7c1e24039f01df00e7c0414039f010100e7c0bf4039f032100e7c0c9c039f02d900e7c073c046b0233011ac0554046b01e3011ac0c6c046b0259011ac0c74046b0abf011ac0dd4046b0373011ac126c046b0c7f011ac2de4046b0767011ac1d74046b076b011ac1e5c046b0799011ac2154046b012b011ac20dc046b08e1011ac26bc046b0817011ac18ec046b01c3011ac01e4018d012b807b804ae1772012b80ef804ae030e012b8513804ae0346012b83f0804ae0f96012b80e1804ae0372012b85d3804ae00f2012b8095808d613a60a4880e7c0b34039f07f700e7c1cac039f074700e7c1bbc14190189801e80626028e0189801080626002e01898327806260096018984558062601ee0189819680626016e018983c280626183e01898197806260f0e01898100806261772018980fc8062603ea018985ba806260f12018980ef80626020a018980808062601fe01898569806260cbe018980b980626031201cf827e8073e086a01cf811a8073e013601cf80e7808de0d0a02378343808de0392023784f480ba2046b039d011ac2b4c046b080b011ac1eb4046b02fd011ac2384046b09af011ac06a4046b08e5011ac2324046b08bf011ac070c046b0b6d011ac0b7c046b000d011ac030c046b05c9011ac0fa4046b02eb011ac1b6c046b02b5011ac1acc1259) (ReplayFast.packedGroup 3 0x159807f805660c56015985cd805661696015984d78056600220159800680566144e015985a6805660cd607ca8063c06bc018f01d30063c1d5c018f09990063c19dc018f01b90063c205c155900c180fc80306009600c183c28030603ea00c185ba803060f1200c180ef8030601ee00c1860f8030615a600c183c380306065e00c1819680306007a00c1832f80306016e00c1810080306018e00c180608056602b201cf82bb8073e190a01cf82d78073e04d6059a80acc1b6402b302c500acc07d402b30b7500acc1e2402b301df00acc0564039f00f700e7c0cbc039f032d00e7c0bf4039f02d900e7c0aa4039f090500e7c067c039f031d00e7c1cfc039f06ff00e7c2dec039f0b7900e7c1bf4039f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x76500acc2b4c02b301f900acc0b9402b308ab00acc193c02b3015900e7c1cbc039f0acf00e7c0d4c039f07b700e7c1d8c039f07af00e7c1d9c039f075d00e7c1dac039f079700e7c1e64039f088500e7c20dc039f0b2500e7c2634039f060b00e7c1824039f01c50061405660202015985178056601ee015985d4805661772015980fa8056616ea) (ReplayFast.packedGroup 1 0x2b300b700acc197c02b3010100acc28bc02b300f700acc2ea402b3032d00acc2ee402b3010500acc2b5402b3076d00acc1da402b3))))
def a10 : List (Nat × Nat) := [(96,0xa083f81f80f907903c41800a203f81f40c004c02080f805c011), (99,0x3ab1abc2fc08003f81f40da06a02f01740b405902a013c07c02d), (149,0x38a14107e03e41e40f107603841980c005402880c004c02080d805c02d0148080038011), (163,0x1c508803f01f20f207883841980c0054028809803001680a0040011), (172,0x1d5838a14106783301500a203f81f40f006c03501780b405902a014009e04c02080f807403701700b4040011), (196,0x25612803901a80c803801800a40480220090044014004), (207,0x71422010007903c41d80e8068033c1980a9051013c09803001700b4040011)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11d808e804a6120a0129839f804a60dfe012983fb804a60dfa012980aa804a60e0e01298381804a604b2012981ba804a60ab6012982b0804a608ae01298362804a616a601298136804a6043e06ea8063c031c0b35011d81628047605b2011d81548067a018f05770063c09ac0b5d00c180808030601ee00c183c380306065e00c1832f80306016e00c1817e8030602e600c180608031e059e00c7808e8031e134a00c784d78031e004200c7817d8031e018e0129818d804a6046601298238804a60b5e012982cd804a6086a01298362804a60dbe01298109809da018f065f0063c02dc018f01010063c03dc018f01730063c0474018f09a50063c0084018f00170063c26bc018f01070063c1954018f032d0063c1e14018f0bb90063c077c018f00ff0063c07e4018f032f0063c0bf4018f03210063c0c9c018f01870063c289c018f00c70094c068c025306ff0094c2444025307030094c04a402570b9b0095c04b4025703430095c0df4025703830095c0d2c025706df0095c084c025706c50139404a602ba0129801d804a61352012984d3804a60d2208cc808ec02dc023b00f7008ec041c023b0173008ec0cb4023b0785008ec2ee4023b0101008ec0c74023b01a9008ec06bc023b0129008ec2ea4023b0b9b008ec031c023b0021008ec27b4023b0b01008ec289c023b012d008ec0044023b011d0095c199c0cc900c7805b8031e01ee00c780838031e025600c780638166a025b06270096c1f2c144d00c7805b8031e01ee00c780838031e025600c78063804b60022012d8006804b6188a05c88094c0c74025300b70094c03dc025301070094c0304025307870094c1e14025302fd0094c0b940253030b0094c0574025301290096c0bec025b009b0096c2c04025b012d00a3c166c028f037f00a3c326c0b25012d8006804b605be012d8167804b615a6012d8172804b60dae012d80968051e1546014782388051e0b5e014782e48051e07d2014781028051e04120147843f8051e11fa014781618051e056a014784978051e0eaa0147811c8051e0e22014783918051e052a0147848482542025b06d70096c0034025b01e30096c0b0c025b09e30096c0f84025b05a70096c11a4025b02b30637404a6016e0129807b804a6020e012980b9804a602020129832f804a61356012984f6804a6007600c68083c051c09f900c7805b8031e01ee00c780b98031e01fe00c7832a8031e025600c784d48031e134e00c783488206a018300b70060c13340183065500964025603f200958025802560f0e0095801e802560cbe0095805b80256183e0095804a803060e5a00c180798030600ce00c180308030606c200c18327803060caa00c18238803060aee00c182cd8030609fa00c1810280306050200c1812c80306059e00c1811881cf2012b0c1f004ac2b4c012b01f9004ac012c012b0785004ac0cbc012b032d004ac00f4012b065f004ac02dc012b0327004ac03dc012b0107004ac0674012b01df004ac07d4012b0b75004ac1e24012b00c1004ac019c012b018d004ac057c012b0721004ac26d4012b08ff004ac05dc012b0171004ac035c012b00c7004ac0564012b02c5004ac1b64012b01cf004ac0254025303730094c0df40253026b01c1402560202009585698025603ea009580c680256033a009580af802560e42009584da8025611fe009580bb8025602e20095806380256145e0095807b802561752009585dc8025615aa009583b6802560ed20095817e8025605ca0095804a804a6144e01298470804a6135e0129817a804a602520165812c8059610be016584aa8059606fe0165816f805960d460165847d82202025301f50094c23fc025300f70094c0b9402530abf0094c0dd402530c7f0094c1d9c0253075d0094c1dac025307970094c1e64025308850094c20dc025308550094c2c940253098d0094c04a402cb090100b2c205c02cb067700b2c182c02cb01b905244025602be009580ce80256031a009584da80256061e009583908025602e2009580bb80256148e009580fa8025616ea0095807e8025601ee0095856a802560eda009583b480256012a016583e5805960fb20165850f805960062016580b28079e13e601e784c68079e05be01e780f3807ce0f7a01f381bf807ce07a601f3822d807ce0ebe01f3847d8086203cf01d300f3c096403cf023104ab4074e082601d381e58074e15e6045680e7c07d4039f01f900e7c23fc039f00f700e7c0cb4039f00b700e7c2ee4039f01df00e7c0414039f010100e7c197c039f08ab00e7c193c039f01cf00e9c185c03a7061500e9c186c03a70b9f00e9c322403a700c500e9c20e403a70697040b4073e145e01cf85d48073e11fe01cf85ba8073e05fa01cf80e78074e144e01d384708074e135e01d384128074e0c7601d383258074e037201d384e18074e0fd201d380f382a6a039f07cb00e7c1f64039f003100e7c011c039f01c500e7c2634039f060b006140566016e0159832f805660202015983c28056603f2015985698056603ea015980c680566033a015980338056602be0159839080566136a0159847f8056602ee015980b880566018e015985178056606220159807b80566175201598196805661772015985238056615aa015983b6805660ed2015983b2805660f0e015981728056602b201cf80e78074e0e5e01d385678074e06a601d383db8074e080601d382708074e0ec601d383d78074e0dbe01d383b38074e0eba01d383b58074e0f2e01d383cc8074e026201d384428074e106e01d381088074e09e601d384c38074e05ba01d381df8074e11fa01d381708074e0e2201d383598074e042e096480e7c02dc039f065f00e7c0404039f0a2f00e7c03dc039f0ba900e7c07d4039f01f900e7c23fc039f0bb900e7c03fc039f0ad300e7c1954039f062b00e7c2e6c039f09af00e7c0bec039f0a2700e7c0474039f07cb00e7c1854039f061b00e7c0dcc039f0b9f00e7c0df4039f038300e7c20e4039f02cf00e7c09ec039f066500e7c240416c1) (ReplayFast.packedGroup 3 0x12f84bc804be1976012f826c804be15e603be8095c02dc025700f70095c2ea402570bb90095c03fc0257065f0095c19540257062b0095c2e6c025701290095c0474025706150095c186c0f7d01298008804a6025e09a8808ec1994023b01a5008ec1f0c023b0625008ec1a24023b08cd04d84031e06ea00c781b98031e18fe00c783ae81e5a01830ad30060c1e1c0183032f0060c0304018f02f30063c0194018f00630063c0d84018f03e90063c2a8c018f04710063c16bc018f059b0063c10d4018f06db0063c2bcc018f02090063c1b14018f02af0063c099c018f0a7f05f34030601ee00c183c3803060f0a00c1819780306016e00c1817e80306018200c781628031e0db200c780638047605b2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb9b004bc04a4012f0147004bc26bc012f0097008ec04ac023b0665008ec047402b3064d00acc05b402b3061700acc19ac02b309c700acc00341301009783418025e0d0a009783458025e144e009785398025e012e0a1c80a3c06bc028f01d70095404be01ca012f8070804be01d6012f8397804be0806012f8270804be088a012f836f804be0426) (ReplayFast.packedGroup 1 0x12f00b7004bc03dc012f0ba9004bc2ee4012f0101004bc03fc012f00f9004bc197c012f0655004bc18ac012f))))
def a11 : List (Nat × Nat) := [(74,0x1fc0fc07c83c81e20c005101fc0fa04c02080f805c011), (75,0x5040fa07803801740b2054028013c09804502080e806c02e01680a4040011), (96,0x1c50a083f01f20f207883301800be05101fc0fa060026010407403601700b403c011), (99,0xaaa0cc057028809802e), (131,0x1c508803f01f20f207883301800a8051018009803001680a0040011), (150,0x3500e805c02b009002800c004), (151,0x7903701b00cc06283001500a203f81f40c204f026011408203f01800a0038011), (233,0xd806602dc15c04c0170078038018)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b81f4801ae1546006b8238801ae086a006b836d801ae00d6006d8079801b60c9e006d82cd801b60412006d8579801b614fe006d8157801b617c6006d843e801b60e3a006d810a8245a00d705e10035c1e2400d70ad30035c202c00d707ad0035c06fc00d700370035c03a400d702ff0035c07e400d7065f0035c02dc00d701030035c077c00d701f50035c2eec00d7098f0035c26ec00d70c850035c2e0c00d702fb0035c021c00d705af0035c0ca400d706df0035c084c00d7026f0035c1b1400d7059b0035c01dc00d7006d0035c046c1035003b8025800ee0f0a003b804a800ee037e003b801b800ee01d2003b817f800ee183e003b856a800ee0eda003b83b4800ee15a6003b80fc800ee0f0e003b8197800ee065a003b801e800ee0cbe003b805b800ee064e003b8396800ee1122003b807b800ee01fa003b8080800ee0206003b80fa800ee1772003b85dd800ee131e003b85ba800ee010e003b8035800ee058a003b836c800ee00da003b804b800ee0042003b804d800ee0076011982cd8046606fe011985608046608320119822d8046605b20119815480466057a0119847d804660ece0119811580466120a0119841b804661522011985d381e3a01370625004dc0654013709f3004dc2dfc0137099b004dc18640137067b004dc183c01370697004dc1f4c1445003b83c2800ee006e003b805b800ee01d2003b80df800ee03f2003b8396800ee0206003b84c7800ee0cbe003b83c3800ee15a6003b817f800ee1122003b807b800ee0202003b80fa800ee065a003b85dc800ee058a003b836c800ee012e003b804d800ee0042003b8197800ee1776003b85ba800ee010e003b8036800ee05f2003b8042800ee05f6003b8312800ee05ee003b80ef800ee01f2003b801d80466131a0119816f804660c16011984ac804660d9601198363804660232012f8602804be1542012f8194804be0252012f82d7804be04ea012f813e811c2025306bd0094c1afc025306d10094c1b64025302c50094c0b64025309050094c248c025302b10371404660d060119834e8046614f60119808c804a614360129840c804a60396012980c2826f2007701f9001dc1e1400770b75001dc189400770787001dc0cbc0077030b001dc05140077015d001dc00ec025309990094c266c025301cb0094c0c94025306970094c2dbc025301290097c206c025f0a8f0097c0b64025f02b104a2404a60d2e01298192804a605ee012983c3804a6065e01298196804a6064e0129834e804a602320129840c804a60622012984de804a6030a012980e3804a6143601298511804a60c1e0129833b804a612be01298094804be08e2012f854f804be076a012f816c804be113e0b108094c041c025305af0094c107c0253022b06514041e0d8a0107813e809a2012f0037004bc06fc012f098f004bc021c012f02f7004bc2c04012f0987004bc0b7c012f060b004bc0514012f0959004bc302c012f02f5004bc06bc1349006d8312801b603be006d8080801b603f2006d832f801b6016e006d8327801b600ea006d803b801b6180a006d8318801b6035e006d834e801b614f6006d808c801b6134a006d840c801b60396006d8010801b6137a006d83e6801b60c2a006d830d81efa00d707850035c00dc00d700b70035c03a400d701bf0035c07e400d7072d0035c040c00d7098f0035c021c00d701f50035c2dd400d702ff0035c2eec00d7032d0035c03dc00d70bb90035c224400d706250035c077c00d701010035c2b4c00d7032f0035c197c00d701730035c041c00d706550035c01b400d7006b004bc3014012f01af004bc1a74012f0a7b004bc0464012f09a5004bc2064012f01cb004bc0084012f09bd004bc1f34012f0615004bc186c0f7d009580fc802560096009583c3802560f0a0095819780256065a0095801e802560cbe0095805b80256183e0095819080256012a009781838025e01d6009780708025e01ca0097804b804a60252012f8033804be171e012f8320804be0c86012f832a804be0cae012f80be804be0256012f80978051e0ab6014781bf8051e0b1a0147822d8051e07a60147820c8051e040a0147836f8051e0426014781148051e146608868097c0b14025f00e10097c03ac025f03070097c0474025f03750097c1584025f04570097c104c025f01d30097c0f2c025f06df0097c084c025f02290097c0abc025f0977044c404ae099a012b8270804ae088a012b826c804ae077e012b8201804ae040a012b810982eb2025300e50094c0384025300eb0094c0c1c025302e50094c04a4025700ef0095c0bcc025700630095c0d84025705770095c23dc025704710095c16bc0257059b0095c10d4025702090095c081402570213048c404a601ca01298070804a601d601298181804a60caa0129832b804a6018201298162804a60252012b82cd804ae0ab6012b8167804ae04b201548094c03ac025300e10094c0394025303030094c1954025306570094c0304025302c50094c0474025303750094c15dc025305610094c115c025303cb0094c0acc18dd00c1827e803060e5e00c1827080306088a00c1826c80306077e00c18159831ba012f0095004bc0394012f00e1004bc03ac012f0307004bc307c012f0ad5004bc1db4012f0769004bc07e4012f004b004bc1e1c012f0785004bc0cbc012f032d004bc00f4012f00b7004bc0c84012f0327004bc03dc012f019d004bc0304012f0067004bc0634012f015f004bc291c012f0721004bc26d4012f0311004bc05dc012f030f004bc025c0253012f0094c0b14025301290095c156c0257037f0095c2b040257058d0095c116c025704190095c0b3c025702590095c23ec025707670095c0814025706df0095c084c025707530095c04c40257078f0095c25e402570739044a404a6016e012985dc804a601c201298075804a6023a012982b0804a608ae01298209804a603a601298063804a60dbe01298109804a612f20c14808ec0b3c023b0259008ec08c4023b085f008ec1af41725) (ReplayFast.packedGroup 3 0x1bf001dc00ec00d700670035c063400d7015f0035c1cb400d708910035c27ec00d7088f0035c03dc00d700fd0035c040c00d7019d0035c07d400d702f70035c189400d701770035c05c400d70bb90035c263400d709870035c263c00d709b50035c2dd400d70b030035c266400d7099b0035c182c00d700990035c19dc00d701d10035c0c9400d708370035c1f7400d706170035c185400d7061b0035c0b9c00d703830035c2dfc00d707bf0035c0d2c00d703030035c193c00d70107047d400ee012a003b8074800ee183e003b8569800ee03f2003b8025800ee0f0e003b83c2800ee065e003b8196800ee007a003b832f800ee016e003b801d801ae05e6006b8032801ae00c6006b8030801ae06c2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6b831f801ae0c92006b8325801ae0c56006b8581801ae1386006b80e4801ae144e006b8096801ae02d6006b8048801ae0c2e006b8335801ae136e006b84e48260a007701f9001dc012c00770785001dc0cb40077003d001dc197c007700b7001dc307c007702e5001dc2b540077076d001dc1da400770095001dc0bfc007700e9001dc00dc0077) (ReplayFast.packedGroup 1 0x6b80fc801ae0cbe006b805b801ae01ee006b807c801ae0202006b80ef801ae03ea006b84c3801ae1752006b8580801ae1262006b84d2801ae0062006b80a8801ae029e))))
def a12 : List (Nat × Nat) := [(29,0x7f03f01f20f2078830014407f03e8130082011), (53,0x2820cf03f81f40f006c03001500a004f024010405c02d0100044018004), (77,0x5f823c08003f81e00dc04f01f00d804e02000f8044014004), (96,0xf907903301700a8051018009803a01b00a003c018), (131,0x3d81760b805b829813e036), (142,0x7f03c41d00cf06002dc15e0a905101fc08203f), (148,0x3e41e20e106603141520a5), (149,0x67833017c0a802600e806c02e0140078038018)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x998050825f2012b065f004ac0bf4012b00fb004ac0404012b097d004ac19241099009381cf8024e0742009382588024e0ef2009385cc8024e10aa009383cc8024e0ed6009383b38024e0ec6009383af8024e0f5e009383ae8024e0f2e009383c38024e0552009381b08024e0f0a0093832f8024e016e0093817e8024e05ca009381678024e00da009382e68024e02ba009385ee8024e01ee009385c78024e0c9e0093832a82d3a00db07870036c0b3c00db02a90036c326c00db02590586400ee0096003b83c2800ee007a003b832f800ee016e003b80fc800ee0076006d8012801b602b6006d80d9801b600da009380338024e161e0093865e8024e03360093831f8269200db003d0036c00ec00db01b30036c012c00db07850036c056c00db032f0036c0cb400db01170036c045400db085d0036c1c3c00db00250036c07e400db07870036c197c00db00b70036c0bf400db0c1f0036c0c8400db03270036c0b9400db00490036c0bcc00db00650036c018c00db00610036c01b4012702ff0049c03a4012700370049c06fc01270093004ac03cc012b063f004ac193c012b0655004ac2694012b080d004ac0274012b00ad004ac02540133099d004cc1d2c013309bb004cc263c01330c8b004cc182c01330087004cc1f14136d009380df8024e006e009380748024e05fe0093832f8024e016e0093817e8024e05ca0093807b8024e0202009380818024e03ea009384ce8024e1262009385178024e134a009385dd8024e1376009385ba8024e0c16009380428024e010e009383158024e136e0093804a8024e0f8a009383ef8024e00ee0c8a8036c0c9c00db03210036c00f400db004b0036c1e1400db07870036c00ec00db070f0036c217400db032d0036c0cbc00db01150036c045c00db00490036c018400db00630036c019400db02f30036c06cc00db00250036c02dc00db02fd0036c307c00db02e50036c01b401270093004cc0c1c013300e1004cc039401330095004cc0464013300990062c0314028b02c5008e4031605fa00c583c2803160f0e00c5804a803160cbe00c5806280516012e014583158051603ba09a4808cc2a0c0233045d008cc2a0402330381008cc22640835009781978025e0dae0097804c8025e0236009783628025e025e0097804b804660232014581fd805160dda0145849e805160de60145837a805160dbe02728097c1ac4025f03990097c2a140671011983628046603f20119808c804be0652012f84e1804be0646012f804b804be076e012f81fd804be08d6012f8359804be0dbe012f839c804be11fa012f850581b52012f0787004bc0cbc012f0205004bc025c025f06df0097c084c025f0a3304434046e0b52011b82108046e08c2011b81eb8046e056a0af2808cc1b1402330119008dc0edc023703fb008dc11ac023706b3008dc1b7c023708fd008dc259c0237095d008dc09d4023706af0483404660f0e0119810280466012e0119836f8046604260272804bc23cc178d0095803d8025614220095819a8025611d203308049c06cc0127032d0049c0cbc012701150049c21740127070f0049c07e4012707870049c1e140127065f0049c03cc0127063f0049c190c0127064f0049c1954012709a50049c07c4012701dd0049c2dd401270b090049c2064012707890049c0c44012701750049c024c012b0095004bc025c0233045d008cc2a040233055d008cc0e040233041b008cc163c02330205008cc084c0233027f04434025e0f0e009783c28025e012e0119835f804660d7a011983fb8046601320119812c804660462011985c380466165e011983a980466054e05a8804cc21d4013303cd004cc0ad41885009581628025605b20095804a8026617ae00988036c0c9c00db03210036c00f400db004b0036c1e1400db07870036c00ec00db070f0036c217400db032d0036c0cbc00db01150036c045c00db00490036c018400db00630036c019400db02f30036c06cc00db015b0036c009400db01f90036c197c00db00b70036c0bf400db0c1f0036c0b9400db00f70036c040400db01050036c077c00db01f50036c24c400db0a2f0036c269400db02f50036c18fc00db063b0036c192c00db062b0036c2c2400db08190036c270c00db03110036c05d400db069b0036c072400db006d008cc0c1c023300e5008cc031402330097008cc026402330a83008cc117402330a81008cc0e0402330899020d403160f0e00c583c280316065e00c58196803160e5e00c580358031600f600c582028031609c600c5843980316088e00c5814180316040a00c581098221a00db07890036c01b4018b00930062c025c018b0ac10062c1d9c018b076b0062c1dbc018b00990062c2fb4018b0bf70062c024405d10099816c8026614fa0099803d8026605660332804bc0b14012f085f004bc0254012f0875004bc0f34012f02b506214025605b2009581548025614fa00958158832aa0127072f0049c2b3c012707630049c1d9c0127076b0049c1dbc0127007b0049c2fb401270bf70049c0ba4012301b90048c07041335007b816c801ee05520cb08036c22ac00db006d003dc289c00f705fd003dc180400f7002f003dc267400f709b7003dc1f7c00f707d5003dc06e400f701910412401b60126006d83f0801b60372006d80e1801b61336006d8062801b61536006d80c8825c200d7072f0035c132c00d70c9b02684012602b6004980128012603f20049805b801260092006b8074801ae006e006b8396801ae01ee09868024c06cc0093015b0024c0094009301f90024c197c009300b70024c01ac0093072d0024c1fc400930b8f0024c03ac0093063f0024c190c009306550024c195c009309a50024c0274009301dd0024c261c00930b010024c2064009309c30024c00c4009301510024c052c0093014f0024c26dc009301750024c1a6c009301c90024c07a4009301690024c012400db01a10036c01ec00db097f0036c288400db09d30036c289400db0a5b0036c297c00db07d50036c180c0fbd) (ReplayFast.packedGroup 3 0xad30049c0e840127039f0049c12c4012705e70049c1e64012705e30049c1dac012703610049c1d9c012707630049c1d7c012707af0049c1d74012707970049c024c01330abf004cc03a401330037004cc06fc013300990062c1734018b01130062c0444018b015d0062c303c018b00a705ee402660ef2009985cc8026610aa009983cc802660ed6009983b38026601260099855f802660f0e009981548026606c20099816c8026607420099819780266065a0099832f80266016e0099817e802660e720099816180266056200998141802660fee009980f180266113e0099818e802661256009984b08026606220099811180266086e0099801080266012a009985c7802660c7e0099832080266109a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7850062c0cbc018b032d0062c0b0c018b02b10062c0a0c018b006d0062c224c018b06e90062c0a5c0e89009983bc8026617320099842a802660ee2009983b6802660ed2009981bc802660f76009981bb80266093a009983af802660f2e009983d781d72012707790049c2e64012708550049c1e1c012707850049c0cbc0127032d0049c02dc0127) (ReplayFast.packedGroup 0 0x62c1e1c018b02a90062c0b64018b))))
def a13 : List (Nat × Nat) := [(29,0x3f81f80f907903c41800a203f81f4082011), (36,0xcf06001fc0fa07803801900c005402781340900410168080022004), (53,0x1c507e03e41e40f1066030015c0ac054028812006002400c005c028), (54,0x7141f80f907903c41c20cc064830015e0ac0510248120030), (61,0x1c507c83c81e20e106783301400920278078038018), (72,0xbf02000fe06702f015c09e03e), (73,0x7141f80f907903c41980c005101fc0f8060026010405a011), (74,0x141036017008202f016808003a00c), (75,0xe285f02800fc07c83c81c00cc06002f816e0ac054028012007f03e81b00c004802080f00740300170078038018), (76,0xaaa0fc05702880f802e), (98,0x7141f80f907903c41c20cc064830015e0ac0510240110030), (140,0xe283c81c00cf05f02d81440a003000d803c01c), (141,0x1f20e005d02dc0c004801d0078038018), (151,0x3801700a00498180090018)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b842a801ae0746006b8259801ae0f32006b83cb801ae0ed6006b83ae801ae0ece006b83d7801ae0ec6075e8025c077c009701010025c03f4009700f90025c03dc009700fb0025c1df40097064f0025c236c009708590025c1e0c009707810025c197c009700b70025c0bf40097004b0035c009400d701b30035c209c00d709a50035c24c400d706490035c192c00d7062b0035c18bc00d700d50035c022400d700d30035c2c1c00d709c30035c26fc00d7032b0035c0c4400d7006b0072c20dc01cb09e10072c230c01cb00e10072c039401d700e90075c2e1401d7050f0075c112c01d703c30075c0aa401d702bd0588403a609aa00e982c2803a6058a0c6c8072c142401cb0b8502c04038602b600e180188261a00d70bc50035c2e14176d004b807b8012e0f06004b83c08012e0efe004b83be8012e0ef6004b85cc8012e10aa004b81d18012e0966004b82be8012e0f32004b85c28012e04f6004b83b58012e0ece004b83b18012e0ebe004b85d98012e0f5e004b83ae81e5a0077003d001dc02dc00770c1f001dc0b940077004b001dc0cb400770785001dc00ec00d7006b0070c019c01c301fb0070c063401c3015f0070c038401cb02ff0072c03a401cb00370072c06fc01cb072d0072c27ec01cb088f0072c224401cb00f70072c067401cb01f50072c19c401cb06250072c2ee401cb09870072c263401cb09b50072c2bd401cb09990072c266c01cb00250072c182c01cb067f0072c19dc01cb039f03ee403860f0a00e180af80386031a00e180fd8038600ce00e183c380386065e00e18196803860cbe00e1805b8038601ca00e18012803860e1e00e1808a80386022e00e180a280386171e00e184f7803860e5a00e18181803860c7e00e18320803860caa00e1832b80386060e00e180758038601c2014f80a38053e0296014f80a780546013a015180cb80546134a0151809d81c82029f078700a7c0b3c029f00b700a7c1cb4029f030700a7c1de4029f0b9900a7c2154029f077100a7c1db4029f078500a7c0bf4029f0ba900a7c261c029f097b00a7c0b8c029f003100a7c26dc029f014f00a8c1ce402a308fd00a8c0a9c02a30b4700a8c2d3c02a30b4900a8c2cbc02a307b300a8c101c02a303c100a8c084c1759014f81cd8053e095207c480a5c05ec0297072100a5c066412f9014783bc8051e1732014781978051e065a014782b88051e08b20147847e8051e05060b4280a2c0094028b015f00a2c1de4028b0b9900a2c03dc028b010100a2c0674028b03d500a2c2ea4028b098700a2c25ec028b072100a2c0264028b003100a2c0b7c028b013b00a2c28bc028b09a500a2c0bd4028b062b00a2c0474028b0cc300a2c0d54028b07c504db40476058a011d836c8047604b209548072c057c01cb018d0072c07ec01cb00670072c1de401cb0b990072c215401cb065f0072c02dc01cb0c1f0072c0b9401cb03a10072c0e7c01cb04b10072c1e6401cb057b0072c1dac01cb02cf0072c1d9c01cb07630072c1d7c01cb07af0072c1d7401cb07970072c0394023b00f7008ec0674023b0131008ec2ee4023b0bc1008ec2214023b09b5008ec1734023b0501008ec2634023b030f008ec0b0c023b02a7008ec1b64023b0259008ec2cbc023b02df008ec2764023b092f008ec2554023b0287008ec1b44023b0a0d04a34039603f600e5803380396183e00e585c78039613de00e58396803960caa00e582cf803960a0200e5816280472012702e50049c2214130d006b83c3801ae0f0a006b8197801ae065a006b80358024e05e6009380328024e00c6009380308024e01ca0093823d8024e1096009381d48024e07e60093821d8024e0e720093847e8024e054e009381418024e0db6009383598024e056a009383fb8024e10fa0093838e8024e0fe60093848f8024e040e009381058024e0516009383888024e0dd60093814780a9200d707850035c01ac012700370049c03a40127009300a2c056c028b070f00a2c0094028b078700a2c0cb4028b065f00a2c02dc028b02fd00a2c261c028b005700a2c03dc028b009d00a2c2e3c028b072d00a2c18fc028b064100a2c1954028b065700a2c0cac028b084d00a2c0c74028b013b00a2c25f4028b014500a3c212c028f02a7007940516055201458079805160e6a0145827b8051607c6014582188051610c6014581178051605360cac8079c1ce401e702c30079c1fdc1265006b83c3801ae0f0a006b8197801ae065a006b8035803ce05e600f38032803ce00c600f38030803ce01ca00f38425803ce0b0600f381d4803ce07e600f3821d803ce08f600f3847e803ce054e00f38141803ce059e00f3836d803ce0d6600f3815a803ce0fe600f38102803ce0e3a00f3848f803ce040e00f38105803ce051600f38388803ce0dd600f3814780a9201cb007b0072c28440675006b83c2801ae0126006b80ad801ae065e006b8196801ae022e006b8012801ae0ef2006b85cc801ae0f0e006b832f801ae016e006b803580396109600e582c180396096a00e581d3803960f5a00e581d48039611fa00e5815380396059e00e58405803960ede00e583b5803960ece00e583b1803960ebe00e583d7803960eba00e583cb80396105a00e584c38039601ee00e585c7803960c9e00e5832a82d3a00d707850035c024c00d7015b0035c1c3c00d700250035c1e1c00d7032d0035c197c00d700b70035c0bf400d702e50035c0b6400d702a90035c039400d700570035c03dc00d7009d0035c2e3c00d703030035c18fc00d706410035c195400d706570035c269400d7031d0035c04ec00d7097d0035c01ac01e702cf0079c1cc401e708630079c0b0c09ed006b8035803ce079e00f385b4803ce02de00f3820a803ce0d6600f381178247a01cb07790072c2e6401cb08550072c1dc401cb07850072c0cb401cb02e50072c261c01cb097b0072c221401cb02df0072c026401cb00c50072c0e6c01cb078f0072c12a401cb07350072c1d9c01cb07970072c1d8c01cb075d0072c1d7c0f5d) (ReplayFast.packedGroup 3 0x98d0000c0004018706090061c182c018702c50061c1b64018707390061c23f4018702a70061c0b7c018703ed0061c1c9401870b570061c2d3c01870b2f0061c0474018702b50061c0c1c0187064f0061c030c01cb06d10072c0c94128d00d5801d80356183e00d581d2803560f0a00d5801e80356016e00d5817e8035605ca00d580af8035602ba00d582f28035600da05ce8025c00ec0097003d0025c197c009700b70025c307c0097077d0025c1dfc009707810025c2164009708db0025c193c009706d70025c03d4009700f70025c0404009701030025c012c01ab02ff006ac021401ab00dd006ac2ebc01ab08df006ac0b1401ab0bf9006ac01ac01ab0025006ac06cc1261006b83bd801ae1732))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc3812c8030e0e7200c3847e8030e054e00c384928030e0e4a00c385ab8030e065600c3818381cb20003077b0000c2e64000308550000c1e640003076b0000c1d9c000302cf0000c0e940003006b0000c0cb4000300b70000c0b94000300f70000c041400030bb90000c2ea400030bdb0000c2f74000308850000c20dc000305030000c173c0003) (ReplayFast.packedGroup 1 0xc383c28030e0f0e00c380008030e059e00c381d28030e00d600c3805b8030e17b600c385ee8030e0a0600c382e78030e058a))))
def a14 : List (Nat × Nat) := [(0,0x38a14107f03e41e40f1067833015e0a203f014009e04c02080b4040011), (29,0x1fc0fc07c83c81e20c005101fc082011), (37,0xe203f81f80f907903c41800a203e8104040011), (53,0x15541fc0cc05102480fc04c), (73,0x554088014009e045018008002200c), (97,0x1c508803f81f20f207883301800af05101f80a004c02080b4040011), (106,0x1c507f03f01f20f2078830015e0a20288130082011), (112,0x88013c09a0300100044018007), (116,0xe204001fc0f907882b80fc06001700a0038018), (121,0x38a10007c83c81e20ec068033c1920a2), (142,0x1f20f105782a4148088), (163,0xe283f01f20cf05f02e015c0a203e012007403601700a003c018), (165,0x10006102f014009a03c010007402800c)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x870052c18fc014b06570052c2134014b03ed0052c0c74014b02b30052c218c014b074703fb4021e074a0087844f8021e016e0087803e8021e013a0087807c8021e0a060087836c8021e058a008780268021e00ae008781548021e05b2008785698021e0ef6008785cc8021e0ee60087832f8021e01ea008783948021e060e008780738021e01be008780718021e08ee008782d98021e0b42008785a98021e0d8a008783758021e0f560087810f8021e023e008780528021e0c920087807e8021e12620087817d8021e010e0143813b8050e04da0143841b8050e0d9a0143836f8050e0de6014380028050e12460143821c8050e1622014381878050e145203ec807ec0aa401fb031d007ec075401fb0863007ec25f401fb029d007ec10e401fb022b048a40296060e00a5804e80296055200a5801b802960cbe00a5805b8029605fa00a585df80296109a00a584d580296106e00a5818e80296014a00fd8002803f610c600fd8527803f6053a00fd8175825aa01f3065f007cc195401f3062b007cc299c01f300f5007cc0294135500eb8154803ae05b200eb81d2803ae065e00eb8196803ae0cbe00eb817e803ae050600eb8158803ae01e600eb806a803ae113e00eb818e803ae087200eb84b0803ae109a00eb8188803ae0c92097c8072c0aa401cb02d90072c0e9401cb006b0072c0cbc01cb032d0072c0b9401cb0b010072c299401cb02df0072c173c01cb07390072c23f401cb02c30072c0a0c01cb02b10072c03cc01cb08930072c035401cb089f0072c244401cb07050072c1c1c01cb02890072c0a6401cb09090072c258401cb07450072c2abc01cb06f504a84030e074a00c380358030e006e00c381978030e065a00c3805b8030e01ee00c3807e8030e177200c3806180396002e00e5801080396106e00e5821c80396174e00e582e78039611fa00e581418039601aa00e582f28039602be00e585e080396131a00e5860a803960a0600e5816f803960c1200e581f6803960db200e5815a803960d6600e5848f80396045200e5823b8039601ce087a806ac0a9c01ab02d9006ac0ac401ab089f006ac1d240e8900c3807b8030e074a00c3801b8030e065e00c381968030e016e00c384c38030e14ca00c381858030e02be00c382e78030e0bca00c381418030e05b200c381588030e113e00c380798030e12c200c383a28030e063a00c381888030e0e9200c3804a810e20003004b0000c1e1c000307850000c0cbc0003032d0000c00ec0003003d0000c197c000300b70000c0bf400030c1f0000c0c84000302e50000c0004018700250061c1c3c018701b30061c056c018700c3006ac035401cb00eb0072c027401cb09a50072c0bd401cb063f0072c18ac01cb00ef0072c0cac01cb01fd0072c039401f302c5007cc1b6401f30259007cc047401f30905007cc1a8c192900e58072803e60e4e00f98287803e600da04f88072c01cc01cb00e5007cc1b6401f30259007cc1cdc01f309db01d5403ae009600eb83c3803ae01aa00eb8167803ae0f0a00eb8000803ae02b600eb801e803ae036600eb8387803ae004a00eb8196803ae007600eb832f803ae016e00eb817e803ae183e00eb8172803ae012600eb8580803ae130e00eb816f803ae029200eb8075803e600e600f98162803e604b200f9808e803e602aa00f9817a803e6134a00f980a1803e6134200f980bc803e6075600e48075c012c01d707870075c1e1401d7003d0075c000401d700250075c02dc01d7015b0075c261c01d701490075c2c0401d7032d0075c024c01d700d50075c197c01d7003b0075c06cc01d700c30075c1c3c01d702fd0075c307c01d702e50075c195401d7062b0075c003401d700ef0075c269401d701fd0075c050c01d709a10075c060c01d700e50075c0eac01d7033f0075c283c069100e585d88039600da0bc2806ac00f401ab00b7006ac197c01ab003b006ac012c01ab032d006ac1e1401ab0001006ac009401ab01b3006ac056c01ab00c3006ac1c3c01ab0787006ac0cbc01ab0c1f006ac0dec01ab0573006ac000c01ab02a7006ac0a0c01ab0093006ac015c01ab009d006ac269401ab063f006ac192401ab00ef006ac2c1c01ab032b006ac07f401ab0417006ac161401ab02b1006ac227c01ab074903a24030e01ee00c380808030e012600c385808030e134a00c3816f8030e05ea00c383158030e000600c3808e801ce0e5e0bc48001c0dec176d00018025800060f0e000183c2800060076000183bd8000617320001842a80006007a0001832f80006016e0001860f80006074a000182be800060f320001803580006059e000183b5800060ece0001806a800060002000380618000e00fa000380728000e002e0003800e8000e106e00038001801ce0a0600738162801ce04b2007380aa801ce0bca007380fe801ce0e5a00738077801ce060e00738327801ce0b42007385a7801ce04620073814981cf200070c1f0001c00ec000703a50001c01ac00070ad30001c012c000707870001c0cbc0007032d0001c1dec0007003d0001c197c000700b70001c0bf4000702f90001c19540007062b0001c000c00e70bf50039c03bc00e709a90039c01cc01d701fd0075c1a2c01d7013d0075c179401d7031b011940396183e00e5801e80396007600e580258039601aa00e5806180396013a00e583c2803960f0e00e58000803960ef600e585cc8039610aa00e583cc803960ed600e583b380396059e00e5832f80396016e00e58072803ae0a0600eb8162803ae04b200eb80aa803ae0bca00eb80fe803ae0e5a00eb8077803ae060e00eb831f803ae0c9e00eb84d5803ae169e00eb817d803ae05260a2a8072c307c01cb003d0072c00ec01cb004b0072c035401cb00c30072c027401cb007d0072c1e1401cb07870072c000401cb02cf0072c0e9401cb065f0072c02dc01cb02fd0072c0b9401cb06550072c18ac01cb00ef0072c269401cb01fd0072c0c7401cb05e50072c078c01cb006d0072c0c6401cb05cf0072c00441351) (ReplayFast.packedGroup 3 0x8780008021e0186008781d28021e00d6008781968021e0cbe0087805b8021e010e00a582f28029603fa00a580af802960e5a00a5807780296012600a581838029601ce00a5806f8029601c600a5831f802960c8200a5802b80296013a00a5823b802960b6600a582d080296135600a584eb802960d8a00a5817d80296087200a58109802960dbe02768043c307c010f003d0043c00ec010f004b0043c1e14010f07870043c0004010f00c30043c0e94010f006b0043c00dc010f032f0043c0cb4010f065f0043c02dc010f02fd0043c0b64010f02a90043c0394010f00570043c01f4010f009d0043c03ac010f05cf0043c044c010f010f0043c03e4010f05030043c0b14010f06d90043c2414010f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x370052c1e1c014b032f0052c0cb4014b065f0052c02dc014b0ba70052c173c014b08fd0052c0a0c014b00d50052c1794014b01fd0052c057c014b072d0052c03bc014b098d0052c3054014b00e70052c038c014b03030052c0b7c014b03ed0052c11dc014b05a10052c08240ea90087860f8021e007a0087801d8021e0096008783c28021e0f0e) (ReplayFast.packedGroup 0 0x14b03a50052c1e14014b))))
def a15 : List (Nat × Nat) := [(0,0x7f03f01f20f2078830014407d02080b8040011), (1,0xaaa0fe05702880fc02e), (57,0xaaa0fe05402880fc028), (67,0xfe07e03e41e40f106002880fa04c020808002200c), (82,0xaa81c50a004401fc0fc07c83c81e20cc06002740fc07d026010405e02d010004400e004), (97,0x38a14107f03f01f20f2078833c1980a203f013c09804101780b4040011), (106,0x3f01f20f207883841a80cf066032413a092)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x97c8003c00f4000f003b0003c307c000f00010003c17ac000f00250003c0ebc000f065f0003c02dc000f077d0003c1dfc000f07810003c1e0c000f08590003c193c000f06d70003c03d4000f00fb0003c03dc000f01010003c040c000f00070004c17d4001301630004c261c00130a010004c0b8c001302df0004c181c0013004b0004c10fc00130009003dc144c00f702c5003dc2e1400f70589003dc021400f70037003dc00cc00f70bf9003dc26ac00f705f1003dc11fc00f702f5003dc09f400f70213003dc256400f70bad003dc098400f70263003dc2ef400f7093b003dc003c00f7071d003dc2c6c0bb90009842c80026016e0009832f800260efa000983278002601ea0009807b80026004a000984c3800261402000983038002605be000980828002602020009807f800260efe0009836b80026103e000983c0800260bee000981d680026096e00098172800260c560009805d8002610d600098004801ee134a007b8462801ee0bba007b81fb801ee0362007b80d5801ee0d66007b815a801ee117e007b83f4801ee125a007b84d8801ee05d6007b83478032a009700250025c197c0097017b0025c25f4009709890025c1924009700d304f64001e10b20007801e8001e016e0007832f8001e0efa000783278001e01ea000780818001e02020007807b8001e0efe0007836b8001e0f020007801d8001e0002000782fb8001e0eb6000783c58001e183e000782f58001e004a000781d78001e075a0007825b8001e0ef6000785cc8001e000e004b817f8012e010a004b806e8012e1262004b84ef8012e175e004b818e8012e0362004b80d58012e058a004b85348012e17f2004b80788012e03c6004b818f8012e0596004b81668012e0e36004b803b82aea000f02d90003c0c54000f08590003c00f4000f00b70003c197c000f077d0003c193c000f00f50003c0404000f003b0003c307c000f00010003c17ac000f00250003c1624000f00070025c144c0097062b0025c02ec009709a50025c17740097031d0025c0b0c009702ab0398400060076000183bd8000617320001801e80006183e000180008012e05e6004b80338012e00ca004b80318012e00c2004b8025801ee0366007b8061801ee065a007b8197801ee0f0a007b83c3801ee0e1e007b803d8038e075600e383d68038e08fa00e3821e8038e07ea00e385e18038e0bae00e3836d8038e0d6600e3815a8038e0e7200e3847e8038e050600e381538038e114e00e3848f8038e0fee00e3843e8038e0e3a00e381038038e041600e381458038e155e00e385718038e051e02a4803dc01ec01c703490071c283c067d00c380128030e0cbe00c3805b8030e0efa00c383bf8030e0f0200c383c18030e10b200c3846d8030e0c9e00c3807c8030e01d200c380618038e01c6010f80428043e02c2010f84988043e013a010f80518043e015a010f80878044e0c560c3e8087c0b64021f010f0089c112c022703bb0089c0b1403fd010f83bf8043e0f06010f807e8043e05b2010f80878044e0222011381f88044e05520113815e8044e12c6011384958044e056e07428088c0acc15e5010f83bf8043e0f06010f807e8043e0426010f813e8043e0efa010f83c08043e010a010f846f8043e01d2010f80718043e05b2010f836b8043e174a010f801b8043e05ee010f84ce8043e05be010f80058043e1746010f81628043e03fe010f80758043e12b2010f85de8043e1106010f835e8043e0e26010f810681d6201fb06d7007ec0ff401fb03b3007ec0acc18dd00f9821e803e60dbe0c768061c1dfc018706d70061c1e0c018700250061c0b94018702d90061c030c01f3062b007cc269401f300a3007cc03a401f300e3007cc058401f30011007cc26a401f30319007cc07fc01f30c6d007cc0ecc01f303bb007cc09ec01f30213007cc03ac01f3009d007cc267401f30883007cc0b8c122900eb8156803ae0e1a00eb835c803ae057200eb8482825a201d302d90074c1dfc01d306d70074c0b0c01d300a50074c07fc077500e382198038e08de00e381f28038e05660af28061c0b640187077f0061c03a4018700870061c10240187044b0061c0f0c018702b305794029605620c748043c1dfc010f06d70043c0b14019d004b80308012e00c6004b80328012e00ce004b82f28012e18e6004b81b08012e0f0e077e8000c00ec0003003d0000c197c000300b70000c0bf400030c1f0000c0b940003004b0000c1e14000300010043c0bfc010f00370043c021c014b00250052c1c3c014b01b30052c056c014b09870052c015c014b00f70052c0274014b084d0052c24c4014b063f0052c1924014b02fb0052c0214014b00f50052c1ca4014b0b070052c0c1c014b00e70052c038c014b032b0052c07f4014b00a50061c030c01d705b50075c11f401d7043d0075c168c01d706c50075c1b7c01d70213013b4030e0f0e00c3839c8030e0fee00c381618030e065e00c381968030e055200c381588030e01e600c384888030e13f200c383818030e148200c383668030e0d9200c3813a8030e084a00c381c380392014b04330052c16b4014b046f0052c1664014b06c50052c1b7c014b0213013b4021e0002008780258021e0f0e008783c28021e065e008781968021e00760087801e8021e0cbe0087805b8021e183e008781d28021e00d6008780618021e010e00a5817080296002e00a5801080296003a00a5821c80296106e00a58052803ae014e00eb8075803e60bca00f980fe803e60e5a00f98077803e601ce00f9806f803e60cae00f9823b803e60b6600f981f6803e6042600f9836f803e60d6600f981148256a01d703a50075c01ac01d705e90075c2b4c01d700370075c0bfc01d7077b0075c02dc01d702d90075c0aa401d700e50075c173c01d701110075c057401d700eb007cc2eec01f30c0f007cc06f4165100eb81d2803ae060e00eb8073803ae01be00eb823b803ae0b6600eb815e803ae045600eb836f803ae10e200eb8544803ae114a0a3a8072c0a0c01a9) (ReplayFast.packedGroup 3 0x980cb800260012004b82fa8012e009600bb803d802ee087e00bb805d8030e134a00c384988030e0c7e00c383158030e05f600c3807a8030e01de00c382898030e060e00c381958030e10c600c3864a8030e122200c3812c8030e0e0600c382c48030e01ce00c3806f8030e08fe00c382db8030e042600c3836f809c2017702a7005dc0cb40177032f005dc04540177031d005dc04ec017700f3005dc0cac01770721005dc05341631007b80bd825f20097065f0025c1904009706490025c03bc009709a50025c0cac0097031d049940026050600098153800260586000981d78002605b2000980728002603c60009815880026113e0009821f80026063a000984b080026134a00098188800260c92))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7800380026065a00098197800260f0a000983c3800260e1e0009842e80026022e000980ad800260bba0009839c8002611fa0009816180026054e00098141800260fee000983cf800261016000983b7800260ed6000983b3800260ec6000983af800260f5e000983ae800260f2e0009804980026105a0009802b8002601ee0009804e8002602ae) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x780008001e0bee000783ad8001e0f16000783ba8001e007a0007860f8001e0bd6000780128001e075e000781d68001e096e0007832f8001e016e0007817e8001e0642) (ReplayFast.packedGroup 0 0x1e0076))))))
def a16 : List (Nat × Nat) := [(0,0x1fc0fc07c83c81e20c005101f4082011), (3,0x1fc0fc07c83c81e20c00510104040011), (61,0x8e018409a03c010007402800c), (67,0x1c407c83c81e20af0548288124090), (82,0xf907903c41c20c905c028013e092), (114,0x7e03e41e40f1070833c1980c90628274124045), (117,0x4001f20e8070835417009d), (124,0xfe07c83c81c00bb05b828012407e0300078038018), (126,0xfe07c83c81c20bb05b828813809203f0078038018), (136,0x1f20e105b827c13a099)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x65d0027c03b4009f077f0027c1b5c009f07830027c0b94009f038b0027c2b64009f04a10027c0e24009f07b50027c1d8c009f075f0027c1ebc009f075d0027c1e5c009f007f0027c16ec009f003b0027c0c64009f00ab0027c0f64009f02b30027c31bc009f04650027c31c4009f004f002fc00cc00bf005f005bc02a4016f0801005bc230c016f08d7041b402ae05f200ab83c0802ae0cba00ab8631802ae001a0afc803fc0bfc00ff0bc9003fc056c00ff0037003fc029c130d006381778018e15b6006383b28018e05ca00638031801fe00ca007f8033801fe06ba007f804382ae200cf077f0033c1e0c00cf027b0033c095c00cf03570033c31ac00cf034f0033c090400cf08970033c20f400cf06ad04204019606de0065828c80196186e04c88031c060c00c700230031c0bbc00c707810031c073400c7065d0031c1dfc00c706d70031c1e0c00c7077d0031c0b9400c702f90031c194400c700630032c00f400cb01610032c004400cb097b0032c015c00cb007d0032c076400cb0b070032c31c400cb0c630032c262400cb06490032c193400cb06210032c014400cb0a670032c2c2400cb006f0032c21a400cb08370032c306400cb0c0d0032c0acc18dd006383c08018e0cba0063816c8018e0efe0063836b8018e1116006383c18018e0efa006381618018e0562006381558018e1246006384a28018e0d9a006381918018e0e16006383868018e05a2006381698018e04be0063837e8018e00c2006383988018e04960063818e8018e0e06006384df8018e04f2006380ed8018e05da09888030c222c00c307830030c0dbc00c305190030c219400c306eb0030c091c00c307090030c09e400c306f90030c1bd412c1003d83c1800f60efe003d829a800f60aca003d812b800f606ae003d813d800f618d6003d81a7800f60482003d844b800f6107a003d835682102000f00010003c307c000f038f0003c1704000f05370003c30dc000f04eb0003c001c007b0429001ec0054007b0567001ec02c4007b077d001ec0e3c007b0c37001ec13ac007b0007001ec10a4007b0015001ec159c007b0069001ec0e34007b04a3001ec2b54007b076d001ec1ed4007b0763001ec1d7c007b07af001ec1d74007b0797001ec1944007b0783001ec1b74007b0781001ec1974007b0ac5001ec1dac007b0799001ec2154007b05bf001ec1e24007b02d9001ec03b4007b081f001ec00b4007b078f001ec2f3c007b0ab7001ec0aa4007b001b001ec00f400c302e10030c012c00c303190030c2e5400c30b650030c0c6c00c302c70030c091c00c300ab0030c243400c308d70030c26ec00c306cf0030c0bd400c306c10030c06ec00c30a8b0030c205c00c302170030c1a7400c307930030c18141005004b81548012e0f06004b836e8012e05b2004b83bf8012e0dae004b84458012e01d6004b851f8012e0fee004b83858012e0592004b83618012e0daa004b84a98012e0d6e0a36801ec0044007b0069001ec1944007b02e5001ec2994007b0903001ec01f4007b00a7001ec0c6416cd001b83c18006e0efe001b81718006e0066001b82338006e0456001b813e8006e0426001b815e82452002b0783000ac1dfc002b0257000ac0d5c002b027b000ac31ac002b034f000ac0904002b0897000ac24dc002b0203000ac08e40e21000781c78001e186e000782758001e0f06000783bf8001e05ca000781778001e000e00158180800560162001582b38005606ae0015813d8005618d6001581a78005604820015844b80056107a0015835682102000f02ef0003c0e3c000f038d0003c128c000f0ad50003c1db4000f07b50003c1d8c000f075f0003c1ebc000f075d0003c1e5c000f0c370003c13ac000f07810003c1974000f077d0003c03b4000f077f0003c1b5c000f07830003c2b14000f076b0003c00b4000f078f0003c001c002b02e1000ac006c002b0015001ec31ac007b0837001ec159c007b006f001ec2f3c007b0ab7001ec00ec007b0319001ec2d94007b007f001ec020c007b00ab001ec2f34007b08df001ec0f6c007b00d3001ec0acc007b0c6f001ec230c08cd003b8154800ee0f06003b836e800ee05b2003b83bf800ee0dae003b8445800ee147e003b83fb800ee0e16003b8164800ee0d86003b8491800ee0daa003b84a9800ee055a003b8159800ee0d4e0a088016c0e3c005b0c370016c13ac005b07830016c1b74005b02d90016c1df4005b07810016c03b4005b077f0016c1b5c005b088b0016c2b14005b076b0016c0b0c005b02b10016c0aac005b00090016c248c005b09450016c28fc005b05670016c1c2c005b070d0016c0c94005b02d10016c0b4c005b025f0016c0c7c005b00690016c1fdc005b06eb0016c1bf4005b0ab70016c0b5c005b02470016c208c005b02790016c087c08cd000781c78001e071a000782518001e15aa000783b68001e0f6a000783b18001e0ebe000783d78001e0eba000783cb8001e0efa0007861b8001e09d6000783288001e158a000783b58001e0f320007842a8001e0b7e000783c48001e05b2000783c08001e01da00078003800b600fa002d8053800b6165a002d85b6800b6102e002d818d800b6172a002d8004800b60ace002d85b3800b616d6002d815482ada001307830004c095c0013035701274001e071e0007861b8001e09d6000780088001e071a000782518001e15aa000783b68001e0f6a000783b18001e0ebe000783d78001e0eba000783cb8001e0efa000783288001e05b2000785628001e0ed6000785808001e12f6000785328001e156e000781858001e1906000782b38001e0066000780168001e17fe000780348001e08ce000783108001e11720007815e8001e01020007803f8001e12fa000785e68001e06220007858880f6a00030c1f0000c00ec000300010003c17ac000f03af0003c001c001302f30004c019c001300650004c018c001300610004c17d4001303f70004c10fc0013047f0004c1b6c001301110004c02940013077f0004c1c3c0bb9) (ReplayFast.packedGroup 3 0x4f83c08013e0cba004f83be8013e0ca2004f80278017e02c2005f80088017e12f6005f802b8017e00fa005f85838017e0c920c3e8027c0be4009f02ff0027c1dfc009f06d70027c0b94009f004f002fc14d400bf094d01a64013e05f2004f817f8013e05de004f816c8013e0efe004f836b8013e1116004f83c18013e0efa004f81728013e0dba004f80278017e0586005f81588017e0556005f801d8017e1246005f84a28017e10ca005f85e58017e0e1a005f81688017e05a6005f812f8017e0dfa005f81238017e10c2005f83848017e0dd6005f813c8017e043e005f837c8017e0dea005f858882bea009f077d0027c01a4009f06510027c0be4009f02ff0027c008c009f02ef0027c1e04009f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7f836b801fe1116007f83c1801fe0efa007f836e801fe00be007f8161801fe0562007f8155801fe069a007f801d801fe1246007f84a2801fe147e007f812d801fe09da007f8385801fe05a2007f812f801fe02b6007f801b801fe0dfa007f84c3801fe048e007f8384801fe00ae007f813c801fe05da0988802fc13a400bf038b061b4013e0046) (ReplayFast.packedGroup 0 0x7f8011801fe05de007f816c801fe0efe))))
def a17 : List (Nat × Nat) := [(0,0xfe07e03e41e40f10600288082011), (3,0x3880fe07e03e41e40f1070830014407f02600b0040011), (4,0xe203c81e20e807082bc15a0a2), (10,0x1c407c83c81e20af056828813a092), (13,0x7101c20cf066030013a04c02000bc02200f), (22,0xe203f81f20f207883841980c906002b414407f03e8130080030), (29,0x3880f907903c41d00e106782b414409c), (30,0x3880f907903c41980c80600288138090024010005c02c), (37,0xe203e41e40f1074038419e0cc06402b414409d), (39,0x7101fc0f907903c41c20c005101fc0fa04d02000c005e02c014808003a011), (47,0xe203e41e40f106603201800ad0510120080028), (48,0xe204001e40f107583a01c20d806b03501a00c005f02f015c0a802000c005c02c), (49,0x7101f80f907903c41c20cc06002880fe07d026810006002e016008003a011), (50,0xe203e41e40f1066030015c0a202000b8058028), (51,0x3880f907903c41980af0568288138090), (63,0xe203e41e40f107083301800ad051017009a04802000f006002f014008003a011), (85,0x38807d03401340600290100074032011)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x247007dc22bc01f7090f007dc1b0401f70203007dc2abc01f700f7007dc115401f70035007dc15a401f702a9007dc1fdc124d00f783c1803de0efe00f78115803de04fa00f78109803de041a09188074c0b8c01d302e50074c039c01d302d90074c1dfc01d306d70074c1e0c01d300eb0074c012c01d305690074c00d401d304550074c08ac01d3027d0074c084c01d30883048a4015e01de0057802b814d200c302e50030c03bc00c300f10030c019400c300e900304019601de006582008019600ca00f7800a812f201d301610074c03bc01d307830074c1dfc01d30adb0074c1d9401d300110074c03a401ef0491007bc0d6c01ef07b9007bc146401ef040d007bc1ebc01ef027b007bc1d7401ef0797007bc03d401ef097b007bc263401ef001f007bc0b8c01ef08f5007bc00bc01ef044d007bc14e401ef022b007bc084c01ef02bd048a403d615a200f583b1803d60f6a00f583b6803d60ee200f5842a803d60a7600f583c4803d6002200f583be803d60ca200f5816c803d60efe00f5836b803d600fa00f58596803d616da00f5840b803d6063600f585ca803d601ea00f78491803de128a00f78385803de05a206fc807ac01f401eb004d007ac0c3c01eb02b3007ac2ac4078900f183bf803c60dae00f1817c803c6058a00f180678019201df08eb01a0403a6002200e980b0803a60efa00e98328803a605ca00e98073803a617c200e98208803a606da00e983ae803a60f2e00e98074803be05c200ef800f803be003200ef841b803be00de00ef8077803c6009a00f1803e803c614ce00f1817a803c60c9200f184f0803c6079200f1835982a3201df07830077c1dfc01df0ba70077c263401df05690077c0b8c01df08f50077c115401df022b0077c09f401df02130077c0af4122900e98172803a601ce00e98008803a602c200e983be803a60ca200e984bd803a600fa00e9809f803a602ae00e98596803a616da007e8073c005400cd007f80b0801fe0612007f816c801fe0efe007f836b801fe17c2007f8208801fe06da007f82b5801fe157e007f83ae801fe0f12007f83da801fe0f2e007f83b6801fe0ee2007f842a801fe102e007f818d801fe034e007f85ca801fe01d6007f8025801fe0ad2007f80da801fe0272007f838a801fe021a007f8084801fe005e007f85738054a00c302d90030c1dfc00c306d70030c222c00c307830030c018400ff035d003fc14d400ff0519003fc103400ff02c3003fc0ac400ff02ab003fc0d3400ff027b003fc1b7c00ff00eb003fc248c00ff0945003fc1cc400ff0255003fc1c2c00ff02d3003fc2ccc00ff0911003fc1bac00ff0253003fc1c0c00ff021b013c4018600c2007f81c58015a00c307830030c1b7400c302d90030c1dfc00c306d70030c1df400c302c30030c0ac400c302ab0030c002400c309230030c251400c3070b0030c1c3400c302d10030c0b4c00c3025f0030c01840df9005782138015e002a05648027c1e04009f01cd0027c1974009f00070027c1df4009f00ed0027c1dfc009f06d70027c1e0c009f00010027c2b6c009f07650027c307c009f00230027c060c009f004f002bc0c0400af034d002bc01fc00af00b1002bc23c400af0039002bc037c00af0161002bc038c00af000b002bc30dc00af0491002bc0d6c00af07b9002bc1ebc00af075d002bc1e5c00af0005002bc267c00af00570073c31c401cf0c630073c113401cf03c50073c0acc18dd000b80b08002e0046000b83c08002e0cba000b83bf8002e0dae000b83c18002e15b6000b83b28002e090a000b81a88002e0f6e000b83d78002e0eba000b83cb8002e000a000b84cf8002e00ae000b86388002e18c6000b82218002e077a000b8159831ba000b00050005c002c106d00e380468038e00a200e384c48038e01b60740806fc017c0a69007f8177801fe15b6007f83b2801fe05ca007f803f8037e00ca00df80338037e06ba00df804382ae200ff02e5003fc0bbc00ff077f003fc1b5c00ff0301003fc0d3400ff003d003fc058400ff0023003fc1e0400ff065d003fc1e0c00ff0013003fc018c00ff007f006fc0d7401bf0519006fc09ec01bf00bb006fc267c01bf0057006fc31c401bf0c63006fc113401bf03c5006fc0acc18dd00bb81ae802ee06b600bb8248802ee15b600bb83b2802ee0f7200bb83d7802ee0eba00bb83cb802ee05c600bb8017802ee0a7200bb8167802ee02aa00bb8420802ee04960b94803fc008c00ff02ef003fc0b6400ff02e5003fc019c00ff036f003fc2f8400ff036d003fc1d7400ff0797003fc00c400ff0057003fc267c00ff002f003fc15a400ff02a9003fc00ec00ff02c1003fc2e5400ff07f7003fc0b1c124d003181b7800c60f020031832e800c60efe0031836b800c60f0600318638800c618c60031822a800c6079200318159831ba005f00310017c00bc106d006380118018e021a006383168018e0c420063852b82c1a009f00070027c060c009f00230027c1e04009f065d0027c0b64009f00010027c2b6c009f07650027c307c009f00630027c013c00ff007f005dc0584017700bb006fc0b1401bf00c3006fc0d7401bf0491006fc0d6c01bf07b9006fc1ebc01bf075d006fc1e5c01bf00b7006fc015c01bf0c71006fc318c01bf044d006fc0f1401bf022d00ff4030e186e00c384698237201770161005dc008c01770781005dc19740177077f005dc1b5c01770783005dc2b6c01770765005dc1cbc01770485005dc0d44017707b7005dc1ebc0177075d005dc1e5c017700b7005dc015c01770c71005dc318c01770443005dc0ef4017702b30637402de14ca00b784bd802de00160bfe803fc0b6400ff077f003fc1b5c00ff088b003fc1e0c00ff077d003fc2b6c00ff0765003fc01fc016f035d005bc14d4016f0ab9005bc0b0c016f02b1005bc248c016f0945005bc1b34016f06d1005bc1c2c016f070d005bc0b44016f02d3005bc097c016f0263005bc1bf4016f06eb005bc2564016f02d7005bc2044016f0221005bc093404f1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x10180858294201ff02e5007fc03bc01ff00e7007fc2afc01ff07b5007fc1db401ff0771007fc104401ff077d007fc194401ff0781007fc073401ff02d9007fc03b401ff077f007fc012c01ff0569007fc03ec01ff0455007fc065401ff09f3007fc2dfc01ff07fd007fc02f401ff01b9007fc1d3400fd00fb83bf803ee0dae00fb8075803ee0efa00fb83c0803ee01da00fb83c1803ee045600fb8088803ee04fa00fb8109803ee110600fb85e8803ee0e2600fb8175803ee04ca00fb83a7803ee185209448074c0b9401d300e70074c0db401d30be10074c1d7401d307970074c1e0c01d306dd0074c1dfc01d306d70074c0d3401d302d90074c0b8c01d300e9007dc0b0401f70b95007dc0b1c01f7) (ReplayFast.packedGroup 2 0x1c601de00718172801c601ce00718208801c601d2007180b0801c60efe0071836b801c6069a007183be801c60ca2007183c1801c6133e00718026801c600ba007180f6801c600fa0071809f801c602ae0071807f801c60632007185ca801c6115e0071817a801c6136600718038801fe00fe010180d6804060d3a))))
def a18 : List (Nat × Nat) := [(2,0x5540248044014009), (5,0x3880f907903841800a805102480fa04d024810005002000e804401c00a), (23,0x554027804401e004), (24,0x7102380f907903841800ae05101f409a040017008003a011), (39,0x7101fc0fc07c83c81e20e106002880fe07d016008003a011), (43,0xe203e41e40f1064030014404802000b805801c), (48,0x7101f80f907903c41c20cc06002880fe07d026810006002e0160080038011), (49,0xfa04d02480f005202000e8044010005), (50,0x1c407c83c81e20cc06002a014404001700b005001c), (56,0x7101f20f207883841980c005802b41500a203f81f409a04902000b805202000e0044018008), (91,0x5540880140092030017808002200c), (93,0x7c83c81e20e106002f81760b005782b0144040016004401e004), (97,0x1c407c83c81e20cc05682a4144028), (111,0xe203e41e40f106603201800a20240100058028), (113,0xf405c01f00f007602f010007401800b), (115,0x3880f907903c41980af0568288124090), (119,0x1c4060024c08001c), (120,0x1c407c83c81e20cc06002a4144092048010005c02c), (122,0xe204441f20f207883841800ac051012408003001600a4040011), (123,0x3880e104f827411c087), (125,0x1ac438811808003e41e40e807083201800ae054027c13a09203f813c09204001c0080022008)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x830078c03a401e3097b0078c263401e302e10078c007c01e302e30078c00cc01e30bff0078c303401e3022b0078c09f401e302130078c245401e308310078c0ae4110500e983be803a60ca200e98184803a60f0200e98076803a6158a00e983b5803a600fa00e98053803a6165a00e985b6803a6187600e9818c803a6009600e983d3803a60b8600e9842a803a60f1200e9840b803a6011e00e980db82142010700110041c1df4010700690041c0584010700ef0041c305c0107042b0041c00ec010703190041c2d940107007d0041c02dc0107098d0041c007c17fd006180778018605b2006183bf801860dae00618445801860f06006183be8018615b6006183b28018600c20083806f8020e0586008381588020e1246008384a28020e0d9a008383688020e0e16008383868020e05a2008381698020e04be008381318020e0dfa008383758020e05ae008380388020e1572008382068020e12b20083810d8020e102200838126809e200e307830038c0b5c00e3088b0038c030c00e302470038c100400e3021b013c4018605fe006183bf801860dae006181728018605f200618014801860a6a006184a680d32005300ef0014c0b640053077f0014c1b5c005307830014c1b74005300830014c0b840053001f0014c00a400c300190030c018400e300e90038c01c401e300f10081c0b0c020702b10081c0d34020709230081c2514020702510081c1b440207070b0081c0b440207090d0081c091c0df900f183be803c600d200f1856c803c6094200f181c4803c60b7600f183da803c6009600f183b1803c6063200f183af803c6127e00f183d7803c600fa00f183ae803c60f2e0c688074c0bfc01d3077d0074c1e0401d300ed0074c1dfc01d306d70074c0b9401d30b6b0074c06fc01d300370074c029c01d3080f0074c31a401d3098d0074c306401d302df00324018601de006183be801860f020061807680186182e00618030803a618d200e9805382daa010707830041c1b74010700ef0041c0b640107077f0041c1b5c0107088b0041c1df40107003f0041c0184010700710041c01fc010700830074c0b0c01d302b10074c03ac01d30a3f0074c248c01d309450074c1c2c01d302d10074c0b4c01d3025f0074c1bf401d306eb0074c091c01d307090074c086c04f1008383be8020e00d20083817c8020e0f06008383bf8020e05ca008382dd8020e00960083818c8020e1206008381718020e0066008382328020e04560083813e8020e04260083815e8245200ff02a9003fc0aac0b750071816c801c605be00718006801c600ca007181ec801c607ba00718161801c601d600d48032c0acc00cb06b30032c08bc123d0061821380186085600618161800ea007f077d001fc1e04007f00ed001fc056c007f0b6b001fc00dc007f00a704c34004e01de001383c08004e039a0013816c8004e0efa001380768004e0efe0013836b8004e1116001383c18004e15b6001383b28004e05ca001380788004e00ca001383288004e00c2001381808004e0026003f81a6800fe00ae003f80b0800fe00e2003f8568800fe0922003f829d800fe06b6003f83dc800fe0a32003f8206800fe0ec6003f83c4800fe0f5e003f813d800fe0dbe003f83da800fe0eba003f83b6800fe0f2e003f83b8800fe10aa003f803f800fe007e008384cf8020e05c20083800f8020e00320083841b8020e00de008380748020e0582008385ca8020e112e0083818d8020e0496008384208020e01fe008382268020e0086008380808020e0a72008381548020e152a008383818020e04f2008381768020e1186008380418040e1496010383a68040e024e08168080c048c020301950080c292c132d00ff836f803fe045600ff854482d6a01d3077f0074c1e0c01d3027b0074c010401d305390074c0b3c02a9004182068010601de004183be801060f020041807680106024600418020803a6089a00e980ca803a6008600e985258265a0083077d0020c0bc40083022b0020c02ec00830c4b0020c010414b1003f8568800fe0ec6003f83da800fe0eda003f83b8800fe10aa003f83c1800fe081a003f836f800fe0efe003f813d800fe0a76003f83c4800fe0efa003f8328800fe01de003f83c0800fe01da003f836b800fe1116003f840f800fe00fa003f8066800fe01d2003f818c800fe0582003f85ca800fe112e003f818d800fe0496003f8420800fe126e003f817b800fe04c2003f83a6800fe1366003f840b800fe05ea003f80e1800fe0196003f807f800fe0a72003f8102800fe0e4a003f8226800fe0d6e003f801f804060daa010181e28040605aa010181178229a01ff0809007fc048414a500e98026803a615a200e983b1803a60f6a00e983b6803a60ee200e9842a803a60efe00e983c1803a604f600e9829d803a60f1200e98206803a601de00e98172803a6017600e98226803a601d200ff829c803fe059e01548074c01f401d301ed0074c017401d3077d0074c194401d307810074c03b401d3077f0074c065401d309f30074c2dfc01d307fd0074c02f401d301b50074c06e401d3074d040b402ee0efe00bb836b802ee05b200bb8075802ee0f0600bb83be802ee05e200bb8115802ee042600bb8441802ee189600bb8389802ee05d600bb8132802ee12be00bb81878251200ff077f003fc1e0c00ff027b003fc0b8c00ff00bb003fc0b6c00ff007f0074c14e401d302cf0074c055401d308410074c092c1729007f8171801fe06b6007f8248801fe15b6007f83b2801fe0f72007f83d7801fe0eba007f83cb801fe0f06007f83bf801fe0efa007f81a3801fe006a007f8124801fe089a007f807b82aba00e300ef0038c0b6400e3077f0038c1b5c00e307830038c0b9400e306dd0038c039c00e30be10038c104400e3036d0038c1d7400e307970038c01c400ff02e1003fc007c00ff0019003fc20dc00ff02dd003fc213c00ff02c9003fc0b1c00ff06fd003fc2e5400ff02d1003fc251400ff094b003fc1d0c00ff06d3003fc086c1515) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8c28047c08ac011f02bd049540236027e008d80538023603da008d842a8023602c2008d83c080236039a008d83be8023601da008d83bf80236037e008d801b802361376008d84c78023600ea008d803b80236017e008d804780236011a0103841b8040e0e32010384f88040e102e010380868040e0322010380d68040e0c66010385268040e13460103833982c9201eb02df007ac003c01eb006501de403c602c200f18077803c615b600f183b2803c6002200f18041803c6092200f181ad803c60f7200f1807a803c60f5e00f184bd803c6131a00f183ae803c6003e00f183cb82ffa010700110041c1df4010707810041c03b401070bcf0041c0584010700ef0041c1e0c0107077f0041c1b740107) (ReplayFast.packedGroup 2 0x40e0552010380618040e0802010383c18040e0dba010380778040e05b2010383bf8040e04fa010380478040e00e207428029c017400a700bf0029c01d400a700bd0029c20dc00a7005304c9402fe014e00bf802e802fe05fe00bf846b802fe132200bf841b802fe01a6))))
def a19 : List (Nat × Nat) := [(9,0x3880fc07c83c81e20e1066030014407f03e813408002e0160080038011), (20,0xe203f01f20f207883841980c005682880fe04d024010006002f0148080038011), (31,0x38807f027813406002f014808002200c), (32,0x3880f907903c41d00e1066030017c0ac04801fc09e04902000b004c02000e0038010007), (41,0xaa811105d82dc07c03b01b80c005e02000f804401c004), (48,0x7101f80f907903c41c20cc06002880fe04d024010006002f0160080038011), (50,0x1f20e105c0274132088), (56,0x7101f20f207883ac1b60cc06002f81780ad051010005001c), (63,0x3c41c20d10600138090040), (65,0x7101f20f207883841980c005682880fe04d024810006002f0148080038011), (70,0x1d58d625540e204440fe07d02781340920300178044018008), (71,0x4001c20d8068033c13e09d), (93,0x38811807c83c81e20e8070833017c0ac04f82741240900160080038008), (95,0xaa811105d80f807603701800bc04c02000f804401c004), (116,0x7102220f907903c41c20cc06002b414409d03f813809204001800bc052011), (120,0x7101f20f207883841980c005101fc09a04902000c005e02c0148080038011), (122,0x3e41c20c005c02a013a04902000a0022009), (127,0xe105d82bc14409f04e824811e08c), (128,0x1fc09e04901f009804001f00b0038010007), (129,0x7101f20f207883ac1c20cf066030015a0a204f810005001c)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7970009c004c003305b9000cc004400330bd9000cc25ec0033098b000cc2c04003302e3000cc2adc003302cf000cc0064003f0319000fc2e54003f09a9000fc092c003f0081000fc028c003f083f000fc2694003f09ab000fc2314003f02f7000fc2394003f00d3000fc070c003f0a2d000fc201c003f060d041b4006606160019800880066158a001983b5800660f320019842a800660042001983be800660ca200198315800660f020019832d8006605fa0019816c800660efe0019836b800660e620019818e800660e7e001984d280066013e0019805180066165a001985b68006614ce001984d4800660f4a0019805e800660266001983858006615520019849180066056603da8009c1dfc002707830009c09ec0027038f0009c0be4002702fd0009c0b64002706d70009c222c002702e50009c0b0c002702b10009c0aac0027034d0009c248c002709450009c1cc4002702550009c1b340027070b0009c1c34002702d30009c2ccc002709110009c1bac002702e30009c094c002707030009c2bb4002702790009c0f6c002706f90009c1bd41621000780008001e183e000781728001e000e001380098006607260019829e80066186e001980738006609e2001982b68006601620019800c8007e01060028800cc0e4c00330391000cc129400330779000cc2e6400330855000cc1dc40033076d000cc1ed400330763000cc1d7c003307af000cc1d7400330797000cc02c40033077d000cc01a4003302ef000cc008c0033003f000cc17140033003b000cc0c64003302c3000cc16f400330161000cc2d940033007d005b4004e000e0013816c8004e0efe0013836b8004e0f02001383be8004e00020013856d8004e0eca0013860f8004e05ca001380e68004e009e001380778004e00260019801980066060200198058800660072001981a68006601be001980b08006600b600198568800660922001981ad800660f720019855c80066081a001983b1800660f5e0019816280066116a00198081800660f6a001983ae800660eda001983cb8006600e2001984cf80066003e0019800c80106106e0041803a8010600820077856b801de0552007780aa801de1252007783fb801de10920077813181caa00e30ad10038c1d8c00e307b50038c1db400e3040d0038c03bc00e302d90038c1dfc00e306d70038c1df400e302e50038c013400e3005d0038c07b400e300bb0038c113400e300610038c2b5c00e302a90038c27d400e3030f0038c0acc00e30a7101e24016e02c2005b80778016e05b2005b83bf8016e0dae005b83c18016e15b6005b83b28016e0dba005b80618016e0802005b82428016e06a2005b83db8016e01ea005b83d78016e0eba005b83cb8016e00b6007184cf801c605c20071800f801c600320071841b801c605ba00718427801c6059200718163801c6172a0071837e801c605a2007184a2801c61296007183a1801c60da60071810d82a2a00b700c3002dc100400b70071002dc13b400b702ff002dc013400b7005d002dc07b400b7005b003bc01840885007183bf801c60dae007181a6801c605b200718154801c6009600718160801c6172a007183fb801c6058e09268030c1df400c307810030c03b400c3077f0030c06fc00c301950030c1fec00c307fd05bf4016e0186005b82008016e0f06005b836e8016e0efe005b836b8016e069a005b80778016e05b2005b81158016e04fa005b81098016e00b6006185ca8018600e200618457801860e8600618367801860da2006184b38018612920061815c8018605a606ea802dc1df400b700c3002dc1dfc00b70111002dc0ef400b70653002dc2b3c00b70763002dc1ed400b7076d002dc1dc400b706d7002dc03d400b702d9002dc012c00b700fb0276400ce183e00338000800ce000e00338027800ce002600338077800ce0efa003383c0800ce01da003383bf800ce0dae003383c1800ce15b6003383b2800ce05ca00338030800ce02c200338078800ce00ee00338248800ce06b6003383dc800ce157200338206800ce0f5e00338162800ce0eba003383cb800ce0206003380198016e003e005b85ff8016e131a005b80268016e00a6005b805d811320067077f0019c1b5c0067040d0019c040c00670ad10019c1d8c006707b50019c1db4006707710019c0b140067053b0019c1e24006701610019c03bc006702e50019c02dc0067004d0019c0174006701ed0019c029c006701d90019c023400670ad70019c02ec0067044d0019c00cc00b70781002dc197400b7077d002dc03b400b7077f002dc1b5c00b70783002dc041400b700bd002dc264c00b708f9002dc034c00b70193002dc263c00b7031f002dc079400b5010583c0804160cba010583be8041601da010583bf804160dae010583c1804161376010584c880416063e0105806980416132a010584568041603ca005a805dc1e0c0177077f005dc09f401750103816f8040e001e0103803280f1200ef0161003bc03bc00ef077d003bc1e0400ef00ed003bc1dfc00ef06d7003bc1e0c00ef0adb003bc1d9400ef06dd003bc030c00ef0401003bc121400ef0351003bc1edc00ef07af003bc1d7400ef0797003bc03d400ef00770081c0b840207001f0081c006402070bff0081c20dc0207098d0081c01d4020700a70081c014c020709bb0081c110c020701bf0081c08ac0207027d0081c084c020704ed0081c2a24020708310081c0ae41131007783bf801de0dae00778061801de08020077807a801de159e007783b1801de0f6a007783b6801de0ee20077842a801de01de007781a8801de090a0077856d801de0eca007783db801de0f5e007783ae801de0f2e00778277801de0f12007780b0801de06120077805b801de011a00778276801de00960077818c801de172a0077818d801de020600778221801de006600778053801de0efa007783c0801de01da007783c1801de0efe00778029801de021a00778082801de102e007780dd801de00ee09ba8082c06b4020b069d0082c18cc14a1) (ReplayFast.packedGroup 3 0x2c3000fc0ac4003f02ab000fc0d34003f0731000fc248c003f0945000fc0954003f031d000fc1b4c003f0323000fc1c2c003f0265000fc2694003f07c1000fc2ccc003f009d000fc1874003f02e3000fc0f7c003f098b000fc0b7c12d900198010800660cb6001980e6800660366001980c180066134a001980508006603ba00198583800660c9a09be8009c00840027077d0009c19440027062b0009c0be4002707810009c196c002700ed0009c207c002707830009c1dfc00270ac50009c1dac0027038d0009c16fc00270ad50009c1e640027038f0009c128c002705c10009c159c002707890009c1db4002708550009c09ec002707770009c1ed4002707630009c1d7c002707af0009c1d740027))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x13832d8004e158a001383b58004e0ede001380108004e0026001f800c8007e0ef2001f82e38007e0ada001f800f8008e0b7a002380b08008e03ee002380088008e12f60023803e8008e013a002385b68008e134a002380d582ca2003f0021000fc1df4003f0651000fc18ac003f0781000fc196c003f02d9000fc1dfc003f06d7000fc207c003f) (ReplayFast.packedGroup 0 0x1383be8004e0ca2001383158004e0f02))))
def a20 : List (Nat × Nat) := [(3,0x1c407f03f01f20f207883841800a203f80b0040011), (9,0x3880fc07c83c81e20e1066030014407f02000c005c02d014808003a011), (12,0xfe07d02680ec06002d012008003a011), (48,0x7102fc11e04f01fc0f404f017808003e011)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x23856d8008e157e002383dd8008e0062002382648008e0f6a002383af8008e00b2002380a08008e03b6002381628008e0eda002384d18008e137e002383b88008e0212002383218008e0c9a002381918008e1246002381598008e18560b40800ec0e2c003b0565000ec021c09d1001183c0800460cb60011817e800460efa00118076800460efe0011836b80046103e0011856d800460eca00118172800460022001d8009800760032001d801280076039a001d80d980076002e001d807780076003a002380b08008e0046002b8043800ae090a002b81a8800ae09de002b8200800ae159e002b83db800ae0f12002b807a800ae0ec6002b83d7800ae12f6002b83da800ae0eba002b804e800ae019a002b80ec800ae0eda002b83cb800ae134a002b8498800ae0ee2002b831f800ae0c96002b8317800ae0c62002b8044800ae0116002b842a800ae137e002b840b800ae106e002b80ba800ae02fe002b80e1800ae00f2002b8592800ae008e00ca8011c0584004707810011c005c004700ef0011c06cc004701cd0011c00940047065b0011c1df4004700ed0011c1dfc004706d70011c207c0047036d0011c15ac00470abf0011c2f84004704110011c1e24004707b50011c1d740047076d0011c1e5c004707710011c21540047001f0011c25ec0047009d0011c0334004701d90011c2694004709310011c18fc0047064b0011c18bc004706310011c02240047008b0011c26fc004708170011c20dc004701750011c05fc004701c30011c01e400470b250011c011c0195001f816f8007e001e001f803280f22003b00ef000ec0074003f0087000fc1004003f001f02744007601de001d816c800760efe001d836b800761116001d83c1800760efa001d8208800760aca001d8011800760dbe001d8161800760562001d8075800761246001d84a2800760da2001d83858007605a2001d81698007604be001d8131800760dfa001d83758007614da001d816b800760436001d840880076049a0278800cc0e4c0033056d000cc021c09e10017832d8005e039a001780d98005e03060017800c8005e0c92001783258005e160e001780ed826fa0027038f0009c159c002700870275400460f020011832d800460efa00118562800460ed6001183b7800460c560011832880046002e00118012800460026001180b08004603ee001180088007612f6001d803e80076013a001d85b680076134a001d80d5800760366001d83bc804f200270013000ec03bc003b02f9000ec0bf4003b077f000ec1b5c003b02e5000ec008c003b001d0015c10b40057001f02de400760efe001d83c18007605ca001d836b8007605fa001d817c800760046001d813d80076002e001d8012800760026001d8077800760efa001d8328800760c56001d83c0800760cb6001d816c80076039a001d80d980076134a001d804f80076013a001d80518007603ba001d800e800ae003e002b856c800ae0942002b81c4800ae0f6a002b83b1800ae0ebe002b83d7800ae0eba002b83cb800ae001a002b84c5800ae12f6002b8580800ae1352002b84d3800ae05c6002b8185800ae0b76002b817b800ae00de002b8167800ae0052002b841f800ae08ca002b8125800ae0492002b8015800ce0f2200338019800e60632003980758227a006705bb0019c1dfc006706d70019c0a7c006702a10019c1fb4006706a90019c1d24006700650019c0c3c00670ab101ec4003605be000d8006800ce00ca03d88011c25340047034d02b24007601de001d816c800760efe001d836b800761116001d83c1800760822001d82138007604f6001d8161800760562001d815580076069a001d8398800761246001d84a28007604aa001d8366800760646001d8385800760e1a001d8169800761666001d84df800761222001d83758007604a6001d8188800760e06001d84b0800760df20278800bc004c002f00ef000bc1df4002f0651000bc18ac002f02f9000bc1e04002f065b000bc0bf4002f00ed000bc207c002f0783000bc1dfc002f0ac5000bc1dac002f038d000bc16fc002f0ad5000bc1e64002f04a3000bc1704002f0567000bc10a4002f0789000bc1db4002f0855000bc09ec002f07b5000bc1d8c002f075f000bc1ebc002f075d000bc1e5c002f001f000bc16e4002f0011000bc2f64002f0023000bc005c003b001d0019c20dc0067006f0019c2e9c00670a6b0019c300c00670ab70019c028c006700d10019c00a4006704670019c010c006708c30019c032c006700d30019c26bc006708e50019c23d4006706950530400a6045600298109800a6040a0029815e82452004705c10011c2b140047076b0011c1e64004708550011c16fc004707890011c0bf40047001f0011c16e400470bd90011c00440047038d0011c128c00470ad50011c1db4004707b50011c1d8c0047075f0011c1ebc0047075d0011c1e5c0047077f0011c1e0c0047027b0011c1df4004706510011c18ac004702f90011c1e040047065b0011c03b40047081f0011c262c0047097b0011c2c04004702e30011c0c2c00470ab70011c0b3c004700230014c0c64005302bf0014c2e54005309a90014c092c005300a30014c20fc005309a50014c2314005302f70014c08e4005308e50014c070c005308070014c1834005307910014c0a44005302a10014c0a8c005302bb03a84008e158a002383b58008e156e002381678008e06160023817e8008e003e002382dc8008e0efa002383288008e0c56002383c08008e0cb60023816c8008e0efe0023836b8008e01d6002383988008e113e0023818e8008e0e7e002381508008e134a002383828008e013e002380518008e0dfa002385338008e1352002383858008e017a002380998008e1246002384af8008e056603da800fc1e0c003f06df000fc1dfc003f027b000fc0b64003f06d7000fc222c003f02c3000fc0ac4003f02ab000fc03ac003f0731000fc248c003f0945000fc1c2c003f02d3000fc2444003f06eb000fc092c003f0703000fc086c04f1) (ReplayFast.packedGroup 3 0x77f0005c1b5c0017034d0005c0074001701b30005c1e04001701cd0005c196c0017077d0005c03b4001707830005c060c001700230005c0094001700310005c00cc001709ad0005c0bec001700d30005c2624001701db0005c2bdc001708690005c021c0017002b0005400ce030600338050800ce03ba00338583800ce0c9a09be8018c060c006306490018c192c00630b070018c076c137d002b8171800ae06a2002b8242800ae15b6002b83b2800ae0f6e002b83d7800ae0eba002b83cb800ae0efe002b83c1800ae04f6002b83be800ae1082002b81a3800ae059e04ec8012c196c004b00890012c0144004b07410012c036c1311002380c18008e02c20023816c8008e0efe0023836b8008e0efa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x76d001cc1dc40073077f001cc1b5c007302d9001cc03ac007306df001cc07340073077d001cc03b40073088b001cc05d40073017f001cc2ba400730b25001cc1bac007301c5001cc086c00730279001cc1bdc00730023001cc115400730035001cc22b400730193001cc15a4007301ef001cc05540073031f038c4008e045609148005c0b940017) (ReplayFast.packedGroup 0 0x1cc0b8c00730781001cc1e0c007300d3001cc0bec00730abf001cc1ed40073))))
def a21 : List (Nat × Nat) := [(5,0x7101f20f207883841800b005101fc0fa04d02000b805a028010007402200c), (6,0x3e41c20c806002e013a04802000a4022009), (8,0xe203f01f20f207883841980c005101fc08003001700b4040011), (9,0xe203e41e40f10660300144090026010005c028), (11,0x7f03e8134076030016808003a011), (12,0xe203f01f20f2078830014409003e010005c028), (14,0xe203e41e40f10640300144090024010005c028), (15,0x3e41c20c005c02b813a04902000b8022009), (17,0x3841bc0be04f827413408e), (18,0x7a02e00f807602d010007401800b), (20,0x38419e0be05d82bc13e09d), (21,0x3880f107083001600af05502a014409202000a002200f), (24,0x7d03d01b009a03c012808003a011), (25,0x12d03e81e80d804d01e008003a011), (28,0x3880f907903c41d00e106002f81600ae04e82480fe07d02e813408002e015808002200f)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x75f0010c001c0043000b0010c0034004304eb0010c0b14004307810010c1704004301cd0010c2b140043076b0010c1e64004308550010c16fc004307890010c00440043038f0010c0214004300af0010c0bfc0043065b0010c0bf4004302d90010c1df4004300ed0010c1dfc004306d70010c1e0c004300210013c29dc004f07ff0013c119c004f02ed0013c0144004f027d0013c0074004f05b90013c0014004f001f0013c24c4004f00a10013c027c004f009d0013c262c004f02e30013c2ffc004f096b0013c1884004f02090013c0994004f097d0013c314c004f09450013c06041851001f83c08007e039a001f80428007e0cb6001f83be8007e01da001f84728007e17f6001f809b8007e03aa001f80548007e015a001f84be8007e0c9209aa800ec1e0c003b077f000ec09f4003b02c5000ec0b64003b06d7000ec222c003b077d000ec0ac4003b02ab000ec0294003b0a41000ec2514003b0227000ec1b34003b06d1000ec1c2c003b070d000ec0b44003b0263000ec1d14003b06fd000ec29b4003b02d7000ec2044003b024d013c400360f02000d804280036015e000d817f800360cb6000d817e800360efa000d8076800360efe000d836b8003605ca000d817c800360c56000d8328800361802000d84a680036069a000d800880036150e000d80518003614ea000d861f8003613c6000d8006800760b7a001d800b8305a0023038d0008c2b540023038f0008c128c002307970008c1db40023075d0008c1ed4002307af0008c1d8c0ebd000b83c08002e0cb6000b817e8002e05b2000b83bf8002e0dae000b83c18002e0efa000b856d8002e0eca000b81728002e0022000b81808002e016a000b80138002e069a000b80098002e0032000b80e68002e0366000b800e8002e02c2000b80058007e01de001f800f800ae04f6002b8043800ae090a002b81a8800ae09de002b8200800ae159e002b83db800ae0f12002b807a800ae0ec6002b83d7800ae0eee002b83da800ae0eba002b83b6800ae0f2e002b83b8800ae10aa002b801a800ae0632002b8160800ae057e002b85ca800ae112e002b8125800ae126e002b8015800e604c600398473800e600ba0039804e800e6026a0039809f800e603b20039802c800e6008a003984d6800e601a600398044800e600720046802cc0ab400b3070d04a44011e137e004784d18011e06460047834e8011e021a004784a48011e0f4a0047841b8011e061e0047809382732006b00b5001ac0b94006b0087001ac0d44006b0485001ac2b6c006b0765001ac1edc006b07af001ac1d74006b0797001ac1dfc006b06d7001ac03d4006b0783001ac09ec006b0161001ac06cc006b0027001ac0c04006b0781001ac196c006b02d9001ac03ac006b0047001ac0114006b09ad001ac0274006b08e7001ac0b8c006b0041001ac110c006b0035002cc13b400b302cf00aa401160366004583c080116039a0045805a801160cb6004583c18011605ca00458325801160c5e0045802280166137e005980ec8016611ce005981718016611ea005980208110a008b00b50022c2b3c008b07630022c1ed4008b076d0022c1dc4008b07830022c1b7c008b02fd0022c1df4008b07810022c03b4008b02e50022c0c44008b01750022c05fc008b0ae90022c2c94008b06eb0022c086c008b004d0022c110c008b0045002cc064c00b308f50027c0b94009f08e70027c0174132d004d84418010a008f077f0023c1b5c008f02d90023c03ac008f00b50023c0b94008f00870023c0d44008f04850023c2b6c008f07650023c1edc008f07af0023c1d74008f07970023c03d4008f07830023c09ec008f01610023c06cc008f07810023c0734008f00270023c0c04008f065b0023c0bf4008f077d0023c0bec008f00d30023c0224008f002b0023c239c008f004d0023c0174008f013f0023c0764008f00390023c268c008f09bf0023c0434008f064d0023c0c8c008f08370023c248c008f09e10023c0acc077900398567800e60ec6003983da800e60eda003983b8800e60f060039836f800e60efa003983c0800e601da00398445800e60622003980ba800e602fe00398574800e6164a00398375800e604360039813c800e60dee00398021800e6115a0442800fc0c04003f00b5000fc009c003f02e5000fc004c003f000b000fc03bc003f077f000fc1b5c003f034d000fc0074003f02d9000fc1df4003f0adb000fc0db4003f0abf000fc1eec003f0be1000fc1044003f04c9000fc1ed4003f075f000fc1d74003f001f001cc0b140073076d001cc1e5c00730771001cc011c007306d1001cc0bd400730923001cc00e4009f030f0027c0acc009f009f0027c2d04009f0c290027c194c009f061f04c24011e0f060047836f8011e0efe0047836b8011e0efa0047851c8011e12aa004784898011e04c6004784a28011e1296004781598011e0e86004783698011e12420047815b8011e043600478350825920073077f001cc1b5c007302d9001cc02d4007304c9001cc0b14007300eb001cc0c04007308b5001cc007c00730161001cc06cc00730781001cc073400730027001cc196c007302fd001cc1e0c0073077d001cc0b94007309ad001cc0bec007300d3001cc0224007300390023c239c008f004d0023c0174008f013f0023c0764008f00470027c268c009f09bf0027c0434009f064d0027c0c8c009f08370027c248c009f09e10027c0acc07910047855f8011e0f6a004783b68011e0ee2004783c18011e0dbe004783be8011e0f02004780768011e1116004781888011e02ea004780bf8011e15d2004785928011e0dd60047810d8011e04f20047837b8011e008600478456811520087022b0021c008c008708310021c2084008706ad0483400e60efe0039836b800e605b200398075800e6003e003980b0800e60f02003980e6800e60f0600398171800e60072004380208010e08aa0043847a8010e021a004384d18010e03c2004385318010e0c9a09be8020c08ac008302130020c220c1229) (ReplayFast.packedGroup 3 0x7c0034001f04eb0007c1704001f038f0007c1e04001f00850007c02bc001f077d0007c03b4001f077f0007c1b5c001f00270007c16e4001f000f000dc006c0057009d0015c029c005709310015c04dc11c9001b85628006e0ed6001b85808006e1316001b800d82ada001f02df0007c003c0057006501ed4009e0efe0027836b8009e05b2002781628009e01d6002783af8009e0efa002783c08009e01da002781588009e069a002785f28009e01aa002785208009e128a002786298009e156e002783688009e04c6002785758009e037e0027801b8009e1602002780538263a004300010010c307c00430ad50010c1db4004307b50010c1d8c0043))
def a22 : List (Nat × Nat) := [(5,0x7101f80f907903c41c20cc06002880fe04001700b4040011), (6,0x7101f80f907883841980c005101fc08002f01680a4040011), (7,0xeac70334397e03880fc07c83c81e20e1066030014409d03f813008002f016808002200c), (8,0xaaa0cc0600288098040), (14,0x3880fc07c83c81e20e106603241520a204f8268124028), (15,0x75638187101fc07f03e81b406002f016808003a00c), (16,0x3880fe07e03e41e40f1070830014407f026008003a011), (32,0xf2070835017c0bb04f827412408e), (33,0x3841bc0dc06602f81780ac04f8274134090), (38,0xf207083701a80cc05f02f015809f04e8268124090), (39,0x1780a003e01880b404001f00b004401c008), (44,0x2000f907b03841aa0b8)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1639 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1639 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 3, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1639 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<131) : outRef i%2≠0 → outRef i/2<1639 ∧ newAt (outRef i/2)=i := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<131 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<131 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<131 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<131 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<131 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<131 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<131 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<131 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<131 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<131 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<131 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<131 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<131 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<131 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<131 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<131 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<131 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<131 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<131 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<131 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<131 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<131 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<131 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<131 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<131 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 39, newAt (1600+i.val)<131 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1639) : newAt i<131 → wantedMask (newAt i)=get4 s23 i := by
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
  · by_cases he13_19 : i<1216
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
    · by_cases he19_22 : i<1408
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
      · by_cases he22_24 : i<1536
        · by_cases he22_23 : i<1472
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
        · by_cases he24_25 : i<1600
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg0 : ∀ i : Fin 64, outRef (0+i.val)%2=0 → outRef (0+i.val)/2<8020 ∧ wantedMask (0+i.val)=rootMask (outRef (0+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg1 : ∀ i : Fin 64, outRef (64+i.val)%2=0 → outRef (64+i.val)/2<8020 ∧ wantedMask (64+i.val)=rootMask (outRef (64+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg2 : ∀ i : Fin 3, outRef (128+i.val)%2=0 → outRef (128+i.val)/2<8020 ∧ wantedMask (128+i.val)=rootMask (outRef (128+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldEq (i : Nat) (hi : i<131) : outRef i%2=0 → outRef i/2<8020 ∧ wantedMask i=rootMask (outRef i/2) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H2_R2.H1 := by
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
