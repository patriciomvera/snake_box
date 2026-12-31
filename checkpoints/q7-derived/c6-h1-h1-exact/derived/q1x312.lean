import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2_H1_R2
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
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x3ac82963ab9fbf7ec9f8005a4d98059cd8f0594d8c151c575145058414805607ec5f7f7df83172621f4c263428926242880a1c987261828605847a3057c15e17d85a7083430907f03a10c0839d0e9439f0e7814409b426b0c303040c343060c140c703180c5097425c083c21002f013a else (if page < 2 then 0xc9c3254eb53ac808c29f51214477e1822d4ea53d408a816f4f6c16c4f440f54ec40f24ea93a84e900ef4e88bc62f30bd0456cbc840b1ffd7f0dfb67e10e9825bc9983af89927ff116e1dc07711ec4d9f1ea05d617785c100045cd1765fdd7ed1f823655fdc7f01fb37e04d4f3adc298 else 0x412d04d413951358f16563df8f87529562852916543a00e8250d8e8450e204780d20138005ff77f8dfc87ee9f892f795012facbec2f755042af0ab82b0d49d2af54992b08aba2b055a57ead42e50c060517fc5fe180860117f0604180c5fd1801fc77e203940f314524f5dfb87e1c328)) else (if page < 4 then 0x5f7195b64319005db1884620584e5d7975d5f1d7c6581d608583169981ce070819a04b805e00f8015ffb7f9dfcc7ef9f8d571d5c857255cc81be065811600e8011ffa7f2dfbd7e315b7493d24e496d5ac596517345d517a5616063812204380320027fe1fe47f25fbb7e290a259a9040 else (if page < 5 then 0x4f213c64ef53c54f11e335e51bd86f65d306d912124871218484d214499125e498db796b7913644c1182461517f6be9b007275cb471dd905737dce962998a573918a473858a37381c9a726d7ee724d7ec723d7eb7239b206cb9b186dc989f6dcd89b62698996b9daec5f797dd6ba5ae8 else 0x3690d5b31d0bee2b1499e25207b71d506090f4c32f0a9423305c80f97725ee67c99d807619eda7455d167345cd47359e72707dbed7a4dbb06ed5e956d55b5c79adb596d6de5f7989e8a797952a643de3b6439e3978d98ae62b18aa79dde76618585e617585b78b57f55fc9e48791d3c0))) else (if page < 9 then (if page < 7 then 0x28149f527849d026fc9aa21dc87621cc87221b486c4c646b94c506b84c213021ad92f51ad46b44b752d31ac91c11aa50d93edcefc1a146772d0866628b065678a539d5c5d6e05b716bf5ae9672599965a593564058395ce56ed5ad5675544529945a4b2129443050ae414cf883b0ce89 else (if page < 8 then 0x434d0d243450c33ed4fb43ec8fb13ec0fae3eb4f9e3becefa3be0ef73bd8ef53bd0ef33b94ed63b1cdff37f8dfc37ecdfa37e4df837dcdeb3768dc936bcce13380cde3368ccf32a8c9c2cfcb3e2cf0b3b2ce8b392cdcb342c58b062bd0ae22b40a2a28a4a272898a252890a232888a13 else 0x3530ca63260c971d240dc194029b0a3428b09b826609902610588160053014004f813b030c16305060b982d20ac4c493074c192ff4bf92fa4bd12f34bc52f04b992e54b8d2e24b852dc4b6d2d94b612d74b592d14b412ce4b352cb4b292c947011bf46f51bc46ed1ba46e50d8435d0d4)) else (if page < 10 then 0x6d3dcc96ae9ad671fdacc77a5ad075b9ace71e5d6771e178b71c9ac55dd1ac36945a4369058a062757e15f157c15d857cb5dcd57258b56a936813e358e93b926714551ed87b556093b502a8ab73dd0aaf48c8ab13dc092f39d0753356874b35591b51d390c01d34d5342e8d5235380e9 else (if page < 11 then 0x7a11c290d6c96b05d120e7a8969c7a71e70601ce4c1d818381d99a487985c2f5cf4c3f4b30a2168987bc0b2cd6c4aa8c2a2cd92a941cd30041a571d5099ed17c61cf37ca5ca37c71e437909c387c75f147c41ef16dfdeef79f9b0568f1aa86a9ded76a99ec85d413974e65ba46e9dd0c else 0x5cd1f031888c92321062a04a072e45150163d40e514d4cc953251603553d57b53b961a58dd62158815a25591563524063d5a556515940056507d6a25a8de0453a9db54889d7545217075bda0ba82c60ab82aa0a9829e0a4828e0a2828609e01005df458d238253503664e1bfb0dd1d8c)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0xe5c830bb122a04280382ebcc2041a8bca25680701de805a635c362187cf68014d0c22f096ce417437b49d116c5864c7749ecbd259b87762584e8e586c38d4ab036d60bd8cd69583890e285b63d9e0ad3ae8c750cfc0ce033c38b0eb00fb0b442e103842de7089c2d0a9c2dc25557a9 else (if page < 14 then 0x1540192585502b2e75275055123b695499334d00d7160922e49f095b4629ab36ac50462e682b357e5a3a5cd57484a5806c60a8a9f0d3881475bd26839f03a00690e6d5cf0e02470cfba4be532e5c5855a528561882bdad14f2574a21e17a72a0c8dc4bdd317488d93d64dd7282a18a94 else 0x63198c1781d757663581d608982071b98e178a1879737198c66398e47675d99766d5ae09181e46e1d92664d82f3602d8137009c0676697196035987649171a5ef581b718dcac7a1d8da6365c69762d29d4a7979b064006e3108a960b98a9545a8d1848d8a870d99ab00ae42f1063e0b5)) else (if page < 16 then 0x5d34c250b345553098a9d2ac126f0394c3860b02ce4a9c1f007c42fa0bf15bf4ab527f49d92730b1c37c0014c3c54b4d20077c2ee0bf42fe05f417f4a952a60d283510d7107254b907541d83490e0c19105f02e20ac48840b1070c0b301855e41d8f764980c630d8c27489bbe6b89eb5 else (if page < 17 then 0x6909ad9055cd291da0abf49c8a884914e4a637d25703482af04cc78c1e3cd4302c4d8135e012c15e0c362f4529f7335b67701d0be5fa987b6d7cf606cd5255637577b607d8215f99b4564f023e43f580472d9a4b69150b975c97b861b1db35eccd1554b02bb0d680fc3040c2730d094f else 0x53fcc330d9db2a53ec4f9154c2216cd90740b8cbe24944c321d9436b0da835d494895805e12a86c68064554d4fc53f4f9c4d5142053bd4913d48e5358095a34d551474061550370559e47151c641ed2492ed954c55e15522a48c2e2a149715734d706d2816b01dd12b0a998c45e7c18e))) else (if page < 21 then (if page < 19 then 0x307c5c534b45bf08e4c231620bef53e45ee308459c26a45aa30adcdb16749a36c79a141ef87b93ee07bb6cdc59116245fa6845a2468dd87a6eb427a05580d01bb415582d929c364c50153385cf171d7915ced5495840c3064d05d06ad057a2ec901c584554d3d88fe0555cba17639b57 else (if page < 20 then 0x7e425a01c40b70af42ca0b242bf4a68051585c7f868c407f00fc03a1575a0e0148a7b4a8c5a278b955516ac59b1efc7c00d0950e018ca2b2e5859001f8b9717452982d040070e305700e0056615c89a20bb43841ef4034045c18c15e45b416e037001bc0d55814f571648f6a165058a else 0x2a5d7476b61a036821b2f64b010736a0ab34929a0f68105b217a5cb51849b9268b010e56f929b744da1b72cc60a15cc55705f80941fb055821bd89616a45a8168c5a516903734584371177103545884ee48d4c22035034408d1246164c2c149e4c3e4b79d930964567017005b6058a2d)) else (if page < 22 then 0x6864ba06fe830826905d317485c96831b47181db42631c2ba64cc5715c2991a74d457b6d1055b30a4a9b01e9aaf2e6059e5d19a1036ad3f157e08d849f8dac0454bb35545a096e7550a17adb9315952501bb06115cc455e15b1d905de5b400cc056b682d4e46cc19314e69a0a5d14360 else (if page < 23 then 0x6eb9932708ce5464c054f17c45f02b6cda9272c9ca2f9c5ef55592ec6f80c3d30d45ed31e4081155834617952ea17a855f4c4d2d248cc5ec419d06417994d60da458015f92b34f085e32cd4daa41984e913ac5592a613010e3c4e8587506515b5169415905e5f6c1a3789cf8317ed3c1 else 0x20bd2fcc54415141a54c6cdc8380173e628973f5d24fb6150c300)))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 1 then 0x52e002404080bb00f2028c12c80a501de018c11580c301160adc041808f03de0a6c123802d046e0304008812703d600640248005006a0004001801d005609cc021822d009e002c00681cf00fe003c022817d0426055403d80670252007c1138085011200a409b81ed025e006c1b68223002600840038015 else 0x2c70486017c078817f)
  (v >>> (15*(i%64))) &&& 32767
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x5c045004403b0114045011404501140450114045004004500d80450108045011404501140450114045006c0450114025011401500740450114045011404501140230114045011402c007c00a01140450114002003802000180260114000000c0290058019006803e00040240084022 else (if page < 2 then 0x11404501140450114045011404100dc045011404501140450114045011404501140450114045011404501140450114045011404500d002a011404500f00450114045011404501140450114045011403800e8045011404501140450114045011404500c004500cc00b011400c00c403d else 0x1000140114045011404501140450114045011404501140450114045011404501140450114012011404501140450114045011404501140450114045011404500240450114045001c045011400f00a0045011404501140450114045011404501140450114045011404501140450114045)) else (if page < 4 then 0x11404501140450114045011404500bc008009c04501140450114045011404501140450114045011404500600450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045 else (if page < 5 then 0x114045011404501140450078045011404501140450114045011404501140450114039011404501140450114045011404500b4045010c0450114045011404500ac0450114045011401c00d404500340450010045011404501140450114045004c0450114045011404501140450114045 else 0x1140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011004501140450114045011404500c804501140450114045011404501140450114045011404500b804500fc04501140450114045011404501140450114045))) else (if page < 9 then (if page < 7 then 0x1140450114045011404501140450114005011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045 else (if page < 8 then 0x1140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045 else 0x1140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045)) else (if page < 10 then 0x1140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045 else (if page < 11 then 0x1140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045 else 0x1140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x1140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045 else (if page < 14 then 0x1140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045 else 0x1140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045)) else (if page < 16 then 0x1140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045 else (if page < 17 then 0x1140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045 else 0x1140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045))) else (if page < 21 then (if page < 19 then 0x1140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045 else (if page < 20 then 0x1140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045 else 0x1140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045)) else (if page < 22 then 0x1140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045 else (if page < 23 then 0x1140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045011404501140450114045 else 0x450114045011404501140450114045011404501140450114045)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then (0xd603b01680afb01680ac017d80bc05a02b94847e5211d948447380dc04e007ce037017809f7017809c00f9c06e029013ee029013801f701780a404f84042019008e1010807402308074032011c202100f8046100f80640230807c03a0118f84763e1118e8446e807403600dba02100e806e36109b603b00f806fb00f806c0176c07601d00ddb00e806c017d807403600bb601f00e806fb00f8074037f00e806c0175c06e017003d701b807c02f5c03e017003ee01f00b801f88144062011a20310108047101080440138808402200dc402200d004e2021008803f1008803c01b0807c02200f9e02f008803e7807c02200fbc03e011007fc02200f003cf008803c017f008803c017880b402200d8403a011006cd016804401b3403a011006da01d00880366804401a005b402200d002f402200d002da011006802fa011006802f1014804401324052011004d2011004801648044012007,0xab40a860a590a2c0a160a0009ea09bc098e09610933090608d908ab087d0850082207f507c807b2079c07860758072a071406e606b9068b065d0630060205d505a9057b054d051f04f204c404960469043c040f03e203b50388035a032c02ff02d302a50279024c021f01f101c301960168013b010f00e200b60089005b002e0000) else (if page < 2 then (0xba04d02280366812c08a00dda04d0258116e8134096045a585167813409600bd604f026812ed813c09a04ba484474812408a009d2059024811748144092047920470228026b813c08e007ce057027811e7812408e007ae04f024811f1409a045002e2815409a045c5024811400b8a0650248117140aa049022e281340920459a0490228016a8134092045fe03f017807ff80fc06e01ffe03f01d807ff80fc076037fc07603700ffe03b01b80be7612f9d847e7611d9d8446740ba03d00f807803b01900aa740ba03d00f807803b019006aec0f603b00ddd81ec07602bbb01d80ac03737097ff03b80fc06f3603b00f8070037019009802d3605b00f8070037019009802d6e07701b805edc0ee037013db80dc04e017e20310148047880c405a011c405a029008f101880bc023880bc052011c405e02d008cbc2532f08ecbc223f80c405e0279684a65a11f9684765a111c405a02b012eb01d80bc057d80bc05600b,0xb0c0ade0ab00a820a540a3e0a1009e209b4099e09700942091408e608b8088a085c082e07ff07d007a107720743071406e606b8068a065c062e060005d305a60590057a0564054e04ea04860457042803f903e303b5035102ed02be028f02600232020401d701a9017c014f01390123010d00e000ca00b4009e0088005b002d0000) else (0x1fc0de067017ff03781ac05ffc0e206f017ff03881bc09ffc0e206f033ff03881bc0d7f40da04d016fd03881b405bf40e206d026fd03881b40cbf40da06b026fd03881b40d7c40d2049014f10348194053c40d2065024f1034819c053c40d2067024d8429f610a4d8427761097d8425b61094d8423f6108ed84223fc0be04f00fff02f815c09ffc0be05b00fff030817c03f840be04f00fff030817c09ff40ba04d00edd02a813403bf40c205d00efd030817409b840ba05500ee102e815409bf40ba05b00edd02d813403b840ba05b00efd03081740b75908de102c8154093840b2057024f10308144023c40a2049008e10288124023c40a204d008e102881340234409a049008f1028813c023840a204f008d102781240234409e04d008d3c23f4f088d380dc05e028013c09404600767813c09600fcf02f813c0979e04f025811e9a11da684476813408a00d,0xa690a3b0a0d09df09b109830955092708f908cb089d086f0841081307e507b70789075b0745072f0719070306ed06d706c106ab069506670639060b05dd05af05810553052504f704c9049b046d043f041103e303b5039f03710343031502e702b9028b025d022f020101d301a501770161014b00e700b80089005a0044002e0000))) else (if page < 4 then (0x9f04c825c10f9e0af04f823fb419a0ad046e682b413a08dcd056823410b9a0ad046822eb413a08d045e482a4132089c904c822410b52099044821724132089043d482641120878103e81c40c30207f0388186040fe07d030c081fc0fa071bf85f6fe171bf8586fe14fbf84eefe137bf84befe12dbf84a6fe11fbf8476fe111fe077037817ff81ec0de05f8103f81bc0bf0207f03d817efa171be8586fa14dbe84defa12fbe84b6fa11fbe8476fa1118103e81b40bbfc0f605b01dfd03d816c077fc0fa07b01dff03e81ec0b7fc0fa07b035f7033815c06ffc0ee05701bff03b819c06ffc0ee06702bdc42c3710a7dc429b7109bdc425f71096dc42537108fdc423b71088f103681a40630207f03881bff81bc09e02f,0x8ac087d084e081f07f007c1079207630734070506d606a706780649061a05eb05bc05a60590057a0564054e05380522050c04f604e004ca04b404860458042903fa03e403ce03b803a2038c03760360034a0334030502d702a9027b024d021f01f101c3019501670151013b0125010f00f900e300cd00b700a1008b005d002e0000) else (if page < 5 then (0x72835418a045d5066831408b920c50428117941920c5022ea832418a045e506a832418b9a0c90628216fc16e0af04fdf82ec15e09fbf05d82dc15ff40be05e02ec1640aa04d5f02f01760b20550268075f40be05e02ec1640aa01d7d02f81780bb0590268075f40bc05d82c815409a01d7d02f81760b20550268075f60bb05580eeec15609b01ddf82ec15603bbf05d82cc137ec0be05c02dc1640a604b7b02f81700b7059025806dec0b805b82c814c09601b7b82dc12e037f705b829c06f6e0a704b80dfdc16e0a704bfb82fc16e097bf05b82cc14f620af05682a7b41620ad052d882b414a08db105782b4157d60bb05782aeec15e0ab045f582b415608beb05d82b4157760ad055822fac15e0ad055d782b415608bbb05782b41577e0b7057829f9c16e0af053db82bc14e087e705b82a414f6e0a9053821f9c15e0a9053d782a414e087b705782a414fc20a104e82678414209f04cd0827c13a099bf05d827c137b60bb04d822f6c17609f04ddd827c13608bdb04e826c1177609d04d822e8413e09904beb82dc132097d704c825c10f6e09904b821f5c13e09904bdb827c132097,0xd1f0cf00cc10c920c630c340c050bd60ba70b780b490af30a9d0a4709f1099b0945091608e708b80889083307dd07870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x14e027a5012d080867c03f3a01d9b00dcc80665c02f2a01591008c7803e3401b1600b89004c3801e1400bf60eb06d82efe41ee0e906cfc83dc1ea0e9f907b835c16ff20f707382dfe41ee0e706bf6839419a0aded075833415bf20e906482a7e41d20e5054fc83a41ce0a9f9074839c19301070837c143c20df067827f841ba0d5066ee836c19a09de106e836c13bc20dd06d8337e41b20c904cfc83841b2099f90708364193f20d906a8267e41b20d704cf0834419a0c9e1068833c193c20d106783374419e0cd064f7834419e04fdd066831411bda0dd06683174419a0c5046f6834419a0c5dd066832c18bd60cf065822fac19a0cb045e7833419608beb0678334197b60cf066832fa41a20c9044f4832418a089d90648314113920c70628227a41920c7062eb833c18e087cf064831c10fce0cf064831f5c19e0c9063f2831410a045,0xa210a0c09f709e209cd09b809a3098e09790964094f093a0925091008fb08e608d108a208730844081507e607b707880759072a06fb06cc069d066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 9 then (if page < 7 then (0xc005b027008003600e6002b813804001700730015809c02000b0039800a804e010005001cc004e010004601cc004f027008001e00e7f030013007e0200063f018009803e0100031800980398100031e00c004c01c0080018cc060026009804000c6403001300480200063f818009303f0103f818007e020004ff018009303e0103f018007c020004f001260730207803001260700207803000e0040009f003001260600207003000c0040009e7030009c040009e6030012604c020640300126048020640300090040009e002e812604001d6002e808003a009e002d812604001b6002b81260400176002b01260400166002b008002c009e002a0080028009e0027812604000f60027808001e009e0027012604000e60027008001c009f14189c5022404103f607bf903cfb81dfd40ebde06fed036f581afa40d3ce067e1030ef817f740bbb605bd902ce881473409b9604bbf01fde80f6cc06762031af017d680b6ac05752029,0xb340aeb0aa20a590a1009d4098b094208f908bd0874082b07e207a6076a072e06f206c30687064b060f05d30597055b051f04e304a7046b042f03f303b7037b033f030302c7028b024f02390223020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (if page < 8 then (0x70030016c06002000db301800b6026010006d900c005b0120080036c005d02d808003a01b7f030015c07e02000bbf01800ae03e010005d800ae039810005de00c005701c008002ee006002b80c004001766030015c04c02000bb201800ae024010005d800ba057010007402efe06002b00fc0400167e030015807c02000b30015807302000b3c01800ac0380100059c00c0056018008002cce06002b009c04001666030015804c02000b3201800ac0240100059800ba056010007402cc005b02b00800360166002b815804001700b3f81800a803f0100051f80c005401f0080028c005401cc080028f006002a00e004001470030015006002000a3381800a80270100051980c00540130080028c806002a00900400146002e815004001d00a30016c0a802000d8051800ae054010005c028c005602a008002c0147f03000fc040011fe03000f8040011f803000e0040011e40300090040011e002e808003a011e002b008002c011e002a0080028011ff030013c07e020007bf018009e03e010003d8009e039810003de00c004f01c008001ee006002780c004000f67030013c04e020007b3018009e026010003d900c004f012008001ec005b027808003600f6002b813c040017007b0015809e02000b003d800a804f010005001ec004f010004601efe06002700fc04000e7e030013807c0200073001380730200073c018009c0380100039c00c004e018008001cce060027009c04000e66030013804c02000732018009c0240100039800ba04e010007401c,0x1197114e110510bc1073102a0fe10fa50f5c0f130eca0e810e380def0da60d6a0d210cd80c8f0c460bfd0bb40b6b0b220ad90a900a540a0b09c20979093008e7089e0855080c07c30787074b070f06d30697065b061f05d6058d0551050804bf0476042d03e4039b0352030902c00284023b01f201b6016d012400db009200490000) else (0xb4052025ac0473808e5011d500e8057a015002ec0272c05600b9601b005d601b005ec01e00b9600d005d600d005ec01a00b8e017003ce017003ce00f003c7004801e7004801ee009003c500480163003d801fa01cb78b1c0f611abff81f80c003f01f0081fc0c003f01cc081f80c003e01cc081fc0f006001f80e0040fc07803000f80700207803000e60700207f038018007e0300103f01c00c003e0180081c00c00398180081e00e006001c00c0040fe06703000fc04e0207e033818007c0270103381800730270103c019c0c00380138081c00ce060018009c040fe06603000fc04c0207e033018007c0260103301800730260103c01980c00380130081c00cc0600180098040ce066030009c04c0207f032018007e0240103f01900c003e0120081900c00398120081e00c806001c0090040e006403000c004802067032018004e0240103301900c00260120081fc0c005d01f808003afc06002e80f804001d6002e80e604001d78030017407002000eb801800ba0300100075980c005d013008003ac806002e809004001d7f030016c07e02000dbf01800b603e010006de00c005b01c0080036,0xd480d280d150d020cef0cce0caf0c9d0c7c0c5b0c3b0c1c0bfb0bdb0bbc0b9b0b7b0b5b0b3a0b1a0afb0ada0ac70ab60a9e0a860a6e0a2509e909ad0964091b08df0896084d081107c8077f073606fa06b10668061f05d6059a0551050804bf0476042d03f103a8035f031602cd0284023b01ff01b6016d012400db009200490000))) else (if page < 10 then (0x7c82e4133f20b9054fa02f01700b20520253d412bea0a5a504afa82f6f412bea0b3b304ad98296ec16e0b3e50568296b414a085ad0548297541320959904a8216741320959b049cb824e541279609b045d5826c1174e097043cb822410f1e089043e2822410b1608793042fd03a8157e81d40cbec0e79c08e027ee067023f7034819f4819408b7c0b601bbe05b025f702b805ef815c02fdc0be057b2055022d1018806402a012008a004fa03d00efd01e80b7d0168077e80f4077e80ec03be80ec05bc80dc033c80dc053d402bd404b28057d012f501cf2015ea033cc02b98097b01b80cf280b404b94052025a404a005,0x7830761073f06f606e106cc06b706a2068d06780663064e062c060a05e805c605a405820560054b0536052104ff04dd04bb0499047704550440042b040a03e903d503b40393037203510330030f02ee02cd02ac028b0234021301f201d201b10191017101510131011d010900f600e300cf00bc00a8009500820062004100200000) else (if page < 11 then (0x8003f01c20de06d03601a80d00664001f20f607903a81b00a90514001840bc05802800f804001f00d003a7407a01f00f007602a00d440120050010007402200e0058023f01da0bc05d82a812603afe07803bc1d40e60677e030012608103f81c78a0e5066f141ca0c9e105c0264126088a804980a23c04f01f008003e01a00b6402a0126090044c780bc05b01f00ec04001f00b6c02e0140099049f1419a0c9f2077839019e0af0516782bc1440920478212c008003081780b805001078036418009903c01c0090040d906002701320780240100039e40df06a033c13e092a104f018008001e00e0062000c205c02c014007802000e80500192e03700f806002f015009afc07f03d01d80e206e03080fa000fe07a03b01840bc05802800f8041c20dd06002780f804c020007afc08003f81e80ec05e01f5c010007103601a00a0030f0060022810c0840380102e008003881b80d804f02680c28812408a04302138a04d024fc83d41abf20f5072f683ac157de0ed075f4839c14fee0e9073f6839418bd20e5062f903a81cc0e405175839fac1cbce0e5fb06f836f741b609bfb06e836f741b60cbf706b825fc81b40d606a024b6c127ae093db06bea824f5c1abc80d4066032018a084e4066032018a0840227203501980c50420112f415a09dbd05d8276f41760ad,0xf440ed30e6f0df20d9b0d2a0cd40c8b0c420c1f0bfc0bc00b9e0b470b0b0aa70a6b0a4809ff09b6095f08fc0899085007fa077d072606c2064505e2058b053404de047a043e041b03f903d703b503930371034f032d030b02cf02ba02a50290026e024c022a020801e601aa01950180016b0156014100f800af0066004400220000) else (0x7702f815e0ad054828812408e0427e03ec1de0dfe406a03301900b405602a00880257703901a80cc06401146c0e406a03301900451b03901680ac0540097302180ec06e034019c08c02600b0038010007be81d007803801900900298d8bf20b601b6362fc82b805d7e8ba20ac0165fa2e882a0051978c6a0c00205d22d48288045740b4e0a201170237683800c1b68d5e0d606a01580a9b68d620d602b6b0343833809dcb8e060e607201980c9cb0e2e0e603372c38183900c9c58dda0e403270236c83680b5b68d620d402a6d835783500a9ac0d0e0cc02657e2aa8248025d58e820f003875639683a80d5d00e2e0ea0355540450210014004d1065d0640123b51d041e4072eae0f203971419c0c0e2830009dc405d710075c405b71006ddac1fc07eed60fc03e756397f0236deb0344eae343e8832fe8632ee362fde342fcdfa2e9df82e8da62bfd54043021000c004fc04001f40f407403881b80a003c0168046fc08003f81f40dc05e01d80defc08003f81f40dc05e01f00eef811c03f81f40c203b01000740357e03f81f40f407102f00f805fdc0bb05802bc14c08efe07e03c01c20de06e03401800a09701b807c02f011803a000f9072836018a0b8,0xdf70d870d580ce90c9f0c550c0b0b740b1d0aeb0ab90a870a550a2309f109bf098d0941090f08dd0891085f082d07fb07c9079707650733070106cf069d066b062c05fa05c805a30580055d05470531051b050504e004bb04a3048b0473045b0443042b041303fb03e303cb03b3037402ea0286022201b1014d01040094004a0000))))) else (if page < 18 then (if page < 15 then (if page < 13 then (0x55400500180099e0be05802bc1540a6f005602000e206e036014007803001680900197c07e02000fa06c030816c07803baa8085005001aaa02100140060025f823c0fe05d82dc10007f038813c076037010007e000fe07d03881840bc04d01d8082e008003f81c40d804f02680c2fc0fe04001fc0f405701f00dc03f0007f03d015c07c037010007c03555010804f008803c009fc0b604001fc0ec06e02f00f8070037019005aaa0440120084028012406002000e804401c004bc05802b41540a404647813c05e01f00ec04001f00e803afc0fe04001fc0fa07203701900bc05401f00dc044012b802000e206e027813406002de406a03200dc05e0270110048014004e200cf880e005702000e206001800bc03ffc0f907b03c01d00e006c030017008003c4001fc0fa07603881b80a004d01f00ec0615c08003881b80d805001f00c005e0260075f010007d03a01b00b803cbf02000fe07a038819c07c037eac70303501980c9f80e406f03501980c804e017008af808003e81e80e206501e5f810007f03e81b80bc03b00ff5638b83940fe071037c001fc0f406e03380f806e032014805bd01b007c03b01800b405402400d5fc10007d03d01b007803001680abab1c0c1c807f03881bc0c95c08003f81c40ce05e02800f806002f0075f810007f03981b807d2e05701b806e03001780a403e00ec9054828812408a044ea83341780a004e8233341780a004e824eec15c08003e81d00e206e03601a007c03b01800bc01d5c08003e81d00e206b01f00ec06002f0075402000e206e02480c0052026008f5638185c01c808003881b80a004901800b7761abe000fe07103701ac0bc05001f00c0057e00e406a03481980c8048014008a200900278124060029010004401d2005001e00c004001d00d004401c005a804800e0060029013008003a01100700165c0ae03881ac07c03b01800bc01d7e05b82000fe07a01f00dc03e017007c001fc0fa07a03b01c807c03c01b808804001f00e806802e0120078030014006ac036017807c03b01800b404001f00e80580197f05600f006002d015008003a01a0065600f006002d015008003a01a002cbc15803c01800b405402000e8068019e40e607203341780bb05802b41480a2f2076839819a0ad051480140078030010007403401400880380191f056027007803001680a804001d00d00323c09e03f813c07c02f010007c0359a0ad051024811a086,0x1baf1b7d1b341a9d1a2c19fa19bb191618a6184217d117611715167e15e4159b152a14781414139813821311128711fd1173111c10b81079100a0fb30f4f0f030e860e170da60d4d0cc30c790c080bbf0b760b3a0a8909ff098f090208ea086d07fe078d071006860615059704980401038303130295021801cf014500ba00490000) else (if page < 14 then (0x4b023803c01800b405402000e80680231004801c40c2030010004401c008d5e09303501980c97e04001fc0fa06701f00ec06e02fba01c406f024c11c01ebe02000fa07302e00f23c03e01b808003e01a008801efc0fe04001fc0fa07603700f80779a0bb05002741277c09602ec10007d03880f0076030016806e5807d03580f00760300168092500a801c00c00520260088016c008003f81840b0049010007c0237c07e02000fe07d03a01b007803be5c7030be03c81e00e607202000fa07a03300f23c09e03f815c07c037010007c035c505b80df5c18e0b80500264129b00b8050026412c094e806ed03881bc0c802ffc07903741a80cf06602f81440a004f824810801e9e04e01780b803e01e008003e01d00d00380190007c83c81c20de06803341400920307903841be0d4067824bc81dc0e405f02c015e0a9051024811c084f206a033c17c0a2050027c13a0920424001fc0fa06e03601780b604d01f55409702b80dc06701f00ec06002f0070013e41d00e1067832418c088b003800fa07103081600a002000ed702780dc05e01f00c005e026010007c02c00ecc064830011204c02000a0031c4059f1417603be5c70307581c40d2045014d5408802400a004f02280c0040011007d54088024010805002781140600200088023ab1c0c2e0080038819009e04d01800a73c14409f049023c109c506603201800a802000a3301900c005d0100075c506603201800ae02000bb8a0c00498194081c50728300126040e2024c1035807a01f00ec06002d015008003e01d008f140ca04de806ed03501980c9c08d63c80cc064031412bc40628117c81c80de068033c1940c60578288124084e283001300850200063b01760b0056828812408c0435a604e0072d30260031c507003301900c003001038a0fc066032018007c0204001fc0fa076036017009e03e01e00efb817c0b005782a811ddc0be05782a814c08ecc04e024011a08a0427e02000fa06c02a80f007602000f8076f811c04e02000fa05b01e00ec04001d,0x172f16b1164016011590154414fa1496142513e9135e12fa1296122511b4111a10a91086103d0ff40fa80f040e6d0def0da60d1c0c9f0c2f0ba20b4c0adb0a4409e109cb09a8094f08cf084207c20779072206d906820645060805e5055b053804f904e104a5048203f803ae034b0326030102aa025301d6018d014400fb007e0000) else (0x1b80bc050027412808cbc05002741340940464041fc0fc0780380181880a404a0230110085f006002c415c0a80487402e01520a60520223a01700b00548298111d00b805802a4148088f407603a01ca0c405276034019a0ca0620233b01b80d00668328189940aa04d023811808bfa07703b01d60ca0557803001620ac0540243c01800b105702b0121d80dc068033419408c8003e41ec0f406c02e3e41ec0f407403601710007c83d81d00d805c5f010007d03d01b00b94a035016809c04b0054a00d00300148098011f80dd06d035019809cde05f027c1340960477702c015e0aa053023a5806c01800b405400cd805c026412c0940446c02e014009904b0223841bc0dc06c03401410007083781b00d00504001f20f4074036017190098048022410c084d805c028013209404470030014209e04e02437814009f04d025811d900a8048022410c084c6053025811c088043dc02c01520a60520223a01700b00548298149e00e907303901900a8fc07803b41d40e40667602f01600ad0520233b01780ad0550290119d80bc05802b41540a48003e41d00d506282e3ab1c0c2fc0fe04001fc0fa069032017809e03ebf03f810007f03e81ac0bc04f01f7141920858802400a002d010004401c008aa801f008803c009c4060024c0fa05e01047c13808003e816c07602000ed8417609c04001f40c203b01000740197f05d827010007d02a80ec04001dbf02000fe07a030815c07c037e060f2011df810007f03b01840b603e01dc001f40f405501d808003e01dfe07002ec16e09e04001fc0c205c02800ec06e02000f803b58824f880ae03f81c409a030017808003e01a0088033f815008003f81e80ce03e01e00dc06002d01500a401910048014006202d010004401c008e80703,0x144513fc13b31369132012d7128e124511fc11b3116a112110d8108f10460ffd0fb40f6a0f210ed70e8d0e430df90db00d670d1e0cd40c8b0c420bf90baf0b650b1c0ad30a8a0a4109f809af0966091d08d4088b084207f907b0076606cc065b063805d40595054b04e7046903f80394036f030b02a801ea01d2013a008900180000))) else (if page < 16 then (0x37819e0bb051028013e09b04c8212000fa07403881840bc04d01e0082000fa06102f014004001d00a00323c07f02780f804001f00d0047e81e80e206102f0134078020b002000e206102f013404001d9d02e80fe05b01f00ec06401dbe02000fa07a02a81140791c03e818408a02000e8016c008003081700ae0500107c839c1b00d006783241111c03e818404001d00a0032fc07f03d01d80e205e01f5200d00580280124088008a401a00b005002481180114c02e014009a04a02200329806c02e01340940440065f810007f03d01d80dc05ebf02000fe07a03b01b807d7c04001f40f407403600f2f808003e81e80e805c01e5f00fa07a03a01b00b803c8e017007801d00d00500192e03700f806002f013003a10048014006001200600258010006102f01600a0020b002000c205e02e01600a12803400e006002901300925006801c00c00520240044b00d803c01800b404800ca601b00b805002681100194c03601700a004d025003220050010004401c00c0044400a00300088038018008bf02000fe076037017807d7e04001fc0f406e02f00fa3c05e010007c0340160074780bc03e010007c02c00e8f017807c02000f806801d7003881b80d806802800c2e008003881b80d80680285c010007103701a00a0030b802000e206e03601400611e01f008003e01a00b003a5c06e01f00c005e02a0074400a0030010004401c0088800c004001100700300111c02e00f004001d00d003220050018008002200e0065600f006002c81500900188e00f004001d00d00500191c02e00f004001d00d00523805c01e008003a0140064400a00300100044018008c505e02c015a0aa042fc83d81ca0d806482e2000f907b03d01920b8e105c026412c0940446e02f013a09a04a02337014009d04d0250119fc0c005f82e816c0aefe06002fc1740b604f7b03781b00d7063025a000e106f03701b00d0,0x15b2154214d2146213fe139c133812d4127d122611cf1179112210cb1074101d0fc60f6f0f180ec10e6a0e130dbc0d650d0e0cb70c600c090bb20b5b0b040aad0a5609ff09a8095108fa08a3084c07f5079e074706f00699064205eb0594053d04e6048f043803e1038a033302dc0293024a020001b7016e012500dc0093004a0000) else (if page < 17 then (0x3241700a004c8258127f20c905c02a414c09904b4a00d006701800a40220079401c40ce03701800a40491e03f816c07602000f805af80fc04001f40f405500edf010007d03601840aa03c8e01f40aa03b010007c03b7c04001f40d805b02680efe41920a90530290110028eb06682f01760b00568232f808003e81d00e206b01dc7007802000e8068022005880124060020008803801971023009802c00e004001ee207602f01600ae04600b5fc0ec05e02c015c08c016be81d00d806803281100491d022009002800c0040016c207603701a00ce04601347c0ec06e034019c08c0268f811804c016007002000f6003f81f40c204f00e8046c007f03881840b004f0105f80fe07d038813c07601fbf01fc0ec071030813c07d0007c83d01b00c9054fd03841b60cf066826be41c20de06e03401417c04001f40f405c019f402e01600a9052021ef015e0ad0548230117aa0c505e028013a09ae201fc0fa07101780b7841920bd05482801337c03f81f40e206501df283341780ad05502336018a0b8050026410bce0b805802a4148088e706482dc1520a40445b82c01520a404c821f880f906482c0152099ee05f02bc1540a90474680b403a00f006c0157603c01dc0cc05601b6c02dc1320930447602ec15e0ad054fc8384140099049fc838413a099049f902e816c0b30197f03dc1cc0d605b7302d815c0a70436d02e813809b0457f03f01f60da05d6b02d813c097043554042008f880cf027f102480e0060029012008002200c97047816e0ae03700dc06002f010007c03400e8e01f40e4056011008003a01a0090030014006fe07001fc0fa06e03081780b805001d80dc041f808003e81e80e806102e01600a003c0107801f40e206e03401840bc0500268082c20fc04001f40f405c01e008003a01a,0x1492144913f3139c134512ee1297124011e91192113c10e6108f10380fe10f8a0f330edc0e850e2e0dd70d800d290cd20c7b0c240bcd0b830b3a0af10aa70a5e0a1509cc0982093908ef08a6085d081407cb0782073806ef06a5065b061f05e305a7056b052f04f304b7047b043f040303de03bb034c02b4021c018500fb007e0000) else (0x1c08d5e07f02f815009f6004001fc0fa061028013c09a0208f016c09e03e01d808003e00ee106f03701b00d004e8267811abc0c205f02a013e3807d02680f004001d00a0047f81f40e204f01f00ec04001f00d0046000e206e030814009e04902280c004001f004f083781b80cf06482801337004081f40e206e03401400611c02e00f007602000f8074019c08d5e0e0030817c0a801fbe02000fa07103581700776004001f40c205502801240410007d030816c0a003e01d808003e016e203f813c08003f81e80ae02000f803b880fe04f02000fe07a02f015c04001f0074780fe06101f008003e01a0075f010007f03e81b00b803b8003081700ae05001f00dc04001f00d7803001000740340140088038018008bf02000fe07302f00fb6016e09f04e826758955023c0d404f01780a803e010007c03a00e0026b106b81680a9abc12607f02f815009fac41a807f02f815009f8d816c0ae01b00bb1b830008197c190048d120ce0276890660132fc02b00597e0150028db60e00306db06d016b2e03000818d016c036c680ae0176b106b03500ac054bf40ac05400b0051b641c00da030016b1a830017404001d65e06002e808003ac681c405702b010007f03e81c40617c04001fc0fa06102a80ef8817e08f02000fe057010007f811abc0b405602a70236183540b4056e046af06b81680a9c007f03e81e80c205802b80f806e02000ef0235785801a808003e81840bc054028012408a020fe05b82780fe07d03080ec06e02000f80778a13a03d00f807803b01b806b43838019c09303f817ed810007f03d01d80dc03e01c00dc0640268003f81f20f4070835816c0999b02d80ec03e01c00dc06400793048013c03e00f0025f02dc15e0a904980dabf036018a0b8050026412800be105e027413409404671419a085e205002780f805e02a010004401c008,0x153514e91478141413be1372130e129211fb11a5114110dd1084102d0fc90f4c0ece0e430ddf0d880d0b0c900c460c0a0b630b310ae50a990a5a0a350a1009eb09c609a1097c09570932090d08e808c308840845080607c70788071506be065a061b05dc059d0513046c03e2037e033202a8024401e00197014e00e8009f007c0000)))) else (if page < 21 then (if page < 19 then (0x8003f81f40c20550280124076020fe04001fc0f406702480f806e03001780a4023c409682000fe07a02f01240600290124001f40f406502480f007003001680a40235502500a801c00c00520260120044015f808003e81d00c205e02d8140076020e203f81f80f906483001580a805102000fe07d030813c08003001600a4040011e202000fe07a03081780b005002480c00520240106af07001fc0c005f02a013f1a071015c0a803f81f40c204f0180046000fe07d03081780aa05001d80835887101fc0e004001fc0fa06e03081780a004901000476019c0c005b826409c04000f0073880e006d83341800990270100042011e203f81900c004f02700fe07d0308120080020ee07603ac1b60cd05d82ab58858010007f03e81840a80490100047601800b7056026408002c00f00736c19a0bb0500274133f20f206d0364132092fe06683001760a003f010003c01c00c6683001760a8050010005001e00e0062d3830015c0a202000bb341900c005d828009004000f0070031c408003e41d00d80500266aa04400a004f02480c005a020008d54088014009e03001680a4040011e203f018009e04981000230007c83c81c20d406803341700a004c824b8a0f907903ac1a80bb05b82b413e0928003e41e40e807083781b00d4068033416e092bb050027412808c045fc835419a0c904ec400a004f01800b4040011005c4009e0490180080022007880140060020008803800bc08d5e01388014009e0300148080022007ed4703e0617e07f039010007f03e81980c805e02780fbab1c0c2fc17c04001fc0fa07a035013c07c03c016809e3c05e02780f804001f00b0047b81bc0d0067832815c0a2049024011a0840274a00ce04901b80c00520119701fc09e03e01b80c005e029008f603141780ad0550216bc14409f049023c109abc1a809302d01580a9c0c1c807203501980c9c08d5e65d0b0035019008003e81840bc0540280114041c407c83dc1e40ee07202bc14408e94019409203801800a4023c407c83a01920a904c8253b51abcaa817e09404781760b704f02000fe072032018407c03b01c00dc060029010007c023c40bf047810007f030816c07c02000ff102fc12e07f02000fe06701f00c005fda8d5e07203501980c9ac40b405602a5f025808003e81ac07803b01800b6b814409e04901fc0c205f02a00bb5881fc0c205f02a5d0051027812401ef907b03a01aa0c905c4001f20e106f03701a0099,0x1bec1b7c1ae51a6719dd195d18e017e0173b16e2166215f2153e14ce145013b8136212e21272122911e0116310e6109a101d0fc60f530ee00e890dfe0d800ce80c9f0c630bff0ba80b510b2c0ac80ab00a16096208fe08670810079f0756070d06c1067505c1055004f904a2037902fb027d023101ff018e011e00df00a000570000) else (if page < 20 then (0xaa80490088028013e80b803e01e00ec05e02000e803001755009e0110078013e813409203c014808003a0110040016aa04400a004901800bc0400110064700c204d01e008003a0140064001840bc05002680f004001d00a0032aa04400a004f02280c00400110065f810007f03381780ae04f01f5f823c08003f81e00dc04f01f00d804e02000f8044014004ed46af03501980c97401f80f907903841760b705102480f801e00c77033c18a0bb05b82c015e0ad051024aaa044009e04d02280c00520200088012aa044009e04d02280c00400110030012d404401f20e1049014009a030010006002401100700180091c03e813407803b010007c03a011f2070836017c0b805b828813e099049554088014006002f014808002200a0025d0051027012401cd621c40bf05f01f808003f81f40c205602a00fac008003e81840b004d0100047880e406a03301900c5d5e0da06b03500fe06102f8153f81f20f206a033c19a0c005102100fc0610200084023abc2c00d404981fc0fa06102f01500a00490100047c81a80cf06002f81440a004e024811c0840200078038018aaa0f9079035019e0cd060028812408e042010003c01c00c702357858029c08003f81b80c2054027812408a020008803ba01bb40fe06f032013eaa05380dc05e02b814009e04900f806c02e00e00255506002881380920200072e803e41e40d4067833414409d04c824811c08400f7f03c81c80c8062830015807f03e818409e04502000f8058020008c401900c00560288124084028013c080030016008003a0110027903781a80cf05f028814009f04c824811c08400f4a00ee06702480c0052011d5e17e07f03901c008003f81f40dc064030015009e03eaaa0c0051027812404000f6af0bf04b81fc0f204001fc0fa06402f013c07c03001780380140060027030bf04b81fc0e404001fc0fa06402f013c07c030017803b811abc2c008003f81840bc054028012404001d008f030bf04b81fc0e404001fc0fa06402f013c07c03001780a401dc407f03f01e40e0067030015807f03e818408002c0100074023d58d621c407f03f01c007f03e818409e02000e8047880f2066830015e0ac05102801240400160078039d58e0608003e81e80d406601e00c005a02400671010007f03e81b80bc03001780a801df80cd06002ec14007c0200078038018d5e0f203901a80cc064011002800c004e806ed2aa04b00fa06601d80c005a024008801ba01bb4aa81c405701980a003001780a40400110070022aa071015009e04001fc0bc03001680a404c02000f8046aa047c15003b01c00c005a0290130046aa071015c03e01800bc05a029008f0235787102fc0ae04001fc0f406102f014009203c01800bc054020007554017804401e004a004901e00c005a02a010004400bac438817e0be03f010007f03e81980c3c407f02000fe07a03380c005e02dc806002b810007f03e81d80c204001f00ec05c020008f5635887102f80fc04001fc0fa066030815006002db003201800ae04001fc0fa06102a010005c020008f560e204a01fc0fc07003201800ae04001fc0fa066030817808003001700a4040011,0x23dc239d232122e2226621f3218f2112209f203b1f7c1f3d1ea31e261da61d261c651bf41b771af71ab81a1e19ba1970190a185917b216f4163315721526147f1426137f12a711db113710e0102c0fd30eeb0e2a0d830cb50be90b420a9d0a0309850908088807ee073a06860606059304ab046c03fd037d030c025b01b4010f0000) else (0x11c07c83c81c20d4067833414409f04c824810803c0100077f81f80f907903901c20d4067833418a0ba05782a814409f04c8248109f20e104e826412de40cf06282ec15e09f04e8264125f20e106682ec14409d04c824b841b00cf06282ec1700af051027c133bc0bb05b827c1340990477400e283200e405a02b015002400a00363406682ec16002e01600a37685f01e40f007002000fa07a03801a80cc03c00ef0235785f01c008003f81f40b405601dfc83c81c20bb05b828813e0990497c83c81760b704f82741320929601b009a03c01800b4048011b802000fe0710358134060011e203f01e00cc05c02bc15a0a9e406002f81680ac0540270078025c20cf05d82bc13e09de283e41e40e106783241600af0548290144092aa804d008803400d7e04001fc0e606e02f5f810007f03e81b80b604f01f7c83b01ca0cd06482b7c81c20dc06c03501a009f04e824bb01760b005682a8153fc0fc07c83c41800a2008f101fc0f907903841800a203f010004201d008f141fc0f206a03301900c005c028814009f04e826412408003f81f40bc04c02000b4038011d805001e00b40520110070030011c507e03e41e40e0066030015a0a20500274132092024010003c004e283e41e40cc06002b41440a004e824809804000f0063880fc079030015c0a8051027012407f03e818408001c008fc83241800b8051028013209404902280c004000c5d82b414009d04a022f880f907903801980c0051027c1320600270100042011c806002781380480200084023800a804f027008002801080470015c09e04e010005c021008e002b813809802000b8042011e046af08882000dc06102f01500a004f026811404000ebf02000fe06e0358178076037bf04781fc0c005f82d815e0ac04001fc0fa07203501900bc05a02a013c08003a016008001d7c09602000fa06c030813406002d008df810007f03e81b80bc03b017fe02000fe07d03a01b80d805e01d80dfab1ac41fc0e406281fc0fa072030813c09204501f00dc0440200090047ab1c0c2fc0fe04001fc0fa06402f013c07c03bfc04001f40d806102f016c0a003b0104700fa04d01e008003a011002f56358955038817e07e01fc0fa06101780a402200eaa812d02e0140078030010007402200c0055f00fe07d036018409a03be203f01c00c005701fc0fa04d02000b8040011eac6b12aa07101fc0fc05401fc0fa06101680a402200cd621c409483f00fe07d03080f35887101f807f03e81840bc05c0280082aa83301800a20260102000f907b03841aa0b8f405c01f00ec05a02000e8030017fc0fa04d01d80c005a02000e8046aa04441760b701f00ec06e030017808003e0110070012aa044417603e01d80dc06002f013008003e0110070013e41c20b804e8264111c4060024c08001c,0x1fdd1f1e1e391dfd1d8d1d2a1cad1c571bd71b7e1ad71a5719e71984192018bc185817e917a0170816c9167f161b15d21562151914c3142b1304129511bc110a104b0fa70f5e0eac0e490de60d830d200c6c0c080ae10a6309ff0982089a08000783071f067805eb059404fc044803e20362031602cc025d01ee013a0086003d0000))) else (if page < 22 then (0x3c819e0c505f02ec1440a004f8274125c5079033c19a0be051028013e099049007bf81f80f007083781b60cf06683001417e01f20f20678314144099049013403c011006df807c83c819e0c5051026412402c00f0073b51abc2e008003f81c409a0300148046e0080038819409a03001480465007102480dc06002f01480478810007c83c819e0af054828813e0990497102000f906482a4133f80e006401f00e2051008f101f20d705f0298133b60cd05d827412808caa8110028012406002000f8044019c407c83dc1e40e406782bc14408eb002000c2055024808003a0118003f81f20f607803801b00c806002f816e0b20578258101f20f206c833c1760b704f826412408ef9073833c1920b7057d5409404782200b704f01c40ca05001f00e006e030014808003e011e203e41920af0548266aa047823811006c02e013203e01e00ec06e030010007c03a011e046ed0bf05801fc0fc07c83c01d00e006002e00fe07102780f8041c08d5e16007002000fa071028013c08a02000edd0088028813809202781240600220100048022004e046af049f903841a80cf05f028813e099049023810801ed62160070035010007f03e8150092020008e682dc15e0ad054828813a0990490213841b00cf06282f81760b8051027c132092c6c5d107602ec05c02c0146b032e8714098048e046af07603581a80cf06682300c174014409800c5f010007d03981b00798d01d80bb01700b005155023c11c088036017009901f00f0076030010007c03a0110037102fc11e04001fc0b603e010007f5883c80d406603201680a9c407c83c81c20a204e8264125e40e606682ec15e0ad052028813bda8d5e071037819009f7004001f40e206e02680c0023fc0fc078038419e0cd060027c13b55025011c038819c07803b01b80c005202000e8047ab1a1c2f80cc04001fc0fa07103301700775500277e07f02000fe07d03701800b405402700f807603700f004bb816e0b005782b41520a204c824811c0848f01fc09e03e01d808003e01d008d54088031410804f024811406002000e8046000f907283601920b8d806482e0132096042fc83241600a90520267e814009a03c018008003a014008803aaa031410808003e81840bc04f024811406002000e8047880f9079038419809d04c824b8810007c83c81c80d006783341920b8057828813e0920277c838419e0c505d82bc14409f04cf9033c17c0bb05802bc15a0a5051023b880f4066032018a0bc05c0264089fc0fc07903c01c20d4067833418009d04c824be41e40d4067833414409f04e8264124084ba04f01fc0fa05e01f00f0076032010007c03a00e,0x1e221da51d1a1c9d1c031b761af61a921a2e19a31959190318b9187017fd178c1728166915ec15a314c8147e13b012d5123b1194116f10d8104b0fce0f440eeb0eac0e390e070dbd0d710ca30c320bd90b750b050ab90a5509e5093e08b1089907da075006df0652060805bf057604fa044603e2032302b3023601c5012e00a40000) else (if page < 23 then (0x8003f01c20de06c03501a00cc04efc83c81c80cf06482dc1600af056828811de40e607203341760b005682901457e01f20e705c02dc1600ad05480a3b81760b005782b413e08ee203f81f80f907903001440980490064023c407f03f01e00c005c01f8080031008f101f80f006002e00f80400188047880fc07803301800b804f010005c02c014007b1a07101f80f006602e005c02c0147101f80f0066030017009c02000b805802800e6683001760b0051027012404001700b005001ce046af03f817c0a801ffe07e03e41e40c00510260060011e046af03f81840be054aaa0e0060028812406002a0103e41bc0d7067832416e09fe061c407f03f01e40e003f81f40e206102d8140041c407f03800fe07d03881840b80500278083ab1c0cc681c403f81f40e206102780c00235541c00d4060028812406002a010004555029c11004201b80bc04f02681140600200088012aa87142fc17c07c83c81c20c005102480fe07d03881b00c8054028012008003000f0070023da8d5e1700a702000fe07203881900bc04f02681140600110075f82f80f207083601a80d0067830014409f04e824810807f03e81c40d806402a014009e0400180046fc0fe078030017e0bb04f82000fe07d03801b80c805e02a0103971c0c3880f907903c01cc0d806481fc0fa07103701340600118003e81e80d804d01d808003e01d008d5507e030014409203e0102aa83201800a20490120081d00dda17e0be03f010007f03e817809e04d01f00efab1c0c38811103f81f40e204d0180046e008003e81c40ca05002480c3b51abc2e008003e81c40a004f02480c3ab1c0c2e008003e81c40dc06402480c0023e40e607203781a00cf06682bc14408e0276b10e204781fc09e04001fc0f4054010007c01dd58d621c403f81f40e2049018008003e011aa807f03e81c409e03b01b80c004001f008f9037819e0cc06283001440a004f827412407f026011408003ffe07e03c81e00e1067833418a0c00500274124045e5871709403c01800be05c02c815e07703801240800360180047f81f80f0070833c18009d038013008001ec680cd05d80b8058028eac7030b801fc0fa0710320140092030eac6b107f03f00fe07d038818009203b01b80c003c01d0090047ab1ac4aa81c407f03f00fe07d03881800920300100074024011e065540e283c81900c004f02000fa071037010006002000f0074023c4067030013c08003f81e80b4054027010004001daaa0f207803001440920380103b51abc2e014e04001c40dc06402f014009e04902280c001dd58d6255407f03f00fe07d038818009203b01b80c004001e00e8048023d58e0607f03881bc0c9d58e0617004001f40e206e0320140092030aa8110027812406002000e80475885f810007f03e81e80dc05402780f806fd58e0617e03f81f40e206402d81400760370187f03e81c40ca05002480ec061f20e705f02dc164096043d54088013c0920300100074022008f907383601a00cf0648313a01bb40fa06d03300b7f81f80f90790300144041008f903841bc0d6067832418a0a004e8264124045,0x235422e3225921e921762120209520171fa61f0e1e9b1e031d6c1d201cb01c641bfe1ba81b011a7619e9196918c2179916cb158a14be13f01373131a12c1121a119a113610b610290f9f0f050e780deb0d200c7c0bae0b240ad80a58098a08bc07e1073c06d60615052d04e1045403ee036102c70265020f019c014600fa00970000) else (0xfe07e03e41e40e0066030015a0a204c02480e20310100064023c507f03e41e40e006603001600ad054028812407d038814008002e0140083f81f80f907903341800a204c0248040019008ff03f01f20f207083001440980490080032011aa81c507e03c81c80cc06403001700b005782b41520a204281fc0fa07102801000400110047141fc0cc06403000fc040aaa1c507c83c81c20cc06002c015a0a2049010005c028aaa0c005402881240400147c83c81c80de068033c19a0c805802bc15a0a905102601240900427603ac19a0b00568290117f20e706402c01520a404c0240109e40e406f034019e0cd06282ec1600af0568288124084aaa0c005702881240400177f03f01f20f206002881300920380080032011e806ed2aa05f029c08003f81f40c805e02e014009e04d022804401c00d,0x9a008d507e2074b06b4058b053404800427034f02f9028901d8017f00e80000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1487 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<8381 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6MidBank) i else 0x5204000100001001000020040104000000020000000000000002000102020000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<8382 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<8382 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<8382 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<8382 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<8382 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<8382 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<8382 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<8382 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<8382 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<8382 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<8382 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<8382 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<8382 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<8382 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<8382 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<8382 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<8382 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<8382 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<8382 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<8382 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<8382 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<8382 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<8382 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 15, refAt (1472+i.val)<8382 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1487) : refAt i<8382 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<8382, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1487) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<8382, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1487
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x63804f8018e0136006382b48018e068a006381a38018e09fa006382718018e00c6006781a98019e14c2006780b78019e0a76006783518019e066a0067819b8019e0b6e006783548019e06a20067858b8019e01b6006781678019e119a006783b88019e0e66006781478019e043e006781118019e06920067840d8019e0a52006783ae8019e0466006782798019e0656006783948019e144e006782ba80d3200c704e30031c145400c704c70031c017c00c705b50031c205400c705b90031c1aa400c7055f0031c157400c70b890031c182400c705290031c0a5c00c7023303b3400d616ca00358184800d6160600358463800d60b3a00358526800d605da0035801a8018e06da006381b98018e06e2006383488018e06de0063855e8018e01420063804f8018e0136006380f08018e12a6006382dd8018e0b2e006382f48018e0bd6006382cd8018e09fa006382718018e0bce006382d08018e0b4a0063834f8018e00c6006781b58019e14c2006780b78019e0a76006783518019e066a0067819b8019e0b6e006782dc8019e0d2e006781b48019e162e0067806d8019e0ab6006782b68019e04ee0067852d8019e059e006784658019e0aba006783678019e16fa006783bd8019e0ee2006783998019e061e006781478019e0446006783658019e0eb6006784678206a00c704e30031c017c00c705b50031c16e400c706970031c157c00c7056f0031c156c00c70b890031c157400c706090031c14a400c70b8b0031c08cc00c7053d0031c08840e9d005f82718017e0a02005f81178017e1046005f80fd8198a006b0b65001ac0c24006b0b03001ac2934006b0b75001ac08b4006b02fb001ac019c006b005f001ac018c006b00350078c00b401e300f100b5c028402d7009f00b5c026c02d7016b0123c091c04b303c9012cc0f7c04b303ef012cc0e2404b3068f012cc13f404b304e3012cc141404b302cf012cc1dc404b30633012cc07cc1081024780b58091e16ca024785268091e1606024785ba8091e045a0247817d8091e00ce0247802f8091e00c60247801a8091e005a024780788091e01360247804f8091e0142024782dc8091e0b6e0247819b8091e066a024781848091e048e025981f38096607ca025981ed8096607a6025981dd80966072e025981bd8096603c2025980b7809660a760259827e8096603fa0259852e8096607b2025981eb809660ada0259839080966056e0259813b80966055e0259852d80966059e02598251809660aba025983678096614a20259827b80966061e0259818d809660eba0259819681a2a048f016b0123c2d94048f0a4d0123c2c0c048f0b750123c08b4048f02fb0123c019c048f005f0123c018c048f00350123c00b4048f00f10123c026c048f00a10123c16e4048f05b70123c0cdc048f03350123c0c24048f02ed0123c091c04b3056d012cc1c8404b30259024ec13f4093b04e3024ec0b3c093b0a5b024ec1dc4093b0a33024ec18cc093b0505024ec07cc093b072d024ec198c093b0535039740966056e025981578096604ee02598368809660e8e0259818d809660e8a025981998096607a2025981e780966078a0259845e80966077a025981ca8096606f2025980bc8096602de0259806d809660b36025982ad8096614ba02598366809660bce025985be80966078202598187809660b42025981df80966034e0259846d809660b4a025980ef82c42048f05b90123c0cdc048f06b10123c1ab4048f04fd0123c138c048f02bf0123c1414048f02810123c2e24048f0247012cc14ac04b30771012cc210c0e81024782ad8091e0a0a024782718091e09fa0247834e8091e0aba024782858091e0a52024783678091e0a720247841f8091e04660247827d8091e0e9e024781858091e048e0259812c82072050304e30140c0cdc050303350140c132c05030281024ec1e4c093b0833024ec08cc0a5102bf81c180afe0a76038480b5c2d9402d70a4d00b5c2c0c02d70b7500b5c08b402d702fb00b5c019c02d7005f00b5c018c02d7003500b5c00b402d700f100b5c027c02d700a100b5c0c2402d702ed00b5c157c02d7088300b5c05ac057f03c9015fc0f7c057f0389015fc138c057f0b89015fc1414057f01f9015fc18240e59016b85ba805ae066e016b819a805ae04fa016b8441805ae0ade016b82af805ae16ca016b8526805ae1606016b8116805ae05f6016b8033805ae00be016b8031805ae006a016b8016805ae01e2016b804d805ae013e016b8050805ae0b72016b8184805ae05da016b8156805ae165e016b8368805ae06f2016b81bd805ae171a0a328078c16e401e305b70078c0cdc01e303350078c22dc01e3059f0078c168c01e306250078c110401e304450078c110c01e304390078c0e9401e3038b0078c16ec01e302c50078c2aa401e30b2b0078c171c01e3053b0078c1a8c01e300db0078c1c0401e3041b0078c271401e308ff0078c1c8401e302b70078c09dc01e302af0078c2dfc01e305cd0078c1b3401e30a510078c0ccc01e3030f0078c0c6c01e302bf0078c145c01e305d10078c2d7c01e301a50078c1b2c01e30a550078c03c402d7040100b5c05ac093b01d9024ec077c093b010d024ec1274097b06a1025ec2114097b04bf025ec12f41121022d85ba808b60b72022d82db808b6066e022d819a808b616ca022d8184808b61606022d8463808b60b3a022d85c1808b60142022d801b808b6013e022d804d808b6172e022d85cc808b6173a022d81f3808b607be022d81f2808b607b6022d81d7808b6117e022d81e9808b60686022d82f5808b607c6022d81dd808b603c2022d80a0808b602de022d809c808b60a76022d8351808b611fa022d806e808b601b6022d8338808b60b36022d82f1808b607b2022d80a8808b603b6022d80de808b61156022d82ca808b60ada022d8390808b60eb2022d82e4808b60aba022d82ad808b60346022d80d2808b613f6022d8367808b60b0e022d8116828b2173b0b9905cec2e5c173b0b6505cec2e741705) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5af0031c031c00c70b1d0031c16d400c7022f0031c16c400c7026d0031c140400c706bf0031c13fc00c702e10031c137c00c701f70031c139400c7072b0031c13ec00c703270031c182400c7032b0031c14e400c7022b0031c0b5c00c70ae90031c095c00c705170031c0bc400c702010031c2b9c00c703a50031c0e2c00c7071d0031c017400c700430031c225c00c707a90031c10e400c700590031c06cc00c702bd0031c2c4c00c707a50031c1f6400c704310031c0c5400c703330031c1b44120100358581800d6116e003582cf800d60b4600358526800d605da003585b2800d606120035801a8018e0a26006381b18018e06ce006381af8018e06ba006385668018e0ae2006382dd8018e0142) (ReplayFast.packedGroup 2 0x6782da8019e0b620067853b8019e14d200678033805ae0716016b802e80e9201e307430078c1d7c01e3052f03984019e0b66006782d78019e018e0067858e8019e0b6a006782d88019e14ee006785348019e0716006781d28019e16120067802c82a7200c704450031c16cc00c701a70031c128c00c7))))
def a0 : List (Nat × Nat) := [(26,0x7f03f01f20f20600288130011), (47,0x19a0bb05802bc15a0a9), (49,0xe203f81f20f207803341800af056828813209204281f40e004902000c0022008), (51,0x3880f907903c01c20cd060028813209203f81c009e04902000c0022008), (120,0x10007c83d01e00e406c03201700a8), (320,0x38a0f205e02e01600af05682a4144085), (351,0x7141980c8060027008001c)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x36d82da80db60b66036d858180db6116e036d820c80db6083e036d820e80db60b7e036d846280db6024a036d80f380db60b76036d82d280db60bce036d834f80db616b2036d85ae80db6082e036d81b480db6048e036d81ce80db609ba036d80fc80db615ce036d80a280db60a2e036d84b58233a06d3055d01b4c16c406d305b501b4c09b406d306bf01b4c07f406d3020101b4c2b7406d3091b056f40b1e00c602c782da80b1e0b6202c7801a80b1e160602c7818f80b1e14ee02c7853480b1e058e0369851c80da606d6036981b480db61496039081b5c0ea406d7005d01c740da60246036982d980da6045a0369858680da602ee036980ba80da6062a0369802e80da613b2036981c680da60b2e0369848f80da60b360369834f80da60bce036982d281682062b05b3018ac16bc062b0905018ac0dd4062b03a7018ac0cf4062b0597018ac16ec062b0b25018ac166c062b05a5018ac16840bcd02c782da80b1e0b6202c7801a80b1e14d202c7853b80b1e057202c7803180b1e045e02c7813680b1e060202c782d980b1e0b5e02c7827f80b1e160602c7852680b1e05da02c7811180b1e062a02c781b280b1e0b5a02c781dc80b1e084202c781c880b1e075602c7821b80b1e126602c7809180b1e000a02c7802180b1e0aba02c7815680b1e0d3e02c782d280b1e0b4202c782f380b1e0b3602c782cb80b1e0bc602c782ca80b1e0b9202c781a980b1e0ab602c7848d80b1e0d0e02c7812680b1e045602c7811480b1e0e6202c7859c80b1e0e7202c783ad80b1e058e074881a9c16cc06a705af01a9c031406a705b501a9c08bc06a705b101a9c09b406a7050101a9c1afc06a702e101a9c07dc06a704e501a9c1c7406a7072b01a9c1e9406a7060901a9c016406a7022b01a9c0b5c06a707a901a9c0bc404ad0315858180c5600c6031582da80c56006a0315853b80c560b620315853480c5604460315815c80c56045e0315813680c5606020315828080c560b5e0315827f80c56149a0315817680c56048e0315809180c56000a031580b380c56062a035385a380d4e07520353821a80d4e0aba0353815680d4e0306035382ad80d4e12360353834380d4e049a0353811580d4e04520353839880d4e16720353839c80d4e0eb60353816381d22030702e100c1c07dc030704e500c1c1c740307072b00c1c1e940307032700c1c061c030707b100c1c060c0a85031580b380c560246031582da80c560b620315853480c5605720315811780c5604da0315818080c560b5e0315827f80c5605da0315811680c5606520315812c80c56055a0315815b80c560ab60315848d80c560d0e0315812680c5604560315811480c560e620315859c80c560e72031583ad80c56058e0748815bc0784056f05b3015bc128c056f05b5015bc1404056f06bf015bc137c056f01f7015bc1394056f04fb015bc1cac056f032b015bc0c9c056f06e5015bc06fc0a85028f82d980a3e0b5e028f84d980a3e120a028f81d380a3e067a028f82cb80a3e0b76028f858c80a3e0b36028f82d280a3e0b4205e6812cc22dc04b3059f012cc0e8404b305db012cc10cc04b305bb059a4091e0b66024782d78091e018e0247824d8091e0602024782d88091e116e0247820f8091e168a024782df8091e073a024781c18091e034e024780f08091e0b4a024780218091e0e1a024783358091e121a0247838c8091e10ee0247859b8091e156a024780518091e0e3a024780e781ba2044705b30111c16bc044708b70111c167c044705a30111c0464044702230123c16b4048f044b0123c1084048f03910123c0eac048f09330123c0014048f00c50123c0094048f00430123c1e94048f00570123c0164048f08710123c1984048f05670123c23ec048f04b104504088e0232022382d98088e0b5e022380638088e02f2022381118091e000a024781168091e168e024781d48091e071e0247854e8091e00b20b088116c059c045b05b30116c16bc045b00c70116c0c04045b05b10116c069c045b01e10116c18a4045b07ad0116c0294045b01dd03ed4088e0b66022382d78088e083e022385a28088e1666039c8031c16d400c7022f0031c16c400c7026d0031c0c0400c705010031c1afc00c705b30031c00d400c704ff0031c2c0c00c70a4d0031c111400c704430031c106c00c704a30031c001400c700630111c148c044705370111c139c044702d30111c20dc04470aaf0111c13ec044702e90111c18040447038b0111c0bbc044704e10111c08a404470ae90111c145c044702230116c10e4045b01210116c0194045b07e90116c015c0f29022380028088e163a022382da8088e0b66022382d88088e14d20223815e8088e00ce022381d28088e0862022380218088e00ba0223814a8088e055a0223846b8088e0f36022383b58088e0e3a0223834d8088e0902085a8031c293400c70b030031c00d400c704430031c106c00c700630111c16d40447022f0111c16c40447026d0111c1404044705af0111c13fc044702ed0111c088c045b04310116c156c045b055d0116c1a1c045b024d0116c08ac045b02290116c1824045b05290116c1804045b07390116c1cac045b09610116c13d4045b095903a54088e1606022385268088e0882022382dd8088e0b8e022383808088e0d3e022382d28088e0b42022382f38088e0b36022382cb8088e0836022382218088e088a022382da8088e0b620223801a8088e00ce022383bd8088e0872022380b58088e0446022d8032808b600c2022d84ec808b614ce09048111c1114044700670111c10e4044701e30111c0454044704410111c16ec044705c70111c1c040447069f0111c1694044705a10111c179c0447059b0111c165c04470b1d0111c16d4044705b30111c16c4044705af0111c22dc0447059f0111c168c0447097f0111c1734044702230116c2764045b04dd0116c07e4045b0a670116c2b9c045b03a50116c1744045b00250116c04b40e15022385848088e029a085280b5c13fc02d7053900b5c0ad401e1) (ReplayFast.packedGroup 3 0xb0301b9c10f406e701e501b9c2d1c06e7012301b9c293406e7077b01b9c16d406e705b101b9c00d406e70a6701b9c0da406e7038f01b9c10d406e7017901b9c2c4c06e7018703d640dc600c6037180b380dc602460371852680dc6058e037183bd80dc60b6a0371811780dc60b620371813680dc60d7e037182d980dc60b5e0371801a80dc609fe0371858180dc603c20371811680dc6161a0371815b80dc60652037180bb80dc602f2037180ba80dc606de037182ad80dc612360371834380dc6049a0371811580dc615be0371830480dc60a52037184b08256206df08b701b7c167c06df05db01b7c10cc06df091f034f40db6149a036d801a80db60602036d816380db60ef6036d80b580db600c6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x500c1c059c0307037100c1c2d1c0307043d00c1c07940307037300c1c0ea403070183024ec105c093b0435024ec05e4093b0025024ec1eb4093b0187037e4105e0b6a041781178105e0b62041781368105e0d7e041782d78105e0aba041782ad8105e1236041783438105e049a041781158105e15be041783048105e0a52041784b08256206e7) (ReplayFast.packedGroup 1 0x3070a4d00c1c0b1c0307077b00c1c018c030705b500c1c08bc0307050100c1c00d403070b0300c1c0bb40307036d00c1c048c0307))))
def a1 : List (Nat × Nat) := [(49,0xe203f81f80f907903341900c005782b414409203800c0052011), (181,0x8003e41e00e406a8320150099), (193,0x3880fe07e03e41e40e406683201800af056828812407f01800a4040011), (273,0xe203f81f80c8060028813c09c04901c409e04001800a4040011), (278,0x38807f03e81c40dc05002480c0052011), (291,0x1c407f03f01900c0051027813809203f81c409004001800a4040011), (300,0x3880f2067030013c07f03e81c409c04902000c0040011), (327,0x7101fc0fc079030014409e04901fc0fa0710300124080030010007803a011), (347,0x3880fc06682e015a0aa04c82140fe07d03881a00a0030), (355,0x1c407f03f01f20f2072038419a0c806002bc15a0a204900c0052011), (394,0x3880fe07e03c81800a204f027012407f03e81c40c004902000c003c011), (425,0x5540e203e41e40cd05c02bc15a0a2042814006002000f8068022008), (436,0x1c408003f81f20f207803901c00cf064030015e0a204f8264124080), (437,0x7e030013c09c03e0100042011), (439,0x72033818006a033019009c040), (440,0x7101fc0fc07c83c81c80cd064030015e0ad05102480fe07d02480c0052011), (523,0x7102000fe07c83c81e00e4070033c19a0c806002bc15a0a204c8248108080)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5b30169c010c05a704a10169c16bc05a700c70169c16c405a705b50169c09b405a706bf0169c13fc05a702ed0169c2b6c05a7022b0169c0b5c05a704350169c095c05a701190169c009405a70a9d0169c081405a7061d0169c016405a7093502c94090e05a60a5280f7c0ac403df00ef00f7c0aec03df030900f7c16c403df04ff00f7c07bc048704f50121c13dc048702410121c090c05bb0259016ec14f405bb02c7016ec14a405bb029b016ec1d8405bb076d016ec0b0c05bb02bd016ec145c05bb0209016ec0b6405bb078d016ec0a440eb902c7816480b1e05ae075c80f7c078403df05b300f7c069c03df04a300f7c16bc03df00c700f7c16d403df05b100f7c29a403df0a7700f7c0c7c03df02bb00f7c08bc03df026d00f7c140403df06bf00f7c13fc03df02f300f7c07bc058f06090163c14a4058f072b0163c0ba4058f06010163c07ac058f02050163c08a4058f02590163c1d24058f02570163c2ba4058f02ef0163c1384058f032d0163c145c058f02df0163c2584058f026b0163c0ca4058f055d0163c0bd4058f07db0163c072c058f079b0163c2704058f05510163c2ccc070d01ef80f0807be0b6601ef8251807be0b6a01ef82d8807be14d201ef853b807be057601ef8117807be04da01ef8280807be0d7e01ef827f807be059201ef856d807be045601ef816b807be120601ef8574807be04ae01ef83ae807be0a2e01ef8102807be065601ef818c807be0c0201ef8395807be064e01ef8372807be037e01ef8139807be03de03868139c046404e7017903d5407be0b6601ef80d3807be094601ef81d0807be0d060b1e80c1c16d4030705b100c1c00d403070a6900c1c29dc030702bb00c1c16cc030704ff00c1c2c0c03070a4d00c1c11040307044500c1c110c030705bb00c1c128c030705c700c1c1c040307018300f7c182403df0a5300f7c182403df02b100f7c03bc03df02bb00f7c16d403df022f00f7c140403df05b100f7c13fc03df052900f7c07bc04e7072b0139c13d404e704f70139c096404e7053d0139c0a6c04e707610139c1db404e702c30139c0af404e705170139c082404e702d90139c1e3404e7029103ae4096603d60259810281e320447049b0111c0c040447053d0111c164c044702e70111c01ac12ed01ef82da807be0b6201ef8534807be074a01ef82d9807be14ee01ef81c5807be008601ef82d7807be018e01ef8117807be04da01ef827f807be05d201ef8300807be03d601ef8102807be045201ef83c6807be15d201ef8177807be09c201ef828b807be0f3601ef84b0807be00b601ef82ae807be153a043080c1c16cc0307044500c1c069c030705af00c1c031c030703a500c1c0e2c030705b100c1c22dc0307059f00c1c168c030702c900c1c2b6c030702d700c1c10c40307075b00c1c052c0307002500c1c2a740307033300c1c237c0307071900c1c1c34114100ef826f803be03de00ef80fb803be09ca00ef813981de200c705b50031c08bc00c705b10031c09b400c705010031c1afc00c700350031c13fc00c70b030031c293400c702ed0031c018c01df01830077c148c01df05250077c14dc01df04e70077c0b4c01df08370077c2abc01df04fb0077c0ba401df01f70077c180401df02ef0077c138401df02050077c08a401df0ae90077c095c01df05170077c096401df02c70077c048c01df00050077c059c01df02130077c1cf401df02230077c259401df080f0077c15cc01df06870077c0bac01df04cd0077c1ef401df07490077c03bc05bb0317016ec0b7406e307e501b8c1a6c0edd022383ca8088e00ae0223811180dc608960371821f80dc60fd203908109c16c4042705b50109c09b4042706bf0109c248c0427021301b8c1a1c06e30a7301b8c17f404d502c782da80b1e0b6202c7817980b1e083202c7820f80b1e06a602c781c180b1e058e0371809280dc603ce0371849180dc60426037183fd80dc6063a0a72812cc16d404b305b3012cc16c404b30035012cc13fc04b30b03012cc0ae404b30a69012cc0b1c04b30123012cc001404b3025901b8c112c06e3039101b8c0eac06e304a301b8c292c06e3004301b8c1e5406e3005703cd40966058e02598091809660b620259811480966040a025982da8096604da025981118096605f6025981b5809660e920259811680966099a0259819481a1a044702c70111c048c044705af0111c126c044705b30111c0bb40447080d0111c088c04b30493012cc120404b3025901b8c2d1c06e3038f01b8c0ea406e3071d01b8c010c0c0d02598091809660b62025982da8096604da025981168096604b20371819480dc60ab606868163c1084048f0a3901234060e0b6a0183801a8060e05e6018385818060e058e018380c180dc605f6037181a980dc606d2037181b880dce087e0373803280dce00c2095681b4c0bec06d3043d01b4c019406d3006104cf40d4e05f60353820c80d4e00ca035380308254203070a4d00c1c0b1c0307077b00c1c018c030705b500c1c08bc0307050100c1c1afc030705b300c1c00d4030704ff00c1c2c0c030708b700c1c167c030705a300c1c0bb40307018301a9c0d9406a705ad01a9c112c06a703b901a9c10fc06a7042101a9c24cc06a704a301a9c049406a701e701a9c001406a7069f01a9c169406a705a101a9c179c06a7059b01a9c165c06a705e301a9c165406a705c901a9c0da406a7090501a9c0db406a7043701a9c105c06a702e101a9c137c06a701f701a9c139406a7035301b9c1c7406e704fb01b9c1cac06e700b501b9c1bf406e7032b01b9c0c9c06e701af03ec40db603ce036d809280db605da036d859e80db6004a036d80c381bf206d3036501b4c0ee406d305ad01b4c24cc06d3069f01b4c169406d305a101b4c179c06d3059b01b4c165c06d305e301b4c165406d305c901b4c10fc06d301e701b4c049406d3042101b4c16d406d305b101b4c22dc06d3059f01b4c168c06d30a6701b4c0da406db09d901b6c10dc06db0b1301b6c061c1679) (ReplayFast.packedGroup 3 0x2b10169c16d405a705b10169c29a405a70a770169c090c05a700ef0169c0aec05a7022f0169c0c2405a705010169c13fc05a701ef0169c2d1c05a7038f0169c0ea405a702d3016ec182405bb0529016ec0b7406e3072b01b8c13d406e304f701b8c096406e3053d01b8c0a6c06e3076101b8c1db406e302c301b8c0af406e3051701b8c082406e302d901b8c1e3406e3029103ae40b760b6a02dd853b80b76071e02dd82d980b760b6202dd853480b76075202dd802180b76094202dd82d780b76018e02dd812180b76045e02dd813680b7609fe02dd817480b760c0202dd811480b7604b202dd857480b7605de02dd827080b760a2e02dd83cd80b7612c202dd802d80b760aba02dd854e810d205a7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x257827f8095e05da0257856d8095e04560257816b8095e086e0257812b80b76023202dd801280b7605e202dd810280b760c3a02dd83d480b760b2602dd802c824d205a7) (ReplayFast.packedGroup 0 0x25782d98095e0086025782d78095e018a025782d88095e0b6a025781368095e0d7e))))
def a2 : List (Nat × Nat) := [(49,0x7101fc0fc07c83c819a0c806002bc15a0a204900c0052011), (119,0xcd06482b4132085), (193,0xe203f81f80f9079038419a0c906002bc15a0a204901c0040011), (247,0x1c407e03e41e40e407083341920c005882bc15a0a204c82480fe07d0388100040011), (265,0xe203f01b60bc05782a814c0a204f8264124084), (273,0x2aa04a0144092043021006e0300148090022004), (289,0xf907283341920ad), (291,0xe203f81f80c8060028813c09c04901fc0e204802000c0052011), (299,0x2aa07101fc0f907383241800af04c82100fc07102000f0060029010007c03a011), (300,0x3841920b805b8264128087), (313,0xb802000fe071036013c060011), (355,0x3e41e80e706c03241700b7), (361,0xe203f01f20f207083341920c005882bc15a0a204c82480fe07102000a4040011), (425,0x1c00cd06403001760480200084030011), (436,0x1f80e0066830017607c0200084030011), (438,0x3b51abc0fa071030813c092030010007c022008)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb1500dbc0774036f019100dbc1934036f06190325403060b6a00c182d880306006a00c185348030614ee00c182d9803060b5e00c1858180306149a00c1817680306018201b781b2806de0b5a01b78222806de089601b781dc806de07ee01b78210806de072201b781d5806de126601b78251806de018601b78011806de024601b78021806de0d3e01b7830e806de0b4a01b782d0806de0bce01b782cd806de0b2e01b782f1806de0b2a01b782e4806de140e01b78432806de0f4a01b78004827fa018305b50060c16c4018300350060c29a401830a770060c16cc018305af0060c2c0c01830a4d0060c0bb4018300c70060c0304036f044300dbc2d1c036f03f500dbc107c036f038f00dbc0ea4036f002300dbc048c036f04a100dbc010c036f061d00dbc281c036f086500dbc1e94036f000904ff403060b6600c182d780306018e00c180db803060c1200c182da803060b6200c1801a8030614d200c1853b80306057200c1818f8030609c600c1827f80306160600c1852680306094600c180d380306052600c1814780306018201e981c1807a6071a01e984ec807a60b7601e982cb807a6166a01e982cd807a60b4a01e982d08179a01830b030060c0c7c018305b50060c00d401830a770060c16c401830a690060c2934018304ff0060c138c018302b90060c06dc018306090060c16cc018305af0060c031c018304a30060c069c018302930060c0a3c018301e10060c1404018308b70060c167c018305a30060c0bb4018300430060c1c340183066b0060c23cc018300bb0060c15e4018303030060c1cac018302e90060c07dc018306010060c0814018302250060c07a40183078d0060c1dd4018302ef0060c1384018302cd0060c1e6c018305290060c016c018301b10060c072c018303250060c20e40183064d0060c2ad40183036f0060c2284018302ad0060c1b44018302970060c247c0183092b0060c0ca40c6d00bb805e802ee017e00bb805d803060182026a8147c0dd4051f028f01ce40a4e0b6a0293828080a4e0b660293858e80a4e0836029381f880a4e0716029381d280a4e00460293802180a4e044e029382bc80a4e06060293804080a4e0e56029384ff80a4e05d2029380fb80a4e03ea0293846b80a4e08ea05c08113c16cc044f05af0113c02f4044f00bf0113c02ec15a901b782da806de0b6201b7801a806de14d201b7853b806de057201b7818f806de09c601b78280806de0b6601b782d7806de09fe01b78581806de116e01b782cf806de0b4601b78526806de0a4e01b78190806de059601b78113806de05ae01b783ba806de0afa01b783ae806de05ca01b780f6806de03d201b78199806de065601b7829e806de0c0201b7811a806de0e5601b78193806de036e029382d680a4e088a0293822580a4e07ee0293821080a4e07560293806180a4e00460293809180a4e0c56029383d280a4e13d6029380c382cfa036f05b500dbc16cc036f05b100dbc16bc036f02ed00dbc031c036f01b70149c110c05270b470149c0fd40527041f0149c0e3c052703a90149c008c052701230149c1284052700430149c187405270a0703d2406de0b6601b782d7806de018e01b78251806de0dca01b780d8806de036601b780d7806de036e0293812080a4e04d6029381c180a4e06ea029381be80a4e02460293801181e9204d705b30135c128c04d705af0135c031c04d705b10135c09ac052700430149c2b5405270b850149c05ec052700230405409ae051e039c8120c16cc048305af0120c2c740483038b0120c2b540749018381848060e0b620183801a8060e09fe018385268060e05da018381808060e0eee018380318060e0576018380c1809060ef6024181098090605920241816b81d6a042702430109c03bc042702bb0109c16c4042705af0109c13fc042706090109c14a4042702130120c13d4048304f70120c090404d7078f0135c1d0c04d702510135c1d2c04d701eb0135c0a4404d702930135c14f404d7029b03b64084e0c12021380778084e0576021382da8084e045e021382d88084e04da021382808084e09fe021383958084e155e021383008084e03d6021381028084e04520213812c8084e0e96021385748084e0e7a021382708084e042605168115c0cbc045702c90115c0b5c0ca9018381848060e149a018381768060e0602018383bb8060e00c6018381218060e006a018380778060e0576018382da8060e045e018382808060e0b620183827f8060e1606018381588060e0306022b817d808ae0456026b8304809ae0a52026b812c809ae0a7a026b8300809ae0536026b8395809ae0ec2026b827a809ae0586026b815e809ae0db6026b81048145a04b301eb012cc08140e91022b8158808ae063e022b815d808ae0b62022b82da808ae04da022b835f808ae09fe022b8179808ae0592022b81158096605ae02598163809661206025985748096609f20259828b80966147e0259815e80966042a025982c2809660a42026a812bc0e2c04af005d01d24060e0612018385268060e05da018381808060e0eee018380318060e0562018382da8060e0b620183801a8060e14d20183853b8060e0486018380778060e0576018381178060e0a02018382d98060e09fe018385818060e0306025781698095e06ca025782d68095e0896025781dc8095e0722025781d58095e1266025782518095e0d3e025782d28095e0b42025782f38095e0b36025782cb8095e0bc6025782ca8095e0b920257812b809660c12025982948096605ba025983958096609ea0259827b8096604b20371829e80dc60536037183b080dc60eda0371816180dc6057a0371828b80dc604120371816c80dc60f1a0371814881d7205bb05b5016ec29dc05bb0391016ec16cc05bb05b1016ec29a405bb03ab016ec010c05bb0243016ec08bc05bb026d016ec13fc05bb02ed016ec0ba405bb0601016ec08a405bb0259016ec2ba405bb02ef016ec138405bb0517016ec258405bb055d016ec10dc05bb0119016ec00940c0d) (ReplayFast.packedGroup 3 0x17f8380805fe16c6017f80be805fe0716017f826e805fe14ce017f827d805fe074a017f8195805fe0046017f84ba805fe11c208a080bec16cc02fb01e300bec048402fb097f00bec2d8c02fb01a700bec128c02fb05af00bec189402fb013b00bec26b402fb080700bec06f402fb017f00bec05f414d900c182da803060b6200c1801a80306160600c1852680306063e00c1853b8030614d200c18060807a6147201e9812b807a6036e01e9852580e42036f05b300dbc16bc036f0a3500dbc030c036f012300dbc0dac036f031500dbc069c036f01e100dbc05ec036f0b0d00dbc0174036f002900dbc0e34036f09d900dbc16ec036f059700dbc166c036f05e700dbc1684036f05a500dbc1a7c036f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3ef00f4c16ec03d3012300f4c05ec03d30b0d00f4c2c5403d301dd00f4c06fc03d3058900f4c1bc403d3087500f4c25bc03d304af052f405fe0d7e017f82da805fe0b66017f82d8805fe09fe017f845b805fe0b3e017f82d1805fe0882017f8221805fe0836017f821c805fe07e2017f82dd805fe034e017f80f1805fe0242017f84bf805fe0b8e) (ReplayFast.packedGroup 1 0x3d301e100f4c069c03d308b700f4c167c03d305a300f4c189403d305e100f4c0d5c03d3043b00f4c106403d3))))
def a3 : List (Nat × Nat) := [(93,0x7102760fe07e03c81b00c806002e015c0a204f026412407f03e81c40c0040018008003a011), (96,0xe203f81f80f9079038419a0c806002b815a0a90510248060011), (190,0x3811abc3880fe07903c01c007f03e81c00c2049017808003a011), (191,0x7101fc0fc07c83c81e00e006403001780ae052026412407f0380100040011), (193,0x1c407f03f01f20f206683001620ad0510248052011), (219,0x3880fe07e03c81800ae051027813809203f81c40c004902000c0042011), (244,0x3f81f80f207003201800ae03f81f40e206002d010007c03b018007803a011), (265,0x1c408003f01f20f2073038019a0c906002c415e0ad0510264124090), (275,0x5540e204ec1b00b804c80f8078030010007c03a011), (277,0x3f81f20f007383801b00c906002e016e080), (288,0x1c408f04702200f207803601800b8051027813809904901c008003e01e00c0040011), (299,0x78030013c09c0380100042011), (300,0x3601920b805b8280132087), (309,0x38812e08f04702200fe07e03c81b00c806002e015c0a204f026412407f03e81c40c0040018008003a011), (327,0x7101fc0fc07903201800a204f027012407f03e81c40c0040018008003c011)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x18380df8060e0b1a018383ed8060e161e0183843a8060e095e09208061c16c4018700350061c13fc01870b030061c2934018702ed0061c060c018700c300f7c0aec03df023700f7c0f2c03df03d100f7c0f3c03df077700f7c078403df01ef0109c1dec0427022b0109407be046e01ef81e7807be048601ef82da807be0b6201ef853b807be14d201ef851b807ba046f02bb011bc16c4046f05af011bc13fc046f01f1011bc138c046f02cf011bc21b4046f0917011bc093c046f04f903ae4030e030600c381848030e060a00c382da8030e0b6600c382d78030e160600c385268030e018602378183808de048a02378594808de0796023781e8808de079e023781e6808de0786023782f3808de0246023780f0808de018e023780d3808de0b76023782d0808de161a023782d2808de0d3e0237858b808de164e023780ee808de037e023782c6808de0fb602378326808de161e02378257808de0c9602378486808de098a08688061c060c018703090061c16d4018700350061c0bcc01870b030061c2934018702ed0061c1ddc018704e30061c03040187077b0061c08dc018700c30169c0d4c05a703690169c058c035301a90169c10fc05a7006501c8406a6024601a982d9806a60b5e01a98063806a603c201a98586806a6035202d381c480b4e071a02d384ec80b4e06fa02d382dd80b4e0b2e02d382cd80b4e0bce02d382d080b4e0b4a02d3834f80b4e164e02d380ee80b4e037e02d3837c8262a0353005d00d4c019403d10163821c8058e00ca038a8061c16cc01870b030061c22dc0187059f0061c168c018706250061c2934018702d30061c0d94018705ad0061c11140187044b0061c0ee4018704490061c10fc018703f70061c1084018703910061c24cc018705bd0061c128c018701250061c079c0187013b0061c1a7c018705a50061c1684018705e70061c166c018705970061c178c018705950061c1724018702d70061c2394018707ed0061c2284018701a90061c012c018701630061c263c018700c3016ec1b6405bb0b3f016ec06fc0c8d016380068058e10ce0163802b827da018705b30061c012c018705af0061c030c02c7013b00b1c079c02c7012500b1c128c02c702ed00b1c187402c70163016ec0b7406af01b101abc06bc06af07a101abc1bf406af000904ff40b76094602dd834080b7611ce02dd804980b760d92090e80b1c16cc02c705af00b1c030c02c705b500b1c05b402c704c300b1c058c0c5902d782d980b5e0b5e02d7806180b5e027602d780f380b5e024a02d782da80b5e033202d780ab80b5e037a02d7838b80b5e167e02d7847380b5e001a02d7800480b5e0cb602d7836c80b5e131e07d08169c16d405a705010169c0c1405a705b30169c00d405a70b030169c22dc05a7059f0169c168c05a70a4d0169c0bb405a7017f0169c020c05a703b70169c16ac05a704470169c0d8405a70b470169c10f405a703f50169c107c05a70aeb0169c0e3c05a709330169c079405a704a10169c0b0c05a701370169c04a405a704770169c2b8405a7054f0169c053405a7000d0169c002405a7098f0169c27fc0df902c380bd80b0e03ca02c382d980b0e0b5e02c3806380b0e16c602c384d680b0e03b602c380cc80b0e02ae02c383dc80b0e0f7602c3851780b0e0f5a02c3848880b0e035602c380cf80b0e02c605fa8149c169c05270b630149c177c052709ad0149c067c052701db03dd4020e0b66008382d78020e018e008382da8020e0b62008385818020e034e008380f08020e0526008381588020e0712008381c18020e06ee008381c68020e0672008381be8020e06ea008380928020e12fe008385868020e02f6008380118020e028a008383858020e0c72008384708020e1342008380968020e010605fa811bc138c046f05b5011bc1404046f06bf011bc16c4046f04ff011bc1374046f01f9011bc2b9c046f04fb011bc2564046f0537011bc0a5c046f0529011bc1824046f0237039540ac603c202b182d980ac60b6202b182d780ac6056202c3844b80b0e0cae03ee8158c0784056305b30158c16bc056303a30158c24140563039d0158c0e64056301250158c04ec056305970158c25fc0563017b0158c201c0563059b0158c241c056305e70158c16940b41029380f080a4e0b6a029382d980a4e0b620293801a80a4e16060293852680a4e14ce0293814980ac6071202b181c180ac613b202b181be80ac6024a02b184bf80ac60b2e02b180bd80ac60b3602b182f380ac60b4202b182d280ac6120e09688149c16d4052705b10149c299c052702f90149c0784052705b30149c16bc052700c70149c13fc052708b70149c167c052705a30149c07dc052701e90149c04940527013b0149c08940527097f0149c2c34052702930158c05ec056308070158c2d8c0563029b0158c077c056301bf0158c18dc056305bb059340a6e0b66029b858680a6e03c2029b825180a6e0b5e029b806380a6e11ce029b837a80a6e0b76029b859380a6e0c96029b80ee80a6e03220910814bc149c052f02d702be40a4e0b66029382d780a4e018e029382da80a4e1652029384c380a4e1306029382f380a4e033e029380ed80a4e037a029382d080a4e13ae05a48112c04ec044b01e10112c16cc044b01a70112c16bc044b00c70112c16d4044b08b70112c0cbc044b03eb0112c16fc044b017b0112c1694044b08070112c241c044b08a50112c1c54044b01bf0112c152c044b07ad0112c0cb4044b0323032a407a603c201e982d9807a60b5e01e98063807a6116e01e982cf807a60b4601e98312807a60bc201e9821d807a6083201e981f7807a603d2022582dd808960246022585868089602f6022585878089603ba0b3a80fbc078403ef05b300fbc069c03ef04a300fbc16bc03ef00c700fbc22dc03ef059f00fbc168c03ef031700fbc256403ef031900fbc07a403ef012500fbc1b1403ef013b00fbc226c03ef01db00fbc06f403ef08e700fbc1bd403ef064d00fbc20e403ef0a6b00fbc16ec0c95) (ReplayFast.packedGroup 3 0x818040803a613b600e983d1803a60cfe00e98174803a60de600e9801c803a610aa00e98331803a600f200e98074807be05fa07c68061c16c4018700350061c13fc01870b030061c22dc0187059f0061c168c01870a4d0061c0bb4018703090061c030c03df04d900f7c1c2403df036300f7c0d9c03df035f00f7c0d7403df0a0100f7c252403df05a500f7c16ec03df02f900f7c168403df05e700f7c166c03df059700f7c060c03df035100f7c0aec03df087f00f7c209403df02fb00f7c086c03df01f100f7c1c6c03df089300f7c1ddc03df031d00f7c07f40ded018382d98060e034e018382d78060e018e018383538060e159a018382878060e0246018385868060e162e018385938060e03ba))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x81825180206088a008180d3802060b5e008180638020608360081858e802060186008182da802060a02008182d880206006a0081827f8020605da0081815c8020614ee00818534802060182008184ec80206074a0081812b8020607960081802180206004600818113802060936008180028020600d2008182bc802060c3600818502802060606) (ReplayFast.packedGroup 1 0x206160600818526802060882008182dd802060b8e00818380802060d3e008182d2802060b42008182f3802061166008182cd802060b2e008182d9802060886))))
def a4 : List (Nat × Nat) := [(64,0xe203f81f80f9079038419a0c806002b815a0a204901c0060011), (65,0x1c407f03f01f20f207003341900c0057028813809203f81f40e203001600a0040011), (97,0x7101fc0fc07c83c819a0c005882b4144011), (177,0x78038018009c0380100042011), (193,0x3ab1abc3880fc04981fc0fa07102480c003a011), (212,0x3880fe07e03c81c00c806002b814409c04901f40e204902000c0042011), (244,0x1c407f03f01e40e0064030015c07f03e81c40c0040018007803a011), (251,0x1c407f03f01f20f207003641900c0057026412407f03e81c4080030010007803a011), (274,0x1c407f03e41e00e006c03201800b805702700fe07d03881840a004802000c004001d), (283,0x7101f20c905682a4132028), (329,0x3811abc1ac0d404001fc0dc06102a014009203e01b808003a011), (331,0x8003e41e40e706c02dc1520a2), (333,0x7030e205f01fc0f203f81f40e205c028012406002f), (344,0x1c407f03801900c0057028813c09203f81f40e2040018008003a011), (353,0xe046af0e203f80fe07203881840a805002480c005e0220100074024011)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x638031802ee16e200bb85b9802ee014200bb801b802ee078600bb8594802ee0bce00bb82d0802ee0b4a00bb8040802ee078e00bb805d8054e05f6015380a9805ae0792016b8032805ae00c2095480a9c16d402a705b100a9c29dc02a70a69051b402ee02f200bb80f0802ee0176015381e48054e02820968805dc16cc017705af005dc031c017705b5005dc16c401770a77005dc29a401770379005dc0e540177004304794020609ca008182ad82a2200c700050031c0c1c00c700350031c13fc00c700c30031c01e400c7002b0031c0c1400c705b50031c16cc00c705af0031c2c0c00c700630040c0f44010303cf0040c0f34010303c30040c2ca4010300c70040c069c010301e10040c16ec010301230040c2c34010305e70040c1684010305a50040c1a7c01030b170040c2cec010301dd0040c06fc010307db0040c193401030b0f0040c067c0103064b0040c2434010304c5043440016006a0005827f8001601860005803c8001600560005858180016000a0081805080206013603bc803cc16d400f30501003cc16c400f304e3003cc20bc00f3017f003cc180400f30695003cc08d400f30609003cc14f400f301ed0419400160056000582da800160a0200058182800160b62000582d780016006a0005827f8001605e60005858180016000a0079805d801e601020079803c8054e05f6015381a98054e0352015384ad8054e09ba015380fc8054e12b20153836d8054e0c62015381048145a017708b7005dc167c017705a3005dc1894017705ad005dc112c01770449005dc10fc017703d1005dc0fdc01770421005dc16f401770125005dc079c01770069005dc2bc401770629005dc063401770b3f036c401e60b6a007982d8801e60b5e0079801a801e6160600798040801e603c20079803c802ee14ce00bb8041802ee0176015380a9805ae117a016b81e6805ae072a016b82cd805ae0b76016b859a805ae0bce016b82d28168202a705b300a9c078402a7008300a9c049402a7097f00a9c08b402a7017700a9c05ec02a703f300a9c260c02a7090900a9c16ec02a7015304c0402ee0b5e00bb845b802ee083a00bb81e1802ee168a00bb82df802ee07d600bb81ce802ee0b7600bb82d2802ee02f600bb8011802ee0c6a00bb80e982872010703ef0041c195c07450081821e80206079e008181fa80206083e008180f28020602f600818034818a200f305b3003cc16bc00f300c7003cc00d400f304ff003cc2c0c00f30a4d003cc078400f30083003cc02ec00f302b1003cc0be400f301e9003cc07dc00f30125003cc089400f3022d003cc25fc00f30177003cc05ec00f303f3003cc260c00f30987003cc16ec00f30153003cc071c130100058015800160186000582da800160b620005801a8001609fe0005858180016063e0005815c8001614ee0005853480016000a0079851c801e6036e0079852580e42000b05af0002c01e4000b03d10002c0fdc000b04210002c0eac000b00050040c008c01030af10040c048c0103007503d2401e60b6a007982d9801e60b5e00798176801e6018e0079803c80206168e008181e78020607ea0081820f80206071e008181d4802060936008180028020600d200818011802060246008183d2802060c360a04803cc16d400f30501003cc16bc00f3028f003cc078400f300bb003cc020400f30303003cc05fc00f302fd003cc01e402d7016b00f7c2e3c03df08bd00f7c0d0403df03cd00f7c0f0c03df059b00f7c16ec03df05e700f7c2c8c03df05a502d0405ae0b5e016b824d805ae048e016b8002805ae02ce07c6803cc01dc00f3007900b5c01d402d700950135402ee06f200bb81c1802ee06fa00bb8578802ee02ce00bb8091802ee02f600bb80c681eb2010305b30040c069c010304a30040c16bc010300c70040c02ec0103004302bc400ae0186002b82da800ae0a02002b82d9800ae0b5e002b801a800ae09fe002b8581800ae116e002b82cf800ae0b46002b8526800ae0882002b8222800ae0886002b820d800ae0b76002b8063800ae034e002b82e3800ae0e02002b82d3800ae0d3e002b82d2800ae0b42002b82f3800ae0b36002b8060800ae0602002b8040800ae045e002b8031800ae02fe002b827b800ae09ce002b8015805ae0ef6016b821c805ae01d2016b8078805ae02d601ef80f1807be024201ef84bf807be062e01ef8159807be16c601ef82a4807be033e05de8015c1104005705bb0015c171c005707010015c1a7c005705a50015c1684005705e70015c166c005705970015c16cc005701a70015c16bc005700c70015c0ed40057035b0015c16d4005705b10015c13fc005708b70015c167c005705a30015c0ae400570a770015c29a4005709d90015c0e94005702570015c010c005700f10015c0ccc0057070d0015c19ac00570b670015c2284005707190015c2ad4005706610015c1bcc005701cb0015c00ac03df001d0404405fe0e52017f80fd8198a010300350040c030c01030b030040c2934010304410040c16ec010305c70040c1c040103069f0040c1694010305a10040c179c0103059b0040c0304010308b30040c0264010100c182da803060b6200c1827f80306117a00c182718030616f200c18417803060c1200c1830081a5201030a4d0040c2c0c010304450040c16d4010305010040c00d4010300810060c03a40183017f0060c138c018100e9821c803a60b6a00e982d8803a602c600e98030803a614ce03a48060c2c0c01830a4d0060c1104018305bb0060c171c018307010060c1a7c018305a50060c1684018305e70060c110c018300810060c10e4018304450060c25b4018304310060c16bc018305b30060c031c018308b30060c106c018301e30060c069c018303cb0060c25f4018300050060c04840183077b0060c166c018305970060c2c74018305b50060c1404018300350060c22dc0183059f0060c168c018306250060c05fc0183017d0060c2664018304e70060c13940183038b0060c0bac018300230060c05ac137d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x25b0031c14f400c702050585400ae0b66002b80d3800ae0946002b82d7800ae018e002b85c2800ae1166002b81be800ae0732002b82f3800ae0086002b8386800ae0b42002b8335800ae0b4a002b8486800ae0e32002b855a800ae0de6002b80e5800ae03920ab68002c0c14000b05b50002c2c0c000b08b70002c167c000b05a30002c2934000b00050015c1c24005703630015c0d9c0057035f0015c0d7400570a010015c0d44005705a50015c16ec005705a10015c060c005705e70015c02840057009b0594400160186000582da800160a0200058182800160b620005801a8001609fe00058179800161606000585268001600560005803c80016000a006381838018e04da006381178018e02fe) (ReplayFast.packedGroup 2 0x2ee048600bb8077802ee057600bb82da802ee0a0200bb82d8802ee09fe00bb8031802ee09ea00bb827b802ee058e00bb8294802ee10d600bb8300802ee03d600bb810281d2a00c705b50031c140400c706bf0031c16cc00c705b10031c05fc00c7060b0031c08d400c7))))
def a5 : List (Nat × Nat) := [(2,0x7101fc0fc07c83c819a0c806002b4144011), (21,0x3880d806002e015c0a204f027013209204001fc0fa04001800b8040011), (49,0xe203e41e40e406682c015a0a40510264124084), (60,0x3880f206682e01600ad0548288132092), (64,0x1e40cf05f02ec1600af0568294144092), (65,0x3880e006002b813c0800388180080030), (93,0x3880f907903341920b00568288132092), (96,0x17e03880f907903341600ad0510264124028), (116,0xe203e41e40f007003001320920380100042011), (191,0x19a0bc05802b41540a4)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x25b82dd8096e1576025b80ef82352048f05b30123c2c34048f01e10123c069c048f04a30123c16bc048f00c70123c2c9c048f01ef0123c063c048f01bf0485409060b66024180f0809060246024184bf80906120a024181d3809060b2e024182dd809060b36024182f3809060b42024182d2809060d3e0241848380906162e096880f5c07ac072d022582d9808960246022585868089603c2022580fb8089602e2022580fd8089612fe0225810980896071a022584ec808960b76022582cb808960b36022582f3808960b42022582d2808960d3e0225848380896162e09688109c16cc042704a30109c16d4042700130109c04ec042708db0109c06c4042701b50109c1e84042700b103a6407ee0b6601fb8586807ee03c201fb80d3807ee094601fb82d7807ee018e01fb845b807ee0b3e01fb82d1807ee0c4a01fb82f0807ee087601fb82dd807ee164e01fb80f7807ee031e01fb80df8242a03ef05b300fbc22fc03ef037b00fbc0f7c03ef059b00fbc04ec03ef097f00fbc179c03ef05a100fbc169403ef090705084054e03c2015382d98054e034e015382518054e149a015383bd8054e0b5e015380638054e0b6a015382d88054e006a015385818054e116e0153820e8054e07b2015382df8054e118a0153820c8054e0b760153841e8054e0b4a015382f38054e024a015381f58054e0d3e015385ac8054e16ba015384618054e02a601f78533807de073a01f780a2807de12d601f78486807de0cda01f78335807de03a201f780ef81bb202a70b0300a9c22dc02a705bf00a9c169402a7041d00a9c16ec02a70b4500a9c00d402a7038300a9c258c02a7001300a9c2bbc02a70a1501e1401fe0b66007f82d7801fe018e007f8033801fe000a007f82da801fe0b62007f801a801fe1606007f818f801fe14ee007f8534801fe00fe015385a38054e07ca0153820f8054e071e015381d48054e094a015380918054e0026015380218054e15ca0153802b8054e00b2015380438054e10ce0153837f8054e0de60153803e8054e0cee0674803fc22dc00ff059f003fc168c00ff028f003fc054c00ff01eb003fc01fc03ef038d00fbc276403ef05bb00fbc165c03ef0b3500fbc166c03ef05a500fbc16840bcd007f80b8801fe03c2007f82d9801fe034e007f8251801fe0b5e007f8063801fe0026007f8021801fe0d4a007f823e801fe00fe01f7803e807de03ee01fb855d807ee036201fb80da807ee0f3601fb824a81f1203ef05b300fbc010c03ef012300fbc2c3403ef01e100fbc069c03ef05af00fbc031c03ef05bb00fbc07bc03ef093700e3407be03c201ef8593807be0c9601ef80ee8193203db049b00f6c11fc101901eb845f807ae07c601eb82cd807ae0b7601eb82f3807ae166a01eb82d28168202a701e100a9c16cc02a701a700a9c128c02a705af00a9c031c02a705b100a9c22dc02a703b300a9c107402a7034f00a9c0f6402a705bf00a9c0e0c02a7017100a9c169402a7001300a9c1c3402a7004300a9c1a9402a7066b00a9c01f402a7090d00a9c051c02a7071900a9c184c02a70b3700a9c1bcc02a700a7030a4019e000a006782da8019e0b66006782d88019e0b5e0067801a8019e16060067845b8019e0b3e006782d18019e149a006782208019e088a006782218019e0836006781f08019e0b76006780638019e034e006782e38019e0e02006780b58019e02a600678033807ae087201eb80f1807ae024201eb84bf807ae16c601eb80f4807ae14ce01eb81d2807ae024e01eb8450807ae025a01eb8471807ae0e1601eb82ac807ae03b606168093c067c024f012702a4407a6116e01e982cf807a60b4601e982d9807a603c601e98090807a612fe01e985b1807a60b6a01e981c5807a6002601e9838b826b2039f070100e7c16cc039f01e300e7c0484039f097f00e7c2d8c039f01a700e7c128c039f05af00e7c031c039f062500e7c126c039f047f00e7c25e4039f097b00e7c25c4039f06eb00e7c049c039f06a100e7c2284039f019d00e7c24a4039f01cf03874019e0b62006782da8019e04da006780b58019e0882006782dd8019e0b8e006783808019e0b66006780d38019e0946006782d78019e018e006781f08019e163a006781da8019e06b60067827f8019e116e006782cf8019e0b460067815c8019e14ee006785348019e0186006781c58019e074a006781818019e01620067803e8019e0026006784ff8019e00ce01e98218807a6035201e980e3807a6066601e980f4807ae0ab601eb8415807ae0aba01eb829b807ae059a074280f4c0b8403d3067700f4c1c7403d306f300f4c016410c901c782d98071e034e01c782518071e0b5e01c780638071e0b6201c783868071e0cd601c785b38071e114201c7838c8071e10ee01c783d98071e0de601c7805381852035305b100d4c16d40353026d00d4c0f8403530b1d00d4c16cc035305af00d4c0bb40353076500d4c0f2c0353067d00d4c126c0353047f00d4c0bfc0353097700d4c26540353007700d4c01d40481016b82da805ae0b62016b8074805ae14ee016b85348095a02a703e100a9c16cc02a703f100a9c01ec02a7044100a9c16ec02a705c700a9c1c0402a7044500a9c069c02a704a300a9c16bc02a700c700a9c2c7402a705b500a9c16c402a708b700a9c167c02a705a300a9c189402a700c300a9c10e402a701e300a9c048402a7097f00a9c262402a7098d00a9c2d8c02a70b0500a9c263c02a7063d04c84030e07c200c3853b8030e14d200c381c58030e0d4a03a48002c1964000b05b50002c16cc000b05b10002c16bc000b00350002c13fc000b0b030002c22dc000b059f0002c168c000b0a4d0002c030c000b000500a9c0aec02a7024300a9c20b402a700bb00a9c143c02a7051300a9c145402a7036300a9c0d9c02a706a700a9c280402a7094900a9c158402a7056900a9c128c02a702fb00a9c086c02a7049b00a9c1c6c02a7035900a9c08ac02a709d100a9c2dec02a704c500a9c229402a7047700a9c0bf40be1) (ReplayFast.packedGroup 3 0xb0007c003c044b09ff0112c1c740f4901eb82d9807ae0b5e01eb8063807ae00b201eb80e48244a02ab05b300aac127c02ab05b500aac004c02ab013700aac2d8c02ab012f00aac26b402ab00b300aac02d402ab014f00aac05540dfd0137809b807ae025201eb823b8153a025f05b30097c16bc025f00c70097c2d8c025f01270097c26b4025f08a10097c053c025f004b0097c04bc0f41015382d98054e0b5e015380638054e0b6a015382d88054e006a015385818054e116e015382cf8054e0b46015382518054e034e015380f08054e02a601eb8091807ae161a01eb8112807ae14ce01eb80f58090602e2024180fd8090612fe024181208096e028a025b80938096e1442025b84508096e048e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7f8002801fe0b6a007f82d8801fe006a007f8581801fe116e007f82cf801fe0b46007f803f804a602a6012982d5804a6168e0129821e804a607ca0129820f804a615d601298499804a603ca012980aa804a6071e01298533804a6075201298007804a600b2012980e4804a6029a012980f5804a60dce0129809480896114608a08007c2b94001f) (ReplayFast.packedGroup 0 0x1fe00ce))))
def a6 : List (Nat × Nat) := [(2,0x3880fe07e03e41e40cd06002b4144011), (7,0x5540880140092030016808003e011), (51,0x1c407f03f01f20f206683201800a204901c0060011), (63,0x3880fe07e03e41e40cd064030014409203f80c0040011), (97,0xf907903c01c20cd06002ec16e0ac051026412407a038010007c03b01800a8040011), (147,0x2000fe07a03081780ae05002480f806e020), (151,0x1c08d5e1c404001fc0f406102a014009203c010007402200c), (155,0x8003081540a004901e008003a00c), (169,0x1c407f03f01f20f207003201800ac05102480fe07d03880c0040011), (170,0x702357871010007f0308140092030016808003a011), (181,0x1c407c83c81e00cd06002881320920380100042011), (212,0xe203c81e00d806783001700af05602a81500a204f0270132092038010007c03c018008002200a), (227,0x702357871013808003f81f40e4022010007c03a01a009004401800a), (231,0x3a01abc38807f03e818409203001680a4040011), (244,0xe041c4078030013807f03e81c00c204902000b4040011), (245,0xe2044410007f030816c04001f), (246,0x7102480dc06002d014808002200c), (247,0x75638181fc0fa07a03881a80c805002480f806e030), (251,0x3880fc070030015809c04001fc0fa0500248100058020), (253,0x1c4079038018007f03e81c40c0050024810006002d), (265,0x71010007f03e81b00c2030016808003a011), (291,0xeac7030e201fc0fa071028012406002d)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8b833e8022e049a008b81278022e152e008b83c88022e0ab6008b82ae81a22003b0013000ec05c4003b01e1000ec16cc003b01a7000ec128c003b05af000ec031c003b0905000ec26cc003b033d000ec0e54003b0597000ec11fc003b059b000ec1f14003b05e7000ec0224003b01d1000ec063c003b008d000ec06d4003b05a1000ec2a9c003b0273000ec20e4003b0875000ec1a04003b05a5000ec2acc003b01750550400360b66000d80d3800360946000d82d780036018e000d82d880036118e000d82ce80036075e000d845f800360686000d82f58003607c6000d81bd80036072e000d82cd800360bc6000d8386800360086000d82f3800360b2a000d8335800360b42000d82e4800360b4a000d848680036028e000d838c800360ac6000d859b800360de6000d805380036003a000d838e80036001a0614803fc16cc00ff01a7003fc128c00ff05af003fc031c00ff05b5003fc16c400ff0a69003fc29dc00ff02bb003fc13fc00ff08b7003fc167c00ff05a3003fc0d6c00ff03b5003fc110400ff03e1003fc030c00ff038b003fc0e9400ff05bb003fc0c0c00ff00b1003fc01f400ff007b003fc004c00ff05c7003fc0fc400ff0701003fc2b5c00ff01c7003fc0f2c00ff01a9003fc11fc00ff0431003fc052c00ff0a9d003fc009400ff06d5003fc022c00ff01ad03e24019e000a006785818019e116e006782cf8019e0b46006785268019e00ce007f81b1801fe06ce007f81af801fe06ba007f8500801fe06a2007f81a2801fe0b76007f804f8060a00cf00050033c16d400cf05b10033c00d400cf0b030033c293400cf0067003fc01fc03d302fb00f4c05ac03d3009f00f4c026c03d303d300f4c02fc03d303df00f4c019403d3006104d2402fe14ee00bf8534802fe06f600bf802e80e5a00ff0a4d003fc2c0c00ff0035003fc13fc00ff0067003fc2dc400ff05b3003fc2dcc00ff01a7003fc16bc00ff00c7003fc001400ff05b5003fc16c400ff007f005fc02fc03d30a6700f4c048403d3009f00f4c028403d3003700f4c026c03d301e100f4c0f6403d303df00f4c0e5c03d30b2900f4c25fc03d3014500f4c179c03d3012700f4c168403d305a500f4c1a7c03d30b5d0486404860b66012180d3804860b5e01218063804860b6a012182d880486116e012182cf804860b46012182208048608360121821c80486074a012182dd8048603c601218090807a612fe01e980a2807a60b8e01e98093807a60e0201e98450807a6025a01e98471807a60e1601e982ac807a603b60616805fc02fc03d3009f00f4c00dc03d301e100f4c07dc07b100bf8220802fe083600bf81f0802fe087200bf82dd802fe03d200bf82e381c0200ff05b3003fc069c00ff05af003fc031c00ff04a3003fc0c2400ff05b5003fc16c400ff0a77003fc29a400ff007f005fc027c017f00a1005fc026c017f01e1005fc0dec017f0397005fc2ca4017f03bb005fc0f4c017f070d005fc010c017f05e7005fc087c017f026d005fc23cc017f066b005fc1684017f03dd005fc1694017f067d005fc2434017f0303005fc1c64017f0ab5005fc075c0af1007f82da801fe0b62007f8534801fe14ee007f82d9801fe034e007f82d7801fe018e007f8251801fe0612007f845b801fe0b3e007f82d1801fe089a007f8220801fe163a007f820d801fe07c2007f81c5801fe074a007f82dd801fe013a007f804b801fe0036007f8021801fe0b8e007f81e5801fe07e2007f8380801fe043e007f8136801fe15d2007f803f802fe086200bf808a802fe153a00bf8012802fe00b200bf805f807ee0f7e01fb82bc807ee00fa09fe803fc16c400ff05b5003fc09b400ff05b3003fc010c00ff01a7003fc16bc00ff00c7003fc128c00ff067d003fc0c0c00ff025f003fc097400ff0579003fc212400ff00bd003fc02fc00ff0517003fc23ac00ff06e1003fc04cc113d006782da8019e006a006781798019e16060067803f8019e05f6006780918019e00ce01fb8094807ee087e01fb8032807ee00c209568094c16d402530a770094c292c0721012382da8048e0b62012381798048e06d20123853b8048e14d2036a8033c01fc00cf02fb0033c019c024700050091c16d4024705b10091c16bc024700350091c13fc024702f30091c2c0c02470a4d0091c04a40247077b0091c0d4c0247012300fdc137403f7095b00fdc256403f706db00fdc082403f7025100fdc145c03f7053903af4048e024601fb8112807ee03f60241803280906071a024184ec809060b76024182cb80906048e024182cd809060d3e024182f3809060b4a05a08112c0dec044b006501ef404a600fe01298033804a6000a012982da804a60b620129801a804a616060129818f804a614ee01298534804a6147201298091804a6062a0129802e804a6071a012984ec804a606f6012982dd804a60b2e01298123804a60b360129834f804a60bce012982d28168200ff0067003fc001400ff05b5003fc16cc00ff05b1003fc00d400ff0b03003fc22dc00ff059f003fc168c00ff0625003fc01fc025303650094c16b40253044b0094c0ee4025304490094c0f9c025304210094c24cc025305bd0094c128c025301710094c048c0253069f0094c1694025305a10094c179c0253059b0094c165c025305e30094c1654025305c90094c04a4044b043f0112c079c044b02250120c299c048303ab0120c003c048300870120c061c048301af0120c2cf404830b3f0120c150c048307ab0120c242c0483015f0120c1b640c91022582d9808960946022582da8089613b2022580098089602760225838b80896026e022582ac808960fda0225845080896096e0225833c80896036207a08094c0d94025303b90094c16b4025309330094c1a7c025305a50094c1684025305e70094c166c025305970094c178c025305950094c1724025305b50094c16cc025305b10094c29dc02530a690094c2764025303ab0094c004c025300430094c003c025300570094c021c0253079b0094c12540f89) (ReplayFast.packedGroup 3 0x4f823f8013e070e004f82cd8013e15b6004f80458013e0bce004f81818013e047a004f812f8013e04ba004f82d08013e0c7e004f831e8013e0a52004f84248013e0b4a004f8027801f60cda007d83c8801f61172007d816c81772003b02ed000ec2934003b0035000ec2c0c003b04ff000ec0aec003b01e1000ec0034003b083d000ec00ac003b0ad7000ec1d94003b05b1000ec16d4003b026d000ec05c4003b05b3000ec069c003b04a3000ec16bc003b00c7000ec004c003b001d003ec010c00fb06a5003ec1a0c00fb08f3003ec0c0c00fb047d003ec01f4011b008b0046c0d54011b04330046c2c7c011b01470046c1c64011b05630046c1984011b06f30046c029c0c29008b815d8022e09fe))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1d8063800760b6a001d82d880076006a001d85348007614ee001d818f8007600ce001d815d80076000a001d827f800761606001d85268007605da001d825180076034e001d803f8007603c2001d800680076107a001d80b8800760056001d856b8007604da001d83b280076003a004f84e08013e13b2004f81ba8013e06f2004f85998013e0b2e) (ReplayFast.packedGroup 0 0x1d82d9800760b5e))))
def a7 : List (Nat × Nat) := [(6,0x7101fc0c0056028813c09c04902000fe07d02000b0040011), (14,0x7101fc0fc07c83c81c20cd060028812407f03e80c0040011), (51,0x3880fe07e03e41e40cd0640300144011), (69,0xf9079033c1920be05b82c015e0aa0510264124037), (95,0x3e41e40e106683001760b7056028813209202000b0042011), (144,0x3880fe07903c01c00c806002780fe07d0380100040011), (145,0x1c407e03e41e40cd060028813209203e0100042011), (148,0x3880fe07c83c81c20cd060028813209203f0100042011), (274,0x70030015809c02000b0042011)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7b821a801ee02f2007b84a5801ee0392007b80a6801ee030e007b8569801ee064607ac8027c264c1165002b82d9800ae0b5e002b8063800ae05da002b8526800ae000a002b801a800ae00ce002b800e800ae0ef6002b8576800ae0eca002b827f800ae0576002b854c800ae0b6a002b82d8800ae1606002b845b800ae0b3e002b8251800ae034e002b80158013e03c2004f81158013e0a52004f8027801ee05ee007b8533801ee127e007b803d801f6107a007d80b8801f600fa00a3803f8028e011a00a380928028e028a00a384b58028e144200a380518029e04da00a7811e8029e011600a781e38029e086600a782ed8029e08fe00a782dd8029e142600a784868029e10f200a783368029e03be09848051c0784014705b30051c0494014701450051c25ac0147083d0051c069c014705af0051c031c014705b10051c229c014703bd0051c2e14014703f30051c179c014709970051c16ec014705a10051c02940147006d0051c1694014707e70051c077c1309008d81f780236085e008d813680236047a008a803fc078400ff084f003fc077404e5007d815d801f60746007d84d9801f6072a007d81cc801f6024a007d8136801f6047a007d8045801f612ce007d8139801f6030e094a803dc137400f702f7003dc078400f705b3003dc069c00f705af003dc031c00f705b5003dc16c400f708c7003dc167400f703af003dc22fc00f70343003dc17ac00f703df003dc22bc00f7095d003dc166c00f705e3003dc049400f70145003dc179c00f70595003dc25ac00f705a1003dc172400f705a5003dc1a7c00f705cf003dc2d7400f708b9003dc243400f70ae7003dc238400f7066d003dc0ba400f7071d003dc072400f7000303ca4013e006a004f827f8013e00ce004f815d8013e149a004f800e8013e0ef6004f854c8013e0b62004f85818013e000a004f85768013e0056004f80f08013e0456004f82948013e064a004f81768013e0eca004f82da8013e0b5e004f8027801ee02e2007b803d801f60712007d84e0801f61482007d81bc801f6024a007d8136801f6047a007d8045801f6070e007d8139801f6030e094a803dc05c400f701e1003dc16cc00f701a7003dc128c00f705af003dc031c00f708b7003dc167c00f705a3003dc189400f70013003dc084c00f705e1003dc10ec00f703c9003dc16ec00f7047f003dc1f1400f709a3003dc07440c99004f85268013e1606004f801a8013e000a004f80338013e003a004f83bd8013e15da004f80158013e03c2004f82d98013e0946004f827f8013e0576004f854c8013e0b6a004f82d78013e118e004f82ce8013e075e004f845f8013e0686004f82f58013e07c6004f81bd8013e001a004f81ef8013e115e004f82cd8013e0bc6004f82dd8013e1352004f809d8013e024a004f824d8013e12e6004f82f38013e0b2a004f81558013e0b42004f82e48013e151a004f82d28013e07a6004f85098013e1422004f80348013e0dd2004f84838013e131e004f838a82872005705b30015c069c005705af0015c031c005702ed0015c1d94005705b50015c16c4005708b70015c167c005705a30015c1894005704410015c2c74005703e10015c10e4005703cb0015c16ec005701e30015c11fc005705c70015c00ac009f0a670027c0e94009f01450027c265c009f00a50027c01b4009f006b0027c1514009f01d104cd400ae0882002b82dd800ae0b8e002b80f1800ae0796002b82d9800ae034e002b8251800ae0b5e002b8063800ae0b6a002b82d8800ae116e002b82cf800ae0b46002b8312800ae0716002b8009800ae0426002b838b800ae160a002b8429800ae1312002b8382800ae0862002b81f8800ae0606002b81368022a003b0035000ec019c003b02bb000ec0014003b05b5000ec16cc003b05b1000ec16bc003b04ff000ec2c0c003b0a4d000ec29dc003b0a69000ec0074005703650015c16b4005704450015c112c005703b90015c0f9c005703910015c0eac005709330015c128c005701710015c004c005700c50015c010c0057069f0015c1694005705a10015c179c0057059b0015c165c005705e30015c1654005705c90015c00ac009f06050027c1d34009f00890027c021c15a9002b81b2800ae0772002b82d6800ae1266002b834f800ae0b4a002b82d0800ae0bce002b82cd800ae0b2e002b82f1800ae0b2a002b82e4800ae07ce002b8222800ae0b6a002b82d9800ae0b62002b82d7800ae05da002b8181800ae00f6002b81fb800ae15ae002b8136800ae0eca002b81e8800ae0116002b823f800ae086e002b83e2800ae0232002b80438252a003b05b5000ec16c4003b0035000ec29a4003b0a77000ec019c003b0005000ec16cc003b05af000ec2c0c003b0a4d000ec0bb4003b00c7000ec0074005704430015c2d1c005703e50015c0e3c005703a90015c127c005700130015c010c0057002b0027c0ccc009f0aed0027c1d94009f03cf0027c013c00fb0435003ec01f400ff06a5003fc181400ff060f003fc070400ff071d0330401f60606007d803d801f607ea007d81368022a009f01190027c2a74009f005904a5400ae1606002b81c7800ae0b66002b81d4800ae0086002b81f2800ae0026002b824f800ae0b56002b8499800ae168e002b8526800ae0886002b82d7800ae018e002b801a800ae0576002b82da800ae0b62002b827f800ae116e002b82cf800ae0b46002b80158013e0356004f80598013e0c22004f83068013e0c0a004f83078013e0ce6004f83798013e1146004f838e8013e086a004f833f8013e1142004f83308013e0f52004f81738013e08ee004f80e28013e05e2004f80518013e11ae004f82a68013e152e004f81728013e07ea004f82ad8013e0a7a004f81438013e045207368015c0f94005704430015c16cc005705af0015c031c005705b50015c16c4005702ed0015c1a94005703030015c01ec005703f50015c2b5c0057026d0015c1d940057008b0015c10d4005701790015c052c00570a9d0015c07340f71) (ReplayFast.packedGroup 3 0x7d8062801f6009e007d8136801f6047a007d8045801f6086e007d80a1801f61296007d8012801f600b2007d8043801f6035e007d837681eca00f70013003dc04ec00f707c5003dc022400f70087003dc286c00f707a1003dc11ac0f3d002b8176800ae149a002b8002800ae006a002b8033800ae003a002b83bd800ae15da002b83b2800ae09fe002b815d800ae1532002b82da800ae0b66002b82d8800ae0b5e002b8581800ae116e002b82cf800ae0b46002b8312800ae018e002b8015801ee0b56007b8221801ee168e007b81f2801ee087a007b81e7801ee1266007b8092801ee03ca007b834f801ee0456007b82d2801ee0a52007b82d0801ee0bce007b8027801ee04da007b811e801ee0116))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2b854c800ae0eca002b8015801f606ca007d82d6801f6088a007d8225801f60772007d81f3801f6087e007d81e8801f61266007d8251801f602e2007d8092801f603ce007d823f801f60d3e007d8115801f60b4a007d8294801f60b42007d82f3801f60b36007d82cb801f60bc6007d82ca801f60b92007d803d801f60722007d8533801f6120a) (ReplayFast.packedGroup 1 0x76006a001d8033800760576001d8002800760b6a001d82d9800760b62001d82d78007609fe001d858180076149a001d817680076003a002b83bd800ae15da))))
def a8 : List (Nat × Nat) := [(14,0xe203f81f80f907903341800a204900c0040011), (39,0x6342aa071015c03e01800b4052011), (61,0x2aa01f40d806102800f006002d012008003a011), (63,0x7f03e81c40d804f01d80c003e011), (70,0xf907903ac1c00c906002ec16e0b00510264124060027010006e02e)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9d8176802760166009d805880276013a00bf853f802fe00ae00bf80c4802fe014a00bf83d6802fe0d7200bf80b382d12016701190059c0f0c016708bd0059c0f3401670b8f0059c035c0167059b0059c16ec01670a9b0059c179c016701870059c168401670b270059c1a7c0b4900b182db802c6004a00b180a5802c603c200b180bc802c6023200b1845b802c6014a00b180e4802c6030e00b18139802c60f5a00b180b6802c602ce00b180b0802c6158200b1852b802c602d200b1848f81a7a014f014b0053c1ed4014f08d50053c1eec014f07230053c12cc014f05f904134029605da00a5830f80296126a00a583cf80296127200a585a2802960012067e804ec0464013b039d004ec26cc013b0395004ec2c4c013b0167004ec061c0f59001d818280076000a001d82dc80076066e001d801a800761606001d8526800760882001d82dd800760b8e001d8380800760d3e001d82d2800760b42001d82f3800760b36001d800e80276011a009d821c8027600ca009d803082bda011b02fb0046c0014011b03370046c0cd4011b055f0046c2934011b0b030046c106c011b00d50046c16dc011b08b70046c167c011b05a30046c1114011b04410046c16ec011b05c70046c1c04011b08ff0046c1894011b00d70046c2714011b027d0046c1734011b04430046c220c011b05b90046c00d4011b04ff0046c0ae4011b02ad0046c2a14011b06d10046c251c011b038b0046c095c011b08470046c2bec011b03330046c12a4011b00190046c0174011b06b30046c0c6c011b05170046c1744011b0afd0046c080c011b01a50046c0c3c011b06db0046c1cec011b07b90046c0bbc011b02f50046c072c0fa5001d858180076149a001d8220800760b76001d82e3800760e02001d834f800760b4a001d82d0800760bce001d82cd80076000a001d819b80076066a001d82af800760836001d806a800760b6e001d845b800760b3e001d82d180076088a001d847f800760c4a001d806b80076138a001d844180076163a001d806c800760cd2001d808a800760886001d81828007604fa001d82dc80076006a001d817680076003a008d821c8023603c6008d844c802361522008d80ed80236029a008d80ab8023615ee008d83228023615ca008d849d802360c3e008d8206802360cfe008d85948023608ce008d806681e9a003b0b03000ec2934003b0441000ec16ec003b05c7000ec1c04003b069f000ec1694003b05a1000ec179c003b059b000ec165c003b0005000ec0cdc003b0335000ec157c003b041b000ec0354003b05b7000ec22dc003b059f000ec168c003b0445000ec23fc003b0625000ec035c003b09c5000ec220c003b0b1d000ec0364003b0669000ec0454003b0443000ec0ed4003b035b000ec0c14003b027d000ec16e4003b0035000ec2a14003b038b000ec2b3c003b04a9000ec015c003b0059000ec0244003b010f000ec29fc003b03a5000ec019c003b040d000ec0224003b0401000ec0074011b03010046c2ca4011b00cd0046c1e9c011b07d10046c1ecc011b07b50046c11b4011b00450046c270c011b04610538402260196008983d9802260f6a0089802080226008a0089801c80226007a0a708033c03241539001d836f80076066a001d819b8007604fa001d82dc800760da2001d8156800760572001d82af800760836001d806a800760b6e001d845b800760b3e001d82d1800760882001d82dd800760b8e001d83808007611fe001d82b7800760c4a001d806b800760ba6001d84e28007601b2001d84418007609fe001d8197800760d7a001d827480076003a006781998019e01e2006784a18019e0f020067816d8019e0e620067815e8019e0a620067828b8019e04120252800ec0244003b01c9000ec0164003b0441000ec16ec003b05c7000ec1144003b0b1d000ec19a4003b001d0033c2e1c00cf03f10033c033400cf07a70033c1f4400cf07b30033c11b413d9001d8274800760a02001d803a800760392001d8176800760eee001d811f8007604da001d85968007604ce001d819881f72000b00350002c13fc000b0b030002c2934000b0005000ec019c003b02bb000ec01f4003b001d0044c0d8c011303670044c0d74011306a70044c2804011309490044c0d14011305610044c05c4011302fb0044c086c0113021301ac401f6118e007d82ce801f60612007d8416801f60056007d804f801f6014208ae8015c0f840057009d01e540076006a001d8033800760576001d8002800760b6a001d82d88007609fe001d858180076149a001d800e800ae05f6002b80b5800ae0246002b8015801f60ef6007d8576801f61532007d84a7801f60646007d8164801f60a52007d8051801f600fa0089821f8022600ca0390803ec16c400fb02bb003ec01f4011301710044c0bb4011307650044c16cc011304a30044c16d4011305af0044c07840113083d0044c0224011900a3815d8028e09fe00a3826e8028e127e00a384ad8028e0db600a381048145a011b01e10046c16cc011b05af0046c031c011b01710046c16d4011b05b10046c0e24011b0a410046c0de4011b01250046c09b4011b023d0046c126c011b047f0046c150c011b008b0046c0774011b018d0046c0e1c011b084d0046c02940f910089815d8022600fa00898176802260eca008980098022600ca008981e480226011a0089823f802260232008980bc819ea00fb03df003ec019400fb006104ae400ae09fe002b82d8800ae0576002b817d800ae04b2002b80b5800ae0b6a002b82d9800ae0b5e002b8179800ae05da002b818f800ae14ee002b8534800ae0252002b805f800ae107a002b80b8800ae146a002b856b800ae04da002b83b2800ae146e002b823f800ae0056007d81ba801f600fe007d81c3801f60116007d811d801f6147e007d826f814f2005701710015c069c005701e10015c031c005704a30015c004c0057005d0015c1f140057018f0015c06d4005702730015c236c005703a10015c014c0057008b0015c0c0c0c7d) (ReplayFast.packedGroup 3 0x6650094c24ec025300ed0094c2e14025307ad0094c0334025301dd0094c064413610123812282e1a018705010061c0c04018703050061c2d14018708c50061c19fc018705c10061c179c0187045b0061c1164018708410061c2ca4018700cd0361402fe136600bf8482802fe164200bf82cb802fe0d3e00bf82cd802fe0b4a00bf82d08179a016306d10058c2a14016302ad0058c0ae4016304ff0058c1acc0163021b0058c211c01630afb0058c0a9c016302a50058c145c016302030058c1cec016306db0058c1ffc016308170058c13c4016304d30395402760952009d80f0802760b6e009d80bc802760232009d819a80276066e009d813e802761106009d82b7802760abe009d82dc802760626))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x250061c052c018701e10061c05e4018701190061c22dc0187059f0061c168c018702ed0061c1e7c018707a50061c24e4018702e90061c0024018700c30094c035c0253) (ReplayFast.packedGroup 0 0x12982db804a602960129845b804a61582012981f5804a60d3e01298066826ba0187))))
def a9 : List (Nat × Nat) := [(2,0x1c407f03f01f20f20668300144011), (14,0x7f03f01f20f2066830015a0a204901c0060011), (21,0x7803001580a80380100062011), (51,0x8f01fc09e03b010007c03a011), (62,0x3880f907803241800ac04c8100062011), (68,0xe801c508f03200fe07202f015006e02000f807402400e), (70,0x7f03f01f20f207083341800a204901c0042011), (78,0x38a0f9079038419a0c0054028813209203f81f40e2040018008003a011), (81,0x1f20f206683241760b70500274132092), (82,0x2200c806002881240500278100060029010007402200e), (83,0x17e08f03f810007f03e81e00dc066032013c07c036011008003e00e), (88,0x1fc0fc07c83c81e00e106a033c19a0c506002b41480a204f8264124084), (89,0x3c81900c506002a014409204201fc0fa0710278114080030014008003a011), (95,0x1c507903201800a204f024810007d03881b8080030010007803a011), (97,0x2200fe07903341900c506002ec15c0ad054828813c09204201fc0fa0710278114080030010007c03a011), (145,0x1e40e406f034019e0cd06282ec15e0ad0548288124084), (148,0x38a17e09703f81c80c806002b810007f03e819009804802000c003e00e)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb3a8059c0784016705b70059c05e4016701190059c0cd4016703370059c09f4016708830059c157c016705b90059c0c4c016708b70059c2d1401670ac10059c0e0c016704190059c1374016701f90059c2a0c016701410059c0e74016700b30061c07240187014d0061c1914018708510061c1564018704070061c12b40187012d0061c2b9c018708b902e7402ce073a00b38012802ce0a0a00b380fc802ce118a00b380bc802ce023200b38176802ce127200b3835b802ce13e200b38172802ce014e00b38229802ce126a00b3822d802ce08b200b382e0802ce078600b38420802ce07d600b3806681b0a014f04dd0053c164c014f067f0053c1194014f00a50053c2b9c014f08a90053c032411e500a5827f8029612b200a5828b80296040e074a800fc0274003f0005000fc16dc003f001d000fc0464003f0883000fc157c003f0337000fc0cd4003f0035000fc13fc003f0b03000fc22dc003f059f000fc168c003f001f0052c16ac014b0b470052c107c014b043d0052c24cc014b0a9b0052c0354014b01e50052c0504014b014d04d64007e0b6e001f80bc8007e0232001f819a8007e066e001f813e8007e1106001f82b78007e0abe001f81898007e116e001f82cf8007e0b46001f80f08007e003e00a5805f80296029600a580528029e01ae00a78053802ce039200b380a6802ce030e00b3852b802ce15a200b382dd82c9a014f00d50053c0094014f01190053c2a6c014f07a50053c23c416c100a580948029604fa00a580528029e060200a781828029e118a00a7820c8029e080e00a782f38029e10a600a785948029e029a00a781838030a003f0335000fc0cdc003f05b7000fc0294003f01e1000fc0464003f05b9000fc22dc003f059f000fc168c003f06b3000fc029c003f00d7000fc007c0167014d0059c061c016708530059c2b440167043b0059c16ec164d001f806b8007e01aa001f806c8007e0952001f80f08007e02f2001f808c8007e116e001f82cf8007e0b46001f854d8007e1276001f85b08007e0282001f84298007e0276001f80ed8007e0332001f80de8007e0dea001f81398007e0f5a001f81938007e02d2001f80768007e02be001f83d28007e004e001f800f802ce170a00b384ce802ce0aba00b38411802ce076200b382ff802ce061e058c8053c0cd4014f03370053c16dc014f00a50053c138c014f03010053c0784014f01790053c0464014f08b70053c0cbc014f02ed0053c0ecc014f041d0053c2d14014f0ac10053c1064014f05bb0053c1a7c014f01410053c214c014f014f0053c076c014f014d0053c0664014f07ef0053c1adc014f09f10053c09cc014f07ad0053c0b94014f00090053c05a4014f016d0053c0c8c014f07710053c19fc014f06210053c1754014f07750053c0914014f02e30053c0c84014f05c50053c0fac014f08190053c28a4014f094502034029603c200a580bc80296023200a5805980296014a00a7806a8029e0c5200a780b38029e08f600a783d68029e030e00a780cc8029e153600a7842982d5a014b02ed0052c2d14014b04190052c214c014b014d0052c1ae40149009d8002802760b6e009d800e802760232009d819a80276066e009d813e802760ade009d82af802760b72009d801a8027609fe009d858180276116e009d82cf802760b46009d831280276149a009d815c80276055a009d8542802760da2009d804e8029e06ca00a782d68029e089600a781dc8029e089200a782108029e126600a782de8029e01b200a7806b8029e0d3e00a782288029e155a00a782e98029e0b4a00a782d08029e0bce00a782cd8029e0b2e00a785678029e030e00a7859e8029e066600a784768029e0f0200a781918029e02be00a7815e8029e0eb600a782eb8029e05aa0516804ec2934013b0005004ec16e4013b0335004ec0cdc013b027d004ec00d4013b0a85004ec16dc013b001d004ec0464013b0883004ec157c013b0b03004ec05e4013b009d0053c0e3c014f03830053c2704014f038d0053c2764014f00d90053c0354014f00d70053c16ec014f05970053c19a4014f059b0053c179c014f05a10053c1694014f069f0053c232c014f0b270053c061c014f01970053c1e7c014f07a50053c039c014f09ff0053c11a40219009d800e80276000a009d82db8027602f2009d819a80276066e009d813e802760b72009d836880276055a009d801a802760572009d818f802760232009d8441802760abe009d81898027609fe009d858180276116e009d82cf802760b46009d804e8029e0b5600a782238029e06c200a785a38029e083e00a784998029e0b7a00a7854d8029e01b200a7806a8029e01ae00a7847f8029e00b200a780878029e030e00a783348029e0b9a00a7858d8029e066600a783698029e0f0200a7810d8029e057a00a782a38029e0a2e00a782e88029e011200a780338029e008a00a782018029e082200a783fc8029e09d200a781048029e05b200a7818780952013b001d004ec0014013b05b7004ec05e4013b0a4d004ec16e4013b0335004ec0cdc013b027d004ec00d4013b0a85004ec0464013b0883004ec157c013b0b03004ec0cbc013b01e1004ec0274014f04e30053c02c4014f00bf0053c029c0287012900a1c101c028708ab00a1c22a4028703b100a1c0d2c0287040f00a1c035c0287059b00a1c1684028705bb00a1c165c028700d900a1c169402870acf00a1c1a7c028701870593404a6019201298021823ca014f05b70053c157c014f01790053c0784014f00bf0053c0094014f014b0053c0c04014f03350053c0cdc014f027d0053c16e4014f06d10053c0ab4014f01190053c0c14014f08830053c15bc014f03130053c22dc014f059f0053c168c014f01230053c030c014f00590053c0724014f00910053c061c014f0a570053c09cc014f07ad0053c16ec014f016d0053c04a4014f00d50053c057c014f0b270053c1a7c014f09370053c1694014f05a10053c179c014f0b290053c0334014f05830053c197c014d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6690075c0ea401d708f10075c1adc01d7010f0075c0534138d00b382db802ce02f200b3808c802ce060a00b3819a802ce066e00b3813e802ce110600b382dc802ce116e00b382cf802ce0b4600b38312802ce03c200b38059803ae01b200eb806a803ae01ae00eb8061803ae0b4a00eb82d0803ae0bce00eb82cd803ae0b2e00eb857b803ae13b200eb80a5803ae03f200eb8053803ae039200eb80a6803ae030e00eb852b803ae0f5a00eb82dd803ae01d6012d8593804b60f9a05e08053c0094014f01e10053c05e4014f01190053c24ec014f07a50053c1e7c014f02e50053c23c4014f0b6100534030e03c200c380bc8030e0d3e00c385648030e119600c380ed8030e033200c3852b8030e0b76) (ReplayFast.packedGroup 2 0x3f009d000fc0014003f05b7000fc0074003f0119000fc0cd4003f0337000fc09f4003f0883000fc157c003f05b9000fc00d4003f0b03000fc22dc003f059f000fc168c003f02ed000fc05e4003f001f0059c02cc01d705ab0075c2d1c01d7041f0075c10f401d7038f0075c24cc01d700d90075c035401d701e50075c2a0c01d7))))
def a10 : List (Nat × Nat) := [(15,0xfe07e03e41e40cd06002b414409203f80c0040011), (78,0xfe07e03e41e40e1066830015a0a204900c0040011), (82,0xf907903681a809904a0248110087), (83,0x19782200f907903801a80cd060028813a099049023010807f03e81c40a804f0248114080030010007c022004), (97,0xd620f207003500fe07d03881900a804f02480c0040011), (148,0x7f03e81c409e03b010007c03a011)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb38221802ce168e00b381f2802ce083e00b38499802ce023200b380bc802ce153600b38009802ce094a00b3806c802ce01aa00b3806b802ce11fe00b3802b802ce021e00b380c3802ce0cd200b382e6802ce14fe00b3858d802ce075200b38199802ce0f0200b3818d802ce057a00b383d0802ce008a05d0803ac0cd400eb0337003ac09f400eb0883003ac157c00eb05b9003ac16dc00eb04a9003ac007c00eb00d9003ac035c00eb0115003ac01d4016701790059c0784016700b3005fc29fc017f00bf00a1c052c0287002500a1c050c028f01c900a3c061c028f0a5700a3c09cc028f05bb00a3c05c4028f0b2700a3c22fc028f069f00a3c166c028f05a500a3c16840bcd014384dd8050e0026079e8059c0784016700570059c0624016709bb0059c05c404e5007582b7801d6116e007582cf801d60b4600758312801d6066e0075819a801d60b6e007582af801d6003e0075806b801d60ba60075813e801d601aa007582e6801d601b200758254801d60b7200758368801d6055a0075815c801d611060075827f801d606b600758220801d6163a007581f0801d60b760075854d801d60cd200758009801d60b8e0075802b801d600b2007580e4801d600ea00b38087802ce0e0200b384e2802ce14fe00b3847f802ce074a00b38044802ce00ce00b38206802ce0166014381998050e0f020143818d8050e057a014383d08050e008a05d08059c1004016704e90059c22dc0167059f0059c168c016704410059c16ec016705c70059c1c04016708ff0059c114401670b1d0059c19a4016701150059c0bb4016700ad0059c0c3c016700cd0059c0fc40167055d0059c156c01670b2d0059c1f74016701a30059c170c0167023d0059c20ac016707650344402b611fe00ad83da802b60f6600ad852a802b6138608a0800fc106c003f03d9000fc2d14003f0119000fc0784003f0171000fc004c003f0273000fc061c13e1001d800280076066a001d819b8007604fa001d8441800760b72001d801a800761606001d852680076003e001d817d800760092001d800e802b6139e00ad821f802b6150a00ad804e802b6072200ad802e80eaa009302fb0024c0c14009300050024c16e4009303370024c0cd4009300350024c2c0c00930a4d0024c16ac009309330024c1a7c009305a50024c1684009305e70024c166c009300490056c0e3c015b0af70056c2cbc015b0061021e4012605f60049800280126066a0049819b8012604fa00498441801260b720049801a801261606004985268012605ee004980328012606d60049804e810f2003b001d0024c0014009305b70024c05e40093001f0024c0bec009303350024c0cdc0093027d0024c220c0093056f0024c157c009305b90024c00d4009304ff0024c2c0c009308b70024c167c009305a30024c1894009301e10024c0124015b00b30056c03ac015b00d50056c035c015b00ad00a1c01840287038900a1c17840287043b00a1c1374028701f900a1c1414028705bb00a1c1dfc02870b3b00a1c0b04028701dd00a1c25640287051700a1c26d4028706db00a1c032c0287020901ff402b6066e00ad819a802b601ae00ad806a802b603c200ad82db802b602f200ad8182802b604fa00ad82dc802b609fe00ad857b802b60b3600ad82f3802b60b4200ad82d2802b60d3e00ad8465802b60b9e00ad8096802b606ea00ad81d3802b609ba00ad80fc802b60a0a00ad82dd802b60efe00ad859d802b6058200ad80ee802b612b200ad828b802b6117200ad836d802b6034a00ad852a802b6041200ad83ee802b6015a039a8096c16dc025b03350096c0cdc025b027d0096c0354025b08cb0096c1a7c025b00d70096c0784025b01790096c220c025b056f0096c16e4025b0a830096c2bf4025b038d0096c0c3c025b05bb0096c2cec025b01dd0096c2954025b09310096c27bc121900eb81c1803ae083200eb8541803ae00c2039c8059c01240167001d0059c0784016700050059c16dc016701790059c007c016702fb0059c0c14016703350059c0cdc0167027d0059c220c0167055f0059c16e4016700350059c2c0c016708c70059c2934016702ad0059c2a14016706d10059c0274016708470059c0e0c0167038d0059c276401670afb0059c0dd40167031b0059c0a94016700d50059c035c016705bb0059c165c016705170059c052c0167059b0059c179c016705a10059c16940167069f0059c233c01670b3b0059c0694016701dd0059c0634016701bf0059c1ee4016707dd0059c1d64016706450059c0334016701690059c0e040167064b0059c26dc15850049800e8012603c200498002801260b6e004980bc80126003e0049817d801260ade004982af801260b720049819b80126066a0049801a8012616060049845b801260b3e004982d1801260c4a004980328012600ba00498024802ce0bc200b3821d802ce083200b381d1802ce0b7600b3806a802ce01ae00b3857e802ce167600b38187802ce03ba09b48024c12a40093001f0024c0174009300190024c0bdc0093001d0024c0784009300050024c16dc009301790024c0bec009301190024c0cd4009303370024c09f4009308830024c157c009305b90024c00d400930b030024c2934009302ad0024c1b44009308470024c2bec0093031b0024c145c0093009d0024c28e4009309050024c26cc009303a70024c0364009300d50024c035c009305970024c16ec009306690024c166c009305e70024c1684009305a50024c1a7c009308cf0024c2cec009301a50024c0624009301870024c06fc009307d70024c1ef4009304990024c27fc0093004903e9402760da2009d857d802760a2e009d815c8027609fe009d8058802760406009d827a81b6a003f0005000fc16dc003f001d000fc0464003f0335000fc0cdc003f027d000fc157c003f0b03000fc22dc003f059f000fc168c003f009d000fc007c016705ad0059c112c016704210059c10fc016709330059c0354016701e70059c23dc016708990059c06641679) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xa90803ac0bdc00eb001d003ac001400eb0335003ac0cdc00eb027d003ac157c00eb05b9003ac16dc00eb0035003ac2c0c00eb08b7003ac167c00eb05a3003ac293400eb02b9003ac0ab400eb06d1003ac01d4016703650059c16b4016704450059c112c016703b90059c0f9c016704210059c24cc016701190059c12a4016701710059c004c016700d90059c1a7c016705a50059c1684016705e70059c166c016705970059c2b3c016700570059c021c016701870059c1f1401670b3d0059c1254016703330059c1e5c0167031b03c0401d6066a0075819b801d604fa007582dc801d60da200758156801d6057200758441801d60abe007582db801d6116e007582cf801d60b460075803a802ce0b56) (ReplayFast.packedGroup 2 0xfc12a4003f001f0059c0354016700d70059c0454016700b3005fc05e4017f01e1005fc030c017f05a5005fc1684017f05e7005fc166c017f08bf005fc05c4017f0013005fc09cc017f067b005fc061c017f0199005fc11e4017f0a9b005fc214c16ad00b3858e802ce087200b380f1802ce0282))))
def a11 : List (Nat × Nat) := [(14,0x3f81f80f907903341800ad0510248060011), (15,0x7903c01c00d406403141800ac051024810807f03e813c08a040018008003a011), (36,0x7f03f01f20f2066830015a0a204901f0042011), (58,0xfe07e03e41e40e10668300144092018008003a011), (78,0x1fc0fc07c83c81e00e106a033c19a0c506002b41440a004f8264124084), (86,0x1c08d5e5540bf053823c08003f81f40dc054028013c09203e010007c01c004), (117,0xf907903801a80cf06683201800a204c82481080480200084038011), (150,0x6b10e283f81f20f206683001440a004f826412407f03e81c40920400180078038011)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb3821f802ce155a00b38156802ce150a00b38368802ce128e00b38423802ce072200b38199802ce063600b3800c802ce167a00b3833d802ce037e00b3824b8193a014f001f0053c0014014f03350053c0cdc014f027d0053c220c014f05b90053c00d4014f0b030053c029c0167043d0059c0194016700610059c0e3c01670a8301d44029e000a00a784418029e160600a785a38029e0b6e00a7819a8029e066e00a782af8029e083e00a7806c8029e0cd200a785268029e088600a7808c8029e003a00a781f28029e003e00a7817d8029e04fa00a782dc8029e006a00a7827f8029e057200a781568029e150a00a783688029e108e00a781c78029e06d600a7857d8029e063600a7800c8029e094a00a783598029e0a2e00a781018029e0e9200a7839d8029e0db600a781728029e05ea00a781778029e0f7a00a7802b81f4a0017001f0005c0bec0017001d0005c0014001703350005c0cdc0017027d0005c220c0017055f0005c16e4001705b70005c00d400170b030005c2934001700a70005c02cc001700eb0005c0364001700d50005c02fc001701790005c0784001700c30005c050c001700610005c00a40017014b0005c0e24001703df0005c2d84001704dd0005c05c4001702730005c01fc001701870005c063c001701970005c102c0017012d0005c0ba40017000b00a3c25040b81014380f08050e02f2014381ba8050e0746014384828050e072e014384d98050e09ba014380a08050e0b2e014380b88050e094e014383348050e0b36014381398050e0bce014380c38050e031e014380cb8050e037e014382d08050e0b4a014382e78050e025a014381748050e0016014382e08050e1282014384558050e11b60143833c8050e06360143845c8050e041e07888096c0454025b07bd0096c1d34025b00e70096c27fc025b047100864030e066a00c3819b8030e04fa00c384418030e0b7200c3817c8030e150600c380968030e13b200c382d28030e0b2e00c382d08030e0bce059a805fc058c017f0439005fc2a0c017f006101d2402ce014e00b3800f802ce05f600b3800e802ce000a00b3819a802ce066e00b3813e802ce0abe00b382dc802ce0b6e00b3801a802ce160600b38526802ce055a00b38542802ce0da200b38046802ce108e00b381bd802ce070600b384ec802ce15f600b380f0802ce063600b380b8802ce01aa00b382cb802ce0a2e00b38139802ce0b3600b380df802ce0bce00b383ac802ce0b4200b380d2802ce119e05a48053c007c014f02fb0053c0074014f00050053c15bc014f055f0053c16e4014f05b70053c0cdc014f03350053c00d4014f0b030053c22dc014f059f0053c168c014f0a4d0053c0bdc014f00650053c0174014f00a70059c058c016702250059c1064016703a30059c05e4016701e10059c05c4016700d50059c035c01670afd0059c09cc0167030f0059c0774136900a782548029e003e00a7802e8029e003200a7817d8029e003a00a780028029e066a00a7819b8029e04fa00a784418029e0abe00a782dc8029e0b6e00a7801a8029e09fe00a785818029e118e00a782ce8029e149a00a7815c8029e055a00a783688029e011a00a784238029e15f600a7808c8029e063600a7828b8029e00ea00a781d78029e068600a782f58029e07b200a781cb8029e0bc600a7806c8029e0d6600a781018029e0b2a00a783a48029e0e7600a7836d8029e0b9200a781728029e05ea00a781778029e0cd200a783e98029e00ae07bc803ac078400eb0179003ac046400eb0171003ac09cc00eb067b003ac06fc00eb049703274007e000a001f819a8007e066e001f813e8007e1106001f82af8007e0b72001f82db8007e006a001f85818007e116e001f82cf8007e0b46001f83128007e149a001f800f801d600ea00a782d68029e088a00a782258029e084200a781c88029e126600a7808c8029e01ae00a785428029e150600a782f08029e155a00a781d58029e03ce00a7847880db200eb001f003ac007400eb0005003ac0cd400eb0337003ac09f400eb0883003ac157c00eb05b9003ac16dc00eb0035003ac2c0c00eb08b7003ac167c00eb05a3003ac189400eb0a4d003ac01d4014f05ab0053c110c014f0b470053c0f94014f041f0053c0e3c014f09330053c0464014f01790053c2534014f00d90053c0354014f0a850053c1784014f010f0053c0534014f06690053c0794138d0075800f801d6003a00758002801d6066a0075819b801d604fa00758441801d60abe007582dc801d60b6e0075801a801d6160600758526801d600ea00a7826e8029e150a00a785418029e016600a7806c8029e01aa00a7806b8029e022a00a7805f8029e03c200a780618029e0b4a00a782d08029e0bce00a782cd8029e0b2e00a7845f8029e120a00a780b88029e004a00a781398029e030e00a783cf8029e05d200a6805fc0454017f08b7005fc167c017f05a3005fc1894017f0441005fc2c74017f03e1005fc10e4017f05bb005fc2534017f0669005fc078c017f05c7005fc043c017f014d005fc1c04017f09c504e3402ce083600b381ec802ce168a00b3820c802ce073a00b3808c802ce02f200b380f0802ce02e200b380a0802ce004a00b3803f802ce0f5600b38203802ce030e00b380cc802ce0a0600b3849c802ce13e200b3849e802ce0ab200b38174802ce0b8200b3818d802ce041a078a803ac0dec00eb038b003ac0e0c00eb09c1003ac05c400eb0119003ac078400eb094d003ac061c04e5001f800e8007e000a001f819a8007e066e001f813e8007e1106001f82af8007e0b6e001f85818007e116e001f82cf8007e0b46001f85268007e00ea001f800f802ce0b5a00b38222802ce089600b38210802ce087e00b38499802ce023200b3806a802ce03ce00b3847b802ce113200b380cc82cf2003f08b7000fc167c003f05a3000fc007c016705ab0059c110c01670b470059c107c01670aeb0059c10f4016709330059c2a6c016700d50059c0794016701410059c05341359) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1f820d8007e01aa001f82db8007e116e001f82cf8007e0b46001f83808007e11fe001f83128007e01ae001f84e28007e08a2001f806c8007e0cd2001f82208007e06b6001f81848007e05ca001f80038007e01da001f80738007e0002001f81e58007e0b26001f82718007e105e001f839a8007e1066001f82008007e05fe001f82eb8007e0112001f80ce8215a003b021b004e4002e000a000b819a8002e066e000b813e8002e1106000b82af8002e0b72000b82db8002e006a000b827f8002e1606000b845b8002e0b3e000b82d18002e149a000b800e8002e003e000b817d8002e014e000b8005802ce0b5a00b38222802ce07ce00b38210802ce139e00b3808c802ce02e200b38253802ce01ae) (ReplayFast.packedGroup 2 0x55845b801560b3e005582d1801560882005582dd801560b8e005583808015611fe005581848015602660055802a8023e1142008f801d8023e0f6e008f80e68023e10aa008f83228023e0e46008f80478029e081a00a785c380fc2013b08b7004ec167c013b05a3004ec2afc013b0695004ec2274013b040d004ec1c6400cd001f819b8007e066a))))
def a12 : List (Nat × Nat) := [(5,0x1fc0fc07c83c819a0c00510248060011), (14,0xfe07e03e41e40f0070835019e0cd062830015a0a204f8264124084), (15,0x3a01c5caa81c507803201800b8056826410807f038010006202000f8074022009), (42,0xfe07903c01c80de068033c19a0c506002b414409204202000fe07d03801b80d605d02a013c08c040018808003e01d0070034010007), (58,0x7802b00fe07d038817009e03c01800b402200c), (78,0xe040f0076035019e0cd06002c015a0a204e024811808604001fc0fa070030015009e040010007c03a011), (95,0x7c83c81e00e006a033c19a0c005102641240840380100042011)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9830059c0fa4016701410059c04ec0167014f0059c076c016701bd0059c201c0167058d0059c162c016708c90059c0c3c016702f50059c08040ea100a7820c8029e078600a781f58029e080e00a780a08029e027600a782ae8029e100e00a7854f80fea013b06b3004ec1404013b009d0053c0aa4014f02a10053c0a8c014f0b770053c1cb4014f04e301de4007e0612001f84418007e0ade001f82af8007e0b72001f82db8007e066e001f819a8007e116e001f82cf8007e0b46001f83128007e06b6001f82208007e163a001f820d8007e0872001f82dd8007e01b2001f806a8007e01ae001f808a8007e03c6001f80a08007e10a6001f82e38007e0cd2001f80a88007e03b6001f80ae8007e0e02001f84e28007e003e00a781d28029e00ce00a780448029e015a00a782068029e080200a781878029e019a00a781f88029e0aba00a782ad8029e13ce00a78367800aa003f08b7000fc167c003f05a3000fc1894003f05b7000fc0cdc003f0335000fc157c003f041b000fc035c003f0441000fc16ec003f05c7000fc2714003f0439000fc214c003f01bd000fc076c003f014f000fc04ec003f0141000fc078c003f0115000fc09f4003f0883000fc16e4003f06b3000fc154c003f001f0053c1034014f058b0053c201c014f058d0053c0bd4014f04010053c0c3c014f020103a84007e066a001f819b8007e04fa001f82dc8007e0aa6001f84418007e0d66001f817c8007e116e001f82cf8007e0b46001f83128007e0b6e001f82af8007e0836001f806b8007e0882001f82dd8007e0b8e001f84e28007e01aa001f806c8007e163a001f82548007e169a001f857e8007e0416001f83a88007e05ea001f81088007e0f42001f8004817020037000b000dc0c2400370005000dc0cd400370337000dc09f400370883000dc15bc003705b9000dc00d400370b03000dc231c00370a4d000dc2a140037001b000fc2764003f038b000fc165c003f009f000fc0284003f009b000fc17b4003f037b000fc0de4003f0b69000fc1574003f055b000fc0074003f05ff000fc2a7c0f09001b80058006e0612001b80028006e066a001b819b8006e04fa001b84418006e0ade001b82af8006e0b72001b82db8006e006a001b85818006e118e001b82ce8006e149a001b800d8007e013e001f80508007e0136001f80bc8007e03c2001f800f8029e01b200a7806a8029e01ae00a78053802ce117e00b381d7802ce068600b382f5802ce07c600b381dd802ce07a600b382cd802ce0bc600b382ae802ce0ab600b382f3802ce0b2a00b38367802ce0b4200b382e4802ce061e00b382d2802ce0cd200b38465802ce016600c381cb8030e025200c384688030e07ae00c380e68030e04da00c3832f80f52016704a90059c29fc01670a8b0059c072c0167058d01eb4029e001600a7800d8029e013600a780508029e000a00a7819a8029e066e00a7813e8029e0b7200a783688029e055a00a781848029e110600a782b78029e0b6e00a7801a8029e09fe00a785818029e149a00a7800e8029e00aa00a780948029e013a00a781e08029e07d200a782ae8029e0ab600a782ff8029e153e0784804ec1404013b0b87004ec0ef4013b04e3004ec2dec013b017f004ec0b2c013b0235004ec210c0a79005581cc80156072a005582ae801560ab600558091801560bfe0055854f81e12003f06d1000fc0ab4003f03d9000fc0f0c003f03eb000fc0074003f055d000fc156c003f0123000fc17fc003f0a9f03c24006e0952001b80028006e066a001b819b8006e04fa001b82dc8006e0da2001b85268006e006a001b85428006e055a001b815c8006e0016001b81848006e1106001b82b78006e0abe001b82db8006e1606001b845b8006e0b3e001b82d18006e0c4a001b82208006e163a001b820d8006e0b76001b806c8006e01aa001b806b8006e0b8e001b83348006e0b9a001b83808006e138a001b847f8006e003e001b81f08006e0056001b804b8006e0036005581f8801560aba005582ad801560d9e005581878015600aa009d81d280276013a00a781998029e0f0200a7818d8029e057a00a7836a8029e008a05d0804ec025c013b03f1004ec22dc013b059f004ec168c013b08ff004ec19a4013b0115004ec0c24013b02ed004ec0274014f07030053c0164014f01c90053c043c0159009d80008027613fe009d82c9802760082009d8110802760f66009d82c380276039a009d82c68103200ab04a9002ac0ab400ab04ff002ac29fc00ab021b002ac2a2c00ab01cb002ac251c00ab040d002ac0ccc0b19001f80028007e066e001f819a8007e0abe001f85268007e1606001f820d8007e01aa001f82db8007e116e001f82cf8007e0b46001f82208007e0b76001f82e38007e0e02001f847f8007e0c4a001f806b8007e138a001f82b78007e0ba6001f813e8007e0b9a001f84418007e163a001f806c8007e0cd2001f82dc8007e0da2001f801a8007e150a001f81568007e0572001f818f8007e0016001f81848007e09fe001f800e8007e074a001f800f8015600aa009d8199802760f02009d818d80276057a009d815380276054a009d828b802760ba2009d802280276011e009d8280802760d2a009d8435802760512009d8103802760a52009d816a81e0a011f03a50047c12a4011f040d0047c019c011f00c90047c016c011f0a810047c122c0f3100558220801560b76005582e3801560e020055858e801560cd20055808a8015606120055845b801560b3e005582d18015600aa008f802c8023e0392008f80878023e00ce008f80568023e081a008f80668023e170e03f0802ac22dc00ab059f002ac168c00ab0441002ac16ec00ab05c7002ac1c0400ab08ff002ac2c7400ab0669002ac045400ab0309002ac0bb400ab0577002ac1efc00ab067f002ac0ba400ab02e3002ac038400ab009d002ac0c9c00ab02d1002ac170c00ab01a3002ac0154011f07590047c06cc011f01df0047c019c011f07230047c1034011f00cd0047c2e1c07e1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8b70059c167c016705a30059c0274016700a70059c0364016700d50059c035c016705cd0059c02cc0267055d0099c030c026701230099c1b3c02670a9f0099c0c3c0267012d0099c214c026701db0099c295c0267058d0099c0ec40267034b0099c197c07f1012d8254804b6116e012d82cf804b60b46012d85b0804b60816012d81ff804b6136a012d80d3804b6090e012d80eb804b60fe6012d805b804b60172012d8456804b605ea012d8023804b60606012d814a804b60b82012d80fa81da2024704a90091c0f04024703c90091c2e3c024701a70091c214c0247013b0091c2004024702f50091c011c024705c10091c07d4024702990091c08c40ed100c380a0825ba016708c70059c0fbc0167) (ReplayFast.packedGroup 2 0x16700050059c0cd4016703370059c09f4016705b90059c154c016708830059c1acc01670a4d0059c2c0c016700350059c002c0167001b0059c007c016701e10059c16dc016701790059c026c016700370059c0284016703090059c15bc0167055f0059c13fc0167))))
def a13 : List (Nat × Nat) := [(13,0xfe07e03e41e40e1066830014409203f81f4040011), (15,0x38a0fe07903c01c00cd060028813209203f81f40e0040018808003a011), (42,0x7f03c81c80de068033c19a0c506002c015a0a204f026412408402000b805001e), (71,0x78030017409e03f81f40e005e02e013c08002000e806802200e), (78,0x7c83c81c80de067833418a0c005d82e01600ad051027c124084027810005c028), (83,0x1fc0f2072038019e0c806002e81600ad051026412408e04201fc0fa06e028013c09004001700a004001d), (89,0x3f81f80f907903341800ad051027c12407f03e808003a011), (97,0xd5e0e003f817c0a804f), (145,0x3f01c00cf06683001740af05682a0144092047021010007f03e813c0800280100074022004), (150,0xdb20fe072038019e0cd06002e816c0ad051024811c08404001fc0fa06e03201800a804f02000f803a004)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5cd000fc0c3c003f026f000fc09c4003f043d000fc05e4003f01e10096400760036001d802e8007605ee001d817d800760016001d818480076000a001d819a80076066e001d813e800761106001d82b7800760b72001d801a800761606001d8526800760da2001d80468007615f6001d804f800760142001d804d800760a2e001d800e8007e072e001f81e98007e0d66001f81018007e1516001f853e8007e0e76001f82698205a003b06d1000ec0ab4003b001d002a4006e0016001b81848006e000a001b819a8006e066e001b813e8006e1106001b82b78006e0abe001b82dc8006e0b6e001b801a8006e1606001b845b8006e0b3e001b82d18006e0c4a001b85268006e0036001f82d68007e088a001f82258007e0892001f82108007e1266001f82de8007e013e001f80508007e006e001f804d8007e01aa001f806b8007e0d3e001f81f38007e07a2001f81fb8007e0ba6001f85568007e0b4a001f82718007e0aba001f82ad8007e00be001f82d08007e0d9e001f854f8007e0826001f82f38007e080a001f83c28007e0946001f82cd8007e05f2001f85418007e0162001f857b8007e087e001f80f38007e11ee001f809d8007e123a001f80a78007e037a001f83408007e11ce001f84508007e0b86001f83508007e01be001f80d08007e0466001f80af8007e0e9e001f817f821620037000b000dc0c2400370005000dc0cd400370337000dc09f400370883000dc15bc0037055f000dc16e4003705b7000dc00d400370b03000dc22dc0037059f000dc168c00370a4d000dc006c003f05ab000fc110c003f041f000fc24cc003f009f000fc0284003f0037000fc026c003f0179000fc0354003f069f000fc23fc003f03e5000fc0f3c003f03f5000fc1694003f04e3000fc1574003f055b000fc017c003f05a1000fc1b3c003f0a9f000fc1044003f05e7000fc0c3c003f0403000fc1e14003f059b000fc121c003f02f9000fc02c4003f0af7000fc10f4003f01e5000fc26b4003f0293000fc0564003f07f3044e4006e0016001b81848006e000a001b84418006e0ade001b82af8006e0b72001b82db8006e066e001b819a8006e006a001b85818006e149a001b800d8007e0ef6001f800f8029e014e00ad8056802ce013e00b38050802ce013600b381ef802ce137a00b381dd802ce07a600b38187802ce0aba00b382ad81b3a015b03090056c09f4015b08b70056c167c015b05a30056c1894015b04410056c2c74015b041b0056c10e4015b038b0056c0f84015b002b0056c16ec015b00d90056c0354015b00d70056c0454015b01e30056c0504015b0a830056c025c015b05c70056c19a4015b03a50056c0fc4015b07010056c2714015b055d0056c156c015b091d0056c1b3c015b01510056c076c015b015d0056c0c3c015900a781848029e04fa00a7827f8029e014e00b38050802ce006e00b3804d802ce016601238091804ce0aba013382ad804ce02660147806a8051e0286014780a38055e0d9e0157854f81e12028f01e100a3c22f4028f039500a3c0f04028f059b00a3c213c028f05e700a3c076c028f05a100a3c2b240b49014381828050e09fe014382808050e16d2014381178050e00be0143826e8050e03f2014385738050e02fe014384ac8050e09ee00f08099c0e0c026703c30099c017c02670ac70099c1e140d9d012380f08048e02f2012384638048e077a012381f78048e06fa012381cc8048e07d6012384598048e0bda012381f98048e09c6012380a08048e03f2012382828048e01aa0123806b8048e0bce012382dd8048e0e5a012384c18048e0b42012381938048e0c12012380ed8048e0332012382d28048e0f5e012385bc8048e0d3e012383928048e019608c88059c0c140167027d0059c0be401670a830059c1acc01670af70059c0e24016703830059c0ddc0167038d0059c0ce4016703790059c0df40167059b0059c16ec0167055d0059c179c016706cf0059c2a7c016705a10059c0c3c0167037f0059c28940b4900a7813e8029e116e00a782cf8029e0b4600a783128029e088200a7858e8029e083600a7821c8029e071600a782dd8029e01b200a7806a8029e01ae00a7808a8029e03c600a780a08029e0a0a00a785418029e0b8e00a783348029e074a00a783808029e138a00a7834f8029e123a00a782d28029e02a200a780ed8029e02ba00a782d08029e015a00a783228029e0bce00a781878029e019a00a782068029e116600a780408029e045e017e800fc006c003f000b000fc0c24003f0005000fc220c003f056f000fc157c003f05b9000fc16dc003f0337000fc0cd4003f0035000fc2c0c003f0a4d000fc007c014f009f0053c0284014f009b0053c029c016703bb0059c0f4c016703df0059c26f40167055d0059c156c0167030f03674029e016600a785268029e160600a7801a8029e000a00a780058029e003600a7800f8029e03c200a782db8029e02f200a7804d8029e006e00a780508029e013e00a781848029e110600a782b78029e0abe00a782dc8029e066e00a7819a8029e09fe00a780998029e014e0123806c8048e0286012382ae8048e0ab6012380918051e0d9e0147854f81e120287039900a1c04a407d100a781f58029e0ab600a68099c09f402670a6f0099c179c026705a10099c2314026705a50099c0364026700d50099c1a7c02670ac90099c232c026705cf0099c1c44026701510099c076c026708bb0099c295c026705bb0099c04cc0287055d00a1c017c028709e700a1c0e540287034100a1c0efc028700cb0512404ce119601338463804ce077a013381cc804ce170a013382f6804ce09c601338012804ce16f601338468804ce16f201338065823220167000b0059c293401670b030059c00d4016700050059c006c0167001f0059c026c016700a10059c027c016703090059c220c0167056f0059c157c016705b90059c16dc016703370059c0cd4016706b30059c02cc026703bb0099c0f4c026703df0099c26f40267055d0099c0c3c0d9d) (ReplayFast.packedGroup 3 0x5582dc80156006a0055827f80156160600558463801560b3a0055852680156055a00558542801560da2005580468015615f6005584238015613b20055834980156013e005580508015601360055828b80156054e0055815280156053e005582f5801560bd2005584a98015609c60055834c801560e5a0055827881b72003f001b000fc0bec003f000b000fc0014003f0335000fc0cdc003f027d000fc220c003f056f000fc157c003f05b9000fc16dc003f0035000fc2c0c003f08b7000fc167c003f05a3000fc2934003f02f7000fc0194003f005d000fc0074003f00bf000fc1064003f03a3000fc027c003f009b000fc0364003f00d5000fc035c003f06b3000fc2bf4003f0225000fc0fbc003f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xafd0046c0274011b0af70046c2724011b037d0046c0c3c011b02710046c0e04011b05ef0046c069c011b04a30046c163c011b04870046c075c011b00b70046c02e4011b02f50046c0c0c011b046d0046c1704011b01f50046c0a640ed10055800d8015605f6005580058015606120055800280156066a0055819b8015604fa00558441801560ade) (ReplayFast.packedGroup 1 0x11b03350046c0cdc011b027d0046c220c011b056f0046c16e4011b05b70046c13fc011b02f30046c231c011b02f90046c2a0c011b06b30046c154c011b))))
def a14 : List (Nat × Nat) := [(13,0x1fc0fc07c83c819a0c00510248040011), (14,0x3f81f80f9079038419a0c0051024803a011), (15,0x3f81f80f907903341800a204901fc03a011), (42,0x3f81f80f9079038419a0c00510248038011), (70,0x7141f20f206683001600ad051028013e09904902000fe07d037017808002e01600a0038004), (161,0x4001f20f2078039019a0c806002ec1600af056828813209202000b805001c)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f800f801560ab600558013801560836005580248015606660055854c801560aba005583438015605fe00558114801560dd205928024c16cc009301a70024c16bc009300c70024c2ad40093070d04504009e02360ae4800fc0b84003f071d000fc2194003f07a9000fc106c003f02f1054b4006e0886001b82548006e084e001b800a8006e0882001b82dd8006e0b8e001b83808006e0d3e001b82d28006e0b42001b82f38006e0b36001b858e8006e003e001b800d8009e117e002780b98009e1412002782d98009e066a002782db8009e01ba002780898009e13f6002783cf8009e1526002780438009e092a0a64800fc12a4003f0015000fc04fc003f0441000fc16ec003f05c7000fc1c04003f0b1d000fc0ae4003f04ff000fc22dc003f059f000fc168c003f03f1000fc0074003f0335000fc16dc003f05b9000fc14ec003f00dd000fc036c003f0113000fc23fc003f0027000fc0604003f041b000fc1e7c003f0a93000fc1c84003f0277000fc015c003f0059000fc0244003f02ef000fc1e84003f02f5000fc007c009303a50024c0104009300450024c03340093092d0024c19fc0093003b04504007e0da2001f81da8007e0882001f82dd8007e0b8e001f83808007e0d3e001f82d28007e0b42001f82f38007e0b36001f82cb8007e0bc6001f82ca8007e163a001f817c8007e0d66001f85658007e0436001f839d8007e061e001f84438007e0402001f83e88007e0cfe001f803781002003b03f1000ec12a4003b02f7000ec1104003b05bb000ec171c003b0701000ec0ed4003b035b000ec22dc003b059f000ec168c003b05af000ec16c4003b05b3000ec16d4003b00c7000ec069c003b09fd000ec29a4003b03a5000ec23ac003b0043000ec008c003b005b000ec024c003b06d5000ec071c003b01c304054006e0886001b82548006e084e001b800a8006e027e001b82208006e0b76001b82e38006e0e02001b858e8006e116e001b82cf8006e0b46001b800d800760d36001d806e8007601b6001d8069800760b6e001d82dc8007613f6001d820d800760226001d847f800760e42001d813b80076055e001d83cf8007600ae001d802c800760392001d80d7800760f42001d817a80076003a001f81d28007e11d6001f80208007e008a001f82068007e0cfe001f84508007e0a02001f81178007e0076001f84968007e061e001f80658007e04d2001f827481002003b06d1000ec156c003b0441000ec16ec003b05c7000ec110c003b02b9000ec22dc003b059f000ec168c003b0625000ec0be4003b0acb000ec086c003b0a8b000ec0c3c003b0745000ec1034003b033305a14006e0952001b82138006e002a001b809f8006e0882001b82dd8006e0b8e001b83808006e0b4e001b858e8006e0572001b827f8006e116e001b82cf8006e0b46001b82268006e066a001b82d78006e0b62001b82d98006e0b6a001b80638006e034e001b85348006e0a02001b81178006e074a001b84758006e0086001b81138006e00b6001b80828006e0396001b83798006e0af2001b83708006e00ce001b82188006e0016001b82ad8006e0036001d829b800760b02001d829580076150e001d8199800760eba001d813a800760e1a001d816c8177a00370335000dc16cc003705af000dc031c00370507000dc2b8c0037089f000dc283400370333055a4002e066a000b82da8002e0a02000b833b8002e124a000b82388002e064e07de8002c00d4000b04ff0002c2c0c000b08b70002c167c000b05a30002c2934000b00050005c0cd4001703370005c16dc0017055f0005c15bc0017027d0005c002c003704db000dc135c00370709000dc0d8c00370367000dc0d7c0037035d000dc2b3400370351000dc1aac003705a5000dc0784003705bb000dc046400370179000dc0364003700d5000dc1684003708cd000dc179c0037059b000dc006c003b0359000ec0074003f09cd000fc214c003f02fb000fc0cec003f0561000fc1bbc003f062f000fc0c5c003f034d000fc0c34003f0505000fc1f2c003f01a7000fc22fc003f031b000fc1644003f009f000fc05c4003f0627000fc1e24003f0497000fc063c003f02e903e2400760e12001d82d2800760b42001d82f38007606ce001d80bc800760232001d80f080076116e001d82cf800760b46001d85668007603b6001d80cc80076164e001d804f800760142001d804d800760ad2001d81a3800761652001d81a6800760b1e001d8511800760692001d81878222200370709000dc1694003705a1000dc179c00370179000dc0464003701e1000dc0d44003708b7000dc167c003705a3000dc2b34003704ff000dc0bb400370821000dc207c0037056b000dc0bec0037021b000dc0cec003702e5000dc15940037033f000dc0c040037088b000dc04a40037034d000dc006c003b0b29000ec027c003b071f000ec061c0c4d001b80bc8006e0232001b81838006e0136001b80668006e1102001b831c8006e0c4606fa8005c0014001703350005c0cdc0017027d0005c220c001705b90005c2c0c0017001b0005c002c003b09cf000ec10fc003b001d002a4002e0036000b80058007e000a001f819a8007e066e001f813e8007e1106001f82dc8007e006a001f85818007e118e001f82ce8007e149a001f800f8012600aa0049805f80126013e0049802480236044a008d81ef802360bd6008d85418023600c209048024c2c0c009308b70024c167c009305a30024c007c009300550024c0014009305b70024c0cdc009303350024c00d4009305b90024c157c009308830024c09f40093001b0024c03ac009300d50024c030c009300d90024c2934009300bf0024c05e40093000b0024c026c009300a10024c027c0093077b0024c0bec009303090024c15bc009300490046c0784011b008d0053c0274014f055d0053c156c014f01430053c029c015b00610056c0e24015b03c90056c2b1c015b078503674029e06ea00a781ca8029e158e00a783c281b3a013b03ef004ec01840731) (ReplayFast.packedGroup 3 0xb80248002e0666000b800e8002e0cee000b80058007e141608be800ec0ae4003b04ff000ec1604003b0507000ec1424003b04e1000ec1c9c003b0a0d000ec0a44003b025103c64006e0886001b82548006e084e001b800a8006e027e001b82208006e0b76001b82e38006e0e02001b834f8006e0b4a001b82d08006e0bce001b858e8006e0572001b827f8006e116e001b82cf8006e0b46001b800d80076066e001d82d7800760b62001d82d9800760b6a001d800e8007e018e001f81368007e14d2001f85048007e060e001f81d28007e07c2001f85b68007e11d6001f80218007e045e001f85308007e0936001f802b8007e00b6001f803b8007e0396001f83798007e0dc2001f83fc8007e0862))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb82208002e0b76000b82e38002e0e02000b834f8002e0b4a000b82d08002e0bce000b82cd8002e163a000b845b8002e0b3e000b82d18002e0b5e000b82d88002e0b66000b82da8002e0d36000b80638002e14d2000b80d38002e074a000b84758002e0086000b802d8002e017a000b80828002e0396000b83798002e0af2000b83708002e0606) (ReplayFast.packedGroup 0 0xb82548002e084e000b800a8002e027e))))
def a15 : List (Nat × Nat) := [(2,0x7f03f01f20f20668300144011), (5,0x3880f907903c01c20cc062830014409904901fc0fa070020008003a011), (13,0xfc07c83c81e00e1066030014409904901fc0e0040018008003a011), (19,0x5540880134092030010007c02200c), (36,0x3811abc38817e08f02000fe07d02b008003e01d), (78,0x70030015c09e02000b8042011)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x64e801fc20d4007f0119001fc12a4007f08b7001fc167c007f0429001fc283c007f05cb001fc0ff4007f03ed001fc16ec007f069f001fc0074007f0415001fc09dc007f08ef001fc145c007f031b001fc1474007f051b001fc00fc008b03db0022c004c00e9003f8179800fe0a02003f811a800fe04c6003f83b4800fe09da003f8174800fe0e7e003f84f8800fe0d82003f80488249a003b0119000ec035c003b0a9b000ec061c164d001b80f08006e0572001b827f8006e0b5e001b82d88006e0b66001b82da8006e0cb2001b80d38006e14d2001b800d80076003e001d846080076003a003f82d0800fe013e003f8050800fe0136003f82f382db2003f016f05a4400760b5e001d82d980076018e001d80d3800760086001d8335800760e1a001d82548007605ee001d845b800760b3e001d8507800760b96001d8486800760e32001d855a800760de6001d80e58007603920ab6800dc031c003704a9000dc07840037039f000dc2414003709b3000dc047c0037016f000dc04fc00370015000dc165c003708db000dc166c003701b1000dc06bc003701b9000dc179c00370a1f000dc1e5c003707a1000dc16840037048f000dc11dc00370047000dc012c003705a5000dc19fc0037090d000dc00fc0037019f000dc02ac0037045b000dc117c0f7d000b801a8002e0572000b80028002e1606000b845b8002e0b3e000b82d18002e0c4a000b85268002e0882000b82218002e163a000b82138002e0b76000b82e38002e0e02000b834f8002e0b4a000b82d08002e0bce000b82cd8002e0b2e000b80058006e13b2001b85588006e14f6001b810e8006e066a001b819b8006e0b6e001b82dc8006e0a76001b83518006e05e2001b806e8006e01b6001b847f8006e0836001b84e28006e13f6001b813b8006e055e001b83688006e16fe001b85808006e0666001b81018006e113a001b81048006e074a001b80d28006e0802001b80658006e0f6a001b80e681ee200170b030005c2934001704410005c16ec001705c70005c1c040017069f0005c1694001705a10005c179c0017059b0005c0014001704270005c2c74001704430005c00d4001702b90005c22dc0017059f0005c168c0017013f0005c0054001704a90005c006c0017000b000ec0cdc003b05af000ec16c4003b05b3000ec16d4003b00c7000ec069c003b0a69000ec0e94003b08eb000ec010c003b005b000ec02f4003b01b1000ec1bcc003b0579000ec0074003f08bf000fc01f4003f0173000fc282c003f0085000fc106c003f07d5000fc19fc003f09ff000fc0114003f0499042d40076116e001d82cf800760b46001d8220800760b76001d82e3800760e02001d81d2800760b66001d800a800760952001d809f8007611d6001d802d800760396001d82d7800760086001d8063800760dc2001d8024800760666001d83fc800760862001d805e80076034e001d82bc800760606001d8379800760362001d8082800760d7e001d82da800760b62001d818480076163a001d827f800760a02001d800e8007e003e0055802280156083600558416801561532005581e5801560132005581f8801560ab60b7c8022c033c008b00d10022c2d9c008b071d03304007e09be001f82728007e09f6001f83948007e0656001f819381f52003b05b5000ec1404003b05b1000ec0c24003b0015000ec04fc003b0b1d000ec13fc003b001d000fc007c008b041b0022c20b4008b0a990022c0f2c008b00990022c0fc4008b055b05be4007e0606001f82548007e002a001f809f8007e0236001f83e18007e0fc2001f81938007e08e2001f85278007e0cfe001f84ff8007e13f203ca800ec0c0c003b0677000ec1394003b0471000ec1ca4003b032703ef4002e149a000b85818002e006a000b80028002e0036000b81848002e0886000b82548002e084e000b800a8002e027e000b82208002e0b76000b82e38002e0e02000b834f8002e0b4a000b82d08002e0bce000b82cd8002e163a000b815c8002e09fe000b845b8002e0b3e000b82d18002e0c4a000b800580076066a001d82db800760b72001d829d800760d46001d806e8007601b6001d847f800760836001d84e28007613f6001d83908007604ee001d815780076003a001f80228007e003e0055845f8015600560055804b8015603e20055854a80156059e005581f8801560fd60055827b801560d8e005583b9801560eba0055814180156043e081a8022c0e94008b040d0022c010c011d001f81d28007e116e001f82cf8007e0b46001f819a8007e01b6001f829d8007e0836001f813b8007e0b9a001f83518007e0c4a001f82b68007e0ba6001f83908007e0b6e001f858e8007e01ba001f84fd8007e0882001f82dd8007e0b8e001f84e28007e0e02001f847f8007e0b72001f800a8007e05ee001f835e8007e00aa001f82008007e0196001f836a8007e003e0045802080116008a00778275801de061600778277801de0cfe00778450801de113a0077854a801de111e0077801d801de033e007781e5801de06660077824d8199a00ab03a5002ac110400ab05bb002ac171c00ab0701002ac22dc00ab059f002ac168c00ab08ff002ac2c7400ab04e9002ac007c00ab00cd002ac0fc400ab055d04f34007e0a02001f84fd8007e0226001f800a8007e05ee001f83808007e0daa001f817a8007e0082001f80228007e0cfe001f82e08007e1142001f82e88007e0076001f80728007e046a001f84968007e04c6001f80888007e05be001f80868007e01e605c2800ec1b44003b02af000ec110c003b04a9000ec109c003b013f000ec0bdc003b0441000ec16ec003b05c7000ec1c04003b0b1d000ec0ed4003b035b000ec22dc003b059f000ec168c003b02f9000ec1acc003b0acb000ec086c003b030f000ec23bc003b0745000ec1d4c003b051f000ec0ccc003b0319000ec1cec003b08a1000ec07fc003b0201000ec164c003b0401000ec197c003b019f000ec072c003b01d5000ec1e5c003b048f000ec122c1119) (ReplayFast.packedGroup 3 0x5b828d8016e0a22005b839d8016e0402005b83c38016e0d32005b81428016e0516005b81468016e1036005b839f8016e09f2075c801fc16e4007f05b7001fc0cdc007f0335001fc1af4007f003f002dc0c2400b7009f002dc028400b7009b002dc015400b70a8b002dc0e7c00b70397002dc0e5400b7053b002dc138c00b70a9501ce4015607a60055835680156077a0055827182a52007f0179001fc0784007f02b9001fc13fc007f0045001fc0e7c007f02c5001fc086c007f0ac5001fc29a4007f0a75001fc085c007f0835001fc0c3c007f06b3001fc1cec007f01ff001fc080c007f003f029e401160952004580b780116027e0045800a801161556004580c480116037e004583cb801160932))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1d801f800760b6e001d80bc800760b72001d819b80076066a001d80f08007605ee001d815c8007609fe001d845b800760b3e001d802280076073e001d821480076141e001d82e580076058a001d810d800760b76001d834f80076106a001d800e8016e0d66005b820a8016e0ada005b813b8016e055e005b84778016e1596005b83a98016e0a3e) (ReplayFast.packedGroup 0 0x1d8526800761606001d801a80076000a001d8005800760036))))
def a16 : List (Nat × Nat) := [(5,0x7f03f01f20f2070830014409203f81c0040011), (13,0x3880fc07c83c81e00e1066030014409904901fc0fa071020008003a011), (14,0x3f81f80f907903841800a204901fc0fa030010007803a011), (15,0x10007d03d01c409a03b010007c03a011), (31,0x7141f20f207803841980c005d828813209203f81f40e2040010007803a011), (34,0x8003e81c40dc04d018008003a011), (42,0x7141f20cc06002c015c09902000b8058028)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x447001dc0ae4007704ff001dc27c400770059001dc043c00770187001dc2d4400770333001dc1d140077057f001dc1e040077021b001dc0c6400770511001dc147c0077051d001dc146c007703a9001dc22840077001b001dc10440077003b0020c22cc008306990020c0a2c008300410021c0a140087081b03ad4010609d2004181368010615b60041813080106047a0528801dc033400770603001dc24b400770041001dc00ec0cfd001d82d5800761266001d834f800760b4a001d82d0800760bce001d82cd800760b2e001d800a80076023e001d85a38007609fe001d817980076116e001d82cf800760b46001d82d7800760b62001d82d9800760b6a001d85b88007614d2001d84f4800760086001d800e801de00ee009780138025e0f3e009783ca8025e083e0097838e8025e15ae0097800180f3a00ef0043003bc128400ef00c7003bc015c00ef0059003bc23ac00ef06e1003bc04c400ef013d0450400760e0e03f4800dc009400370067000dc01640f3d0013817b8004e0016001380028004e006a001385818004e149a001380f08004e00360013819a8004e066e001382db8004e0b72001380bc8004e003a001380948004e004a001380a58004e002600778184801de013e00778050801de01360077803e801de00aa0077803b8025e02de0097809f8025e002a0097829d8025e0d460097806e8025e01b6009780468025e0122009782b68025e0e42009782ae8025e0ab6009782c38025e0126009785518025e10220097804b8026607c6009981ea80266077600998065802660cbe0099811080266039a009982c980266007207b4804bc2a8c012f014b004bc0094012f02f9004bc12a4012f02f7004bc08bc012f0689004bc0c3c012f06d5004bc0104012f067f004bc025c013304e3054a4025e0296009781e68025e077e0097832f8025e0072009780e6824b2012708c70049c167401270b910049c0ebc012703430049c17ac012705c90049c178c0b290091845b802460b7e009181d980246083a009181a78024607f6009182d28024601960091832f802460d96009180e680246121a0091801e81ed2011b05b90046c09b4011b008d0048c15b4012307210048c2b6c0123055d0048c156c012305290048c08f40d11008d81368023607b2008d81e180236045e008d810f819f200ef05b7003bc009400ef0179003bc16e400ef0337003bc0cd400ef04ff003bc22dc00ef059f003bc0bb400ef08c1003bc10a400ef0a0f003bc172c00ef03db003bc0f1400ef05bb003bc1a7c00ef0501003bc08bc00ef04e3003bc293c00ef0281003bc2a5400ef0663003bc14b400ef072f003bc156c00ef05bf003bc1a1400ef055d003bc149c00ef0325003bc161c00ef00d9003bc035c00ef02e7003bc132400ef09e7003bc0bfc00ef067f003bc192c00ef09ff003bc0ff400ef0039003bc038400ef015f003bc06740be5001382db8004e0296001380128004e02520013817c8004e02f20013808c8004e0b720013819b8004e066a001380f08004e05720013845b8004e0b3e001380228004e1182001382148004e141e001382e58004e0812001382d08004e0b760013834f8004e0bce0013801f8004e082a001382b68004e0e420013813b8004e055e001383688004e00ee001381fe8004e0196001380468004e060e001380478004e13e20013849c8004e00120013833f8004e00720013849a8004e125a00138009802461572009180c580246064e07aa8047c05e4011f01e10047c0724011f01870047c1eac011f07ad0047c05b40e49008d815780236116e008d82cf8023603c2008d80bc80236008a008d82e5802360d3e008d815c8023609fe008d81798023607da008d80468023e078a008f83608023e059e008f83f58023e0d8e008f81438023e0506008f840c8023e1026087c803bc078400ef0179003bc011400ef0429003bc16ec00ef05a9003bc04a400ef0409003bc283c00ef02ed003bc13a400ef00770047c09b4011f0adb0047c1574011f055b0047c14a4011f023d0047c1a24011f082b0047c1a1c011f07650047c08a4011f05010047c14f4011f02690047c0a74011f02150047c1a64011f0283028b401de116e007782cf801de03c2007780bc801de008a007782e5801de0d3e007780a5801de004a0077808c801de095200778179801de07da00778066801de0c7200778046801de078a00778360801de00ee008f83f58023e07b6008f82ec8023e02e2008f80098023e090a067a8046c05e4011b01190046c0784011b008d0047c0724011f00910047c061c011f09ab0047c05b40f55008d84f8802361272008d80048276a010b00590042c0724010b07b50042c12cc0f7500778180801de09c6007780f8801de10da00778418801de05fe007782ec801de02da0650801fc0464007f00d7001fc2c4c007f0187059340076149a001d858180076006a001d8002800760016001d800d80076007e001d800e801de06120077804f801de01420077804d801de00aa0077803b80216073e008581cb80216072a0085829d8021609c60085854a80e7200ef007d003bc16dc00ef0179003bc046400ef05b9003bc0cdc00ef01e1003bc0ae400ef04ff003bc086c00ef01fd003bc016c00ef0835003bc01d400ef016f003bc04fc00ef0077046d401f60d5e007d81eb801f60782007d827182a5200ef0015003bc04fc00ef04a9003bc06c400ef01af003bc06ec00ef08f5003bc1f0400ef02ef003bc042c00ef073f003bc0b940f7d007582db801d6066e0075819a801d609520075845b801d60b3e00758460801d6141e007582e5801d60812007581ed801d6078a007580d3801d609c60075854a801d60b7e0075806c801d601aa007584fd801d607fa00758063801d6090e00758588801d60392007580eb801d603b20075844a801d60fe60075805c801d605ea00758023801d6121a00758181801d60b82007584ff801d60cfe007580a4801d601ca007583df801d6021a00758174801d606220768802dc09c413b9) (ReplayFast.packedGroup 3 0x3b8321800ee0dc6003b80df82bca003b011f000ec0ce4003b037d000ec05ec003b0023000ec1944003b0939000ec01bc13c1001380058004e000a0013801a8004e1606001385268004e0026001d821580076003a003b8346800ee00760041818480106013e004180508010607ca004181e78010609c60a94801dc293400770b03001dc00d40077000b001dc004c00770005001dc10ac0077001d001dc16dc00770b47001dc0cd400770337001dc0374007709fb001dc16e40077068d001dc09dc007706d1001dc16ac00770933001dc22dc0077059f001dc168c007700db001dc23fc007702af001dc09e40077027b001dc1a8c0077069f001dc1694007705a1001dc179c00770015001dc047c0077))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1d853480076034e001d825180076070a001d84ec8007606ee001d81c6800761382001d81ba8007602de001d82cb800760bca001d82dd800761666001d82cd800760b52001d81c3800760bce001d82d0800760b4a001d834f80076166a001d8227800761682001d81c180076003a003b856d800ee15ae003b85a5800ee06f2003b80bb800ee162e) (ReplayFast.packedGroup 1 0x1d80f0800760572001d817980076118e001d82ce800760b32001d82d7800760b62001d82d9800760b6a001d854780076018e))))
def a17 : List (Nat × Nat) := [(9,0x7f03f01f20f2070830014409203f808003a011), (13,0xfe05002780ec06002000f807402200c), (14,0x3880f907903c01c20cc060028813209203f81f40e20400180080038011), (31,0xeac7032aa03140fe07d038813c092045018008003a011), (45,0x1e40e106c02e016e0af051027c132092), (58,0x7141f20cc06002e816c0b0051026411c08404001fc0fa06e028013008002c014008003a011), (62,0x1f20cc06002e816009902000e8058028), (66,0x22208003f81b80bc05701f008003e00e), (70,0x38a0f907903001760b705802bc1440920240100058028), (71,0x3ab1c0c2220fe03f81f40e205e028013c07c030), (72,0x1fc0c806002d810007f03e81b80d806402f015009a048020008003e00e), (73,0xaaa1c507c83c81c20cc06002c014409202000b8058028)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d80dd801360bce004d83e1801360b42004d82d2801360d3e004d802180136013e004d80508013601360b6e8021c05bc0087011f0021c078400870aab0021c150c008704b9058b400de00160037802e800de00320037817b800de05f60037801a800de05720037818f800de000a0037827f800de05e600378581800de116e003782cf800de0b4600378312800de149a00378197800de06b6003781da800de088200378221800de163a0037812b800de084e003782dd800de09520037809f800de0b8e00378380800de00260037819a800de066e003782db800de0b720037829d800de0d460037806d800de01ba0037841a800de022600378162800de0836003784e2800de11fe003784fd800de0d6600378477800de055e0037813b800de0ea60037836b800de0e8a0037818c800de0a3e00378187800de066600378450800de0e7600378178800de0402003780ff800de0802003782a0800de0b260037832f800de033e00378173800de01ca003780e5800de03b2003780ef800de10be00378086800de0f3a0037807d800de025600378345800de0c9e00378414800de093207d28009c16c400270a6902da4002e006a000b815c8002e000a000b827f8002e1606000b845b8002e0b3e000b82d18002e149a000b81768002e0016001381b28004e0b5a001382228004e0896001381dc8004e085a001384998004e023e001380b78004e0d3e001382d28004e0b42001382f38004e0b36001382cb8004e0bc6001382ca8004e0b920013800e8004e0026003781c8800de156200378501800de066a0037819b800de0b6e003782dc800de0d46003785c9800de05ca00378265800de155a00378157800de04ee0037835b800de0da2003785bf800de030e00378199814fa003b0445000ec13fc003b0309000ec2dcc003b009f000ec0284003b0b93000ec0f9c003b03d1000ec138c1529001385818004e000a001380058004e085a0013800a8004e08960013809f8004e0952001381b28004e0772001382d68004e12660013834f8004e0b4a001382d08004e0bce001382cd8004e0b2e001382f18004e0b2a001382e48004e149a001382228004e02de0013808f8004e0892001382de8004e006a0013815c8004e09fe0013845b8004e0b3e001382d18004e0c4a0013800980076066a001d819b800760b6e001d82dc800760d46001d85c98007601ba001d84f880076155a001d82b6800760e42001d81578007604ee001d84fd8007600ae001d8043800760206001d80c380076008a001d83d8800760ba6001d8368800761526001d83d0800760f82001d8199800760646001d824a8007605ea001d807a8007601e6001d83a2800760afe001d83c0800760e86001d83e2800760b82001d82e1800760436001d828e8007609e6001d82778007607ce001d811c800760756001d84ef8007604c604128009c00540027013f0009c12a4002703650009c0ee4002705ad0009c24cc0027069f0009c1694002705a10009c179c0027059b0009c165c002705e30009c1654002705c90009c16c4002705b30009c16d400270a690009c0eac002709df0009c015c002701050009c1e540027079f0009c1f0c00270457038e4002e006a000b815c8002e000a000b827f8002e1606000b845b8002e0b3e000b82d18002e00160013800980076003a003782d5800de168e00378215800de071e00378558800de14060037819a800de066e003782db800de0b7200378346800de03e20037806e800de055e0037813b800de079e00378368800de16fe00378050800de13ca00378199800de030e0af4800ec004c003b000b000ec0014003b0035000ec2c0c003b0a4d000ec0784003b001d001bc0c24006f009f001bc0284006f00370021c026c0087003b0021c0cd4008703370021c16dc008700930021c0154008701790021c01040087016f0021c14ec008700db0021c0374008709fb0021c010c009b014b0026c0264009b007d0026c0324009b084f0026c23cc009b01cd0026c0764009b01df0026c0134014f092d0053c236c014f067f0053c118c014f00f90086402660b6e0099829d80266066e0099819a8026601b6009980218026602960099835180266063e0099827f8026605e600998463802660b3a009980468026601220099804b8026609ba0099850180266043a0099851f8026603e20099851e822ba012f037b004bc0de4012f04e3054a4010e0b72004382db8010e066e0043819a8010e05720043827f8010e118e0043857b8010e0b36004382f38010e0b42004384628010e0b4a004382b68010e0e420043813b8010e0ab6004383688010e1196004380218025e0bde0097803b8025e04360097853a8025e11de009784558025e0636009782c78025e03be08da803bc13fc00ef0375003bc0e5400ef01f105014010e16fa095c8020c13fc008303850020c0f6c008303c50020c29ec00830a030020c1414008304cf0020c132c0083053d0020c07cc1081003b827f800ee151e0b6a800ec0784003b04ff000ec007400770335001dc0cdc007705b7001dc16e400770119001dc05e40077003b0020c2aac008301870020c065c008300410021c00940087014b0021c1e7c008707a50021c03f4008702e50021c043400870a030021c1174008709c1052c401060b6e004180bc8010603c20041855580106037e004180cb80106030e004180ee80106066e0041819a8010601ba0041806d801060d460041829d8010602de0041808c801060b72004185a98010613f6004184f88010613c6004183d28010615f20041807e8010601fe0041822e801060b36004183ac80106021a004182f380106034a004180a4801060b42004184868169200770179001dc0464007701e1001dc13fc007702ed001dc230400770a0f001dc0e14007705a1001dc137400770a7b001dc280c0077021d001dc179c007702e5001dc133c007704cb001dc166c007706b7001dc14f4007701c9001dc061c007707ab001dc05c400770af7001dc22fc0077084f001dc28f41151) (ReplayFast.packedGroup 3 0x87828f8021e0a360087839d8021e05e2008781008021e03fe008781fe8021e0a7a008781738021e00d20087834c8021e07da0087802b8021e117a008783608021e059e06c68034c13fc00d302850034c0a2c00d3028d0034c206c00d3073f0034c13e40eb90057824d8015e0602005784938015e00d20057804a8015e015e005784bb8015e091200a88000c0464000308350000c0364000300d70000c27ec00030b270000c061c000307bd0000c0b9400030001002bc1d2400af01ff02c94013600ba004d800c8013605ee004d827f801360b66004d80098013606d6004d81cf80136120a004d81d38013603c2004d808f8013602de004d809f801360b2e004d82dd8013611b6004d82cd80136037e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x182dc800060b6e0001819a8000600ba0001800c8000605ee0001817980006116e000182cf8000611820001821480006141e000182e5800060856000181cf800060b42000182dd800060d3e00018162800060d66000182f3800060b36000180008021e082a008782b68021e055e0087813b8021e11de008785658021e0ea6008781878021e0a22) (ReplayFast.packedGroup 1 0x180058000605f60001801a8000609fe0001815c80006149a0001858180006000a0001801b80006009a0001819b80006106a))))
def a18 : List (Nat × Nat) := [(0,0xfe07e03e41e40e1060028812407f02600c003a011), (5,0x1fc0fc07c83c81c20c00510248040011), (9,0xe203e41e40e1051027c132092), (14,0x3f81f80f9078033018009903f0100062011), (27,0x7f03f01f20f2070830014409203f81c003a011), (29,0x7101f80f907903c01c20cc060026412404001700b005001c), (32,0x1f20e106603141800af051026412404c02000b005001c), (33,0xeac7030b801fc0fa0710268114060011), (38,0x1c407e03e41e40f007083301800a204c82480fe071020008403a011), (43,0x2aa02d80fe04f01f00dc06002f014805802200a), (52,0x3f81f20d806b033c1920c706282d8140099), (59,0x1f20e1064830013c09902000a003c01c), (75,0x1f20c906002c013809902000b005001c)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5a10009c16940027069f0009c0e34002705bb0009c16cc0027038f0009c128c002701a70009c0e1400270a4d0009c002c002702fb0009c00640027016f0009c0784002700130019c0dd4006705af0019c031c006702b90019c01fc006703870019c00cc006f004d001bc00dc00a700430029c077400a701bf0029c19b400a707f10029c21bc1219004d800280136006a004d8547801360002004d858180136149a004d81768013606f2004d80268014e07060053856b8014e105a0053811b81d8a009b0b030026c0004009b00050026c00d4009b0a8f0026c2764009b05970026c166c009b05e70026c1684009b05a50026c1a7c009b038d0026c16ec009b0a4d0026c002c009b02fb0026c0064009b03850026c047c009b038f0026c004c009b031f0026c091c009b01b70026c0c1c0075003781c6800de0b76003782d4800de02de0037808f800de0b6600378016800de162e00378116800de070600378157800de160e0b4a8019c2c0c006700010019c0014006700350019c2a3c006709d90019c165c0067059b0019c179c006705a10019c16940067069f0019c113c0067038d0019c16ec00670a4d0019c002c006702fb0019c0064006703850019c047c0067038f0019c004c006705b50019c0ae40067031f0019c13fc006708c70019c1a6c006708350019c00cc006f08c5001bc1424006f0247001bc06dc006f052d001bc190c006f0307001bc08b415850033834d800ce071a003382dd800ce0b52003381c2800ce02de003382d9800ce09fe00338019800de02f60037858b800de06fa00378016800de15ae03788019c1a6c006701e10019c047c006705b30019c16bc006700c70019c194c00670b4b0019c0cb4006705230019c0b24006709030283400b61072002d8261800b60906002d80b282172003302b9000cc13fc003308b7000cc167c003305a3000cc18940033035b000cc0ed400330441000cc111400330443000cc2c7400330427000cc0e2c003305bb000cc2ac400330a7b000cc280c003305c7000cc0cd400330337000cc16dc003305b9000cc14ec003306a3000cc0bc4003304cf000cc132c00330701000cc036c003300dd000cc106c003309c5000cc164c003308ff000cc0abc00330277000cc07c4003306d1000cc2dfc003303cb000cc23e400330b01000cc0ccc0033031b000cc080c00330209000cc2274003303a5000cc1004003301a5000cc032c0033065f000cc126c0033006b000cc0754003301df000cc21140151000180058000605f60001801a800060572000180028000609fe0001858180006116e000182cf800060b46000185268000605ee0001800c8000600ba00018000800b60b5a002d8222800b60896002d8216800b6003a002d8525800b60756002d8254800b602de002d809f800b6023e002d8351800b6066a002d819b800b60b6e002d82dc800b61726002d8162800b6155a002d841a800b60ada002d8157800b604ee002d8477800b60d66002d83a2800b61596002d83a9800b60666002d8187800b60a22002d828f800b60a36002d8555800b60e76002d80c9800b6032a002d80df800b605e2002d8100800b60f82002d8327800b6080a002d8034800b601e6002d8248800b6091a002d834c800b613d6002d8054800b600e203f68000c002c0003005d0000c0064000302fb0000c00d4000302b90000c0014000304ff0000c2c0c00030a4d0000c0cbc000300370000c0134000303350000c0cdc000305b70000c16e4000308350000c0464000300010016c0c24005b009f0016c0284005b009b0016c00cc005b002d0029c015400a700930029c204400a700530039c14ec00e706a30039c01cc010f0a8b0043c01f4010f0087004ac1a34012b03e5004ac0f3c012b04e3054a4021e027e005a8039c017400e702f70039c28e400e703970039c28dc00e704e3054a4016e02de005b80f08016e02f2005b80d38016e11b6005b80ef8016e037e005b80dd8016e0f5e005b83e08016e0212005b80798016e14ae005b83ee8016e097606208029c0bec00a704ff0029c0ae400a708350029c156c00a703090029c05e400a708b70029c167c00a708c10029c10a400a705cb0029c10ac00a7039f0029c0f6c00a703c50029c16ec00a701e10029c12a400a702c50029c016c00a70a8b0029c138c00a703fd0029c102400a70a950029c031c00a704870029c069c00a705bf0029c036400a700d50029c2c4400a701d70029c077c00a707f30029c02dc00a7090d0029c0bd400a700530039c011c00e700df0039c067c00e7073b0039c236c00e70aa50039c19fc00e702f10039c07fc00e701850039c0c8400e7007302f940006006e000185268000616060001801a80006000a0001800580006009a000182db8000602f20001817d8000609fe0001815c80006066e0001841a800060b720001819a8000600ba0001800c8000605ee0001818f80006116e000182cf800060b46000180008021e0a76008783518021e01b60087806e8021e00a2008782d58021e168e008781b58021e0d1a008784998021e13f6008781628021e0d66008782b68021e055e0087813b8021e11de0087847f8021e1372008783a28021e0ea6008781878021e06660087818c8021e0a220087828f8021e0a36008784508021e0e76008781008021e03fe008782018021e00d2008782c98021e033e0087834c8021e0f76008781fa8021e03a60087803781f4200a301790028c046400a304ff0028c0bcc00a3032f0028c078400a304a90028c2aac00a3016f0028c04fc00a301890028c061c00a3018d0028c065400a301bf0028c1d6400a3064f0028c1f0400a30abb0028c236c00a301a30028c069400a304910028c126400a304970028c0cac00a300f50028c042400a301070028c042c00a307d30028c1ef400a304730028c20a400a302e50028c04ac00a300510043c17d4010f07490043c1e74010f02f10043c2184010f032d0043c066c010f075d0043c17dc010f03230043c1154010f047b0043c1f240f9d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x33827f800ce05720033819b800ce106a003382dc800ce066a00338179800ce116e003382cf800ce118200338214800ce141e003382e5800ce0856003381c2800ce0b42003382dd800ce0d3e003380f0800ce09ba0033853d800ce1406003382f3800ce05e200338172800ce099e003382cd800ce0a7a00338019800de0d82003782df800de01b20037806b800de164e003784fd800de0b26003780ee800de030e003780c7800de037e00378070800de0f7a00378431800de05d2003784a0800de0812003780d3800de094600378427800de15ee003781cf800de121600378162800de1662092e8019c0bec006704ff0019c0ae4006703370019c20d400670a7b0019c280c006704cf0019c14f4006702e70019c0b94006702f10019c1374006708b70019c167c006705cb0019c1a7c006704290019c16ec00670a0f0019c16dc006701190019c16e4006703350019c0bb4006703010019c1ce40067056d0019c0abc006702770019c0a34006702910019c1b4400670b010019c080c006702090019c14640067039f0019c0ff40067075d0019c00a4006700cb0019c052c006704f30019c015c0067008f0019c0fb4006707bd0019c1a64006702e90019c13541109001385268004e16060013801a8004e000a001380058004e05f6001380008004e003200138009800ce013e00338050800ce0136003a8009c2c0c002700010009c0014002700350009c2a3c002709d90009c165c0027059b0009c179c0027) (ReplayFast.packedGroup 1 0xce149a00338581800ce006a00338002800ce00160033817d800ce00020033800c800ce0026003382db800ce0232))))
def a19 : List (Nat × Nat) := [(0,0x1fc0fc07c83c81c20c0051024803a011), (9,0x7101fc0fc07c83c81c20c005102480fe011), (12,0x3f81f80f907903c01c20cc060028814009904901c008001c), (22,0x3f81f40e206c0328110076029), (25,0x7f03f01f20f2070830014409203f8130060011), (40,0x7c836019e0a004c81fc0fa07103201800a804f026812006001e00e8044018004), (45,0x33c0fe07d03c01c40c805c028013c09a04801d80a004400c)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4a10018c285c006308f50018c1e84006304770018c012c0063090d0018c1fb4006303df0018c298407910029800a800a6149a00298581800a6000a00298009800a60b6600298250800a60ef60029801a800a609fe0029845b800a60b3e002982d1800a60052003181db800c60b5600318223800c606c20031821e800c61266003180f2800c600ca0031834f800c60b4a003182d0800c60bce00318018800ce083e00338576800ce079e0033857a800ce0312003380cc800ce13ea003383fa800ce08ee0b628018c0194006301e50018c24cc006300150018c047c006305b30018c1284006301550018c04dc006302c30018c2d8c00630b6d0018c1fd400630199057a400a6002a0029808f800a60b66002980f0800a602de0029809f800a611b6002980d8800a6035e002980df800a6037600298139800a614c6002982a1800a60f86002983e0800a60d3600298014800c600ca0031802e800c6147603a28014c12e40053013f0014c0054005304a10014c287c005308f50014c1e84005307950014c11dc005300470014c012c005300ed0014c12ac005300f703ab400660b6600198250800660b6a001982d880066116e001982cf80066084a00198214800660b960019821580066024a001980f38006600ca0019809d800660b76001984d3800661422001980d38006608460019818e80066028a0019848380066073e001982628006612fe001984528006608ee0019810080066100a0019820a800660362001983cc80066062e0019817a80066152e00198359829ca002705b30009c1284002705b50009c0bdc002708b70009c167c002705a30009c1104002704430009c058c002704390009c109c002705bb0009c04fc002701e30009c0474002700150009c171c002707170009c1c04002705590009c2d8c002708a50009c11dc002701b104fa40006000a0001801a8000609fe000181798000616060001845b800060b3e000182d180006149a0001818f800060572000180058000605f6000180008004e003200138009800a60b5a00298225800a6085a0029800e800a6072200298499800a602de0029808f800a609ba00298558800a614f600298501800a6066a0029819b800a60b6e002982dc800a6172600298351800a605ca0029806d800a6055e0029813b800a6147e00298556800a60da2002985bf800a6160200298199800a604060029844e800a61556002981d5800a6030e002980df800a60052003183de800c610de00318174800c6128204128009c293400270b030009c00d4002700050009c002c002702fb0009c0004002700190009c0ae40027031f0009c13fc002702f30009c231c0027059d0009c0cbc002700130018c0cd4006303370018c16dc006305b90018c20d4006301190018c00cc006303090018c027c006300a10018c026c00630031001bc0154006f0093001bc0104006f0811001bc14ec006f06a3001bc00dc00770277001dc025c007706d1001dc137400770a03001dc23bc00770a3f001dc07c40077031b001dc22bc00770a3d001dc0f040077005b01e7400de066e00378020800de0a760037827f800de057e003781e1800de07b20037853d800de140600378282800de099e0037829e800de03e608408019c002c006702fb0019c00d4006704ff0019c0ae4006700130019c0cdc006708350019c16e4006703350019c293400670b030019c0014006700010019c0064006708b70019c167c006705a30019c00cc006f00dd001bc00dc007705ab001dc2d1c0077038f001dc1a3400770933001dc29ec00770a03001dc0abc00770277001dc1a7c007702f1001dc133c007701f1001dc1b4400770b7f001dc169400770593001dc0f3c00770b01001dc0ccc007705a1001dc2bd400770203001dc0824007705e7001dc063400770193001dc0ea4007708b5001dc126c00770223001dc032c0077006b001dc1224015100378009800de066e0037819a800de00660037806d800de0d4600378526800de16060037801a800de000a00378005800de05f600378000800de0032003782db800de02f20037808c800de09fe0037815c800de106a003782dc800de03c2003780b7800de1556003780ee800de037e0037801b800ee0076004d81578013604ee004d83688013611de004d818d801360eb2004d846d801360982004d819880136009a0053853d8014e1406005385a78014e1602005380f88014e00ee005381048014e0682005381d68014e0296005381df8014e0196065e8026c0cdc009b03350026c09dc009b05b90026c0ae4009b04ff0026c1d4c009b03810026c0de4009b05110026c147c009b01f10026c0b3c009b083b0026c1d24009b073f0026c1b1c009b04ed0026c13e4009b00690026c0994009b024903ae400ee0b6e003b80bc800ee03c2003b8555800ee030e003b80ee800ee066e003b819a800ee01ba003b829d800ee0232003b827f800ee0572003b841a800ee0b72003b815f800ee118a003b85a2800ee09ba003b853d800ee1406003b82f3800ee13f6003b8172800ee099e003b82cd800ee0f7a003b829e800ee05d2003b857c800ee1282003b84278101a006f05b7001bc05e4006f01e1001bc2aac006f01bf001bc0634006f016f001bc0cdc006f0335001bc0374006f00db001bc1a8c006f04ff001bc0ae4006f0835001bc16e4006f08b7001bc167c006f05a3001bc0bb4006f0301001bc00dc00770277001dc1b44007708ef001dc0c6c00770759001dc1304007701a3001dc0694007705bb001dc00ec009b0a7b0026c280c009b0b010026c0b94009b02090026c2274009b08cf0026c192c009b05a50026c0584009b05a10026c1d54009b05e70026c01b41169003b80cb800ee031a003b80bc800ee0232003b84ec800ee1382003b83a9800ee0b2e003b84fd800ee0a22003b82cd800ee0bce003b82d0800ee0b4a003b8465800ee1162003b8559800ee01c6003b80b0800ee021a003b843d800ee01ea067e801bc13fc006f02bf001bc29ec006f0a03001bc133c0e71) (ReplayFast.packedGroup 3 0x72a800cc16dc00330337000cc0cd4003302f7000cc0bb400330443000cc2c7400330163000cc10e400330427000cc12a4003301e3000cc214c00330117000cc050400330015000cc14ec003300dd000cc0534003309f3000cc155c003309fb000cc0bbc003307bf000cc0b940033073f000cc1d2c0033020b039e4004e05ee001380008004e000a0013801a8004e09fe001385818004e149a001382d98004e00260019800c800a6023e00298014800c616e20031804f800c601420031804d800c603c2003180b7800c6027e0031846d800c60362003180de800c6006200338032800ce044a003381f7800ce14c203c88018c2db4006305e70018c1684006305a50018c04fc006300150018c16cc0063))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x29834f800a60852002982dd800a602f20029808c800a6066e0029819a800a609fe00298139800a60f3e002983d6800a6007e00298193800a602e2002980b4800a602da00298174800a6001200298191800a6082a002981ed800a60c96002982b6800a60e420029815d800a60642002982e0800a60e8600298294800a609e60029827b800a60472) (ReplayFast.packedGroup 0 0x2982db800a6141e002984fd800a6116e002982cf800a60b96))))
def a20 : List (Nat × Nat) := [(0,0xfe07e03e41e40e10600288124011), (9,0x7101fc0fc07c83c81800a204901fc03a011), (12,0x1c507e03c81e00e006603001700a204c82480fe078038010003a011), (20,0x1c50b804402000f907903301800a204c82000fe07d03881300800300100074022004)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1bb000bc1934002f0713000bc2aac002f066f000bc298c002f0543000bc05ec002f0323000bc253c002f0959000bc0c64002f0023000bc2c34002f0167000bc00c4002f0033000bc299c002f0b6f000bc0cf4002f0393000bc0e9c002f0017001bc17ec006f00cf03e1400ce06ea003381be800ce15de03868018c16d4006305b10018c0de400630a6701ca4008e0b6a002382d88008e065e002382aa8008e14ce039c8009c22dc0027059f0009c168c002706250009c17840027043b0009c1064002700130011c16ec0047024701ef400660b66001980d3800660946001985268006616060019801a80066000a001980008006600120019800180066000e001980b78006603c20019808f800660b62001982d7800660ef60019827f80066065e001980118006600320031815d800c615da0031854c800c6045600318017800c602720031850c800c60fee003185ad800c6037e003180a2800c61556003182a1800c612ce003180bd800c606460031850b800c60caa00318128800c615c60031854b8156a005f05b30017c069c005f04a30017c0784005f08b70017c167c005f05a30017c1894005f05e10017c10ec005f03c90017c16ec005f05a90017c2d2c005f01770017c18ec005f06e30017c06fc15e5002382d98008e034e002382518008e0b6a002382d88008e09fe0023804f8008e01420023804d8008e16d60023850b8008e14ce002385b78008e0042002380a281fda004303df0010c29840791001985268006616060019801a80066000a001980008006600120019800180066000e001980b78006603c20019808f800660b6a001982d9800660b62001982d7800660ef60019827f80066065e001981768006602a600198009800661432001980d780066037e001980de800661556001982a18006613aa001981948006602f60019819180066062e0019850b800660caa001983a18006604da001981178006604a2001981278006609f2001983a5800660d0e001981728006605d606fc8009c0784002705b50009c16cc002705b10009c13fc002708b70009c167c002705a30009c1894002703890009c17840027043b0009c106400270a670009c16ec00270b0d0009c020c00270b170009c29840027022d01e44001e0b5e000782d98001e018e0007832c8001e0b6a000782d88001e0ef60007827f8001e116e000782cf8001e084a000782148001e0b96000782158001e070a000780928001e03ce000782dd8001e0d3e000782518001e034e000785338001e0b52000781cf8001e00c2000780a28001e16ba000784b58001e121a000783368001e024e0007801e8001e03be0007820a8001e10720007815d8001e15da0007854c8001e04560007858b8001e078a0007832081b8a000700090001c2934000700010001c1dec000700050001c00d4000704ff0001c2c0c0007032f0001c1104000704430001c2c74000704390001c109c0007038b0001c16ec0007011d0001c1374000705c70001c1c040007069f0001c1694000705a10001c179c0007059b0001c000c000f03350003c0cdc000f05b70003c16e4000f053b0003c1a8c000f00dd0003c036c000f041b0003c155c000f09fb0003c1c84000f00070009c0bec002700610009c1cfc00270af70009c2be4002702e50009c07c4002704a70009c05cc00270a4701e54001e13f60007845b8001e0b3e000782d18001e0c4a000784e28001e0282000783808001e023a000780f18001e02720007847e8001e1462000780ae8001e037a000785aa8001e1702000781848001e0f7e000780038004e07960013854a8004e09ee084a8001c10e40007011d0001c078c000701390001c2c74000704ff0001c16bc000705b10001c16cc000705b50001c03a400070a670001c0484000703a50001c0aec00070aed0001c2a640007022b0001c1c2c000701450001c0f2c000705290001c0bac000700210001c008c0007071d0001c1564000708070001c2964000703f10001c000c0027014d0009c0ca40027026d0009c08f4002707950009c0c240d1100098526800260002000983bd80026000a0009801a8002609fe0009858180026116e000982cf800260b46000981978002600260009819a80026066e000982db8002600320009808c8002602f200098004800be002a002f806e800be01b6002f8061800be005e003182d5800c6168e0031821e800c60d1a00318499800c613f6003180f2800c600ca00318518800c60f3e00318184800c6013e00318050800c607ca003181e7800c609c60a948017c22dc005f059f0017c168c005f05b70017c0cd4005f03370017c036c005f00c30017c0374005f06a30017c14ec005f00150017c05e4005f05b90017c0bdc005f01e10017c00bc006302fb0018c01940063005d0018c1a3c006302bb0018c0144006303090018c027c006300a10018c0894006303c90018c138c1529002f800a800be0b6e002f808c800be008a002f8184800be013e002f8050800be0052002f8347800be07be002f81e4800be09c60a948014c12a4005307fb0014c12640ff9000982db8002602f20009808c800260b720009819b80026066a0009827f80026116e000982cf80026084a0009846080026141e000982e5800260856000980f38002600ca0009809d8002610a6000980a0800260952000980a780026029a000980cc8002602b6000980ae80026037a000983f78002613f6000980148002606120009804f8002601420009804d8002607b6000981e28002607da0009827180026152a000982df8002601aa0009806b800260066000982c0800260aba000980188002605d200098017800260012003785ca800de0b82003782ad800de10820037854f800de0a0200748018c1efc00630031001bc039c021900338254800ce02f20033808c800ce062e0033815a800ce0566003384ac800ce11620033818c800ce01be00338086800ce006200338017800ce0fc6003380c2800ce02be003383ac800ce03460ab28018c1e84006307bf0018c11bc13fd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x17857a8005e0936001780c58005e03ba001780c68005e123209148009c000c00270a4d0009c2c0c002700350009c0014002700010009c0024002700070009c047c002705b30009c16c40027077b0009c13fc002701e10009c05bc002700190009c0bec002700170009c004c004302bb0010c2bb400430a990010c08ac0043094f0010c00bc004303230010c2864004301bf02a14005e0b6a001782d88005e09fe0017804f8005e01420017804d8005e16d6001785338005e16de0017804e8005e00c200208009c0bec002705b30009c069c0027016f0009c07840027011f0009c16bc002700c70009c16d4002705b10009c13fc00270013000bc04e4002f0a19000bc0184002f01df000bc06fc002f) (ReplayFast.packedGroup 2 0x8c0f3c002305ab0008c24cc0023069f0008c1694002305a10008c179c002303a90008c2dc40023011f0008c16bc002305b30008c031c002300270008c003c00230011000cc2964003303e5000cc2db40033071d000cc00e400330a61000cc05ec0033006f03614005e00c2001780f28005e018e))))
def a21 : List (Nat × Nat) := [(1,0x1fc0fc07c83c81800a204901fc0e0011), (3,0x1c407f03f01f20f207803801980c004c82480fe0710260100038011), (4,0x1fc0fc07c83c81800a204901fc03a011), (8,0x155038811007e03c01980c005c02780fe07c038817809a04902000a0040011), (9,0x7101fc0fc07c83c81800a204901fc0fa011), (11,0xed46af2aa02ec16e09e03f81c80e2061026812407603701800a403e011), (20,0x10007d03881840bc050026808003a00c)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x138080819ba002300070008c16e4002303370008c0cd4002300030008c002400230a4d0008c00040023077b0008c0014002300350008c13fc00230b030008c0784002300110009c0bec00270013000bc14ec002f00dd000bc005c004300610010c0084004703090011c027c004700a10011c2bdc0047059b0011c179c004708c50011c0aec004700970011c137400470a450011c1cfc004701f101dd4008602720021845b800860b3e002182d1800860b6e0021819a80086066e0021806d800860186002180b78008601ba00218351800860a76002180f0800860232002182dc8008609fe00218179800860cde002180ee80086031e002180cc80086037e002183e580086143200218515800860eb20021818b8008615ee002180d180086034a0021841a800860b36002182f3800861156002182d080086118a002182d28008604ee0021855980086121a002184f780086061e002180108008e148a0023857f80e5a004303750010c1acc13950017819a8005e066e0017806d8005e01ba001783518005e0b6e0017808c8005e09fe001781798005e116e001782cf8005e0b46001783128005e065e001781c48005e0bc20017821d8005e0d1e001785b08005e09ba001782dd8005e05760017813b8005e13f60017851f8005e0e7e0017836d8005e05ca001781488005e03e20017832a8005e0e86001781e48005e0a32001782798005e01420017835a8005e0a2e001780c38005e041e001783de8005e05d2077c8009c0bec002701e10009c16dc002701790009c0464002705b90009c0cdc002703350009c13fc002702f30009c0cbc002704250009c0e14002701410009c0184002704dd0009c0e7c00270a430009c0f6c0027009f0009c05c4002707ab0009c077400270013000bc1c84002f02bb000bc09dc002f073f000bc1b34002f0291000bc0c3c002f0655000bc0cb41099001381c28004e066e0013819a8004e09fe001385248004e0a1a0013829c8004e056a0013813f8004e0e4e001380788004e0ebe001384698004e0596081a8008c000c002301e10008c001c002305b70008c05e4002301190008c0cdc002303350008c002400230a4d0008c00040023077b0008c0014002300350008c13fc00230b030008c22dc0023059f0008c168c002308c70008c1674002300110009c14ec002700db0009c05bc002700c30009c004c002f0309000bc027c002f00a1000bc026c002f0055000bc005c004306710010c200c0043007d0010c0c8c0043008d0010c0084004702bb0011c1d0c004704f70011c2a5400470b9b045740086066a0021819b8008601b60021806e800860d460021829d800860b72002182db80086057e002185a28008614f2002184fd800860122039c800bc1a3c002f03df000bc0f24002f04e3054a4004e116e001382cf8004e0b46001382db8004e066a0013819b8004e01b6001380618004e02de0013806e8004e03c2001380bc8004e0232001383378004e030e001380cb8004e03320013847e8004e0d1e001385b08004e0e420b548008c000c002301e10008c001c002305b70008c05e4002301190008c16e4002303370008c0cd4002300090008c2934002300010008c1dec002300050008c00d4002304ff0008c2c0c002308b70008c167c002304250008c2304002304290008c172c002303850008c0504002305a10008c16ec0023069f0008c179c0023059b0008c0044002703090009c027c002700a10009c026c002703db0009c2bdc002703c50009c0fb4002704e30009c141400270a950009c0a04002704150009c156c002700d70009c03540027095f0009c076c002701990009c213c002704090009c2ae40027022f0009c0c9c0027052d0009c1cbc002705330009c20ac002707af0009c0c3c0e49001181c28004609ba00118214800460b760011845b800460b3e001182e580046084a001180f0800460b6e0011808c800460b720011819b80046066a0011827f8004605e6001181978004600220013820a8004e0ada001383908004e0576001380098005e078a001783608005e059e001784258005e0e7e001783a58005e0caa0017827b8005e04320017828c8005e10da001782688005e049608128009c0464002704250009c22dc0027059f0009c172c002704290009c16ec002700110009c1054002702770009c2304002705a10009c179c0027059b0009c0e14002704dd0009c1a7c002701410009c283c002701e10009c05e400270013000bc0ff4002f00170010c2bdc004300cb0010c00940043008f0010c27c4004309350010c1e94004309390010c19fc004305930010c0b94004304650010c0294004308dd0010c15ec004303190010c0734004304ad0010c24340043019f04264005e0232001780b88005e1296001780c381eaa002702bb0009c10a4002705bb0009c16a4002704dd0009c22dc0027059f0009c172c0027069f0009c283c002701190009c13fc0027022b0009c234c002705290009c0e7c002706bb0009c0094002707ad0009c061c002709350009c1e94002709390009c164c002702e50009c08140e950011834f8004603c20011806b8004601aa00118593800460332095e8003c000c000f00090003c2934000f00010003c1dec000f00050003c00d4000f04ff0003c2c0c000f08b70003c167c000f05a30003c16bc000f05b10003c16cc000f05b50003c031c000f00070008c047c002300130008c16ac002304470008c2d1c0023043d0008c0e3c00230b710008c24cc002301e50008c299c0023069f0008c0ea4002305a50008c0184002300190008c0044002f05bf000bc2bb4002f03cf000bc2bd4002f049b000bc062c002f01dd000bc0634002f0ad9048a40046116e001182cf800460b460011808f800460b56001184998004603ca001181d48004600c20011800c80046028a001185b880046088e001182da800460b66001182d8800460b5e0011800b8004200330145000cc0164003301c9000cc0534003301eb000cc228c00330559000cc04d41141) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x50001c00d4000704ff0001c2c0c000708b70001c167c000705a30001c0024000700030003c001c002303350008c0cdc002305b70008c16e4002301190008c05e400230011000bc16ac002f0b47000bc10ac002f043d000bc0e3c002f068d000bc24cc002f00dd000bc036c002f01e5000bc1374002f0721000bc0aec002f069f000bc27ec002f05a5000bc1684002f05e7000bc166c002f00170011c0084004702fb0011c01840047073f0011c2be400470af70011c0b940047065d0011c061c0f79002184fd800860282002180f28008602f20021808c8008614620012800bc0c24002f009f000bc0284002f03e5000bc0f3c002f04e3054a4004e02f20013808c8004e16aa001384f88004e032e) (ReplayFast.packedGroup 2 0x1304ff0004c1a6c00130a870004c14dc0013053904e94001e0b66000782518001e0b6a0007809c8001e03ce000780b78001e023e0007817b8001e002a0007809b8001e0e2e000780148001e0fda000784508001e0cf20007825a8001e037607c08001c00040007))))
def a22 : List (Nat × Nat) := [(1,0xfe07e03e41e40c005102480fe011), (3,0x3811abc3880fc03e81c40c204d024808003a011), (4,0x7101f20cc0640314178099), (9,0xaa811004202000fe07102f013c09a0450180080022004), (12,0x1c08d5e1c408882000fe061028013404001f), (16,0x1c08d5e55404201fc0e206102a013c09a0450180080022004)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := ReplayFast.packedGroup 1 0x560722001585338005607560015806280056002200158474800561442001583fb8005611420015805a82362002308e50008c06f410e5
def a23 : List (Nat × Nat) := [(8,0x8003e81b00c20550280124078020), (10,0x3811abc1fc0fc07c83c81c00c005d82dc13209204001f80fa07103601840b8050026812408003c01d80dc04001c)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1487 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 5, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1487 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<69) : outRef i%2≠0 → outRef i/2<1487 ∧ newAt (outRef i/2)=i := by
  by_cases he0_1 : i<64
  · have h := routePg0 ⟨i-0,by omega⟩
    rw [show 0+(i-0)=i by omega] at h
    exact h
  · have h := routePg1 ⟨i-64,by omega⟩
    rw [show 64+(i-64)=i by omega] at h
    exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<69 → wantedMask (newAt (0+i.val))=get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<69 → wantedMask (newAt (64+i.val))=get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<69 → wantedMask (newAt (128+i.val))=get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<69 → wantedMask (newAt (192+i.val))=get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<69 → wantedMask (newAt (256+i.val))=get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<69 → wantedMask (newAt (320+i.val))=get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<69 → wantedMask (newAt (384+i.val))=get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<69 → wantedMask (newAt (448+i.val))=get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<69 → wantedMask (newAt (512+i.val))=get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<69 → wantedMask (newAt (576+i.val))=get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<69 → wantedMask (newAt (640+i.val))=get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<69 → wantedMask (newAt (704+i.val))=get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<69 → wantedMask (newAt (768+i.val))=get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<69 → wantedMask (newAt (832+i.val))=get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<69 → wantedMask (newAt (896+i.val))=get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<69 → wantedMask (newAt (960+i.val))=get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<69 → wantedMask (newAt (1024+i.val))=get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<69 → wantedMask (newAt (1088+i.val))=get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<69 → wantedMask (newAt (1152+i.val))=get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<69 → wantedMask (newAt (1216+i.val))=get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<69 → wantedMask (newAt (1280+i.val))=get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<69 → wantedMask (newAt (1344+i.val))=get4 s24 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<69 → wantedMask (newAt (1408+i.val))=get4 s24 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 15, newAt (1472+i.val)<69 → wantedMask (newAt (1472+i.val))=get4 s24 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1487) : newAt i<69 → wantedMask (newAt i)=get4 s24 i := by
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
theorem oldPg0 : ∀ i : Fin 64, outRef (0+i.val)%2=0 → outRef (0+i.val)/2<8382 ∧ wantedMask (0+i.val)=rootMask (outRef (0+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg1 : ∀ i : Fin 5, outRef (64+i.val)%2=0 → outRef (64+i.val)/2<8382 ∧ wantedMask (64+i.val)=rootMask (outRef (64+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldEq (i : Nat) (hi : i<69) : outRef i%2=0 → outRef i/2<8382 ∧ wantedMask i=rootMask (outRef i/2) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2_H1_R2.H1 := by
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
